//! The encrypted wire carries a canonical FCW2 map of locators. All effects,
//! including action tokens, come from the receiver's local validated view.
use super::*;
use crate::backup::{decrypt_xwing_backup_blob, encrypt_xwing_backup_blob};
use fc_boundary::pcd::{v2::Receipt, OutputId};

impl Wallet<'_> {
    fn resolve(&self, c: &dyn Chain, loc: Locator, parent: Option<Hash32>) -> Result<Node> {
        let (pos, tx) = c.transaction(loc.txid)?.ok_or("detached native receipt")?;
        if pos != loc.position
            || tx.txid != loc.txid
            || pos.height > c.height()
            || pos.height > tx.expiry
        {
            return Err("detached native receipt".into());
        }
        let token = Token(
            *tx.ironwood
                .get(loc.action as usize)
                .ok_or("missing Ironwood action")?,
        );
        if c.spender(token)? != Some(loc.txid) || tx.check(token, tx.transition)? != loc.action {
            return Err("unselected action".into());
        }
        let mut n = Node {
            locator: loc,
            actions: [(loc.action, token)],
            transition: tx.transition,
            id: [0; 32],
        };
        n.id = n.inclusion(self.domain()).effect_id(
            parent
                .map(|event_id| OutputId {
                    event_id,
                    output_index: 0,
                })
                .into_iter(),
        );
        Ok(n)
    }

    fn verify_path(&self, claim: &NoteClaim, packet: &Packet, nodes: &[Node]) -> Result<()> {
        let path: Vec<_> = nodes.iter().map(|n| n.inclusion(self.domain())).collect();
        self.registry.verify(claim, packet, &path)
    }

    pub(super) fn seal(
        &self,
        invoice: &Invoice,
        note: OutputNote,
        claim: &NoteClaim,
        packet: Packet,
        locators: impl Iterator<Item = Locator>,
        c: &dyn Chain,
    ) -> Result<Outbox> {
        let mut nodes = Vec::<Node>::new();
        for loc in locators {
            nodes.push(self.resolve(c, loc, nodes.last().map(|n| n.id))?);
        }
        self.verify_path(claim, &packet, &nodes)?;
        let mut rows: Vec<_> = nodes
            .iter()
            .enumerate()
            .map(|(i, n)| {
                Ok((
                    n.id,
                    i.checked_sub(1).map(|j| nodes[j].id),
                    pack(&n.locator)?,
                ))
            })
            .collect::<Result<_>>()?;
        rows.sort_by_key(|r| r.0);
        let receipts = rows
            .iter()
            .map(|(effect_id, parent, evidence)| Receipt {
                effect_id: *effect_id,
                evidence,
                parents: parent
                    .iter()
                    .map(|p| (rows.iter().position(|r| r.0 == *p).unwrap() as u16, 0))
                    .collect(),
            })
            .collect();
        self.wrap(invoice, note, claim, packet, receipts, nodes.len() - 1)
    }

    pub(super) fn wrap(
        &self,
        invoice: &Invoice,
        note: OutputNote,
        claim: &NoteClaim,
        packet: Packet,
        receipts: Vec<Receipt<'_>>,
        depth: usize,
    ) -> Result<Outbox> {
        let ack = nonce()?;
        let private = pack(&(note.encode().map_err(|_| "invalid output")?, ack))?;
        let ad = invoice.encode()?;
        let delivery = encrypt_xwing_backup_blob(
            &private,
            None,
            &invoice.inbox,
            &nonce()?,
            &pack(&(&ad, claim.output.event_id, sha3_256(&packet.package)))?,
        )
        .map_err(|_| "encrypt native delivery")?;
        let metrics = ProofMetrics {
            fri_micros: 0,
            packet_bytes: packet.package.len(),
            verifier_bytes: packet.verifier.len(),
            receipt_bytes: 2 + receipts
                .iter()
                .map(|r| 37 + 3 * r.parents.len() + r.evidence.len())
                .sum::<usize>(),
        };
        let proof = pack(&(packet.verifier, packet.package))?;
        let plain = Envelope {
            claim: *claim,
            layer: Some(depth as u16),
            proof: &proof,
            encrypted_delivery: &delivery,
            receipts,
        }
        .encode(self.domain().context, &self.profile)
        .map_err(|_| "invalid native envelope")?;
        let wire = encrypt_xwing_backup_blob(&plain, None, &invoice.inbox, &nonce()?, &ad)
            .map_err(|_| "encrypt native envelope")?;
        if wire.len() > Envelope::MAX_BYTES {
            return Err("oversize delivery".into());
        }
        Ok(Outbox {
            wire,
            ack,
            acknowledged: false,
            metrics,
        })
    }

    pub(super) fn decrypt(&self, r: &Reservation, wire: &[u8]) -> Result<Vec<u8>> {
        if wire.len() > Envelope::MAX_BYTES {
            return Err("oversize delivery".into());
        }
        let ad = self.invoice_for(r)?.encode()?;
        let plain = decrypt_xwing_backup_blob(wire, None, &r.inbox, &ad)
            .map_err(|_| "invalid native envelope")?;
        Ok(plain)
    }

    pub(super) fn payload(
        &self,
        r: &Reservation,
        env: &Envelope<'_>,
    ) -> Result<(Packet, OutputNote, Hash32)> {
        let ad = self.invoice_for(r)?.encode()?;
        let claim = env.claim;
        let (verifier, package) = unpack(env.proof)?;
        let packet = Packet { verifier, package };
        let private = decrypt_xwing_backup_blob(
            env.encrypted_delivery,
            None,
            &r.inbox,
            &pack(&(&ad, claim.output.event_id, sha3_256(&packet.package)))?,
        )
        .map_err(|_| "invalid delivery")?;
        let (encoded, ack): (Vec<u8>, Hash32) = unpack(&private)?;
        let note = OutputNote::decode(&encoded).map_err(|_| "invalid native output")?;
        if !r.opening().matches(&self.registry.genesis, &note, &claim) {
            return Err("recipient opening mismatch".into());
        }
        Ok((packet, note, ack))
    }

    pub(super) fn verify_delivery(
        &self,
        r: &Reservation,
        wire: &[u8],
        c: &dyn Chain,
    ) -> Result<Credit> {
        let plain = self.decrypt(r, wire)?;
        let env = Envelope::decode(&plain, self.domain().context, &self.profile)
            .map_err(|_| "invalid FCW2")?;
        if env.receipts.len() > MAX_PAYMENTS + 1
            || env.layer != Some((env.receipts.len() - 1) as u16)
        {
            return Err("unsupported receipt depth".into());
        }
        let claim = env.claim;
        let (packet, note, ack) = self.payload(r, &env)?;
        let mut row = env
            .receipts
            .iter()
            .find(|r| r.effect_id == claim.output.event_id)
            .ok_or("missing tip")?;
        let mut nodes = Vec::new();
        loop {
            let parent = match row.parents.as_slice() {
                [] => None,
                [(i, 0)] => Some(&env.receipts[*i as usize]),
                _ => return Err("expected unary ancestry".into()),
            };
            let loc = unpack(row.evidence)?;
            if pack(&loc)? != row.evidence {
                return Err("noncanonical locator".into());
            }
            let node = self.resolve(c, loc, parent.map(|p| p.effect_id))?;
            if node.id != row.effect_id {
                return Err("effect identity mismatch".into());
            }
            nodes.push(node);
            let Some(next) = parent else { break };
            row = next;
        }
        nodes.reverse();
        self.verify_path(&claim, &packet, &nodes)?;
        Ok(Credit {
            claim,
            note,
            packet,
            nodes,
            ack,
        })
    }

    /// Return the acknowledgment only after durable credit. Re-inclusion of
    /// the same transaction can replace a detached credit before spending.
    pub fn receive(&self, c: &dyn Chain, wire: &[u8]) -> Result<Hash32> {
        self.check_chain(c)?;
        let mut j = self.load()?;
        let r = j.receive.as_ref().ok_or("missing reservation")?;
        let credit = self.verify_delivery(r, wire, c)?;
        if let Some(old) = &j.credit {
            if old.wire == wire {
                return Ok(credit.ack);
            }
            if j.pending.is_some() {
                return Err("reserved credit".into());
            }
            // Reproof uses fresh encryption. Only the same native transaction
            // may replace an existing receipt for this invoice.
            let old_id = old.path.last().ok_or("empty prior path")?.txid;
            if Some(old_id) != credit.nodes.last().map(|n| n.locator.txid) {
                return Err("invoice already paid".into());
            }
        }
        if c.spender(Token(r.token))?.is_some() {
            return Err("spent recipient seal".into());
        }
        j.credit = Some(Received {
            wire: wire.to_vec(),
            path: credit.nodes.iter().map(|n| n.locator).collect(),
        });
        self.save(&mut j)?;
        Ok(credit.ack)
    }
}
