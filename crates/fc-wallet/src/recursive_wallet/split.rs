use super::*;
use fc_pcd::pcd::backend::fri::prove_fixture_split;

#[derive(Serialize, Deserialize)]
struct PendingSplit {
    version: u8,
    event_id: Hash32,
    transition: Hash32,
    recipients: [u16; 2],
    invoices: [Invoice; 2],
    inclusion: Option<Hash32>,
    wires: Option<[Vec<u8>; 2]>,
    acknowledged: [bool; 2],
}

impl Worker<'_> {
    fn split_slots(&self) -> Result<[u16; 2], String> {
        self.profile.split_outputs(self.ordinal()?)
    }

    fn check_split_invoices(&self, slots: [u16; 2], invoices: &[Invoice; 2]) -> Result<(), String> {
        let hops = [self.profile.hop(slots[0])?, self.profile.hop(slots[1])?];
        let claims = [hops[0].claim()?, hops[1].claim()?];
        if claims[0].output.event_id != claims[1].output.event_id
            || claims[0].prefix != claims[1].prefix
            || claims[0].height != claims[1].height
            || claims[0].event_rank != claims[1].event_rank
            || claims[0].tx_position != claims[1].tx_position
            || invoices[0].txid != invoices[1].txid
            || hops[0].inbox == hops[1].inbox
            || invoices[0].opening.outpoint() == invoices[1].opening.outpoint()
        {
            return Err("Split invoices must describe two outputs of one event".into());
        }
        for (index, ((ordinal, invoice), claim)) in
            slots.iter().zip(invoices).zip(claims).enumerate()
        {
            let hop = self.profile.hop(*ordinal)?;
            if claim.output.output_index as usize != index
                || invoice.txid != hop.txid
                || invoice.opening.funding != hop.funding
                || invoice.opening.vout != 0
                || !invoice.opening.delivery().matches(&claim)
            {
                return Err("Split invoice differs from the approved output slot".into());
            }
        }
        Ok(())
    }

    fn load_split(&self) -> Result<PendingSplit, String> {
        let pending: PendingSplit = self.restore("split.pending")?;
        if pending.version != VERSION || pending.recipients != self.split_slots()? {
            return Err("unsupported Split journal or output slots".into());
        }
        self.check_split_invoices(pending.recipients, &pending.invoices)?;
        for ordinal in pending.recipients {
            let hop = self.profile.hop(ordinal)?;
            if hop.claim()?.output.event_id != pending.event_id
                || hop.transition != pending.transition
            {
                return Err("Split journal does not match the approved event".into());
            }
        }
        Ok(pending)
    }

    fn split_body(
        &self,
        pending: &PendingSplit,
        input: &Opening,
        parent: NoteClaim,
    ) -> Result<(u32, Vec<fc_pcd::pcd::application::Delivery>, Hash32), String> {
        let [left, right] = &pending.invoices;
        if left.opening.amount == 0
            || right.opening.amount == 0
            || left.opening.amount.checked_add(right.opening.amount) != Some(input.amount)
        {
            return Err("Split does not conserve the input".into());
        }
        let body_height = self
            .profile
            .hop(pending.recipients[0])?
            .claim()?
            .height
            .checked_sub(1)
            .ok_or("invalid Split height")?;
        let outputs = vec![left.opening.delivery(), right.opening.delivery()];
        let transition = EventBody {
            action: Action::Split,
            body_height,
            parents: &[parent],
            outputs: &outputs,
            spent: &[input.outpoint()],
        }
        .digest(CONTEXT)
        .map_err(|e| format!("{e:?}"))?;
        if pending.transition != transition
            || self.profile.hop(pending.recipients[1])?.transition != transition
        {
            return Err("Split intent differs from approved event".into());
        }
        Ok((body_height, outputs, transition))
    }

    pub fn prepare_split(&self) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let recipients = self.split_slots()?;
        if exists(&self.dir.join("pending"))? {
            return Err("input is already locked for a payment".into());
        }
        if exists(&self.dir.join("split.pending"))? {
            self.load_split()?;
            return Ok(());
        }
        let invoices: [Invoice; 2] = load::<Vec<Invoice>>(&self.dir.join("split.invoice"))?
            .try_into()
            .map_err(|_| "expected two Split invoices")?;
        self.check_split_invoices(recipients, &invoices)?;
        let pending = PendingSplit {
            version: VERSION,
            event_id: self.profile.hop(recipients[0])?.claim()?.output.event_id,
            transition: self.profile.hop(recipients[0])?.transition,
            recipients,
            invoices,
            inclusion: None,
            wires: None,
            acknowledged: [false; 2],
        };
        let (input, _, parent) = self.previous(true)?.ok_or("missing credited Split input")?;
        let (height, _, _) = self.split_body(&pending, &input, parent)?;
        if self.chain.tip().height != height {
            return Err("canonical input unavailable at Split preparation".into());
        }
        self.store("split.pending", &pending)?;
        println!("split_prepared={}", self.ordinal()?);
        Ok(())
    }

    fn split_event(
        &self,
        pending: &PendingSplit,
        input: &Opening,
        parent: NoteClaim,
    ) -> Result<Event, String> {
        let slots = pending.recipients;
        let claims = [self.check_claim(slots[0])?, self.check_claim(slots[1])?];
        let (body_height, outputs, transition_digest) = self.split_body(pending, input, parent)?;
        let historical = self.profile.chain(claims[0].height)?;
        let parent_points = vec![ChainPoint {
            height: parent.height,
            prefix: parent.prefix,
        }];
        let settlement = historical
            .witness(claims[0].event_rank, &parent_points)
            .map_err(|e| format!("{e:?}"))?;
        let spent = vec![input.outpoint()];
        let wire_slots = carrier_slots(&settlement.fact, &spent).map_err(|e| format!("{e:?}"))?;
        Ok(Event {
            label: "wallet-split",
            action: Action::Split,
            body_height,
            parents: vec![parent],
            inputs: vec![input.delivery()],
            outputs,
            spent,
            parent_points,
            tip: historical.tip(),
            projected: ProjectedEvent {
                claims: claims.to_vec(),
                pair: None,
                settlement,
                wire_slots,
                transition_digest,
            },
        })
    }

    pub fn include_split(&self) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let mut pending = self.load_split()?;
        let (input, _, parent) = self
            .previous(false)?
            .ok_or("missing credited Split input")?;
        let event = self.split_event(&pending, &input, parent)?;
        let root = pack_koala_root(&event.tip.prefix).ok_or("invalid Split root")?;
        match pending.inclusion {
            Some(prior) if prior != root => return Err("approved Split inclusion changed".into()),
            None => {
                pending.inclusion = Some(root);
                self.store("split.pending", &pending)?;
            }
            _ => {}
        }
        println!("split_included={}", self.ordinal()?);
        Ok(())
    }

    fn check_split_inclusion(&self, pending: &PendingSplit) -> Result<(), String> {
        for ordinal in pending.recipients {
            let claim = self.check_claim(ordinal)?;
            if pending.inclusion.is_none() || pending.inclusion != pack_koala_root(&claim.prefix) {
                return Err("durable Split inclusion required".into());
            }
        }
        Ok(())
    }

    pub fn finalize_split(&self, outputs: [&Path; 2]) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        if outputs[0] == outputs[1] {
            return Err("Split delivery paths must differ".into());
        }
        let mut pending = self.load_split()?;
        self.check_split_inclusion(&pending)?;
        if pending.wires.is_none() {
            let (input, parent_proof, parent) = self
                .previous(false)?
                .ok_or("missing credited Split input")?;
            let event = self.split_event(&pending, &input, parent)?;
            let verifier = self.verifier(self.ordinal()?)?;
            let proofs =
                prove_fixture_split(&self.profile.genesis(), &event, (&verifier, &parent_proof))?;
            let seal = |index: usize| {
                let ordinal = pending.recipients[index];
                if proofs[index].verifier != self.verifier(ordinal)? {
                    return Err("generated Split verifier differs from approved schedule".into());
                }
                self.seal_packet(
                    ordinal,
                    &pending.invoices[index].opening,
                    &proofs[index].proof,
                )
            };
            pending.wires = Some([seal(0)?, seal(1)?]);
            self.store("split.pending", &pending)?;
        }
        let wires = pending
            .wires
            .as_ref()
            .ok_or("missing finalized Split deliveries")?;
        for (file, wire) in outputs.into_iter().zip(wires) {
            write(file, wire)?;
        }
        println!(
            "split_finalized={} left_bytes={} right_bytes={}",
            self.ordinal()?,
            wires[0].len(),
            wires[1].len()
        );
        Ok(())
    }

    pub fn resume_split_slot(&self, slot: usize, output: &Path) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let pending = self.load_split()?;
        self.check_split_inclusion(&pending)?;
        let wire = pending
            .wires
            .as_ref()
            .and_then(|wires| wires.get(slot))
            .ok_or("no finalized indexed Split delivery")?;
        write(output, wire)
    }

    pub fn acknowledge_split(&self, slot: usize, packet: &Path) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let mut pending = self.load_split()?;
        self.check_split_inclusion(&pending)?;
        let wire = pending
            .wires
            .as_ref()
            .and_then(|wires| wires.get(slot))
            .ok_or("no finalized indexed Split delivery")?;
        if *wire != read(packet)? {
            return Err("acknowledgement does not match the indexed Split delivery".into());
        }
        if !pending.acknowledged[slot] {
            pending.acknowledged[slot] = true;
            self.store("split.pending", &pending)?;
        }
        Ok(())
    }
}
