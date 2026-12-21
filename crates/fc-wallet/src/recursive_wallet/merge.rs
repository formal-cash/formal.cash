use std::fs::File;

use fc_boundary::pcd::PairClaim;
use fc_pcd::pcd::backend::fri::prove_fixture_merge;

use super::*;

#[derive(Serialize, Deserialize)]
struct PendingMerge {
    version: u8,
    recipient: u16,
    invoice: Invoice,
    claim: Vec<u8>,
    transition: Hash32,
    parents: [Vec<u8>; 2],
    carriers: [(Hash32, u32); 2],
    inclusion: Option<Hash32>,
    wire: Option<Vec<u8>>,
    acknowledged: bool,
}

struct Tip<'a> {
    worker: &'a Worker<'a>,
    opening: Opening,
    claim: NoteClaim,
    proof: Vec<u8>,
}

/// The fixture's Merge wallet has two independent carrier credentials and one
/// journal for their joint spend.
pub struct MergeWorker<'a> {
    dir: &'a Path,
    left: Worker<'a>,
    right: Worker<'a>,
}

impl<'a> MergeWorker<'a> {
    pub fn open(
        public: &'a Path,
        left: &'a Path,
        right: &'a Path,
        height: u32,
    ) -> Result<Self, String> {
        let dir = left.parent().ok_or("missing Merge wallet directory")?;
        if right.parent() != Some(dir) || left == right {
            return Err("Merge requires two distinct wallets in one Merge directory".into());
        }
        let route = Profile::load(public)?.merge_route()?;
        let left = Worker::open(public, left, height)?;
        let right = Worker::open(public, right, height)?;
        if [left.ordinal()?, right.ordinal()?] != route.tips()
            || left.keys.funding() == right.keys.funding()
        {
            return Err("wallets differ from the approved Merge tips".into());
        }
        Ok(Self { dir, left, right })
    }

    fn lock_tips(&self) -> Result<[File; 2], String> {
        Ok([locked(self.left.dir)?, locked(self.right.dir)?])
    }

    fn tips(&self, unspent: bool) -> Result<[Tip<'_>; 2], String> {
        let read = |worker| {
            let (opening, proof, claim) =
                Worker::previous(worker, unspent)?.ok_or("missing credited Merge tip")?;
            Ok::<_, String>(Tip {
                worker,
                opening,
                claim,
                proof,
            })
        };
        let mut tips = [read(&self.left)?, read(&self.right)?];
        tips.sort_by_key(|tip| tip.claim.output);
        PairClaim::new([tips[0].claim, tips[1].claim])
            .map_err(|e| format!("invalid Merge pair: {e:?}"))?;
        if tips[0].opening.outpoint() == tips[1].opening.outpoint() {
            return Err("duplicate Merge carrier".into());
        }
        Ok(tips)
    }

    pub fn restore_tips(&self) -> Result<(), String> {
        let _locks = self.lock_tips()?;
        let tips = self.tips(true)?;
        println!(
            "restored_tips=2 slot0_amount={} slot1_amount={}",
            tips[0].opening.amount, tips[1].opening.amount
        );
        Ok(())
    }

    fn check_invoice(&self, recipient: u16, invoice: &Invoice) -> Result<NoteClaim, String> {
        let hop = self.left.profile.hop(recipient)?;
        let claim = hop.claim()?;
        if claim.output.output_index != 0
            || invoice.txid != hop.txid
            || invoice.opening.funding != hop.funding
            || invoice.opening.vout != 0
            || !invoice.opening.delivery().matches(&claim)
        {
            return Err("Merge invoice differs from the approved recipient".into());
        }
        Ok(claim)
    }

    fn load_pending(&self) -> Result<PendingMerge, String> {
        let pending: PendingMerge = self.left.restore("merge.pending")?;
        let recipient = self.left.profile.merge_route()?.merged();
        let claim = self.check_invoice(recipient, &pending.invoice)?;
        if pending.version != VERSION
            || pending.recipient != recipient
            || pending.claim != claim.encode().map_err(|e| format!("{e:?}"))?
            || pending.transition != self.left.profile.hop(recipient)?.transition
        {
            return Err("Merge journal differs from the approved intent".into());
        }
        Ok(pending)
    }

    fn snapshot(tips: &[Tip<'_>; 2]) -> Result<([Vec<u8>; 2], [(Hash32, u32); 2]), String> {
        let encode = |tip: &Tip<'_>| {
            tip.claim
                .encode()
                .map(|bytes| bytes.to_vec())
                .map_err(|e| format!("{e:?}"))
        };
        let carriers = tips.each_ref().map(|tip| {
            let outpoint = tip.opening.outpoint();
            (outpoint.txid, outpoint.vout)
        });
        Ok(([encode(&tips[0])?, encode(&tips[1])?], carriers))
    }

    fn body(&self, pending: &PendingMerge, tips: &[Tip<'_>; 2]) -> Result<(u32, Hash32), String> {
        let (parents, carriers) = Self::snapshot(tips)?;
        if (parents, carriers) != (pending.parents.clone(), pending.carriers)
            || tips[0].opening.amount.checked_add(tips[1].opening.amount)
                != Some(pending.invoice.opening.amount)
        {
            return Err("Merge must consume the two locked tips and conserve their sum".into());
        }
        let body_height = self
            .left
            .profile
            .hop(pending.recipient)?
            .claim()?
            .height
            .checked_sub(1)
            .ok_or("invalid Merge height")?;
        let digest = EventBody {
            action: Action::Merge,
            body_height,
            parents: &[tips[0].claim, tips[1].claim],
            outputs: &[pending.invoice.opening.delivery()],
            spent: &[tips[0].opening.outpoint(), tips[1].opening.outpoint()],
        }
        .digest(CONTEXT)
        .map_err(|e| format!("{e:?}"))?;
        if digest != pending.transition {
            return Err("Merge body differs from approved transition".into());
        }
        Ok((body_height, digest))
    }

    pub fn prepare(&self) -> Result<(), String> {
        let _locks = self.lock_tips()?;
        if exists(&self.left.dir.join("merge.pending"))? {
            self.load_pending()?;
            return Ok(());
        }
        if exists(&self.left.dir.join("pending"))? || exists(&self.right.dir.join("pending"))? {
            return Err("a Merge tip has a pending payment".into());
        }
        let recipient = self.left.profile.merge_route()?.merged();
        let invoice: Invoice = load(&self.dir.join("merge.invoice"))?;
        let claim = self.check_invoice(recipient, &invoice)?;
        let tips = self.tips(true)?;
        let (parents, carriers) = Self::snapshot(&tips)?;
        let pending = PendingMerge {
            version: VERSION,
            recipient,
            invoice,
            claim: claim.encode().map_err(|e| format!("{e:?}"))?.to_vec(),
            transition: self.left.profile.hop(recipient)?.transition,
            parents,
            carriers,
            inclusion: None,
            wire: None,
            acknowledged: false,
        };
        let (height, _) = self.body(&pending, &tips)?;
        if self.left.chain.tip().height != height {
            return Err("Merge must prepare at the common pre-inclusion head".into());
        }
        self.left.store("merge.pending", &pending)?;
        println!("merge_prepared={recipient}");
        Ok(())
    }

    fn event(&self, pending: &PendingMerge, tips: &[Tip<'_>; 2]) -> Result<Event, String> {
        let claim = self.left.check_claim(pending.recipient)?;
        let (body_height, transition_digest) = self.body(pending, tips)?;
        let historical = self.left.profile.chain(claim.height)?;
        let parents = [tips[0].claim, tips[1].claim];
        let parent_points: Vec<_> = parents
            .iter()
            .map(|parent| ChainPoint {
                height: parent.height,
                prefix: parent.prefix,
            })
            .collect();
        let settlement = historical
            .witness(claim.event_rank, &parent_points)
            .map_err(|e| format!("{e:?}"))?;
        let spent = vec![tips[0].opening.outpoint(), tips[1].opening.outpoint()];
        let wire_slots = carrier_slots(&settlement.fact, &spent).map_err(|e| format!("{e:?}"))?;
        let pair = PairClaim::new(parents).map_err(|e| format!("invalid Merge pair: {e:?}"))?;
        Ok(Event {
            label: "wallet-merge",
            action: Action::Merge,
            body_height,
            parents: parents.to_vec(),
            inputs: tips.iter().map(|tip| tip.opening.delivery()).collect(),
            outputs: vec![pending.invoice.opening.delivery()],
            spent,
            parent_points,
            tip: historical.tip(),
            projected: ProjectedEvent {
                claims: vec![claim],
                pair: Some(pair),
                settlement,
                wire_slots,
                transition_digest,
            },
        })
    }

    pub fn include(&self) -> Result<(), String> {
        let _locks = self.lock_tips()?;
        let mut pending = self.load_pending()?;
        let event = self.event(&pending, &self.tips(false)?)?;
        let root = pack_koala_root(&event.tip.prefix).ok_or("invalid Merge inclusion root")?;
        let [left, right] = event.projected.wire_slots.as_slice() else {
            return Err("Merge requires two distinct consuming slots".into());
        };
        match pending.inclusion {
            Some(prior) if prior != root => return Err("approved Merge inclusion changed".into()),
            None => {
                pending.inclusion = Some(root);
                self.left.store("merge.pending", &pending)?;
            }
            _ => {}
        }
        println!(
            "merge_included={} wire_slot0={left} wire_slot1={right}",
            pending.recipient
        );
        Ok(())
    }

    fn check_inclusion(&self, pending: &PendingMerge) -> Result<(), String> {
        let claim = self.left.check_claim(pending.recipient)?;
        if pending.inclusion.is_none() || pending.inclusion != pack_koala_root(&claim.prefix) {
            return Err("durable inclusion required for both Merge debits".into());
        }
        Ok(())
    }

    pub fn finalize(&self, output: &Path) -> Result<(), String> {
        let _locks = self.lock_tips()?;
        let start = Instant::now();
        let mut pending = self.load_pending()?;
        self.check_inclusion(&pending)?;
        if let Some(wire) = &pending.wire {
            write(output, wire)?;
            println!(
                "merge_resent={} wire_bytes={}",
                pending.recipient,
                wire.len()
            );
            return Ok(());
        }
        let tips = self.tips(false)?;
        let event = self.event(&pending, &tips)?;
        let verifiers = [
            tips[0].worker.verifier(tips[0].worker.ordinal()?)?,
            tips[1].worker.verifier(tips[1].worker.ordinal()?)?,
        ];
        let prove_start = Instant::now();
        let proof = prove_fixture_merge(
            &self.left.profile.genesis(),
            &event,
            [
                (&verifiers[0], &tips[0].proof),
                (&verifiers[1], &tips[1].proof),
            ],
        )?;
        let prove_us = prove_start.elapsed().as_micros();
        if proof.verifier != self.left.verifier(pending.recipient)? {
            return Err("generated Merge verifier differs from approved schedule".into());
        }
        drop(tips);
        let wire =
            self.left
                .seal_packet(pending.recipient, &pending.invoice.opening, &proof.proof)?;
        let wire_bytes = wire.len();
        pending.wire = Some(wire);
        self.left.store("merge.pending", &pending)?;
        println!(
            "merge_proved={} proof_bytes={} wire_bytes={wire_bytes} prove_us={prove_us}",
            pending.recipient,
            proof.proof.len(),
        );
        write(
            output,
            pending
                .wire
                .as_deref()
                .ok_or("missing finalized Merge delivery")?,
        )?;
        println!(
            "merge_finalized={} finalize_us={}",
            pending.recipient,
            start.elapsed().as_micros()
        );
        Ok(())
    }

    pub fn acknowledge(&self, packet: &Path) -> Result<(), String> {
        let _locks = self.lock_tips()?;
        let mut pending = self.load_pending()?;
        self.check_inclusion(&pending)?;
        if pending.wire.as_deref() != Some(read(packet)?.as_slice()) {
            return Err("acknowledgement differs from durable Merge packet".into());
        }
        if !pending.acknowledged {
            pending.acknowledged = true;
            self.left.store("merge.pending", &pending)?;
        }
        Ok(())
    }
}
