//! Process-oriented wallet worker for the registered settlement fixtures.

mod fixture;
mod merge;
pub mod native;
mod qualification;
mod split;
mod storage;

use std::path::Path;
use std::time::Instant;

use fc_boundary::pcd::{BackendId, ContinuationEnvelope, NoteClaim, ProofProfile};
use fc_boundary::{eval_hash_call, pack_koala_root, Hash32, HashCall};
use fc_csv::RecursiveV1;
use fc_pcd::pcd::{
    application::{
        carrier_slots, event_id, monetary_hash, Action, EventBody, ProjectedEvent, ANCHOR_VERSION,
    },
    backend::fri::{prove_fixture_event, verify_fixture_proof},
    fixtures::{Event, CONTEXT},
    settlement::{CanonicalChain, ChainPoint, SettlementIndex},
};
use serde::{Deserialize, Serialize};

use crate::backup::{
    decrypt_backup_blob, decrypt_xwing_backup_blob, encrypt_backup_blob, encrypt_xwing_backup_blob,
    sha3_256, XWingKem,
};

pub use fixture::{provision, provision_fork, provision_merge};
use fixture::{Hop, Invoice, Keys, Opening, Profile};
pub use merge::MergeWorker;
pub use qualification::audit_qualification;
use storage::{exists, load, locked, nonce, pack, read, unpack, write};

const VERSION: u8 = 1;
const JOURNAL_VERSION: u8 = 2;
const MAX_PROOF: u32 = 1024 * 1024;
const WIRE_LIMIT: usize = ContinuationEnvelope::MAX_BYTES;

#[derive(Serialize, Deserialize)]
struct Backup {
    version: u8,
    ordinal: u16,
    height: u32,
    prefix: Hash32,
    wire: Vec<u8>,
}

#[derive(Serialize, Deserialize)]
struct Pending {
    version: u8,
    ordinal: u16,
    invoice: Invoice,
    claim: Vec<u8>,
    transition: Hash32,
    inclusion: Option<Hash32>,
    acknowledged: bool,
    wire: Option<Vec<u8>>,
}

pub struct Worker<'a> {
    dir: &'a Path,
    public: &'a Path,
    profile: Profile,
    keys: Keys,
    chain: SettlementIndex,
}

impl<'a> Worker<'a> {
    pub fn open(public: &'a Path, dir: &'a Path, height: u32) -> Result<Self, String> {
        let profile = Profile::load(public)?;
        let keys = Keys::load(dir)?;
        let chain = profile.chain(height)?;
        if let Some(ordinal) = keys.ordinal {
            if profile.hop(ordinal)?.funding != keys.funding() {
                return Err("wallet identity differs from fixture carrier".into());
            }
        }
        Ok(Self {
            dir,
            public,
            profile,
            keys,
            chain,
        })
    }

    fn ordinal(&self) -> Result<u16, String> {
        self.keys
            .ordinal
            .ok_or_else(|| "mint authority cannot receive a payment".into())
    }

    fn next(&self) -> Result<u16, String> {
        self.profile.next_payment(self.keys.ordinal)
    }

    fn proof_profile(&self, ordinal: u16) -> ProofProfile {
        let branched = self
            .profile
            .fork
            .is_some_and(|route| ordinal > route.parent);
        let merged = self
            .profile
            .merge_route()
            .is_ok_and(|route| ordinal >= route.merged());
        ProofProfile {
            backend: BackendId::Fri,
            profile_id: sha3_256(if merged {
                b"fc-pcd-wallet-merge-fixture-fri-dev-fast-v3"
            } else if branched {
                b"fc-pcd-wallet-fork-fixture-fri-dev-fast-v2"
            } else {
                b"fc-pcd-wallet-fixture-fri-dev-fast-v1"
            }),
            max_layer: Some(if merged {
                79
            } else if branched {
                77
            } else {
                64
            }),
            max_proof: MAX_PROOF,
            max_delivery: 4096,
        }
    }

    fn verifier(&self, ordinal: u16) -> Result<Vec<u8>, String> {
        let verifier = read(&self.public.join(format!("v{ordinal:03}")))?;
        if sha3_256(&verifier) != self.profile.hop(ordinal)?.verifier_digest {
            return Err("verifier differs from approved fixture profile".into());
        }
        Ok(verifier)
    }

    fn check_claim(&self, ordinal: u16) -> Result<NoteClaim, String> {
        let hop = self.profile.hop(ordinal)?;
        let claim = hop.claim()?;
        let confirmations = self
            .chain
            .tip()
            .height
            .checked_sub(claim.height)
            .and_then(|depth| depth.checked_add(1))
            .ok_or("claim is outside canonical tip")?;
        if fc_zcash::ConfirmationPolicy::default().tier_for_depth(confirmations)
            < fc_zcash::ConfirmationTier::Fast
        {
            return Err("fixture payment lacks confirmation".into());
        }
        let point = self
            .chain
            .canonical_point(claim.height)
            .ok_or("claim is outside canonical tip")?;
        let fact = self
            .chain
            .facts_at(claim.height)
            .and_then(|facts| facts.get(usize::from(claim.event_rank)))
            .ok_or("missing canonical fact")?;
        let entry = eval_hash_call(
            &HashCall::MerkleLeaf {
                asset_id: CONTEXT.asset,
                tx_digest: hop.transition,
            },
            monetary_hash,
        );
        let anchor = eval_hash_call(
            &HashCall::Opret {
                version: ANCHOR_VERSION,
                merkle_root: entry,
            },
            monetary_hash,
        );
        if claim.context != CONTEXT
            || claim.output.output_index != self.profile.output_slot(ordinal)
            || claim.prefix != point.prefix
            || fact.txid != hop.txid
            || fact.tx_position != claim.tx_position
            || fact.unique_opret != anchor
            || claim.output.event_id != event_id(CONTEXT, fact.txid, hop.transition)
        {
            return Err("claim differs from canonical settlement".into());
        }
        Ok(claim)
    }

    fn ad(&self, label: &[u8], ordinal: u16, hop: &Hop) -> Result<Vec<u8>, String> {
        let mut data = label.to_vec();
        data.extend(self.proof_profile(ordinal).profile_id);
        data.extend(ordinal.to_le_bytes());
        data.extend(hop.claim()?.encode().map_err(|e| format!("{e:?}"))?);
        data.extend(sha3_256(&hop.inbox));
        Ok(data)
    }

    fn seal_packet(
        &self,
        ordinal: u16,
        opening: &Opening,
        proof: &[u8],
    ) -> Result<Vec<u8>, String> {
        let hop = self.profile.hop(ordinal)?;
        let mut ad = self.ad(b"fc-pcd-private-delivery-v1", ordinal, hop)?;
        ad.extend(sha3_256(proof));
        let encrypted_delivery =
            encrypt_xwing_backup_blob(&pack(opening)?, None, &hop.inbox, &nonce()?, &ad)
                .map_err(|e| format!("encrypt private delivery: {e:?}"))?;
        let plain = ContinuationEnvelope {
            claim: hop.claim()?,
            layer: Some(ordinal),
            proof,
            encrypted_delivery: &encrypted_delivery,
        }
        .encode(&self.proof_profile(ordinal))
        .map_err(|e| format!("{e:?}"))?;
        let encrypted = encrypt_xwing_backup_blob(
            &plain,
            None,
            &hop.inbox,
            &nonce()?,
            &self.ad(b"fc-pcd-payment-envelope-v1", ordinal, hop)?,
        )
        .map_err(|e| format!("encrypt continuation: {e:?}"))?;
        let wire = [b"FCX1".as_slice(), &encrypted].concat();
        if wire.len() > WIRE_LIMIT {
            return Err("encrypted continuation exceeds wallet limit".into());
        }
        Ok(wire)
    }

    fn open_packet(
        &self,
        wire: &[u8],
        unspent: bool,
    ) -> Result<(Opening, Vec<u8>, NoteClaim), String> {
        let ordinal = self.ordinal()?;
        let hop = self.profile.hop(ordinal)?;
        let expected = self.check_claim(ordinal)?;
        if wire.len() > WIRE_LIMIT
            || !wire.starts_with(b"FCX1")
            || XWingKem::keygen_from_seed(&self.keys.inbox) != hop.inbox
        {
            return Err("unsupported encrypted continuation or recipient".into());
        }
        let plain = decrypt_xwing_backup_blob(
            &wire[4..],
            None,
            &self.keys.inbox,
            &self.ad(b"fc-pcd-payment-envelope-v1", ordinal, hop)?,
        )
        .map_err(|e| format!("authenticate continuation: {e:?}"))?;
        let profile = self.proof_profile(ordinal);
        let record = RecursiveV1::decode(&plain, &profile).map_err(|e| format!("{e:?}"))?;
        let envelope = record.envelope(&profile).map_err(|e| format!("{e:?}"))?;
        if envelope.layer != Some(ordinal) || envelope.claim != expected {
            return Err("payment does not match the approved invoice claim".into());
        }
        let mut ad = self.ad(b"fc-pcd-private-delivery-v1", ordinal, hop)?;
        ad.extend(sha3_256(envelope.proof));
        let private =
            decrypt_xwing_backup_blob(envelope.encrypted_delivery, None, &self.keys.inbox, &ad)
                .map_err(|e| format!("authenticate private delivery: {e:?}"))?;
        let opening: Opening = unpack(&private)?;
        if opening.funding != self.keys.funding()
            || opening.vout != 0
            || !opening.delivery().matches(&expected)
            || (unspent && self.chain.has_spend_since_checkpoint(&opening.outpoint()))
        {
            return Err("recipient opening or carrier is invalid".into());
        }
        verify_fixture_proof(&self.verifier(ordinal)?, envelope.proof, &expected)?;
        Ok((opening, envelope.proof.to_vec(), expected))
    }

    fn local_ad(&self, label: &[u8]) -> Vec<u8> {
        [label, &self.keys.funding()].concat()
    }

    fn store<T: Serialize>(&self, file: &str, value: &T) -> Result<(), String> {
        let encrypted = encrypt_backup_blob(
            &pack(value)?,
            &self.keys.backup,
            &nonce()?,
            &self.local_ad(file.as_bytes()),
        )
        .map_err(|e| format!("encrypt wallet record: {e:?}"))?;
        write(&self.dir.join(file), &encrypted)
    }

    fn restore<T: serde::de::DeserializeOwned>(&self, file: &str) -> Result<T, String> {
        let encrypted = read(&self.dir.join(file))?;
        let plaintext = decrypt_backup_blob(
            &encrypted,
            &self.keys.backup,
            &self.local_ad(file.as_bytes()),
        )
        .map_err(|e| format!("authenticate wallet record: {e:?}"))?;
        unpack(&plaintext)
    }

    fn previous(&self, unspent: bool) -> Result<Option<(Opening, Vec<u8>, NoteClaim)>, String> {
        let Some(ordinal) = self.keys.ordinal else {
            return Ok(None);
        };
        let backup: Backup = self.restore("backup")?;
        if backup.version != VERSION
            || backup.ordinal != ordinal
            || self
                .chain
                .canonical_point(backup.height)
                .and_then(|point| pack_koala_root(&point.prefix))
                != Some(backup.prefix)
        {
            return Err("backup chain point is no longer canonical".into());
        }
        self.open_packet(&backup.wire, unspent).map(Some)
    }

    pub fn restore_payment(&self) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let (opening, _, claim) = self
            .previous(true)?
            .ok_or("mint authority has no credited payment")?;
        println!(
            "restored={} amount={} output_slot={}",
            self.ordinal()?,
            opening.amount,
            claim.output.output_index
        );
        Ok(())
    }

    pub fn receive_payment(&self, file: &Path) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let start = Instant::now();
        let wire = read(file)?;
        let (opening, proof, claim) = self.open_packet(&wire, true)?;
        if exists(&self.dir.join("backup"))? {
            let existing = self.previous(true)?.ok_or("missing credited payment")?;
            if existing.0 != opening || existing.2 != claim {
                return Err("conflicting credit for wallet invoice".into());
            }
            println!("duplicate={}", self.ordinal()?);
            return Ok(());
        }
        let tip = self.chain.tip();
        self.store(
            "backup",
            &Backup {
                version: VERSION,
                ordinal: self.ordinal()?,
                height: tip.height,
                prefix: pack_koala_root(&tip.prefix).ok_or("invalid chain root")?,
                wire,
            },
        )?;
        println!(
            "received={} proof_bytes={} verify_store_us={}",
            self.ordinal()?,
            proof.len(),
            start.elapsed().as_micros()
        );
        Ok(())
    }

    fn check_invoice(&self, invoice: &Invoice) -> Result<(), String> {
        let next = self.profile.hop(self.next()?)?;
        if invoice.txid != next.txid
            || invoice.opening.funding != next.funding
            || invoice.opening.vout != 0
            || !invoice.opening.delivery().matches(&next.claim()?)
        {
            return Err("outgoing invoice differs from approved fixture".into());
        }
        Ok(())
    }

    fn event_body(
        &self,
        invoice: &Invoice,
        previous: Option<&(Opening, Vec<u8>, NoteClaim)>,
    ) -> Result<
        (
            Action,
            u32,
            Vec<NoteClaim>,
            Vec<fc_pcd::pcd::application::Delivery>,
            Vec<fc_boundary::ZcashOutpoint>,
            Hash32,
        ),
        String,
    > {
        let genesis = self.profile.genesis();
        let (action, parents, spent) = if let Some((opening, _, claim)) = previous {
            if opening.amount != invoice.opening.amount {
                return Err("payment does not conserve amount".into());
            }
            (Action::Pay, vec![*claim], vec![opening.outpoint()])
        } else {
            if self.keys.funding() != genesis.authority.outpoint.txid
                || invoice.opening.amount != genesis.cap
            {
                return Err("unauthorized fixture mint".into());
            }
            (Action::Mint, Vec::new(), vec![genesis.authority.outpoint])
        };
        let output = vec![invoice.opening.delivery()];
        let body_height = self
            .profile
            .hop(self.next()?)?
            .claim()?
            .height
            .checked_sub(1)
            .ok_or("invalid height")?;
        let digest = EventBody {
            action,
            body_height,
            parents: &parents,
            outputs: &output,
            spent: &spent,
        }
        .digest(CONTEXT)
        .map_err(|e| format!("{e:?}"))?;
        if digest != self.profile.hop(self.next()?)?.transition {
            return Err("intent differs from approved fixture transition".into());
        }
        Ok((action, body_height, parents, output, spent, digest))
    }

    fn read_pending(&self) -> Result<Pending, String> {
        let pending: Pending = self.restore("pending")?;
        let expected = self.profile.hop(self.next()?)?;
        if pending.version != JOURNAL_VERSION
            || pending.ordinal != self.next()?
            || pending.claim != expected.claim()?.encode().map_err(|e| format!("{e:?}"))?
            || pending.transition != expected.transition
        {
            return Err("pending intent differs from the approved profile".into());
        }
        self.check_invoice(&pending.invoice)?;
        Ok(pending)
    }

    pub fn prepare_payment(&self) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        if exists(&self.dir.join("pending"))? {
            self.read_pending()?;
            println!("pending={}", self.next()?);
            return Ok(());
        }
        let invoice: Invoice = load(&self.dir.join("invoice"))?;
        self.check_invoice(&invoice)?;
        let previous = self.previous(true)?;
        let (_, height, _, _, spent, transition) = self.event_body(&invoice, previous.as_ref())?;
        if self.chain.tip().height != height || self.chain.has_spend_since_checkpoint(&spent[0]) {
            return Err("canonical input unavailable at prepare".into());
        }
        self.store(
            "pending",
            &Pending {
                version: JOURNAL_VERSION,
                ordinal: self.next()?,
                invoice,
                claim: self
                    .profile
                    .hop(self.next()?)?
                    .claim()?
                    .encode()
                    .map_err(|e| format!("{e:?}"))?
                    .to_vec(),
                transition,
                inclusion: None,
                acknowledged: false,
                wire: None,
            },
        )?;
        println!("prepared={}", self.next()?);
        Ok(())
    }

    pub fn record_inclusion(&self) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let mut pending = self.read_pending()?;
        let claim = self.check_claim(self.next()?)?;
        let root = pack_koala_root(&claim.prefix).ok_or("invalid inclusion root")?;
        if pending.inclusion.is_some_and(|value| value != root) {
            return Err("pending inclusion changed".into());
        }
        if pending.inclusion.is_none() {
            pending.inclusion = Some(root);
            self.store("pending", &pending)?;
        }
        println!("included={}", self.next()?);
        Ok(())
    }

    pub fn finalize_payment(&self, out: &Path) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let time = Instant::now();
        let mut pending = self.read_pending()?;
        let claim = self.check_claim(self.next()?)?;
        if pending.inclusion != pack_koala_root(&claim.prefix) {
            return Err("durable inclusion required before finalization".into());
        }
        if let Some(wire) = &pending.wire {
            write(out, wire)?;
            println!("resent={} wire_bytes={}", self.next()?, wire.len());
            return Ok(());
        }
        let previous = self.previous(false)?;
        let (action, body_height, parents, outputs, spent, transition_digest) =
            self.event_body(&pending.invoice, previous.as_ref())?;
        let historical = self.profile.chain(claim.height)?;
        let parent_points = parents
            .iter()
            .map(|p| ChainPoint {
                height: p.height,
                prefix: p.prefix,
            })
            .collect::<Vec<_>>();
        let settlement = historical
            .witness(claim.event_rank, &parent_points)
            .map_err(|e| format!("{e:?}"))?;
        let wire_slots = carrier_slots(&settlement.fact, &spent).map_err(|e| format!("{e:?}"))?;
        let event = Event {
            label: "wallet-payment",
            action,
            body_height,
            parents,
            outputs,
            spent,
            parent_points,
            inputs: previous
                .iter()
                .map(|(opening, _, _)| opening.delivery())
                .collect(),
            tip: historical.tip(),
            projected: ProjectedEvent {
                claims: vec![claim],
                pair: None,
                settlement,
                wire_slots,
                transition_digest,
            },
        };
        let parent_verifier = self.keys.ordinal.map(|i| self.verifier(i)).transpose()?;
        let prove_start = Instant::now();
        let proof = prove_fixture_event(
            &self.profile.genesis(),
            &event,
            parent_verifier
                .as_deref()
                .zip(previous.as_ref().map(|(_, proof, _)| proof.as_slice())),
        )?;
        if proof.verifier != self.verifier(self.next()?)? {
            return Err("generated verifier differs from approved schedule".into());
        }
        let prove_us = prove_start.elapsed().as_micros();
        let wire = self.seal_packet(self.next()?, &pending.invoice.opening, &proof.proof)?;
        let wire_bytes = wire.len();
        pending.wire = Some(wire);
        self.store("pending", &pending)?;
        write(
            out,
            pending
                .wire
                .as_deref()
                .ok_or("missing finalized delivery")?,
        )?;
        println!("finalized={} proof_bytes={} wire_bytes={wire_bytes} prove_us={prove_us} finalize_us={}",
            self.next()?, proof.proof.len(), time.elapsed().as_micros());
        Ok(())
    }

    /// Mark transport acknowledgement of the same delivery. This retains the
    /// previous backup and recovery record, independently of relay behavior.
    pub fn acknowledge(&self, packet: &Path) -> Result<(), String> {
        let _lock = locked(self.dir)?;
        let mut pending = self.read_pending()?;
        let claim = self.check_claim(self.next()?)?;
        if pending.inclusion != pack_koala_root(&claim.prefix)
            || pending.wire.as_deref() != Some(read(packet)?.as_slice())
        {
            return Err("acknowledgement does not match durable delivery".into());
        }
        if !pending.acknowledged {
            pending.acknowledged = true;
            self.store("pending", &pending)?;
        }
        println!("acknowledged={}", self.next()?);
        Ok(())
    }

    pub fn resume_pending(&self, out: &Path) -> Result<(), String> {
        self.finalize_payment(out)
    }
}
