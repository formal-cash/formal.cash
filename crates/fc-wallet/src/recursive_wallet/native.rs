//! Experimental native wallet. One incoming seal and one outbound spend per
//! recovery identity. Only the public Regtest OP_RETURN profile is enabled.
pub mod dag;
mod delivery;

use super::{
    fixture::ironwood_registry,
    storage::{nonce, pack, unpack, Mirrored, LIMIT},
};
use crate::backup::{decrypt_backup_blob, encrypt_backup_blob, sha3_256, XWingKem, XWING_PK_LEN};
use fc_boundary::{
    pcd::{
        v2::{Envelope, NoteClaim},
        BackendId, ProofProfile,
    },
    settlement::{IronwoodNullifier as Token, SettlementDomain},
    Hash32,
};
use fc_pcd::pcd::{
    application::Action,
    backend::fri::native::{Packet, Registry, MAX_PAYMENTS},
    native::{Body, Inclusion, Input, OutputNote, SpendOpening},
};
use serde::{Deserialize, Serialize};
use std::path::Path;

type Result<T> = std::result::Result<T, String>;

/// A validated v6 effect. The adapter must reject ambiguous/noncanonical
/// OP_RETURNs and must never include Orchard nullifiers in ironwood.
#[derive(Clone)]
pub struct Effect {
    pub txid: Hash32,
    pub transition: Hash32,
    pub ironwood: Vec<Hash32>,
    pub expiry: u32,
}

#[derive(Clone, Copy, Serialize, Deserialize, PartialEq, Eq)]
pub struct Position {
    pub block: Hash32,
    pub height: u32,
    pub index: u32,
}

/// Local consensus and signing boundary. Errors must propagate, never be
/// converted to absence. Inspect decodes the exact signed transaction.
/// All selected reads in a call must describe one validated fork.
pub trait Chain {
    fn domain(&self) -> SettlementDomain;
    fn height(&self) -> u32;
    fn inspect(&self, signed: &[u8]) -> Result<Effect>;
    /// Optional authenticated block hash on the same selected fork as all
    /// other reads. Equality must commit to the entire preceding history
    /// and the validated transactions in this block. None forces full replay.
    fn selected_block(&self, _height: u32) -> Result<Option<Hash32>> {
        Ok(None)
    }
    fn transaction(&self, txid: Hash32) -> Result<Option<(Position, Effect)>>;
    fn spender(&self, token: Token) -> Result<Option<Hash32>>;
    fn submit(&self, signed: &[u8]) -> Result<()>;
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Invoice {
    profile: Hash32,
    id: Hash32,
    inbox: Vec<u8>,
    seal: Hash32,
}

impl Invoice {
    pub fn encode(&self) -> Result<Vec<u8>> {
        pack(self)
    }
    pub fn decode(bytes: &[u8]) -> Result<Self> {
        if bytes.len() > 2048 {
            return Err("oversize native invoice".into());
        }
        let invoice: Self = unpack(bytes)?;
        if invoice.inbox.len() != XWING_PK_LEN || invoice.encode()? != bytes {
            return Err("invalid native invoice".into());
        }
        Ok(invoice)
    }
}

#[derive(Serialize, Deserialize)]
struct Reservation {
    token: Hash32,
    blind: Hash32,
    inbox: Hash32,
    id: Hash32,
}
impl Reservation {
    fn opening(&self) -> SpendOpening {
        SpendOpening::new(Token(self.token), self.blind)
    }
}

#[derive(Serialize, Deserialize)]
struct Received {
    wire: Vec<u8>,
    path: Vec<Locator>,
}

#[derive(Serialize, Deserialize)]
struct Journal<R = Option<Reservation>, C = Option<Received>, P = Pending> {
    identity: Hash32,
    revision: u64,
    receive: R,
    credit: C,
    pending: Option<P>,
}

#[derive(Serialize, Deserialize)]
struct Pending {
    destination: Invoice,
    nonce: Hash32,
    body_height: u32,
    preimage: Vec<u8>,
    transition: Hash32,
    token: Hash32,
    signed: Vec<u8>,
    txid: Hash32,
    expiry: u32,
    anchor: Option<Locator>,
    outbox: Option<Outbox>,
}

#[derive(Serialize, Deserialize)]
struct Outbox {
    wire: Vec<u8>,
    ack: Hash32,
    acknowledged: bool,
    metrics: ProofMetrics,
}

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
struct Locator {
    position: Position,
    txid: Hash32,
    action: u32,
}

struct Node {
    locator: Locator,
    actions: [(u32, Token); 1],
    transition: Hash32,
    id: Hash32,
}

impl Node {
    fn inclusion(&self, domain: SettlementDomain) -> Inclusion<'_> {
        let p = self.locator.position;
        Inclusion {
            domain,
            block: p.block,
            height: p.height,
            position: p.index,
            txid: self.locator.txid,
            actions: &self.actions,
            transition: self.transition,
        }
    }
}

struct Credit {
    claim: NoteClaim,
    note: OutputNote,
    packet: Packet,
    nodes: Vec<Node>,
    ack: Hash32,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Progress {
    Submitted,
    Confirmed,
    Expired,
    Conflict,
    Orphaned,
    Acknowledged,
    Deliver(Vec<u8>),
}

#[derive(Clone, Copy, Serialize, Deserialize)]
pub struct ProofMetrics {
    pub fri_micros: u64,
    pub packet_bytes: usize,
    pub verifier_bytes: usize,
    pub receipt_bytes: usize,
}

pub struct Wallet<'a> {
    storage: Mirrored<'a>,
    key: Hash32,
    registry: Registry,
    profile: ProofProfile,
}

impl<'a> Wallet<'a> {
    fn connect(local: &'a Path, recovery: &'a Path, key: Hash32) -> Result<Self> {
        let registry = ironwood_registry();
        let profile_id = sha3_256(&pack(&(
            b"native-wallet-dev-fast-1",
            registry.genesis.domain().context.genesis,
            registry.mint,
            registry.pay,
            registry.linked,
        ))?);
        let profile = ProofProfile {
            backend: BackendId::Fri,
            profile_id,
            max_layer: Some(MAX_PAYMENTS as u16),
            max_proof: 512 * 1024,
            max_delivery: 4096,
        };
        Ok(Self {
            storage: Mirrored::new(local, recovery)?,
            key,
            registry,
            profile,
        })
    }

    /// None provisions the issuer. A receiver imports exactly one locally
    /// allocated seal. Native signing keys stay with the L1 wallet.
    pub fn create(
        local: &'a Path,
        recovery: &'a Path,
        key: Hash32,
        seal: Option<Token>,
    ) -> Result<Self> {
        let wallet = Self::connect(local, recovery, key)?;
        wallet.storage.initialize()?;
        let receive = seal.map(|token| wallet.reserve(token)).transpose()?;
        wallet.save(
            &mut Journal::<Option<Reservation>, Option<Received>, Pending> {
                identity: nonce()?,
                revision: 0,
                receive,
                credit: None,
                pending: None,
            },
        )?;
        Ok(wallet)
    }

    fn reserve(&self, token: Token) -> Result<Reservation> {
        if token == self.registry.genesis.parameters().0.authority {
            return Err("cannot invoice the authority".into());
        }
        // The approved Regtest genesis fixes Alice's public opening.
        // All subsequent invoices get a fresh receiver-only blind.
        let (profile, initial) = self.registry.genesis.parameters();
        let fixed = SpendOpening::new(token, [11; 32])
            .owner_seal(&profile)
            .map_err(|_| "bad scope")?;
        let blind = if fixed == initial.owner_seal {
            [11; 32]
        } else {
            nonce()?
        };
        Ok(Reservation {
            token: token.0,
            blind,
            inbox: nonce()?,
            id: nonce()?,
        })
    }

    pub fn open(local: &'a Path, recovery: &'a Path, key: Hash32) -> Result<Self> {
        let wallet = Self::connect(local, recovery, key)?;
        wallet.load()?;
        Ok(wallet)
    }

    pub fn domain(&self) -> SettlementDomain {
        self.registry.genesis.domain()
    }

    fn decode<T: serde::de::DeserializeOwned>(&self, bytes: &[u8]) -> Result<T> {
        let plain = decrypt_backup_blob(bytes, &self.key, &self.profile.profile_id)
            .map_err(|_| "native recovery authentication failed")?;
        unpack(&plain)
    }

    fn load(&self) -> Result<Journal> {
        self.load_as()
    }

    fn load_as<
        R: serde::de::DeserializeOwned,
        C: serde::de::DeserializeOwned,
        P: serde::de::DeserializeOwned,
    >(
        &self,
    ) -> Result<Journal<R, C, P>> {
        let bytes = self.storage.load()?;
        let journal: Journal<R, C, P> = self.decode(&bytes)?;
        let local = self.storage.local()?;
        if local.as_deref() != Some(bytes.as_slice()) {
            if let Some(previous) = local {
                let old: Journal<R, C, P> = self.decode(&previous)?;
                if old.identity != journal.identity || old.revision >= journal.revision {
                    return Err("divergent native journal or stale recovery copy".into());
                }
            }
            self.storage.sync_local(&bytes)?;
        }
        Ok(journal)
    }

    fn save<R: Serialize, C: Serialize, P: Serialize>(
        &self,
        j: &mut Journal<R, C, P>,
    ) -> Result<()> {
        j.revision = j
            .revision
            .checked_add(1)
            .ok_or("journal revision overflow")?;
        let bytes = encrypt_backup_blob(&pack(j)?, &self.key, &nonce()?, &self.profile.profile_id)
            .map_err(|_| "native journal encryption failed")?;
        self.storage.commit(&bytes)
    }

    fn check_chain(&self, c: &dyn Chain) -> Result<()> {
        if c.domain() != self.domain() || c.height() < self.domain().checkpoint_height {
            return Err("wrong native chain".into());
        }
        Ok(())
    }

    fn invoice_for(&self, r: &Reservation) -> Result<Invoice> {
        Ok(Invoice {
            profile: self.profile.profile_id,
            id: r.id,
            inbox: XWingKem::keygen_from_seed(&r.inbox),
            seal: r
                .opening()
                .owner_seal(&self.registry.genesis.parameters().0)
                .map_err(|_| "invalid seal")?,
        })
    }

    /// Repeated requests recover the same outstanding invoice.
    pub fn invoice(&self, c: &dyn Chain) -> Result<Invoice> {
        self.check_chain(c)?;
        let j = self.load()?;
        let r = j.receive.ok_or("issuer cannot invoice")?;
        if j.credit.is_some() || c.spender(Token(r.token))?.is_some() {
            return Err("seal unavailable".into());
        }
        self.invoice_for(&r)
    }

    fn parent(&self, j: &Journal, c: &dyn Chain) -> Result<Option<Credit>> {
        match (&j.receive, &j.credit) {
            (None, None) => Ok(None),
            (Some(r), Some(wire)) => self.verify_delivery(r, &wire.wire, c).map(Some),
            _ => Err("missing native credit".into()),
        }
    }

    pub fn spendable(&self, c: &dyn Chain) -> Result<u64> {
        self.check_chain(c)?;
        let j = self.load()?;
        if j.pending.is_some() || j.credit.is_none() {
            return Ok(0);
        }
        let r = j.receive.as_ref().ok_or("missing reservation")?;
        let credit = self.parent(&j, c)?.ok_or("missing credit")?;
        Ok(if c.spender(Token(r.token))?.is_none() {
            credit.note.amount
        } else {
            0
        })
    }

    fn with_body<T>(
        &self,
        j: &Journal,
        parent: Option<&Credit>,
        destination: &Invoice,
        random: Hash32,
        height: u32,
        run: impl FnOnce(&Body<'_>, Token) -> Result<T>,
    ) -> Result<T> {
        let (profile, initial) = self.registry.genesis.parameters();
        let opening = j.receive.as_ref().map(Reservation::opening);
        let (inputs, token, action, output) = match (parent, &opening, &j.receive) {
            (None, None, None) if destination.seal == initial.owner_seal => {
                (None, profile.authority, Action::Mint, initial)
            }
            (Some(p), Some(o), Some(r))
                if p.nodes.len() <= MAX_PAYMENTS && destination.seal != p.note.owner_seal =>
            {
                (
                    Some(Input {
                        claim: p.claim,
                        note: p.note,
                        opening: o,
                    }),
                    Token(r.token),
                    Action::Pay,
                    OutputNote::new(p.note.amount, random, destination.seal),
                )
            }
            _ => return Err("unsupported depth, seal or issuance".into()),
        };
        let body = Body {
            action,
            body_height: height,
            inputs: inputs.as_slice(),
            outputs: &[output],
        };
        run(&body, token)
    }

    /// The signer must only construct bytes. Submission is exclusive to resume.
    pub fn prepare(
        &self,
        c: &dyn Chain,
        destination: Invoice,
        sign: impl FnOnce(Token, Hash32) -> Result<Vec<u8>>,
    ) -> Result<Hash32> {
        self.check_chain(c)?;
        let mut j = self.load()?;
        if j.pending.is_some() || destination.profile != self.profile.profile_id {
            return Err("reserved input or wrong profile".into());
        }
        XWingKem::encaps(&destination.inbox).map_err(|_| "invalid invoice transport key")?;
        let parent = self.parent(&j, c)?;
        let random = nonce()?;
        let height = c.height();
        let pending = self.with_body(
            &j,
            parent.as_ref(),
            &destination,
            random,
            height,
            |body, token| {
                if c.spender(token)?.is_some() {
                    return Err("native token already spent".into());
                }
                let g = &self.registry.genesis;
                let preimage = body.encode(g).map_err(|_| "invalid transfer")?;
                let transition = body
                    .transition_digest(g)
                    .map_err(|_| "invalid transition")?;
                let signed = sign(token, transition)?;
                if signed.is_empty() || signed.len() > LIMIT / 2 {
                    return Err("invalid signed length".into());
                }
                let effect = c.inspect(&signed)?;
                effect.check(token, transition)?;
                if effect.expiry <= height {
                    return Err("expired transaction".into());
                }
                Ok(Pending {
                    destination: destination.clone(),
                    nonce: random,
                    body_height: height,
                    preimage,
                    transition,
                    token: token.0,
                    signed,
                    txid: effect.txid,
                    expiry: effect.expiry,
                    anchor: None,
                    outbox: None,
                })
            },
        )?;
        let txid = pending.txid;
        j.pending = Some(pending);
        self.save(&mut j)?;
        Ok(txid)
    }

    fn invalidate(&self, j: &mut Journal, status: Progress) -> Result<Progress> {
        let p = j.pending.as_mut().ok_or("no reservation")?;
        if p.anchor.take().is_some() || p.outbox.is_some() {
            p.outbox = None;
            self.save(j)?;
        }
        Ok(status)
    }

    /// One replayable boundary per call. No timeout, expiry or reorg releases
    /// an input. Re-inclusion generates a new proof and acknowledgment secret.
    pub fn resume(&self, c: &dyn Chain) -> Result<Progress> {
        self.check_chain(c)?;
        let mut j = self.load()?;
        let p = j.pending.as_ref().ok_or("no pending transfer")?;
        let token = Token(p.token);
        if let Some(received) = &j.credit {
            for loc in &received.path {
                if c.transaction(loc.txid)?.map(|(pos, _)| pos) != Some(loc.position) {
                    return self.invalidate(&mut j, Progress::Orphaned);
                }
            }
        }
        let parent = self.parent(&j, c)?;
        let spent = c.spender(token)?;
        if spent.is_some_and(|id| id != p.txid) {
            return self.invalidate(&mut j, Progress::Conflict);
        }
        let Some((position, effect)) = c.transaction(p.txid)? else {
            if spent.is_some() {
                return Err("incomplete transaction view".into());
            }
            if p.anchor.is_some() {
                return self.invalidate(&mut j, Progress::Orphaned);
            }
            if c.height() >= p.expiry {
                return Ok(Progress::Expired);
            }
            if c.height() < p.body_height {
                return Ok(Progress::Orphaned);
            }
            c.submit(&p.signed)?;
            return Ok(Progress::Submitted);
        };
        if spent != Some(p.txid)
            || effect.txid != p.txid
            || position.height > c.height()
            || position.height > p.expiry
            || effect.expiry != p.expiry
            || position.height < p.body_height
        {
            return Err("inconsistent selected effect".into());
        }
        let action = effect.check(token, p.transition)?;
        let locator = Locator {
            position,
            txid: p.txid,
            action,
        };
        if p.anchor != Some(locator) {
            let pending = j.pending.as_mut().unwrap();
            pending.anchor = Some(locator);
            pending.outbox = None;
            self.save(&mut j)?;
            return Ok(Progress::Confirmed);
        }
        if let Some(out) = &p.outbox {
            return Ok(if out.acknowledged {
                Progress::Acknowledged
            } else {
                Progress::Deliver(out.wire.clone())
            });
        }
        let out = self.with_body(
            &j,
            parent.as_ref(),
            &p.destination,
            p.nonce,
            p.body_height,
            |body, source| {
                let g = &self.registry.genesis;
                if source != token || body.encode(g).map_err(|_| "invalid body")? != p.preimage {
                    return Err("recovery body mismatch".into());
                }
                let tx = Inclusion {
                    domain: self.domain(),
                    height: position.height,
                    block: position.block,
                    position: position.index,
                    txid: p.txid,
                    actions: &[(action, token)],
                    transition: p.transition,
                };
                let claim = body
                    .expected_outputs(g, &tx)
                    .map_err(|_| "invalid native projection")?[0];
                let prior = parent
                    .as_ref()
                    .map(|v| v.nodes.as_slice())
                    .unwrap_or_default();
                let path: Vec<_> = prior.iter().map(|n| n.inclusion(self.domain())).collect();
                let start = std::time::Instant::now();
                let packet = if let Some(input) = &parent {
                    self.registry.pay(&input.packet, &path, body, &tx, &claim)?
                } else {
                    self.registry.mint(body, &tx, &claim)?
                };
                let fri_micros = start.elapsed().as_micros() as u64;
                let mut out = self.seal(
                    &p.destination,
                    body.outputs[0],
                    &claim,
                    packet,
                    prior.iter().map(|n| n.locator).chain([locator]),
                    c,
                )?;
                out.metrics.fri_micros = fri_micros;
                Ok(out)
            },
        )?;
        let wire = out.wire.clone();
        j.pending.as_mut().unwrap().outbox = Some(out);
        self.save(&mut j)?;
        Ok(Progress::Deliver(wire))
    }

    pub fn metrics(&self) -> Result<ProofMetrics> {
        self.load()?
            .pending
            .and_then(|p| p.outbox)
            .map(|o| o.metrics)
            .ok_or("no proof".into())
    }

    pub fn acknowledge(&self, c: &dyn Chain, ack: Hash32) -> Result<()> {
        if !matches!(
            self.resume_without_submission(c)?,
            Progress::Deliver(_) | Progress::Acknowledged
        ) {
            return Err("no canonical delivery".into());
        }
        let mut j = self.load()?;
        let out = j
            .pending
            .as_mut()
            .and_then(|p| p.outbox.as_mut())
            .ok_or("missing delivery")?;
        if out.ack != ack {
            return Err("wrong delivery acknowledgment".into());
        }
        out.acknowledged = true;
        self.save(&mut j)
    }

    fn resume_without_submission(&self, c: &dyn Chain) -> Result<Progress> {
        if self.load()?.pending.and_then(|p| p.outbox).is_none() {
            return Err("no outbox".into());
        }
        self.resume(c)
    }
}

impl Effect {
    fn check(&self, token: Token, transition: Hash32) -> Result<u32> {
        let mut matching = self
            .ironwood
            .iter()
            .enumerate()
            .filter(|(_, nf)| **nf == token.0);
        let (index, _) = matching.next().ok_or("missing Ironwood seal")?;
        if matching.next().is_some() || self.transition != transition {
            return Err("ambiguous seal or wrong commitment".into());
        }
        index.try_into().map_err(|_| "action index overflow".into())
    }
}

#[cfg(test)]
mod tests;
