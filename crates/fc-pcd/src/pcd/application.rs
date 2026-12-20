//! Reference application for the restricted revision 4 single-asset profile.

use std::collections::BTreeMap;

use fc_boundary::pcd::{Context, EventFactV1, NoteClaim, OutputId, PairClaim};
use fc_boundary::{pack_koala_root, Hash32, Seal, ZcashOutpoint};
use fc_csv::{validate_transition, CryptoEnv, Note, Policy, SpendAuth, Transition, WitnessAnchor};

use super::settlement::{
    hash_bytes, CanonicalChain, ChainPoint, SettlementError, SettlementIndex, SettlementWitness,
    HASH_EVENT_ID, HASH_MONETARY, HASH_TRANSITION,
};

pub const ANCHOR_VERSION: u32 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Action {
    Mint = 1,
    Pay = 2,
    Split = 3,
    Merge = 4,
}

impl Action {
    pub const fn arity(self) -> (usize, usize) {
        match self {
            Self::Mint => (0, 1),
            Self::Pay => (1, 1),
            Self::Split => (1, 2),
            Self::Merge => (2, 1),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delivery {
    pub note: Note,
    pub opening: Seal,
}

impl Delivery {
    pub fn matches(&self, claim: &NoteClaim) -> bool {
        self.valid_for(claim.context) && self.note.commitment(monetary_hash) == claim.commitment
    }

    fn valid_for(&self, context: Context) -> bool {
        self.note.asset_id == context.asset
            && self.note.amount > 0
            && self.note.spend_auth == SpendAuth::BonsaiCarrier
            && self.note.policy == Policy::Unconditional
            && self.opening.is_valid_pq()
            && self.opening.blinded(monetary_hash) == self.note.owner_seal
    }
}

#[derive(Clone)]
pub struct Genesis {
    pub context: Context,
    pub cap: u64,
    pub authority: Seal,
    pub initial_note: Hash32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ApplicationError {
    Settlement(SettlementError),
    Layout,
    Genesis,
    Parent,
    Opening,
    Anchor,
    Transition(fc_csv::CsvError),
}

impl From<SettlementError> for ApplicationError {
    fn from(error: SettlementError) -> Self {
        Self::Settlement(error)
    }
}

pub fn monetary_hash(bytes: &[u8]) -> Hash32 {
    pack_koala_root(&hash_bytes(HASH_MONETARY, bytes)).expect("canonical Poseidon2 digest")
}

fn hash_as_id(domain: u32, bytes: &[u8]) -> Hash32 {
    pack_koala_root(&hash_bytes(domain, bytes)).expect("canonical Poseidon2 digest")
}

pub fn event_id(context: Context, txid: Hash32, transition: Hash32) -> Hash32 {
    let mut bytes = vec![context.network as u8];
    bytes.extend(context.genesis);
    bytes.extend(context.asset);
    bytes.extend(txid);
    bytes.extend(transition);
    hash_as_id(HASH_EVENT_ID, &bytes)
}

pub struct EventBody<'a> {
    pub action: Action,
    pub body_height: u32,
    pub parents: &'a [NoteClaim],
    pub outputs: &'a [Delivery],
    /// Application order, independent of transaction wire order.
    pub spent: &'a [ZcashOutpoint],
}

impl EventBody<'_> {
    pub fn digest(&self, context: Context) -> Result<Hash32, ApplicationError> {
        let (inputs, outputs) = self.action.arity();
        if self.parents.len() != inputs
            || self.outputs.len() != outputs
            || self.spent.len() != inputs.max(1)
        {
            return Err(ApplicationError::Layout);
        }
        let mut bytes = Vec::new();
        bytes.extend(b"FCT1");
        bytes.extend([context.network as u8, self.action as u8]);
        bytes.extend(context.genesis);
        bytes.extend(context.asset);
        bytes.extend(self.body_height.to_le_bytes());
        bytes.extend([inputs as u8, outputs as u8]);
        for parent in self.parents {
            bytes.extend(parent.output.event_id);
            bytes.push(parent.output.output_index);
            bytes.extend(parent.commitment);
        }
        for outpoint in self.spent {
            bytes.extend(outpoint.txid);
            bytes.extend(outpoint.vout.to_le_bytes());
        }
        for delivery in self.outputs {
            bytes.extend(delivery.note.commitment(monetary_hash));
        }
        // Burn is fixed to zero in the v1 profile.
        bytes.extend(0u64.to_le_bytes());
        Ok(hash_as_id(HASH_TRANSITION, &bytes))
    }
}

pub fn carrier_slots(
    fact: &EventFactV1,
    outpoints: &[ZcashOutpoint],
) -> Result<Vec<u8>, ApplicationError> {
    fact.encode().map_err(|_| ApplicationError::Layout)?;
    if outpoints.len() != fact.consumed.iter().flatten().count() {
        return Err(ApplicationError::Anchor);
    }
    let mut used = [false; 2];
    outpoints
        .iter()
        .map(|outpoint| {
            let index = fact
                .consumed
                .iter()
                .position(|slot| slot.is_some_and(|slot| slot.outpoint == *outpoint))
                .ok_or(ApplicationError::Anchor)?;
            if std::mem::replace(&mut used[index], true) {
                return Err(ApplicationError::Anchor);
            }
            Ok(index as u8)
        })
        .collect()
}

/// All outputs of one event are projected together before updating the live set.
pub struct ReferenceLedger {
    genesis: Genesis,
    live: BTreeMap<OutputId, (NoteClaim, Delivery)>,
    minted: bool,
}

pub struct ProjectedEvent {
    pub claims: Vec<NoteClaim>,
    pub pair: Option<PairClaim>,
    pub settlement: SettlementWitness,
    pub wire_slots: Vec<u8>,
    pub transition_digest: Hash32,
}

impl ReferenceLedger {
    pub fn new(genesis: Genesis) -> Self {
        Self {
            genesis,
            live: BTreeMap::new(),
            minted: false,
        }
    }

    pub fn claims(&self) -> impl Iterator<Item = &NoteClaim> {
        self.live.values().map(|(claim, _)| claim)
    }

    pub fn delivery(&self, id: OutputId) -> Option<&Delivery> {
        self.live.get(&id).map(|(_, delivery)| delivery)
    }

    pub fn active_balance(&self) -> u128 {
        self.live
            .values()
            .map(|(_, delivery)| u128::from(delivery.note.amount))
            .sum()
    }

    pub fn apply(
        &mut self,
        index: &SettlementIndex,
        event_rank: u16,
        body: EventBody<'_>,
        transition: Option<&Transition>,
        anchor: &WitnessAnchor,
    ) -> Result<ProjectedEvent, ApplicationError> {
        let context = self.genesis.context;
        let tip = index.tip();
        let digest = body.digest(context)?;
        if context.network != index.checkpoint().network
            || body.body_height > tip.height
            || body.body_height < index.checkpoint().height
            || body
                .outputs
                .iter()
                .any(|delivery| !delivery.valid_for(context))
            || (body.outputs.len() == 2
                && body.outputs[0].opening.outpoint == body.outputs[1].opening.outpoint)
        {
            return Err(ApplicationError::Layout);
        }
        let pair = if body.action == Action::Merge {
            Some(
                PairClaim::new([body.parents[0], body.parents[1]])
                    .map_err(|_| ApplicationError::Parent)?,
            )
        } else {
            None
        };
        let mut points = Vec::with_capacity(body.parents.len());
        for parent in body.parents {
            if parent.height > body.body_height
                || self.live.get(&parent.output).map(|(claim, _)| claim) != Some(parent)
                || index
                    .canonical_point(parent.height)
                    .map(|point| point.prefix)
                    != Some(parent.prefix)
            {
                return Err(ApplicationError::Parent);
            }
            points.push(ChainPoint {
                height: parent.height,
                prefix: parent.prefix,
            });
        }
        let settlement = index.witness(event_rank, &points)?;
        let fact = &settlement.fact;
        if anchor.zcash_tx.txid != fact.txid
            || anchor.zcash_tx.height != u64::from(fact.height)
            || anchor.zcash_tx.opret != Some(fact.unique_opret)
            || anchor.opret_version != ANCHOR_VERSION
        {
            return Err(ApplicationError::Anchor);
        }
        anchor
            .verify_anchors(&context.asset, &digest, monetary_hash)
            .map_err(ApplicationError::Transition)?;
        let wire_slots = carrier_slots(fact, body.spent)?;
        if body.action == Action::Mint {
            if self.minted
                || transition.is_some()
                || !self.genesis.authority.is_valid_pq()
                || body.spent != [self.genesis.authority.outpoint]
                || body.outputs[0].note.amount != self.genesis.cap
                || body.outputs[0].note.commitment(monetary_hash) != self.genesis.initial_note
            {
                return Err(ApplicationError::Genesis);
            }
        } else {
            let tx = transition.ok_or(ApplicationError::Layout)?;
            if tx.inputs.len() != body.parents.len()
                || tx
                    .outputs
                    .iter()
                    .ne(body.outputs.iter().map(|delivery| &delivery.note))
                || tx.block_height != u64::from(body.body_height)
                || tx.burn_amount != 0
            {
                return Err(ApplicationError::Layout);
            }
            for ((input, parent), spent) in tx.inputs.iter().zip(body.parents).zip(body.spent) {
                if input.note.commitment(monetary_hash) != parent.commitment
                    || input.witness.seal_opening.outpoint != *spent
                {
                    return Err(ApplicationError::Opening);
                }
            }
            let env = CryptoEnv {
                hash_fn: monetary_hash,
                verify_sig_fn: |_, _, _| false,
            };
            validate_transition(&env, &context.genesis, &context.asset, tx)
                .map_err(ApplicationError::Transition)?;
        }
        if body.outputs.iter().any(|delivery| {
            index.has_spend_since_checkpoint(&delivery.opening.outpoint)
                || self
                    .live
                    .values()
                    .any(|(_, existing)| existing.opening.outpoint == delivery.opening.outpoint)
                || delivery.opening.outpoint == self.genesis.authority.outpoint
        }) {
            return Err(ApplicationError::Opening);
        }

        let event = event_id(context, fact.txid, digest);
        let claims = body
            .outputs
            .iter()
            .enumerate()
            .map(|(position, delivery)| NoteClaim {
                context,
                output: OutputId {
                    event_id: event,
                    output_index: position as u8,
                },
                commitment: delivery.note.commitment(monetary_hash),
                prefix: tip.prefix,
                height: tip.height,
                tx_position: fact.tx_position,
                event_rank,
            })
            .collect::<Vec<_>>();
        if claims
            .iter()
            .any(|claim| self.live.contains_key(&claim.output))
        {
            return Err(ApplicationError::Layout);
        }
        for parent in body.parents {
            self.live.remove(&parent.output);
        }
        self.live.extend(
            claims
                .iter()
                .copied()
                .zip(body.outputs.iter().cloned())
                .map(|pair| (pair.0.output, pair)),
        );
        self.minted = true;
        debug_assert_eq!(self.active_balance(), u128::from(self.genesis.cap));
        Ok(ProjectedEvent {
            claims,
            pair,
            settlement,
            wire_slots,
            transition_digest: digest,
        })
    }
}

use std::marker::PhantomData;

use fc_boundary::pcd::{CodecError, ContinuationEnvelope};

use super::backend::PcdBackend;
use super::header::{Header, NoteHeader};
use super::registry::{ApprovedRegistry, Statement};
use super::step::Step;

pub struct Certified<B: PcdBackend, H: Header> {
    statement: Statement,
    continuation: B::Continuation,
    marker: PhantomData<H>,
}

impl<B: PcdBackend, H: Header> Certified<B, H> {
    pub fn verified_statement(&self) -> &Statement {
        &self.statement
    }

    pub fn continuation(&self) -> &B::Continuation {
        &self.continuation
    }
}

pub struct Received<B: PcdBackend> {
    pub certificate: Certified<B, NoteHeader>,
    pub opening: Delivery,
    pub checked_at: ChainPoint,
}

/// Independent wallet-facing chain and ownership queries. A suffix index
/// alone cannot attest to UTXO existence or possession of the spending key.
pub trait ReceiveView: CanonicalChain {
    fn is_unspent_carrier(&self, outpoint: &ZcashOutpoint) -> bool;
    fn owns_carrier(&self, opening: &Seal) -> bool;
}

pub struct Application<B: PcdBackend> {
    backend: B,
    registry: ApprovedRegistry,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ReceiveError<E> {
    Codec(CodecError),
    Backend(E),
    Chain,
    Opening,
}

impl<B: PcdBackend> Application<B> {
    pub fn new(backend: B, registry: ApprovedRegistry) -> Result<Self, CodecError> {
        if B::ID != registry.profile.backend || backend.profile() != &registry.profile {
            return Err(CodecError::Context);
        }
        Ok(Self { backend, registry })
    }

    /// The caller supplies its decrypted opening and independently derived expected
    /// claim. The caller's chain view must include spend history since the checkpoint.
    pub fn verify_receive<S: Step<Output = NoteHeader>>(
        &self,
        envelope: &[u8],
        expected: NoteClaim,
        opening: Delivery,
        chain: &impl ReceiveView,
        tip: ChainPoint,
        confirmations: u32,
    ) -> Result<Received<B>, ReceiveError<B::Error>> {
        let envelope = ContinuationEnvelope::decode(envelope, &self.registry.profile)
            .map_err(ReceiveError::Codec)?;
        if expected.context != self.registry.context
            || envelope.claim != expected
            || expected.context.network != chain.checkpoint().network
            || !opening.matches(&expected)
            || !chain.owns_carrier(&opening.opening)
        {
            return Err(ReceiveError::Opening);
        }
        let statement = self
            .registry
            .statement::<S>(&(expected, opening.clone()), envelope.layer)
            .map_err(ReceiveError::Codec)?;
        let proof = self
            .backend
            .decode(envelope.proof)
            .map_err(ReceiveError::Backend)?;
        self.backend
            .verify(&statement, &proof)
            .map_err(ReceiveError::Backend)?;
        if chain
            .canonical_point(expected.height)
            .map(|point| point.prefix)
            != Some(expected.prefix)
            || chain.tip() != tip
            || tip
                .height
                .checked_sub(expected.height)
                .is_none_or(|age| age < confirmations.saturating_sub(1))
            || !chain.is_unspent_carrier(&opening.opening.outpoint)
        {
            return Err(ReceiveError::Chain);
        }
        Ok(Received {
            certificate: Certified {
                statement,
                continuation: proof,
                marker: PhantomData,
            },
            opening,
            checked_at: tip,
        })
    }
}
