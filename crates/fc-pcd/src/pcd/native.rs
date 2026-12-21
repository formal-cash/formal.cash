//! Ironwood reference relation. Callers supply independently validated chain effects.
use super::{application::Action, settlement::hash_bytes};
use fc_boundary::{
    pack_koala_root,
    pcd::{
        v2::{NoteClaim, PairClaim, RULESET, UNCONDITIONAL},
        Context, Network, OutputId,
    },
    settlement::{IronwoodNullifier as Token, SettlementDomain, SettlementMode},
    Hash32,
};
use std::collections::{BTreeMap, BTreeSet};

const GENESIS: u32 = 33;
pub(crate) const SEAL: u32 = 34;
pub(crate) const NOTE: u32 = 35;
pub(crate) const TRANSITION: u32 = 36;
pub(crate) const EFFECT: u32 = 37;
pub(crate) const LINEAGE: u32 = 38;
pub(crate) const CLAIM: u32 = 39;
pub(crate) const IRONWOOD_AUTH: u8 = 2;

pub(crate) fn digest(tag: u32, b: &[u8]) -> Hash32 {
    pack_koala_root(&hash_bytes(tag, b)).expect("canonical Poseidon2")
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Domain,
    Layout,
    Policy,
    Opening,
    Genesis,
    Parent,
    Duplicate,
    Amount,
    Settlement,
}

/// Fixed before issuance. The chain genesis differs from the application genesis.
#[derive(Clone, Copy)]
pub struct Profile {
    pub network: Network,
    pub chain_genesis: Hash32,
    pub asset: Hash32,
    pub mode: SettlementMode,
    pub checkpoint_height: u32,
    pub checkpoint_block: Hash32,
    pub authority: Token,
    pub cap: u64,
}
impl Profile {
    pub(crate) fn scope(&self) -> Result<Vec<u8>, Error> {
        let mode = match self.mode {
            SettlementMode::IronwoodOpret => 1,
            SettlementMode::IronwoodMemo => 2,
            _ => return Err(Error::Domain),
        };
        let mut b = b"FCG2".to_vec();
        b.extend(RULESET.to_le_bytes());
        b.extend([self.network as u8, mode, IRONWOOD_AUTH]);
        b.extend(self.chain_genesis);
        b.extend(self.asset);
        b.extend(self.checkpoint_height.to_le_bytes());
        b.extend(self.checkpoint_block);
        b.extend(self.authority.0);
        b.extend(self.cap.to_le_bytes());
        Ok(b)
    }
    pub fn issue(self, initial: OutputNote) -> Result<Genesis, Error> {
        if initial.amount > self.cap {
            return Err(Error::Amount);
        }
        let mut bytes = self.scope()?;
        // Avoid circularity: the initial owner seal uses the pre-issuance scope.
        bytes.extend(initial.encode()?);
        let context = Context {
            network: self.network,
            asset: self.asset,
            genesis: digest(GENESIS, &bytes),
        };
        let domain = SettlementDomain {
            context,
            mode: self.mode,
            ruleset: RULESET,
            checkpoint_height: self.checkpoint_height,
            checkpoint_block: self.checkpoint_block,
        };
        Ok(Genesis {
            profile: self,
            domain,
            initial,
        })
    }
}

#[derive(Clone, Copy)]
pub struct Genesis {
    profile: Profile,
    domain: SettlementDomain,
    initial: OutputNote,
}
impl Genesis {
    #[cfg(feature = "pcd-fri")]
    pub fn parameters(&self) -> (Profile, OutputNote) {
        (self.profile, self.initial)
    }
    pub fn domain(&self) -> SettlementDomain {
        self.domain
    }
}

/// Private to the receiver until it spends. No native key or note seed here.
pub struct SpendOpening {
    token: Token,
    blind: Hash32,
}
impl SpendOpening {
    pub fn new(token: Token, blind: Hash32) -> Self {
        Self { token, blind }
    }
    #[cfg(feature = "pcd-fri")]
    pub(crate) fn witness(&self) -> (Token, Hash32) {
        (self.token, self.blind)
    }
    pub fn owner_seal(&self, profile: &Profile) -> Result<Hash32, Error> {
        let mut b = profile.scope()?;
        b.extend(self.token.0);
        b.extend(self.blind);
        Ok(digest(SEAL, &b))
    }
    pub fn matches(&self, g: &Genesis, note: &OutputNote, claim: &NoteClaim) -> bool {
        claim.context == g.domain.context
            && note.matches(claim)
            && self.owner_seal(&g.profile) == Ok(note.owner_seal)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OutputNote {
    pub amount: u64,
    pub nonce: Hash32,
    pub owner_seal: Hash32,
    pub policy_commitment: Hash32,
}
impl OutputNote {
    pub fn new(amount: u64, nonce: Hash32, owner_seal: Hash32) -> Self {
        Self {
            amount,
            nonce,
            owner_seal,
            policy_commitment: UNCONDITIONAL,
        }
    }
    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        if self.amount == 0 {
            return Err(Error::Amount);
        }
        if self.policy_commitment != UNCONDITIONAL {
            return Err(Error::Policy);
        }
        let mut b = b"FCN2".to_vec();
        b.push(IRONWOOD_AUTH);
        b.extend(self.amount.to_le_bytes());
        b.extend(self.nonce);
        b.extend(self.owner_seal);
        b.extend(self.policy_commitment);
        Ok(b)
    }
    pub const LEN: usize = 109;
    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != Self::LEN || &bytes[..4] != b"FCN2" || bytes[4] != IRONWOOD_AUTH {
            return Err(Error::Layout);
        }
        let note = Self {
            amount: u64::from_le_bytes(bytes[5..13].try_into().unwrap()),
            nonce: bytes[13..45].try_into().unwrap(),
            owner_seal: bytes[45..77].try_into().unwrap(),
            policy_commitment: bytes[77..].try_into().unwrap(),
        };
        note.encode()?;
        Ok(note)
    }
    pub fn commitment(&self, ctx: Context) -> Result<Hash32, Error> {
        let mut b = context_bytes(ctx);
        b.extend(self.encode()?);
        Ok(digest(NOTE, &b))
    }
    pub fn matches(&self, claim: &NoteClaim) -> bool {
        claim.encode().is_ok()
            && self.policy_commitment == claim.policy_commitment
            && self.commitment(claim.context) == Ok(claim.commitment)
    }
}

pub(crate) fn context_bytes(ctx: Context) -> Vec<u8> {
    let mut b = vec![ctx.network as u8];
    b.extend(ctx.genesis);
    b.extend(ctx.asset);
    b
}
pub(super) fn claim_root(
    c: &NoteClaim,
) -> Result<fc_boundary::KoalaRoot, fc_boundary::pcd::CodecError> {
    Ok(hash_bytes(CLAIM, &c.encode()?))
}

pub fn claim_digest(c: &NoteClaim) -> Result<Hash32, Error> {
    pack_koala_root(&claim_root(c).map_err(|_| Error::Layout)?).ok_or(Error::Layout)
}

/// Only consumed inputs carry openings. OutputNote is the complete outgoing data.
pub struct Input<'a> {
    pub claim: NoteClaim,
    pub note: OutputNote,
    pub opening: &'a SpendOpening,
}
pub struct Body<'a> {
    pub action: Action,
    pub body_height: u32,
    pub inputs: &'a [Input<'a>],
    pub outputs: &'a [OutputNote],
}
impl Body<'_> {
    fn tokens(&self, g: &Genesis) -> Vec<Token> {
        if self.action == Action::Mint {
            vec![g.profile.authority]
        } else {
            self.inputs.iter().map(|i| i.opening.token).collect()
        }
    }
    /// No enclosing txid, inclusion position or private opening enters FCT2.
    pub fn encode(&self, g: &Genesis) -> Result<Vec<u8>, Error> {
        let (n, m) = self.action.arity();
        if (self.inputs.len(), self.outputs.len()) != (n, m) {
            return Err(Error::Layout);
        }
        if n == 2 {
            PairClaim::new([self.inputs[0].claim, self.inputs[1].claim])
                .map_err(|_| Error::Parent)?;
            if self.inputs[0].opening.token == self.inputs[1].opening.token {
                return Err(Error::Duplicate);
            }
        }
        if m == 2 && self.outputs[0].owner_seal == self.outputs[1].owner_seal {
            return Err(Error::Duplicate);
        }
        let ctx = g.domain.context;
        let mut b = b"FCT2".to_vec();
        b.extend(context_bytes(ctx));
        b.push(self.action as u8);
        b.extend(self.body_height.to_le_bytes());
        b.extend([n as u8, m as u8]);
        for i in self.inputs {
            if !i.opening.matches(g, &i.note, &i.claim) {
                return Err(Error::Opening);
            }
            if i.claim.height > self.body_height {
                return Err(Error::Parent);
            }
            b.extend(claim_digest(&i.claim)?);
        }
        for t in self.tokens(g) {
            b.extend(t.0);
        }
        for o in self.outputs {
            b.extend(o.commitment(ctx)?);
        }
        for i in self.inputs {
            b.extend(i.claim.policy_commitment);
        }
        for o in self.outputs {
            b.extend(o.policy_commitment);
        }
        b.extend(0u64.to_le_bytes());
        if n == 0 {
            if self.outputs[0] != g.initial {
                return Err(Error::Genesis);
            }
        } else {
            fc_csv::check_conservation(
                self.inputs.iter().map(|i| u128::from(i.note.amount)).sum(),
                self.outputs.iter().map(|o| u128::from(o.amount)).sum(),
                0,
            )
            .map_err(|_| Error::Amount)?;
        }
        Ok(b)
    }
    pub fn transition_digest(&self, g: &Genesis) -> Result<Hash32, Error> {
        Ok(digest(TRANSITION, &self.encode(g)?))
    }
}

/// Selected from a caller-validated chain. Each pair is in application order.
pub struct Inclusion<'a> {
    pub domain: SettlementDomain,
    pub block: Hash32,
    pub height: u32,
    pub position: u32,
    pub txid: Hash32,
    pub actions: &'a [(u32, Token)],
    pub transition: Hash32,
}
impl Inclusion<'_> {
    fn effect(&self, g: &Genesis, body: &Body<'_>, tokens: &[Token]) -> Result<Hash32, Error> {
        if self.domain != g.domain
            || self.height <= g.domain.checkpoint_height
            || self.height < body.body_height
            || self.transition != body.transition_digest(g)?
            || self.actions.len() != tokens.len()
            || self.actions.len() == 2 && self.actions[0].0 == self.actions[1].0
        {
            return Err(Error::Settlement);
        }
        if self
            .actions
            .iter()
            .zip(tokens)
            .any(|((_, token), expected)| token != expected)
        {
            return Err(Error::Settlement);
        }
        if body.inputs.iter().any(|i| i.claim.height >= self.height) {
            return Err(Error::Parent);
        }
        Ok(self.effect_id(body.inputs.iter().map(|i| i.claim.output)))
    }

    /// The receipt verifier supplies parent IDs derived from the canonical path.
    pub fn effect_id(&self, parents: impl ExactSizeIterator<Item = OutputId>) -> Hash32 {
        let mut b = b"FCE2".to_vec();
        b.extend(context_bytes(self.domain.context));
        b.extend(self.block);
        b.extend(self.height.to_le_bytes());
        b.extend(self.position.to_le_bytes());
        b.extend(self.txid);
        b.push(self.actions.len() as u8);
        for (index, token) in self.actions {
            b.extend(index.to_le_bytes());
            b.extend(token.0);
        }
        b.push(parents.len() as u8);
        for id in parents {
            b.extend(id.event_id);
            b.push(id.output_index);
        }
        b.extend(self.transition);
        digest(EFFECT, &b)
    }
}

impl Body<'_> {
    /// Derive expected outputs for the wallet after verifying the parent proof
    /// and selecting the inclusion. This projection alone cannot authorize credit.
    pub fn expected_outputs(
        &self,
        g: &Genesis,
        tx: &Inclusion<'_>,
    ) -> Result<Vec<NoteClaim>, Error> {
        let id = tx.effect(g, self, &self.tokens(g))?;
        self.project(g, id, tx)
    }

    fn project(
        &self,
        g: &Genesis,
        event_id: Hash32,
        tx: &Inclusion<'_>,
    ) -> Result<Vec<NoteClaim>, Error> {
        let mut lineage = context_bytes(g.domain.context);
        lineage.push(self.inputs.len() as u8);
        for i in self.inputs {
            lineage.extend(pack_koala_root(&i.claim.lineage).ok_or(Error::Parent)?);
        }
        lineage.extend(event_id);
        let lineage = hash_bytes(LINEAGE, &lineage);
        let mut claims = Vec::new();
        for (index, o) in self.outputs.iter().enumerate() {
            let output = OutputId {
                event_id,
                output_index: index as u8,
            };
            claims.push(NoteClaim {
                context: g.domain.context,
                output,
                commitment: o.commitment(g.domain.context)?,
                lineage,
                height: tx.height,
                tx_position: tx.position,
                policy_commitment: o.policy_commitment,
            });
        }
        Ok(claims)
    }
}

pub struct ReferenceLedger {
    genesis: Genesis,
    live: BTreeMap<OutputId, NoteClaim>,
    spent: BTreeSet<Hash32>,
}
impl ReferenceLedger {
    pub fn new(genesis: Genesis) -> Self {
        Self {
            genesis,
            live: BTreeMap::new(),
            spent: BTreeSet::new(),
        }
    }
    pub fn apply(&mut self, body: &Body<'_>, tx: &Inclusion<'_>) -> Result<Vec<NoteClaim>, Error> {
        let g = &self.genesis;
        if body.action.arity() != (body.inputs.len(), body.outputs.len()) {
            return Err(Error::Layout);
        }
        let tokens = body.tokens(g);
        let event_id = tx.effect(g, body, &tokens)?;
        if tokens.iter().any(|t| self.spent.contains(&t.0)) {
            return Err(Error::Duplicate);
        }
        if body
            .inputs
            .iter()
            .any(|i| self.live.get(&i.claim.output) != Some(&i.claim))
        {
            return Err(Error::Parent);
        }
        let claims = body.project(g, event_id, tx)?;
        if claims.iter().any(|c| self.live.contains_key(&c.output)) {
            return Err(Error::Duplicate);
        }
        // No state mutation until all claims and input bindings are checked.
        for i in body.inputs {
            self.live.remove(&i.claim.output);
        }
        for t in tokens {
            self.spent.insert(t.0);
        }
        for c in &claims {
            self.live.insert(c.output, *c);
        }
        Ok(claims)
    }
}

#[cfg(test)]
mod tests;
