//! Experimental Ironwood profile. Decoding never authenticates a proof or a receipt.
use super::{
    BackendId, CodecError as Error, Context, Network, OutputId, ProofProfile, Reader, fixed,
};
use crate::{Hash32, KoalaRoot, pack_koala_root};
use alloc::vec::Vec;

pub const RULESET: u16 = 2;
/// Poseidon2 hash_bytes(32, [0]), the canonical unconditional policy.
pub const UNCONDITIONAL: Hash32 = [
    133, 46, 123, 93, 184, 100, 136, 27, 88, 208, 235, 101, 48, 97, 72, 4, 246, 110, 198, 59, 34,
    33, 23, 119, 4, 32, 118, 52, 123, 135, 196, 63,
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NoteClaim {
    pub context: Context,
    pub output: OutputId,
    pub commitment: Hash32,
    pub lineage: KoalaRoot,
    pub height: u32,
    pub tx_position: u32,
    pub policy_commitment: Hash32,
}

impl NoteClaim {
    pub const LEN: usize = 210;
    pub const WORDS: usize = Self::LEN / 2;
    pub const EVENT: core::ops::Range<usize> = 71..103;
    pub const SLOT: usize = 103;
    pub const COMMITMENT: core::ops::Range<usize> = 104..136;
    pub const LINEAGE: core::ops::Range<usize> = 136..168;
    pub const HEIGHT: core::ops::Range<usize> = 168..172;
    pub const RANK: core::ops::Range<usize> = 176..178;
    pub const POLICY_OFFSET: usize = Self::LEN - 32;
    pub fn encode(&self) -> Result<[u8; Self::LEN], Error> {
        if self.output.output_index > 1 || self.policy_commitment != UNCONDITIONAL {
            return Err(Error::Value);
        }
        let mut b = Vec::with_capacity(Self::LEN);
        b.extend(b"FCQ2");
        b.extend(RULESET.to_le_bytes());
        b.push(self.context.network as u8);
        b.extend(self.context.genesis);
        b.extend(self.context.asset);
        b.extend(self.output.event_id);
        b.push(self.output.output_index);
        b.extend(self.commitment);
        b.extend(pack_koala_root(&self.lineage).ok_or(Error::Value)?);
        b.extend(self.height.to_le_bytes());
        b.extend(self.tx_position.to_le_bytes());
        b.extend([0, 0]); // reserved rank
        b.extend(self.policy_commitment);
        fixed(b)
    }
    pub fn decode(bytes: &[u8], approved: Context) -> Result<Self, Error> {
        let mut r = Reader::record(bytes, Self::LEN, b"FCQ2")?;
        if r.u16()? != RULESET {
            return Err(Error::Tag);
        }
        let context = Context {
            network: Network::decode(r.byte()?)?,
            genesis: r.take()?,
            asset: r.take()?,
        };
        if context != approved {
            return Err(Error::Context);
        }
        let output = OutputId {
            event_id: r.take()?,
            output_index: r.byte()?,
        };
        let commitment = r.take()?;
        let lineage = r.root()?;
        let height = r.u32()?;
        let tx_position = r.u32()?;
        if r.u16()? != 0 {
            return Err(Error::Value);
        }
        let claim = Self {
            context,
            output,
            commitment,
            lineage,
            height,
            tx_position,
            policy_commitment: r.take()?,
        };
        claim.encode()?;
        Ok(claim)
    }
    pub fn words(&self) -> Result<[u16; Self::WORDS], Error> {
        let b = self.encode()?;
        Ok(core::array::from_fn(|i| {
            u16::from_le_bytes([b[2 * i], b[2 * i + 1]])
        }))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PairClaim([NoteClaim; 2]);
impl PairClaim {
    pub const LEN: usize = 4 + 2 * NoteClaim::LEN;
    pub fn new(pair: [NoteClaim; 2]) -> Result<Self, Error> {
        if pair[0].context != pair[1].context || pair[0].output >= pair[1].output {
            return Err(Error::Context);
        }
        for c in pair {
            c.encode()?;
        }
        Ok(Self(pair))
    }
    pub fn parents(&self) -> &[NoteClaim; 2] {
        &self.0
    }
    pub fn encode(&self) -> Result<[u8; Self::LEN], Error> {
        let mut b = Vec::with_capacity(Self::LEN);
        b.extend(b"FCP2");
        for c in self.0 {
            b.extend(c.encode()?);
        }
        fixed(b)
    }
    pub fn decode(bytes: &[u8], ctx: Context) -> Result<Self, Error> {
        let mut r = Reader::record(bytes, Self::LEN, b"FCP2")?;
        Self::new([
            NoteClaim::decode(r.slice(NoteClaim::LEN)?, ctx)?,
            NoteClaim::decode(r.slice(NoteClaim::LEN)?, ctx)?,
        ])
    }
}

/// A table sorted by effect ID. Parent references are table index and output slot. Content and edge authentication belong to the verifier.
#[derive(Debug, PartialEq, Eq, Clone)]
pub struct Receipt<'a> {
    pub effect_id: Hash32,
    pub parents: Vec<(u16, u8)>,
    pub evidence: &'a [u8],
}

#[derive(Debug, PartialEq, Eq)]
pub struct Envelope<'a> {
    pub claim: NoteClaim,
    pub layer: Option<u16>,
    pub proof: &'a [u8],
    pub encrypted_delivery: &'a [u8],
    pub receipts: Vec<Receipt<'a>>,
}
impl<'a> Envelope<'a> {
    pub const MAX_BYTES: usize = 2 * 1024 * 1024;
    pub const MAX_NODES: usize = 1024;
    pub const MAX_DEPTH: usize = 512;
    pub const MAX_EVIDENCE: usize = 65536;
    fn check(&self, ctx: Context, p: &ProofProfile) -> Result<(), Error> {
        if self.claim.context != ctx
            || p.backend != BackendId::Fri
            || !match (p.max_layer, self.layer) {
                (None, None) => true,
                (Some(max), Some(i)) => i <= max,
                _ => false,
            }
        {
            return Err(Error::Context);
        }
        if self.proof.is_empty()
            || self.encrypted_delivery.is_empty()
            || self.proof.len() > p.max_proof as usize
            || self.encrypted_delivery.len() > p.max_delivery as usize
            || self.receipts.is_empty()
            || self.receipts.len() > Self::MAX_NODES
        {
            return Err(Error::Length);
        }
        let mut size = 4 + 2 + 32 + 3 + NoteClaim::LEN + 8 + 2;
        for len in [self.proof.len(), self.encrypted_delivery.len()] {
            if len > Self::MAX_BYTES {
                return Err(Error::Length);
            }
            size += len;
        }
        let count = self.receipts.len();
        let mut children = alloc::vec![Vec::new();count];
        let mut pending = alloc::vec![0;count];
        let mut ready = Vec::new();
        let mut used = alloc::collections::BTreeSet::new();
        for (i, row) in self.receipts.iter().enumerate() {
            if row.evidence.is_empty()
                || row.evidence.len() > Self::MAX_EVIDENCE
                || row.parents.len() > 2
            {
                return Err(Error::Length);
            }
            size += 37 + 3 * row.parents.len() + row.evidence.len();
            if size > Self::MAX_BYTES {
                return Err(Error::Length);
            }
            if i > 0 && self.receipts[i - 1].effect_id >= row.effect_id {
                return Err(Error::Value);
            }
            pending[i] = row.parents.len();
            if row.parents.is_empty() {
                ready.push(i);
            }
            for &(index, slot) in &row.parents {
                if slot > 1 || !used.insert((index, slot)) {
                    return Err(Error::Value);
                }
                children
                    .get_mut(index as usize)
                    .ok_or(Error::Value)?
                    .push(i);
            }
        }
        // One mint, one selected tip, every edge counted even across a shared ancestor.
        if ready.len() != 1 {
            return Err(Error::Value);
        }
        let mut depths = alloc::vec![1usize;count];
        let mut visited = 0;
        while let Some(i) = ready.pop() {
            visited += 1;
            if depths[i] > Self::MAX_DEPTH {
                return Err(Error::Length);
            }
            if children[i].is_empty() != (self.receipts[i].effect_id == self.claim.output.event_id)
            {
                return Err(Error::Value);
            }
            for &child in &children[i] {
                depths[child] = depths[child].max(depths[i] + 1);
                pending[child] -= 1;
                if pending[child] == 0 {
                    ready.push(child);
                }
            }
        }
        if visited != count {
            return Err(Error::Value);
        }
        Ok(())
    }
    pub fn encode(&self, ctx: Context, p: &ProofProfile) -> Result<Vec<u8>, Error> {
        self.check(ctx, p)?;
        let mut b = Vec::new();
        b.extend(b"FCW2");
        b.extend([1, p.backend as u8]);
        b.extend(p.profile_id);
        b.push(self.layer.is_some() as u8);
        b.extend(self.layer.unwrap_or_default().to_le_bytes());
        b.extend(self.claim.encode()?);
        b.extend((self.proof.len() as u32).to_le_bytes());
        b.extend((self.encrypted_delivery.len() as u32).to_le_bytes());
        b.extend((self.receipts.len() as u16).to_le_bytes());
        b.extend(self.proof);
        b.extend(self.encrypted_delivery);
        for row in &self.receipts {
            b.extend(row.effect_id);
            b.push(row.parents.len() as u8);
            for (index, slot) in &row.parents {
                b.extend(index.to_le_bytes());
                b.push(*slot);
            }
            b.extend((row.evidence.len() as u32).to_le_bytes());
            b.extend(row.evidence);
        }
        Ok(b)
    }
    pub fn decode(bytes: &'a [u8], ctx: Context, p: &ProofProfile) -> Result<Self, Error> {
        if bytes.len() > Self::MAX_BYTES {
            return Err(Error::Length);
        }
        let mut r = Reader(bytes);
        if &r.take::<4>()? != b"FCW2"
            || r.byte()? != 1
            || r.byte()? != p.backend as u8
            || r.take::<32>()? != p.profile_id
        {
            return Err(Error::Tag);
        }
        let layer = match (r.byte()?, r.u16()?) {
            (0, 0) => None,
            (1, i) => Some(i),
            _ => return Err(Error::Tag),
        };
        let claim = NoteClaim::decode(r.slice(NoteClaim::LEN)?, ctx)?;
        let pl = r.u32()? as usize;
        let dl = r.u32()? as usize;
        let count = r.u16()? as usize;
        if count > Self::MAX_NODES {
            return Err(Error::Length);
        }
        let proof = r.slice(pl)?;
        let encrypted_delivery = r.slice(dl)?;
        let mut receipts = Vec::with_capacity(count);
        for _ in 0..count {
            let effect_id = r.take()?;
            let n = r.byte()?;
            if n > 2 {
                return Err(Error::Length);
            }
            let mut parents = Vec::new();
            for _ in 0..n {
                parents.push((r.u16()?, r.byte()?));
            }
            let len = r.u32()? as usize;
            receipts.push(Receipt {
                effect_id,
                parents,
                evidence: r.slice(len)?,
            });
        }
        if !r.0.is_empty() {
            return Err(Error::Length);
        }
        let env = Self {
            claim,
            layer,
            proof,
            encrypted_delivery,
            receipts,
        };
        env.check(ctx, p)?;
        Ok(env)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_claim_fixture() {
        let bytes = include_bytes!("../../../../fixtures/pcd/v2/claim.bin");
        let context = Context {
            network: Network::Fixture,
            genesis: [1; 32],
            asset: [2; 32],
        };
        let claim = NoteClaim {
            context,
            output: OutputId {
                event_id: [3; 32],
                output_index: 1,
            },
            commitment: [4; 32],
            lineage: KoalaRoot {
                limbs: [1, 2, 3, 4, 5, 6, 7, 8],
            },
            height: 0x11223344,
            tx_position: 0x55667788,
            policy_commitment: UNCONDITIONAL,
        };
        assert_eq!(claim.encode().unwrap(), *bytes);
        assert_eq!(NoteClaim::decode(bytes, context), Ok(claim));
    }
}
