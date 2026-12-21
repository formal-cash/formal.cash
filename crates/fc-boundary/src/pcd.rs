//! Version 1 PCD records shared by applications and backends.

pub mod v2;
use alloc::vec::Vec;

use crate::{pack_koala_root, unpack_koala_root, CoinKind, Hash32, KoalaRoot, ZcashOutpoint};

pub const HISTORY_DEPTH: usize = 24;
pub const EVENT_DEPTH: usize = 12;
pub const HISTORY_CAPACITY: u32 = 1 << HISTORY_DEPTH;
pub const EVENT_CAPACITY: u32 = 1 << EVENT_DEPTH;
pub const RULESET: u16 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodecError {
    Length,
    Tag,
    Value,
    Context,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Network {
    Mainnet = 1,
    Testnet = 2,
    Fixture = 3,
}

impl Network {
    fn decode(value: u8) -> Result<Self, CodecError> {
        match value {
            1 => Ok(Self::Mainnet),
            2 => Ok(Self::Testnet),
            3 => Ok(Self::Fixture),
            _ => Err(CodecError::Tag),
        }
    }
}

/// Only PQ carriers are indexed in v1. The encoded kind is 1 for an active
/// slot and 0 for an inactive slot with an all-zero outpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Consumed {
    pub outpoint: ZcashOutpoint,
    pub kind: CoinKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EventFactV1 {
    pub network: Network,
    pub block_id: Hash32,
    pub height: u32,
    pub tx_position: u32,
    pub txid: Hash32,
    pub unique_opret: Hash32,
    pub consumed: [Option<Consumed>; 2],
}

impl EventFactV1 {
    pub const LEN: usize = 184;

    pub fn encode(&self) -> Result<[u8; Self::LEN], CodecError> {
        let [Some(first), second] = self.consumed else {
            return Err(CodecError::Value);
        };
        if first.kind != CoinKind::PqBonsai
            || second.is_some_and(|c| c.kind != CoinKind::PqBonsai || c.outpoint == first.outpoint)
        {
            return Err(CodecError::Value);
        }
        let mut bytes = Vec::with_capacity(Self::LEN);
        bytes.extend(b"FCE1");
        bytes.push(self.network as u8);
        bytes.extend(self.block_id);
        bytes.extend(self.height.to_le_bytes());
        bytes.extend(self.tx_position.to_le_bytes());
        bytes.extend(self.txid);
        bytes.extend(self.unique_opret);
        bytes.push(1 + u8::from(second.is_some()));
        for slot in self.consumed {
            match slot {
                Some(carrier) => {
                    bytes.extend(carrier.outpoint.txid);
                    bytes.extend(carrier.outpoint.vout.to_le_bytes());
                    bytes.push(carrier.kind.to_tag());
                }
                None => bytes.extend([0; 37]),
            }
        }
        fixed(bytes)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, CodecError> {
        let mut read = Reader::record(bytes, Self::LEN, b"FCE1")?;
        let network = Network::decode(read.byte()?)?;
        let block_id = read.take()?;
        let height = read.u32()?;
        let tx_position = read.u32()?;
        let txid = read.take()?;
        let unique_opret = read.take()?;
        let count = read.byte()?;
        if !(1..=2).contains(&count) {
            return Err(CodecError::Value);
        }
        let mut consumed = [None; 2];
        for (index, slot) in consumed.iter_mut().enumerate() {
            let txid = read.take()?;
            let vout = read.u32()?;
            let kind = read.byte()?;
            if index < usize::from(count) {
                if kind != CoinKind::PqBonsai.to_tag() {
                    return Err(CodecError::Value);
                }
                *slot = Some(Consumed {
                    outpoint: ZcashOutpoint { txid, vout },
                    kind: CoinKind::PqBonsai,
                });
            } else if (txid, vout, kind) != ([0; 32], 0, 0) {
                return Err(CodecError::Value);
            }
        }
        let fact = Self {
            network,
            block_id,
            height,
            tx_position,
            txid,
            unique_opret,
            consumed,
        };
        fact.encode()?;
        Ok(fact)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockEntryV1 {
    pub network: Network,
    pub block_id: Hash32,
    pub height: u32,
    pub previous_prefix: KoalaRoot,
    pub event_count: u32,
    pub event_root: KoalaRoot,
}

impl BlockEntryV1 {
    pub const LEN: usize = 109;

    pub fn encode(&self) -> Result<[u8; Self::LEN], CodecError> {
        if self.event_count > EVENT_CAPACITY {
            return Err(CodecError::Value);
        }
        let mut bytes = Vec::with_capacity(Self::LEN);
        bytes.extend(b"FCB1");
        bytes.push(self.network as u8);
        bytes.extend(self.block_id);
        bytes.extend(self.height.to_le_bytes());
        bytes.extend(pack_koala_root(&self.previous_prefix).ok_or(CodecError::Value)?);
        bytes.extend(self.event_count.to_le_bytes());
        bytes.extend(pack_koala_root(&self.event_root).ok_or(CodecError::Value)?);
        fixed(bytes)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, CodecError> {
        let mut read = Reader::record(bytes, Self::LEN, b"FCB1")?;
        let entry = Self {
            network: Network::decode(read.byte()?)?,
            block_id: read.take()?,
            height: read.u32()?,
            previous_prefix: read.root()?,
            event_count: read.u32()?,
            event_root: read.root()?,
        };
        if entry.event_count > EVENT_CAPACITY {
            return Err(CodecError::Value);
        }
        Ok(entry)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutputId {
    pub event_id: Hash32,
    pub output_index: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    pub network: Network,
    pub genesis: Hash32,
    pub asset: Hash32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoteClaim {
    pub context: Context,
    pub output: OutputId,
    pub commitment: Hash32,
    pub prefix: KoalaRoot,
    pub height: u32,
    pub tx_position: u32,
    pub event_rank: u16,
}

impl NoteClaim {
    pub const LEN: usize = 178;

    pub fn encode(&self) -> Result<[u8; Self::LEN], CodecError> {
        if self.output.output_index > 1 || u32::from(self.event_rank) >= EVENT_CAPACITY {
            return Err(CodecError::Value);
        }
        let mut bytes = Vec::with_capacity(Self::LEN);
        bytes.extend(b"FCQ1");
        bytes.extend(RULESET.to_le_bytes());
        bytes.push(self.context.network as u8);
        bytes.extend(self.context.genesis);
        bytes.extend(self.context.asset);
        bytes.extend(self.output.event_id);
        bytes.push(self.output.output_index);
        bytes.extend(self.commitment);
        bytes.extend(pack_koala_root(&self.prefix).ok_or(CodecError::Value)?);
        bytes.extend(self.height.to_le_bytes());
        bytes.extend(self.tx_position.to_le_bytes());
        bytes.extend(self.event_rank.to_le_bytes());
        fixed(bytes)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, CodecError> {
        let mut read = Reader::record(bytes, Self::LEN, b"FCQ1")?;
        if read.u16()? != RULESET {
            return Err(CodecError::Tag);
        }
        let claim = Self {
            context: Context {
                network: Network::decode(read.byte()?)?,
                genesis: read.take()?,
                asset: read.take()?,
            },
            output: OutputId {
                event_id: read.take()?,
                output_index: read.byte()?,
            },
            commitment: read.take()?,
            prefix: read.root()?,
            height: read.u32()?,
            tx_position: read.u32()?,
            event_rank: read.u16()?,
        };
        claim.encode()?;
        Ok(claim)
    }
}

/// The pair preserves both exact parent claims. It has no output ID of its own
/// and has no continuation envelope encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairClaim([NoteClaim; 2]);

impl PairClaim {
    pub fn new(ordered: [NoteClaim; 2]) -> Result<Self, CodecError> {
        if ordered[0].context != ordered[1].context || ordered[0].output >= ordered[1].output {
            return Err(CodecError::Context);
        }
        for claim in ordered {
            claim.encode()?;
        }
        Ok(Self(ordered))
    }

    pub fn parents(&self) -> &[NoteClaim; 2] {
        &self.0
    }

    pub fn encode(&self) -> Result<Vec<u8>, CodecError> {
        let mut bytes = Vec::with_capacity(4 + 2 * NoteClaim::LEN);
        bytes.extend(b"FCP1");
        for claim in self.0 {
            bytes.extend(claim.encode()?);
        }
        Ok(bytes)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum BackendId {
    Fri = 1,
    Whir = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofProfile {
    pub backend: BackendId,
    pub profile_id: Hash32,
    pub max_layer: Option<u16>,
    pub max_proof: u32,
    pub max_delivery: u32,
}

/// Borrowed slices keep parsing bounded and leave proof decoding to the selected backend.
#[derive(Debug, PartialEq, Eq)]
pub struct ContinuationEnvelope<'a> {
    pub claim: NoteClaim,
    pub layer: Option<u16>,
    pub proof: &'a [u8],
    pub encrypted_delivery: &'a [u8],
}

impl<'a> ContinuationEnvelope<'a> {
    pub const MAX_BYTES: usize = 2 * 1024 * 1024;

    pub fn encode(&self, approved: &ProofProfile) -> Result<Vec<u8>, CodecError> {
        check_envelope(
            approved,
            self.layer,
            self.proof.len(),
            self.encrypted_delivery.len(),
        )?;
        let mut bytes = Vec::new();
        bytes.extend(b"FCW1");
        bytes.push(1); // Spendable continuation purpose.
        bytes.push(approved.backend as u8);
        bytes.extend(approved.profile_id);
        bytes.push(u8::from(self.layer.is_some()));
        bytes.extend(self.layer.unwrap_or_default().to_le_bytes());
        bytes.extend(self.claim.encode()?);
        bytes.extend((self.proof.len() as u32).to_le_bytes());
        bytes.extend((self.encrypted_delivery.len() as u32).to_le_bytes());
        bytes.extend(self.proof);
        bytes.extend(self.encrypted_delivery);
        Ok(bytes)
    }

    pub fn decode(bytes: &'a [u8], approved: &ProofProfile) -> Result<Self, CodecError> {
        if bytes.len() > Self::MAX_BYTES {
            return Err(CodecError::Length);
        }
        let mut read = Reader(bytes);
        if &read.take::<4>()? != b"FCW1" || read.byte()? != 1 {
            return Err(CodecError::Tag);
        }
        if read.byte()? != approved.backend as u8 || read.take::<32>()? != approved.profile_id {
            return Err(CodecError::Context);
        }
        let layer = match (read.byte()?, read.u16()?) {
            (0, 0) => None,
            (1, value) => Some(value),
            _ => return Err(CodecError::Tag),
        };
        let claim = NoteClaim::decode(read.slice(NoteClaim::LEN)?)?;
        let proof_len = read.u32()? as usize;
        let delivery_len = read.u32()? as usize;
        check_envelope(approved, layer, proof_len, delivery_len)?;
        let proof = read.slice(proof_len)?;
        let encrypted_delivery = read.slice(delivery_len)?;
        if !read.0.is_empty() {
            return Err(CodecError::Length);
        }
        Ok(Self {
            claim,
            layer,
            proof,
            encrypted_delivery,
        })
    }
}

fn check_envelope(
    approved: &ProofProfile,
    layer: Option<u16>,
    proof: usize,
    delivery: usize,
) -> Result<(), CodecError> {
    let header = 4 + 2 + 32 + 3 + NoteClaim::LEN + 8;
    if proof == 0
        || delivery == 0
        || proof > approved.max_proof as usize
        || delivery > approved.max_delivery as usize
        || proof
            .checked_add(delivery)
            .is_none_or(|payload| payload > ContinuationEnvelope::MAX_BYTES - header)
    {
        return Err(CodecError::Length);
    }
    match (approved.max_layer, layer) {
        (Some(max), Some(level)) if level <= max => Ok(()),
        (None, None) => Ok(()),
        _ => Err(CodecError::Context),
    }
}

fn fixed<const N: usize>(bytes: Vec<u8>) -> Result<[u8; N], CodecError> {
    bytes.try_into().map_err(|_| CodecError::Length)
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn record(bytes: &'a [u8], len: usize, tag: &[u8; 4]) -> Result<Self, CodecError> {
        if bytes.len() != len {
            return Err(CodecError::Length);
        }
        let mut read = Self(bytes);
        if &read.take::<4>()? != tag {
            return Err(CodecError::Tag);
        }
        Ok(read)
    }

    fn slice(&mut self, len: usize) -> Result<&'a [u8], CodecError> {
        let (value, rest) = self.0.split_at_checked(len).ok_or(CodecError::Length)?;
        self.0 = rest;
        Ok(value)
    }

    fn take<const N: usize>(&mut self) -> Result<[u8; N], CodecError> {
        self.slice(N)?.try_into().map_err(|_| CodecError::Length)
    }

    fn byte(&mut self) -> Result<u8, CodecError> {
        Ok(self.take::<1>()?[0])
    }

    fn u16(&mut self) -> Result<u16, CodecError> {
        Ok(u16::from_le_bytes(self.take()?))
    }

    fn u32(&mut self) -> Result<u32, CodecError> {
        Ok(u32::from_le_bytes(self.take()?))
    }

    fn root(&mut self) -> Result<KoalaRoot, CodecError> {
        unpack_koala_root(&self.take()?).ok_or(CodecError::Value)
    }
}
