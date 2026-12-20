//! Zcash NU8 v7 Bonsai carrier transaction builder, deterministic v7 wire
//! serializer/parser, `expiry_height` no-RBF state machine with automatic
//! quarantine release, confirmation-depth tier evaluator, and ZIP 317 Rev 3
//! fee calculator (5x PQ discount for Bonsai actions).
//!
//! Zero external crate dependencies (`fc-boundary` only).

#![forbid(unsafe_code)]

pub mod lightwalletd;

pub use lightwalletd::{
    BlockId, CompactBlockSummary, DEFAULT_TESTNET_LIGHTWALLETD_ENDPOINT, LightdError, LightdInfo,
    LightwalletdClient, RawTransaction, SendResponse,
};

use std::collections::{BTreeMap, BTreeSet};

use fc_boundary::{
    CoinKind, Hash32, KoalaRoot, ZcashOutpoint, ZcashOutput, ZcashOutputKind, decode_hash32_hex,
    decode_hex, decode_u32_le, decode_u64_le, encode_hex, extract_unique_opret, pack_koala_root,
    pure_hash, u32_le, u64_le, unpack_koala_root, valid_carrier_output,
};

// ============================================================================
// Zcash NU8 v7 Protocol & ZIP 317 Rev 3 Constants
// ============================================================================

/// Zcash v7 overwintered transaction header (`fOverwintered = 1 << 31 | version = 7`).
pub const V7_OVERWINTERED_HEADER: u32 = 0x8000_0007;

/// Zcash NU8 v7 version group identifier (ZIP 273 / v7).
pub const V7_VERSION_GROUP_ID: u32 = 0x26A7_270B;

/// Zcash NU8 consensus branch identifier.
pub const NU8_CONSENSUS_BRANCH_ID: u32 = 0x4E55_3830;

/// Final sequence value (`0xFFFF_FFFF` — Zcash enforces no BIP 125 RBF).
pub const FINAL_SEQUENCE: u32 = 0xFFFF_FFFF;

/// Standard stateless hash-based PQ Bonsai signature length (15,600 bytes, ~15.6 KB).
pub const BONSAI_STANDARD_SIG_LEN: usize = 15_600;

/// ZIP 317 marginal fee per logical action (5,000 zatoshis = 0.00005 ZEC).
pub const ZIP317_MARGINAL_FEE_ZAT: u64 = 5_000;

/// ZIP 317 grace logical actions floor.
pub const ZIP317_GRACE_ACTIONS: u64 = 2;

/// ZIP 317 standard legacy transparent input size per logical action (150 bytes).
pub const ZIP317_LEGACY_INPUT_BYTES: usize = 150;

/// ZIP 317 Rev 3 PQ discount factor for NU8 Bonsai actions (5x).
pub const ZIP317_PQ_DISCOUNT_FACTOR: usize = 5;

/// Effective byte allowance per logical action for PQ Bonsai inputs (`150 * 5 = 750` bytes).
pub const ZIP317_BONSAI_INPUT_BYTES: usize =
    ZIP317_LEGACY_INPUT_BYTES * ZIP317_PQ_DISCOUNT_FACTOR;

/// ZIP 317 standard transparent output size per logical action (34 bytes).
pub const ZIP317_STANDARD_OUTPUT_BYTES: usize = 34;

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZcashError {
    UnexpectedEof,
    NonCanonicalCompactSize,
    CompactSizeTooLarge(u64),
    InvalidHeader(u32),
    InvalidVersionGroupId(u32),
    InvalidConsensusBranchId(u32),
    UnknownInputCoinKind(u8),
    UnknownOutputTag(u8),
    NonZeroOpReturnValue(u64),
    NonZeroShieldedBundleCount,
    TrailingWireBytes(usize),
    EmptyInputs,
    DuplicateInputOutpoint(ZcashOutpoint),
    MissingPqBonsaiInput,
    InvalidUniqueOpret,
    MissingPqBonsaiCarrierOutput,
    InvalidBonsaiSignature(usize),
    ZeroExpiryHeightDisallowed,
    InsufficientInputValue {
        total_in_zat: u64,
        required_zat: u64,
    },
    NoRbfOutpointLocked {
        outpoint: ZcashOutpoint,
        locked_by_txid: Hash32,
    },
    OutpointAlreadyConsumed(ZcashOutpoint),
    InvalidExpiryHorizon {
        submitted_height: u32,
        expiry_height: u32,
    },
    UnknownTxid(Hash32),
    TxAlreadyFinalized(Hash32),
    ConfirmedPastExpiry {
        confirmed_height: u32,
        expiry_height: u32,
    },
    FixtureParseError(String),
}

// ============================================================================
// Canonical Zcash `CompactSize` Varint Codec
// ============================================================================

pub fn write_compact_size(out: &mut Vec<u8>, val: usize) {
    let v = val as u64;
    if v < 253 {
        out.push(v as u8);
    } else if v <= 0xFFFF {
        out.push(0xFD);
        out.extend_from_slice(&(v as u16).to_le_bytes());
    } else if v <= 0xFFFF_FFFF {
        out.push(0xFE);
        out.extend_from_slice(&(v as u32).to_le_bytes());
    } else {
        out.push(0xFF);
        out.extend_from_slice(&v.to_le_bytes());
    }
}

pub fn read_compact_size(bytes: &[u8], cursor: &mut usize) -> Result<usize, ZcashError> {
    if *cursor >= bytes.len() {
        return Err(ZcashError::UnexpectedEof);
    }
    let first = bytes[*cursor];
    *cursor += 1;
    let val: u64 = match first {
        0..=252 => first as u64,
        0xFD => {
            if *cursor + 2 > bytes.len() {
                return Err(ZcashError::UnexpectedEof);
            }
            let n = u16::from_le_bytes([bytes[*cursor], bytes[*cursor + 1]]) as u64;
            *cursor += 2;
            if n < 253 {
                return Err(ZcashError::NonCanonicalCompactSize);
            }
            n
        }
        0xFE => {
            if *cursor + 4 > bytes.len() {
                return Err(ZcashError::UnexpectedEof);
            }
            let n = u32::from_le_bytes([
                bytes[*cursor],
                bytes[*cursor + 1],
                bytes[*cursor + 2],
                bytes[*cursor + 3],
            ]) as u64;
            *cursor += 4;
            if n <= 0xFFFF {
                return Err(ZcashError::NonCanonicalCompactSize);
            }
            n
        }
        0xFF => {
            if *cursor + 8 > bytes.len() {
                return Err(ZcashError::UnexpectedEof);
            }
            let n = u64::from_le_bytes([
                bytes[*cursor],
                bytes[*cursor + 1],
                bytes[*cursor + 2],
                bytes[*cursor + 3],
                bytes[*cursor + 4],
                bytes[*cursor + 5],
                bytes[*cursor + 6],
                bytes[*cursor + 7],
            ]);
            *cursor += 8;
            if n <= 0xFFFF_FFFF {
                return Err(ZcashError::NonCanonicalCompactSize);
            }
            n
        }
    };
    if val > (16 * 1024 * 1024) {
        return Err(ZcashError::CompactSizeTooLarge(val));
    }
    Ok(val as usize)
}

// ============================================================================
// Deterministic Bonsai Stateless PQ Signature Simulation (15,600 bytes)
// ============================================================================

/// Derive a 32-byte Bonsai root public key from a 32-byte secret seed.
pub fn derive_bonsai_pubkey(secret_seed: &Hash32) -> Hash32 {
    let mut pre = [0u8; 48];
    pre[..16].copy_from_slice(b"zcash-bonsai-pk1");
    pre[16..48].copy_from_slice(secret_seed);
    pure_hash(&pre)
}

/// Deterministically expand `(pubkey, sighash)` into a full 15,600-byte Bonsai signature stream.
fn expand_bonsai_sig_stream(pubkey: &Hash32, sighash: &Hash32) -> Vec<u8> {
    let mut root_pre = [0u8; 80];
    root_pre[..16].copy_from_slice(b"zcash-bonsai-sg1");
    root_pre[16..48].copy_from_slice(pubkey);
    root_pre[48..80].copy_from_slice(sighash);
    let core = pure_hash(&root_pre);

    let mut out = Vec::with_capacity(BONSAI_STANDARD_SIG_LEN);
    let mut block_idx: u32 = 0;
    while out.len() < BONSAI_STANDARD_SIG_LEN {
        let mut blk_in = [0u8; 36];
        blk_in[..32].copy_from_slice(&core);
        blk_in[32..36].copy_from_slice(&u32_le(block_idx));
        let chunk = pure_hash(&blk_in);
        let take = (BONSAI_STANDARD_SIG_LEN - out.len()).min(32);
        out.extend_from_slice(&chunk[..take]);
        block_idx += 1;
    }
    out
}

/// Sign a v7 input `sighash` with a Bonsai secret seed, returning `(pubkey, 15600B_signature)`.
pub fn sign_bonsai_input(secret_seed: &Hash32, sighash: &Hash32) -> (Hash32, Vec<u8>) {
    let pk = derive_bonsai_pubkey(secret_seed);
    let sig = expand_bonsai_sig_stream(&pk, sighash);
    (pk, sig)
}

/// Verify a 15,600-byte Bonsai signature against `(pubkey, sighash)`.
pub fn verify_bonsai_input(pubkey: &Hash32, sighash: &Hash32, signature: &[u8]) -> bool {
    if signature.len() != BONSAI_STANDARD_SIG_LEN {
        return false;
    }
    let expected = expand_bonsai_sig_stream(pubkey, sighash);
    let mut diff: u8 = 0;
    for i in 0..BONSAI_STANDARD_SIG_LEN {
        diff |= expected[i] ^ signature[i];
    }
    diff == 0
}

// ============================================================================
// Zcash NU8 v7 Wire Transaction & Deterministic Serializer / Parser
// ============================================================================

/// Witness/authorization payload for a Zcash v7 transparent/Bonsai input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Nu8InputAuth {
    /// ZIP 273 PQ Bonsai input (`0x01`): 32-byte Bonsai pubkey + ~15.6 KB stateless signature.
    PqBonsai {
        pubkey: Hash32,
        signature: Vec<u8>,
    },
    /// Legacy ECDSA transparent input (`0x00`): variable-length `scriptSig`.
    LegacyEcdsa {
        script_sig: Vec<u8>,
    },
}

impl Nu8InputAuth {
    pub const fn coin_kind(&self) -> CoinKind {
        match self {
            Nu8InputAuth::PqBonsai { .. } => CoinKind::PqBonsai,
            Nu8InputAuth::LegacyEcdsa { .. } => CoinKind::LegacyEcdsa,
        }
    }
}

/// Zcash NU8 v7 transaction input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Nu8TxIn {
    pub prevout: ZcashOutpoint,
    pub sequence: u32,
    pub auth: Nu8InputAuth,
}

impl Nu8TxIn {
    pub fn write_wire(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.prevout.txid);
        out.extend_from_slice(&u32_le(self.prevout.vout));
        out.push(self.auth.coin_kind().to_tag());
        out.extend_from_slice(&u32_le(self.sequence));
        match &self.auth {
            Nu8InputAuth::PqBonsai { pubkey, signature } => {
                out.extend_from_slice(pubkey);
                write_compact_size(out, signature.len());
                out.extend_from_slice(signature);
            }
            Nu8InputAuth::LegacyEcdsa { script_sig } => {
                write_compact_size(out, script_sig.len());
                out.extend_from_slice(script_sig);
            }
        }
    }

    pub fn serialized_len(&self) -> usize {
        let mut tmp = Vec::new();
        self.write_wire(&mut tmp);
        tmp.len()
    }
}

/// Zcash NU8 v7 transaction output (ZIP 248 shared output numbering).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Nu8TxOut {
    /// Tag `0x00`: Legacy ECDSA P2PKH transparent output.
    LegacyP2pkh {
        value_zat: u64,
        pkh: [u8; 20],
    },
    /// Tag `0x01`: ZIP 273 PQ Bonsai carrier output.
    PqBonsaiCarrier {
        value_zat: u64,
        bonsai_pk_hash: Hash32,
    },
    /// Tag `0x02`: Opaque `OP_RETURN` commitment output (`value_zat == 0`).
    OpReturn {
        data: Vec<u8>,
    },
}

impl Nu8TxOut {
    pub fn value_zat(&self) -> u64 {
        match self {
            Nu8TxOut::LegacyP2pkh { value_zat, .. } => *value_zat,
            Nu8TxOut::PqBonsaiCarrier { value_zat, .. } => *value_zat,
            Nu8TxOut::OpReturn { .. } => 0,
        }
    }

    pub fn to_boundary_output(&self, vout: u32) -> ZcashOutput {
        let kind = match self {
            Nu8TxOut::LegacyP2pkh { value_zat, .. } => ZcashOutputKind::Transparent {
                coin_kind: CoinKind::LegacyEcdsa,
                value_zat: *value_zat,
            },
            Nu8TxOut::PqBonsaiCarrier { value_zat, .. } => ZcashOutputKind::Transparent {
                coin_kind: CoinKind::PqBonsai,
                value_zat: *value_zat,
            },
            Nu8TxOut::OpReturn { data } => ZcashOutputKind::OpReturn {
                data: data.clone(),
            },
        };
        ZcashOutput { vout, kind }
    }

    pub fn write_wire(&self, out: &mut Vec<u8>) {
        match self {
            Nu8TxOut::LegacyP2pkh { value_zat, pkh } => {
                out.push(0x00);
                out.extend_from_slice(&u64_le(*value_zat));
                out.extend_from_slice(pkh);
            }
            Nu8TxOut::PqBonsaiCarrier {
                value_zat,
                bonsai_pk_hash,
            } => {
                out.push(0x01);
                out.extend_from_slice(&u64_le(*value_zat));
                out.extend_from_slice(bonsai_pk_hash);
            }
            Nu8TxOut::OpReturn { data } => {
                out.push(0x02);
                out.extend_from_slice(&u64_le(0));
                write_compact_size(out, data.len());
                out.extend_from_slice(data);
            }
        }
    }

    pub fn serialized_len(&self) -> usize {
        let mut tmp = Vec::new();
        self.write_wire(&mut tmp);
        tmp.len()
    }
}

/// Complete Zcash NU8 v7 transaction (transparent + PQ Bonsai + `OP_RETURN`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Nu8V7WireTx {
    pub consensus_branch_id: u32,
    pub lock_time: u32,
    pub expiry_height: u32,
    pub inputs: Vec<Nu8TxIn>,
    pub outputs: Vec<Nu8TxOut>,
}

fn read_exact<const N: usize>(bytes: &[u8], cursor: &mut usize) -> Result<[u8; N], ZcashError> {
    if *cursor + N > bytes.len() {
        return Err(ZcashError::UnexpectedEof);
    }
    let mut out = [0u8; N];
    out.copy_from_slice(&bytes[*cursor..*cursor + N]);
    *cursor += N;
    Ok(out)
}

impl Nu8V7WireTx {
    /// Deterministic v7 wire serialization.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&u32_le(V7_OVERWINTERED_HEADER));
        out.extend_from_slice(&u32_le(V7_VERSION_GROUP_ID));
        out.extend_from_slice(&u32_le(self.consensus_branch_id));
        out.extend_from_slice(&u32_le(self.lock_time));
        out.extend_from_slice(&u32_le(self.expiry_height));

        write_compact_size(&mut out, self.inputs.len());
        for txin in &self.inputs {
            txin.write_wire(&mut out);
        }

        write_compact_size(&mut out, self.outputs.len());
        for txout in &self.outputs {
            txout.write_wire(&mut out);
        }

        // Empty Sapling & Orchard bundle counts in v7 wire format
        out.push(0x00);
        out.push(0x00);
        out
    }

    /// Deterministic v7 wire parser enforcing canonical `CompactSize` and strict EOF.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, ZcashError> {
        let mut cur: usize = 0;
        let header = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);
        if header != V7_OVERWINTERED_HEADER {
            return Err(ZcashError::InvalidHeader(header));
        }
        let vgid = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);
        if vgid != V7_VERSION_GROUP_ID {
            return Err(ZcashError::InvalidVersionGroupId(vgid));
        }
        let branch_id = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);
        if branch_id != NU8_CONSENSUS_BRANCH_ID {
            return Err(ZcashError::InvalidConsensusBranchId(branch_id));
        }
        let lock_time = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);
        let expiry_height = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);

        let in_count = read_compact_size(bytes, &mut cur)?;
        let mut inputs = Vec::with_capacity(in_count);
        for _ in 0..in_count {
            let txid = read_exact::<32>(bytes, &mut cur)?;
            let vout = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);
            let ck_tag = read_exact::<1>(bytes, &mut cur)?[0];
            let coin_kind =
                CoinKind::from_tag(ck_tag).ok_or(ZcashError::UnknownInputCoinKind(ck_tag))?;
            let sequence = decode_u32_le(read_exact::<4>(bytes, &mut cur)?);
            let auth = match coin_kind {
                CoinKind::PqBonsai => {
                    let pubkey = read_exact::<32>(bytes, &mut cur)?;
                    let sig_len = read_compact_size(bytes, &mut cur)?;
                    if cur + sig_len > bytes.len() {
                        return Err(ZcashError::UnexpectedEof);
                    }
                    let signature = bytes[cur..cur + sig_len].to_vec();
                    cur += sig_len;
                    Nu8InputAuth::PqBonsai { pubkey, signature }
                }
                CoinKind::LegacyEcdsa => {
                    let script_len = read_compact_size(bytes, &mut cur)?;
                    if cur + script_len > bytes.len() {
                        return Err(ZcashError::UnexpectedEof);
                    }
                    let script_sig = bytes[cur..cur + script_len].to_vec();
                    cur += script_len;
                    Nu8InputAuth::LegacyEcdsa { script_sig }
                }
            };
            inputs.push(Nu8TxIn {
                prevout: ZcashOutpoint { txid, vout },
                sequence,
                auth,
            });
        }

        let out_count = read_compact_size(bytes, &mut cur)?;
        let mut outputs = Vec::with_capacity(out_count);
        for _ in 0..out_count {
            let tag = read_exact::<1>(bytes, &mut cur)?[0];
            let value_zat = decode_u64_le(read_exact::<8>(bytes, &mut cur)?);
            let txout = match tag {
                0x00 => {
                    let pkh = read_exact::<20>(bytes, &mut cur)?;
                    Nu8TxOut::LegacyP2pkh { value_zat, pkh }
                }
                0x01 => {
                    let bonsai_pk_hash = read_exact::<32>(bytes, &mut cur)?;
                    Nu8TxOut::PqBonsaiCarrier {
                        value_zat,
                        bonsai_pk_hash,
                    }
                }
                0x02 => {
                    if value_zat != 0 {
                        return Err(ZcashError::NonZeroOpReturnValue(value_zat));
                    }
                    let data_len = read_compact_size(bytes, &mut cur)?;
                    if cur + data_len > bytes.len() {
                        return Err(ZcashError::UnexpectedEof);
                    }
                    let data = bytes[cur..cur + data_len].to_vec();
                    cur += data_len;
                    Nu8TxOut::OpReturn { data }
                }
                other => return Err(ZcashError::UnknownOutputTag(other)),
            };
            outputs.push(txout);
        }

        let sapling_bundles = read_compact_size(bytes, &mut cur)?;
        let orchard_bundles = read_compact_size(bytes, &mut cur)?;
        if sapling_bundles != 0 || orchard_bundles != 0 {
            return Err(ZcashError::NonZeroShieldedBundleCount);
        }
        if cur != bytes.len() {
            return Err(ZcashError::TrailingWireBytes(bytes.len() - cur));
        }

        Ok(Self {
            consensus_branch_id: branch_id,
            lock_time,
            expiry_height,
            inputs,
            outputs,
        })
    }

    /// ZIP 244-style non-malleable `txid` committing to transaction effects
    /// (header, prevouts, coin_kinds, sequences, and outputs — excluding witness signatures).
    pub fn txid(&self) -> Hash32 {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"ZcashTxId_NU8_v7");
        buf.extend_from_slice(&u32_le(V7_OVERWINTERED_HEADER));
        buf.extend_from_slice(&u32_le(V7_VERSION_GROUP_ID));
        buf.extend_from_slice(&u32_le(self.consensus_branch_id));
        buf.extend_from_slice(&u32_le(self.lock_time));
        buf.extend_from_slice(&u32_le(self.expiry_height));
        write_compact_size(&mut buf, self.inputs.len());
        for inp in &self.inputs {
            buf.extend_from_slice(&inp.prevout.txid);
            buf.extend_from_slice(&u32_le(inp.prevout.vout));
            buf.push(inp.auth.coin_kind().to_tag());
            buf.extend_from_slice(&u32_le(inp.sequence));
        }
        write_compact_size(&mut buf, self.outputs.len());
        for out in &self.outputs {
            out.write_wire(&mut buf);
        }
        pure_hash(&buf)
    }

    /// Witness transaction digest (`wtxid`) committing to `txid` + all witness/signature bytes.
    pub fn wtxid(&self) -> Hash32 {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"ZcashWTxIdNU8_v7");
        buf.extend_from_slice(&self.txid());
        buf.extend_from_slice(&self.to_wire_bytes());
        pure_hash(&buf)
    }

    /// Input-specific sighash for `input_idx` binding `txid` and input index.
    pub fn input_sighash(&self, input_idx: usize) -> Hash32 {
        let mut buf = [0u8; 52];
        buf[..16].copy_from_slice(b"ZcashSigHash_v07");
        buf[16..48].copy_from_slice(&self.txid());
        buf[48..52].copy_from_slice(&u32_le(input_idx as u32));
        pure_hash(&buf)
    }

    /// Convert outputs into `fc_boundary::ZcashOutput` items for formal boundary validation.
    pub fn boundary_outputs(&self) -> Vec<ZcashOutput> {
        self.outputs
            .iter()
            .enumerate()
            .map(|(idx, o)| o.to_boundary_output(idx as u32))
            .collect()
    }

    /// Validate FormalCash witness transaction rules:
    /// - non-empty unique inputs, at least one `CoinKind::PqBonsai` input
    /// - valid Bonsai signatures on all PQ inputs
    /// - unique opaque 32-byte `OP_RETURN` (`extract_unique_opret`)
    /// - at least one `CoinKind::PqBonsai` carrier output (`valid_carrier_output`)
    /// - explicit `expiry_height > 0`
    pub fn validate_csv_witness_tx(&self) -> Result<Hash32, ZcashError> {
        if self.inputs.is_empty() {
            return Err(ZcashError::EmptyInputs);
        }
        if self.expiry_height == 0 {
            return Err(ZcashError::ZeroExpiryHeightDisallowed);
        }
        let b_outs = self.boundary_outputs();
        let opret = extract_unique_opret(&b_outs).ok_or(ZcashError::InvalidUniqueOpret)?;
        if !b_outs.iter().any(valid_carrier_output) {
            return Err(ZcashError::MissingPqBonsaiCarrierOutput);
        }

        let mut seen_prevouts = BTreeSet::new();
        let mut has_pq_in = false;
        for (idx, inp) in self.inputs.iter().enumerate() {
            if !seen_prevouts.insert(inp.prevout) {
                return Err(ZcashError::DuplicateInputOutpoint(inp.prevout));
            }
            if let Nu8InputAuth::PqBonsai { pubkey, signature } = &inp.auth {
                has_pq_in = true;
                let sighash = self.input_sighash(idx);
                if !verify_bonsai_input(pubkey, &sighash, signature) {
                    return Err(ZcashError::InvalidBonsaiSignature(idx));
                }
            }
        }
        if !has_pq_in {
            return Err(ZcashError::MissingPqBonsaiInput);
        }
        Ok(opret)
    }
}

// ============================================================================
// ZIP 317 Rev 3 Fee Calculator (5x PQ Discount for Bonsai Actions)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FeeBreakdown {
    pub serialized_tx_bytes: usize,
    pub legacy_input_bytes: usize,
    pub pq_bonsai_input_bytes: usize,
    pub output_bytes: usize,
    pub input_logical_actions: u64,
    pub output_logical_actions: u64,
    pub logical_actions: u64,
    pub fee_zat: u64,
    pub undiscounted_fee_zat: u64,
}

const fn div_ceil_usize(num: usize, den: usize) -> u64 {
    if num == 0 {
        0
    } else {
        ((num + den - 1) / den) as u64
    }
}

/// Compute ZIP 317 Rev 3 conventional fee with 5x PQ discount for Bonsai inputs.
pub fn calculate_zip317_rev3_fee(tx: &Nu8V7WireTx) -> FeeBreakdown {
    let serialized_tx_bytes = tx.to_wire_bytes().len();
    let mut legacy_input_bytes: usize = 0;
    let mut pq_bonsai_input_bytes: usize = 0;
    for inp in &tx.inputs {
        let len = inp.serialized_len();
        match inp.auth.coin_kind() {
            CoinKind::LegacyEcdsa => legacy_input_bytes += len,
            CoinKind::PqBonsai => pq_bonsai_input_bytes += len,
        }
    }

    let mut output_bytes: usize = 0;
    for out in &tx.outputs {
        output_bytes += out.serialized_len();
    }

    let input_logical_actions = div_ceil_usize(legacy_input_bytes, ZIP317_LEGACY_INPUT_BYTES)
        + div_ceil_usize(pq_bonsai_input_bytes, ZIP317_BONSAI_INPUT_BYTES);
    let output_logical_actions = div_ceil_usize(output_bytes, ZIP317_STANDARD_OUTPUT_BYTES);
    let logical_actions = input_logical_actions.max(output_logical_actions);
    let fee_zat = ZIP317_MARGINAL_FEE_ZAT * ZIP317_GRACE_ACTIONS.max(logical_actions);

    let undiscounted_in_actions = div_ceil_usize(
        legacy_input_bytes + pq_bonsai_input_bytes,
        ZIP317_LEGACY_INPUT_BYTES,
    );
    let undiscounted_actions = undiscounted_in_actions.max(output_logical_actions);
    let undiscounted_fee_zat =
        ZIP317_MARGINAL_FEE_ZAT * ZIP317_GRACE_ACTIONS.max(undiscounted_actions);

    FeeBreakdown {
        serialized_tx_bytes,
        legacy_input_bytes,
        pq_bonsai_input_bytes,
        output_bytes,
        input_logical_actions,
        output_logical_actions,
        logical_actions,
        fee_zat,
        undiscounted_fee_zat,
    }
}

// ============================================================================
// Zcash NU8 v7 Bonsai Transaction Builder
// ============================================================================

struct PendingBonsaiInput {
    prevout: ZcashOutpoint,
    value_zat: u64,
    secret_seed: Hash32,
}

/// Builder for Zcash NU8 v7 PQ Bonsai carrier + unique 32-byte `OP_RETURN` transactions.
pub struct Nu8V7TxBuilder {
    expiry_height: u32,
    lock_time: u32,
    bonsai_inputs: Vec<PendingBonsaiInput>,
    outputs: Vec<Nu8TxOut>,
}

impl Nu8V7TxBuilder {
    pub fn new(expiry_height: u32) -> Self {
        Self {
            expiry_height,
            lock_time: 0,
            bonsai_inputs: Vec::new(),
            outputs: Vec::new(),
        }
    }

    pub fn add_bonsai_input(
        mut self,
        prevout: ZcashOutpoint,
        value_zat: u64,
        secret_seed: Hash32,
    ) -> Self {
        self.bonsai_inputs.push(PendingBonsaiInput {
            prevout,
            value_zat,
            secret_seed,
        });
        self
    }

    pub fn add_bonsai_carrier_output(mut self, value_zat: u64, bonsai_pk_hash: Hash32) -> Self {
        self.outputs.push(Nu8TxOut::PqBonsaiCarrier {
            value_zat,
            bonsai_pk_hash,
        });
        self
    }

    pub fn add_opaque_opret(mut self, commitment: Hash32) -> Self {
        self.outputs.push(Nu8TxOut::OpReturn {
            data: commitment.to_vec(),
        });
        self
    }

    /// Build, sign all Bonsai inputs, verify ZIP 317 Rev 3 fee coverage, and validate
    /// all FormalCash witness transaction invariants.
    pub fn build_and_sign(self) -> Result<(Nu8V7WireTx, FeeBreakdown), ZcashError> {
        if self.bonsai_inputs.is_empty() {
            return Err(ZcashError::EmptyInputs);
        }
        if self.expiry_height == 0 {
            return Err(ZcashError::ZeroExpiryHeightDisallowed);
        }

        let mut total_in_zat: u64 = 0;
        let mut placeholder_inputs = Vec::with_capacity(self.bonsai_inputs.len());
        for inp in &self.bonsai_inputs {
            total_in_zat = total_in_zat.saturating_add(inp.value_zat);
            placeholder_inputs.push(Nu8TxIn {
                prevout: inp.prevout,
                sequence: FINAL_SEQUENCE,
                auth: Nu8InputAuth::PqBonsai {
                    pubkey: [0u8; 32],
                    signature: vec![0u8; BONSAI_STANDARD_SIG_LEN],
                },
            });
        }

        let mut tx = Nu8V7WireTx {
            consensus_branch_id: NU8_CONSENSUS_BRANCH_ID,
            lock_time: self.lock_time,
            expiry_height: self.expiry_height,
            inputs: placeholder_inputs,
            outputs: self.outputs,
        };

        // Sign every PQ Bonsai input against the non-malleable `txid`
        for (idx, inp) in self.bonsai_inputs.iter().enumerate() {
            let sighash = tx.input_sighash(idx);
            let (pubkey, signature) = sign_bonsai_input(&inp.secret_seed, &sighash);
            tx.inputs[idx].auth = Nu8InputAuth::PqBonsai { pubkey, signature };
        }

        tx.validate_csv_witness_tx()?;
        let fee = calculate_zip317_rev3_fee(&tx);
        let total_out_zat: u64 = tx.outputs.iter().map(Nu8TxOut::value_zat).sum();
        let required_zat = total_out_zat.saturating_add(fee.fee_zat);
        if total_in_zat < required_zat {
            return Err(ZcashError::InsufficientInputValue {
                total_in_zat,
                required_zat,
            });
        }

        Ok((tx, fee))
    }
}

// ============================================================================
// `expiry_height` No-RBF State Machine & Automatic Quarantine Release
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TxStatus {
    Pending {
        submitted_height: u32,
        expiry_height: u32,
    },
    Confirmed {
        confirmed_height: u32,
        block_hash: Hash32,
    },
    Expired {
        expired_at_height: u32,
    },
}

#[derive(Clone, Debug)]
struct TrackedTx {
    tx: Nu8V7WireTx,
    status: TxStatus,
}

/// Manages pending Zcash NU8 v7 witness transactions under Zcash's no-RBF rule,
/// locking quarantined carrier outpoints while `Pending`, permanently consuming
/// them on `Confirmed`, and automatically releasing them back to available
/// quarantined inventory when `chain_height > expiry_height`.
#[derive(Clone, Debug, Default)]
pub struct ExpiryStateMachine {
    quarantined_available: BTreeSet<ZcashOutpoint>,
    pending_locks: BTreeMap<ZcashOutpoint, Hash32>,
    consumed_outpoints: BTreeSet<ZcashOutpoint>,
    txs: BTreeMap<Hash32, TrackedTx>,
    max_expiry_horizon: u32,
}

impl ExpiryStateMachine {
    /// Create a tracker enforcing `0 < expiry_height - submitted_height <= max_expiry_horizon`.
    pub fn new(max_expiry_horizon: u32) -> Self {
        Self {
            quarantined_available: BTreeSet::new(),
            pending_locks: BTreeMap::new(),
            consumed_outpoints: BTreeSet::new(),
            txs: BTreeMap::new(),
            max_expiry_horizon,
        }
    }

    /// Register a quarantined PQ Bonsai carrier outpoint as available in the wallet.
    pub fn register_quarantined_outpoint(&mut self, outpoint: ZcashOutpoint) {
        if !self.consumed_outpoints.contains(&outpoint)
            && !self.pending_locks.contains_key(&outpoint)
        {
            self.quarantined_available.insert(outpoint);
        }
    }

    pub fn is_available(&self, outpoint: &ZcashOutpoint) -> bool {
        self.quarantined_available.contains(outpoint)
    }

    pub fn is_locked_pending(&self, outpoint: &ZcashOutpoint) -> bool {
        self.pending_locks.contains_key(outpoint)
    }

    pub fn is_consumed(&self, outpoint: &ZcashOutpoint) -> bool {
        self.consumed_outpoints.contains(outpoint)
    }

    pub fn tx_status(&self, txid: &Hash32) -> Option<TxStatus> {
        self.txs.get(txid).map(|t| t.status)
    }

    /// Submit a signed v7 witness transaction at `submitted_height`.
    /// Enforces Zcash **no-RBF** (rejects spending any outpoint locked by an active `Pending` tx)
    /// and bounded `expiry_height`.
    pub fn submit_pending(
        &mut self,
        tx: Nu8V7WireTx,
        submitted_height: u32,
    ) -> Result<Hash32, ZcashError> {
        tx.validate_csv_witness_tx()?;
        if tx.expiry_height <= submitted_height
            || tx.expiry_height - submitted_height > self.max_expiry_horizon
        {
            return Err(ZcashError::InvalidExpiryHorizon {
                submitted_height,
                expiry_height: tx.expiry_height,
            });
        }

        for inp in &tx.inputs {
            if self.consumed_outpoints.contains(&inp.prevout) {
                return Err(ZcashError::OutpointAlreadyConsumed(inp.prevout));
            }
            if let Some(existing_txid) = self.pending_locks.get(&inp.prevout) {
                return Err(ZcashError::NoRbfOutpointLocked {
                    outpoint: inp.prevout,
                    locked_by_txid: *existing_txid,
                });
            }
        }

        let txid = tx.txid();
        for inp in &tx.inputs {
            self.quarantined_available.remove(&inp.prevout);
            self.pending_locks.insert(inp.prevout, txid);
        }

        self.txs.insert(
            txid,
            TrackedTx {
                tx,
                status: TxStatus::Pending {
                    submitted_height,
                    expiry_height: self.txs.get(&txid).map(|_| 0).unwrap_or(0),
                },
            },
        );
        // Set exact expiry_height from stored tx
        if let Some(entry) = self.txs.get_mut(&txid) {
            entry.status = TxStatus::Pending {
                submitted_height,
                expiry_height: entry.tx.expiry_height,
            };
        }
        Ok(txid)
    }

    /// Confirm a `Pending` transaction at `confirmed_height <= expiry_height`.
    /// Permanently marks spent carrier outpoints as consumed and adds newly created
    /// PQ Bonsai carrier outputs to `quarantined_available`.
    pub fn confirm_tx(
        &mut self,
        txid: &Hash32,
        confirmed_height: u32,
        block_hash: Hash32,
    ) -> Result<(), ZcashError> {
        let entry = self
            .txs
            .get_mut(txid)
            .ok_or(ZcashError::UnknownTxid(*txid))?;
        let expiry_height = match entry.status {
            TxStatus::Pending { expiry_height, .. } => expiry_height,
            TxStatus::Confirmed { .. } | TxStatus::Expired { .. } => {
                return Err(ZcashError::TxAlreadyFinalized(*txid));
            }
        };
        if confirmed_height > expiry_height {
            return Err(ZcashError::ConfirmedPastExpiry {
                confirmed_height,
                expiry_height,
            });
        }

        entry.status = TxStatus::Confirmed {
            confirmed_height,
            block_hash,
        };
        for inp in &entry.tx.inputs {
            self.pending_locks.remove(&inp.prevout);
            self.quarantined_available.remove(&inp.prevout);
            self.consumed_outpoints.insert(inp.prevout);
        }
        for (vout, out) in entry.tx.outputs.iter().enumerate() {
            if matches!(out, Nu8TxOut::PqBonsaiCarrier { .. }) {
                self.quarantined_available.insert(ZcashOutpoint {
                    txid: *txid,
                    vout: vout as u32,
                });
            }
        }
        Ok(())
    }

    /// Advance L1 chain tip to `new_height`. Any `Pending` tx with `new_height > expiry_height`
    /// transitions to `Expired` and automatically releases its locked carrier outpoints back
    /// into `quarantined_available`! Returns the list of newly expired `txid`s.
    pub fn advance_chain_height(&mut self, new_height: u32) -> Vec<Hash32> {
        let mut expired_txids = Vec::new();
        for (txid, entry) in &mut self.txs {
            if let TxStatus::Pending { expiry_height, .. } = entry.status
                && new_height > expiry_height
            {
                entry.status = TxStatus::Expired {
                    expired_at_height: new_height,
                };
                for inp in &entry.tx.inputs {
                    self.pending_locks.remove(&inp.prevout);
                    if !self.consumed_outpoints.contains(&inp.prevout) {
                        self.quarantined_available.insert(inp.prevout);
                    }
                }
                expired_txids.push(*txid);
            }
        }
        expired_txids
    }
}

// ============================================================================
// Confirmation-Depth Tier Evaluator (NU8 25-second blocks)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConfirmationTier {
    /// 0 confirmations (in mempool / pending).
    Unconfirmed,
    /// `1..standard_min` confirmations (~25s - 2.5m on NU8 25s blocks).
    Fast,
    /// `standard_min..final_min` confirmations (~2.5m - 10m).
    Standard,
    /// `>= final_min` confirmations (>= 10m deep PoW finality).
    Final,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConfirmationPolicy {
    pub fast_min: u32,
    pub standard_min: u32,
    pub final_min: u32,
}

impl Default for ConfirmationPolicy {
    fn default() -> Self {
        Self {
            fast_min: 1,
            standard_min: 6,
            final_min: 24,
        }
    }
}

impl ConfirmationPolicy {
    pub fn tier_for_depth(&self, confirmations: u32) -> ConfirmationTier {
        if confirmations >= self.final_min {
            ConfirmationTier::Final
        } else if confirmations >= self.standard_min {
            ConfirmationTier::Standard
        } else if confirmations >= self.fast_min {
            ConfirmationTier::Fast
        } else {
            ConfirmationTier::Unconfirmed
        }
    }

    /// Evaluate `(confirmations, ConfirmationTier)` for a tracked `TxStatus` at `chain_tip_height`.
    /// Returns `None` if the transaction is `Expired`.
    pub fn evaluate_tx_status(
        &self,
        status: &TxStatus,
        chain_tip_height: u32,
    ) -> Option<(u32, ConfirmationTier)> {
        match status {
            TxStatus::Pending { .. } => Some((0, ConfirmationTier::Unconfirmed)),
            TxStatus::Confirmed {
                confirmed_height, ..
            } => {
                let confs = if chain_tip_height >= *confirmed_height {
                    chain_tip_height - *confirmed_height + 1
                } else {
                    0
                };
                Some((confs, self.tier_for_depth(confs)))
            }
            TxStatus::Expired { .. } => None,
        }
    }
}

// ============================================================================
// Frozen NU8 v7 Bonsai + 32B OP_RETURN Fixture Builder & Parser (Task 2.5)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrozenNu8V7Fixture {
    pub network: String,
    pub version: u32,
    pub expiry_height: u32,
    pub txid: Hash32,
    pub wtxid: Hash32,
    pub opret_commitment: Hash32,
    pub koala_limbs: [u32; 8],
    pub serialized_size_bytes: usize,
    pub zip317_rev3_fee_zat: u64,
    pub undiscounted_fee_zat: u64,
    pub raw_tx_bytes: Vec<u8>,
}

/// Deterministically construct the canonical offline Zcash NU8 v7 Bonsai + 32B `OP_RETURN`
/// witness transaction used to freeze `fixtures/zcash_nu8_v7_bonsai_opret.json`.
pub fn build_canonical_nu8_v7_fixture() -> (Nu8V7WireTx, FeeBreakdown, KoalaRoot) {
    let prevout = ZcashOutpoint {
        txid: pure_hash(b"zcash-nu8-testnet-prevout-utxo-0001"),
        vout: 0,
    };
    let sender_bonsai_seed = pure_hash(b"zcash-nu8-testnet-sender-bonsai-seed-01");
    let recipient_bonsai_pk_hash = pure_hash(b"zcash-nu8-testnet-recipient-bonsai-pkh-01");

    // Canonical 8 x 31-bit KoalaBear Poseidon2 commitment root packed directly into 32B OP_RETURN!
    let koala_root = KoalaRoot {
        limbs: [
            314_159_265,
            271_828_182,
            1_618_033_988,
            1_414_213_562,
            1_732_050_807,
            2_130_706_432, // KOALABEAR_P - 1 boundary limb
            42_424_242,
            777_777_777,
        ],
    };
    let opret_bytes = pack_koala_root(&koala_root).expect("canonical KoalaBear limbs");

    // Input value: 250,000 zatoshis; ZIP 317 Rev 3 fee = 105,000 zatoshis; carrier output = 145,000 zatoshis.
    let (tx, fee) = Nu8V7TxBuilder::new(3_100_040)
        .add_bonsai_input(prevout, 250_000, sender_bonsai_seed)
        .add_bonsai_carrier_output(145_000, recipient_bonsai_pk_hash)
        .add_opaque_opret(opret_bytes)
        .build_and_sign()
        .expect("canonical NU8 v7 Bonsai tx must build");

    (tx, fee, koala_root)
}

/// Format a `Nu8V7WireTx` into deterministic JSON for `fixtures/zcash_nu8_v7_bonsai_opret.json`.
pub fn render_fixture_json(tx: &Nu8V7WireTx, fee: &FeeBreakdown, koala: &KoalaRoot) -> String {
    let raw = tx.to_wire_bytes();
    let opret = tx.validate_csv_witness_tx().expect("valid witness tx");
    let limbs_str = koala
        .limbs
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{{\n\
  \"network\": \"zcash-nu8-testnet\",\n\
  \"version\": 7,\n\
  \"version_group_id\": \"0x26a7270b\",\n\
  \"consensus_branch_id\": \"0x4e553830\",\n\
  \"expiry_height\": {},\n\
  \"txid\": \"{}\",\n\
  \"wtxid\": \"{}\",\n\
  \"opret_commitment\": \"{}\",\n\
  \"koala_poseidon2_limbs\": [{}],\n\
  \"serialized_size_bytes\": {},\n\
  \"zip317_rev3_logical_actions\": {},\n\
  \"zip317_rev3_fee_zat\": {},\n\
  \"zip317_undiscounted_fee_zat\": {},\n\
  \"raw_tx_hex\": \"{}\"\n\
}}\n",
        tx.expiry_height,
        encode_hex(&tx.txid()),
        encode_hex(&tx.wtxid()),
        encode_hex(&opret),
        limbs_str,
        fee.serialized_tx_bytes,
        fee.logical_actions,
        fee.fee_zat,
        fee.undiscounted_fee_zat,
        encode_hex(&raw),
    )
}

fn extract_json_field<'a>(json: &'a str, key: &str) -> Result<&'a str, ZcashError> {
    let pattern = format!("\"{key}\":");
    let start = json
        .find(&pattern)
        .ok_or_else(|| ZcashError::FixtureParseError(format!("missing key {key}")))?
        + pattern.len();
    let rest = json[start..].trim_start();
    if let Some(stripped) = rest.strip_prefix('"') {
        let end = stripped
            .find('"')
            .ok_or_else(|| ZcashError::FixtureParseError(format!("unclosed string for {key}")))?;
        Ok(&stripped[..end])
    } else if let Some(stripped) = rest.strip_prefix('[') {
        let end = stripped
            .find(']')
            .ok_or_else(|| ZcashError::FixtureParseError(format!("unclosed array for {key}")))?;
        Ok(&stripped[..end])
    } else {
        let end = rest
            .find(|c: char| c == ',' || c == '\n' || c == '}' || c.is_whitespace())
            .unwrap_or(rest.len());
        Ok(&rest[..end])
    }
}

/// Zero-dependency parser & full cryptographic/wire validator for `zcash_nu8_v7_bonsai_opret.json`.
pub fn parse_and_validate_fixture_json(json: &str) -> Result<FrozenNu8V7Fixture, ZcashError> {
    let network = extract_json_field(json, "network")?.to_string();
    let version: u32 = extract_json_field(json, "version")?
        .parse()
        .map_err(|_| ZcashError::FixtureParseError("invalid version".into()))?;
    let expiry_height: u32 = extract_json_field(json, "expiry_height")?
        .parse()
        .map_err(|_| ZcashError::FixtureParseError("invalid expiry_height".into()))?;
    let txid = decode_hash32_hex(extract_json_field(json, "txid")?)
        .ok_or_else(|| ZcashError::FixtureParseError("invalid txid hex".into()))?;
    let wtxid = decode_hash32_hex(extract_json_field(json, "wtxid")?)
        .ok_or_else(|| ZcashError::FixtureParseError("invalid wtxid hex".into()))?;
    let opret_commitment = decode_hash32_hex(extract_json_field(json, "opret_commitment")?)
        .ok_or_else(|| ZcashError::FixtureParseError("invalid opret hex".into()))?;

    let limbs_raw = extract_json_field(json, "koala_poseidon2_limbs")?;
    let parsed_limbs: Vec<u32> = limbs_raw
        .split(',')
        .map(|s| {
            s.trim()
                .parse::<u32>()
                .map_err(|_| ZcashError::FixtureParseError("invalid koala limb".into()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if parsed_limbs.len() != 8 {
        return Err(ZcashError::FixtureParseError(
            "expected 8 koala limbs".into(),
        ));
    }
    let mut koala_limbs = [0u32; 8];
    koala_limbs.copy_from_slice(&parsed_limbs);

    let serialized_size_bytes: usize = extract_json_field(json, "serialized_size_bytes")?
        .parse()
        .map_err(|_| ZcashError::FixtureParseError("invalid serialized_size_bytes".into()))?;
    let zip317_rev3_fee_zat: u64 = extract_json_field(json, "zip317_rev3_fee_zat")?
        .parse()
        .map_err(|_| ZcashError::FixtureParseError("invalid zip317_rev3_fee_zat".into()))?;
    let undiscounted_fee_zat: u64 = extract_json_field(json, "zip317_undiscounted_fee_zat")?
        .parse()
        .map_err(|_| ZcashError::FixtureParseError("invalid undiscounted fee".into()))?;
    let raw_tx_bytes = decode_hex(extract_json_field(json, "raw_tx_hex")?)
        .ok_or_else(|| ZcashError::FixtureParseError("invalid raw_tx_hex".into()))?;

    // Parse & verify wire roundtrip, signatures, unique 32B OP_RETURN, KoalaBear root, and fees!
    let parsed_tx = Nu8V7WireTx::from_wire_bytes(&raw_tx_bytes)?;
    if parsed_tx.to_wire_bytes() != raw_tx_bytes {
        return Err(ZcashError::FixtureParseError(
            "non-deterministic wire roundtrip".into(),
        ));
    }
    if version != 7 || parsed_tx.expiry_height != expiry_height {
        return Err(ZcashError::FixtureParseError(
            "header/expiry mismatch".into(),
        ));
    }
    if parsed_tx.txid() != txid || parsed_tx.wtxid() != wtxid {
        return Err(ZcashError::FixtureParseError(
            "txid or wtxid mismatch".into(),
        ));
    }
    let extracted_opret = parsed_tx.validate_csv_witness_tx()?;
    if extracted_opret != opret_commitment {
        return Err(ZcashError::FixtureParseError("opret mismatch".into()));
    }
    let unpacked_koala = unpack_koala_root(&extracted_opret)
        .ok_or_else(|| ZcashError::FixtureParseError("opret is not canonical KoalaRoot".into()))?;
    if unpacked_koala.limbs != koala_limbs {
        return Err(ZcashError::FixtureParseError("koala limbs mismatch".into()));
    }
    let fee = calculate_zip317_rev3_fee(&parsed_tx);
    if fee.serialized_tx_bytes != serialized_size_bytes
        || fee.fee_zat != zip317_rev3_fee_zat
        || fee.undiscounted_fee_zat != undiscounted_fee_zat
    {
        return Err(ZcashError::FixtureParseError(
            "fee or size measurement mismatch".into(),
        ));
    }

    Ok(FrozenNu8V7Fixture {
        network,
        version,
        expiry_height,
        txid,
        wtxid,
        opret_commitment,
        koala_limbs,
        serialized_size_bytes,
        zip317_rev3_fee_zat,
        undiscounted_fee_zat,
        raw_tx_bytes,
    })
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn v7_wire_roundtrip_and_tamper_rejection() {
        let (tx, fee, koala) = build_canonical_nu8_v7_fixture();
        let wire = tx.to_wire_bytes();
        assert_eq!(wire.len(), 15_783);
        assert_eq!(fee.serialized_tx_bytes, 15_783);
        assert_eq!(fee.logical_actions, 21);
        assert_eq!(fee.fee_zat, 105_000);
        assert_eq!(fee.undiscounted_fee_zat, 525_000);
        assert_eq!(fee.undiscounted_fee_zat, fee.fee_zat * 5);

        let decoded = Nu8V7WireTx::from_wire_bytes(&wire).expect("valid v7 wire bytes");
        assert_eq!(decoded, tx);
        assert_eq!(decoded.txid(), tx.txid());
        assert_eq!(decoded.wtxid(), tx.wtxid());
        let opret = decoded.validate_csv_witness_tx().unwrap();
        assert_eq!(unpack_koala_root(&opret), Some(koala));

        // Trailing garbage byte must fail parsing
        let mut trailing = wire.clone();
        trailing.push(0x00);
        assert_eq!(
            Nu8V7WireTx::from_wire_bytes(&trailing),
            Err(ZcashError::TrailingWireBytes(1))
        );

        // Corrupt 1 byte inside Bonsai signature -> wire parses, signature check rejects!
        let mut corrupted_sig = decoded.clone();
        if let Nu8InputAuth::PqBonsai { signature, .. } = &mut corrupted_sig.inputs[0].auth {
            signature[7_777] ^= 0x01;
        }
        // Notice non-malleability: `txid` is unchanged while `wtxid` changes and verify fails!
        assert_eq!(corrupted_sig.txid(), tx.txid());
        assert_ne!(corrupted_sig.wtxid(), tx.wtxid());
        assert_eq!(
            corrupted_sig.validate_csv_witness_tx(),
            Err(ZcashError::InvalidBonsaiSignature(0))
        );

        // Dual OP_RETURN in v7 tx -> rejected by `validate_csv_witness_tx`
        let mut dual_opret = decoded;
        dual_opret.outputs.push(Nu8TxOut::OpReturn {
            data: [0x22; 32].to_vec(),
        });
        assert_eq!(
            dual_opret.validate_csv_witness_tx(),
            Err(ZcashError::InvalidUniqueOpret)
        );
    }

    #[test]
    fn zip317_rev3_grace_floor_and_mixed_inputs() {
        // Legacy-only small tx hits GRACE_ACTIONS = 2 (10,000 zatoshis)
        let small_legacy = Nu8V7WireTx {
            consensus_branch_id: NU8_CONSENSUS_BRANCH_ID,
            lock_time: 0,
            expiry_height: 100,
            inputs: vec![Nu8TxIn {
                prevout: ZcashOutpoint {
                    txid: [1u8; 32],
                    vout: 0,
                },
                sequence: FINAL_SEQUENCE,
                auth: Nu8InputAuth::LegacyEcdsa {
                    script_sig: vec![0xaa; 107],
                },
            }],
            outputs: vec![Nu8TxOut::LegacyP2pkh {
                value_zat: 50_000,
                pkh: [2u8; 20],
            }],
        };
        let fee_legacy = calculate_zip317_rev3_fee(&small_legacy);
        assert_eq!(fee_legacy.input_logical_actions, 1);
        assert_eq!(fee_legacy.output_logical_actions, 1);
        assert_eq!(fee_legacy.fee_zat, 10_000);

        // Mixed 1 legacy input (1 action) + 1 PQ Bonsai input (21 actions) = 22 actions = 110,000 zat
        let (mut mixed, _, _) = build_canonical_nu8_v7_fixture();
        mixed.inputs.push(Nu8TxIn {
            prevout: ZcashOutpoint {
                txid: [9u8; 32],
                vout: 1,
            },
            sequence: FINAL_SEQUENCE,
            auth: Nu8InputAuth::LegacyEcdsa {
                script_sig: vec![0xbb; 100],
            },
        });
        let fee_mixed = calculate_zip317_rev3_fee(&mixed);
        assert_eq!(fee_mixed.input_logical_actions, 22);
        assert_eq!(fee_mixed.fee_zat, 110_000);
    }

    #[test]
    fn expiry_height_no_rbf_and_automatic_quarantine_release() {
        let prevout = ZcashOutpoint {
            txid: pure_hash(b"quarantined-carrier-0"),
            vout: 0,
        };
        let seed = pure_hash(b"wallet-seed-0");
        let dest_pkh = pure_hash(b"dest-pkh-0");
        let opret_1 = pure_hash(b"opret-attempt-1");
        let opret_2 = pure_hash(b"opret-attempt-2");

        let (tx1, _) = Nu8V7TxBuilder::new(1_040)
            .add_bonsai_input(prevout, 300_000, seed)
            .add_bonsai_carrier_output(195_000, dest_pkh)
            .add_opaque_opret(opret_1)
            .build_and_sign()
            .unwrap();

        let (tx2_conflict, _) = Nu8V7TxBuilder::new(1_045)
            .add_bonsai_input(prevout, 300_000, seed)
            .add_bonsai_carrier_output(195_000, dest_pkh)
            .add_opaque_opret(opret_2)
            .build_and_sign()
            .unwrap();

        let mut tracker = ExpiryStateMachine::new(50);
        tracker.register_quarantined_outpoint(prevout);
        assert!(tracker.is_available(&prevout));

        // Submit tx1 at height 1_000 (expiry = 1_040)
        let txid1 = tracker.submit_pending(tx1, 1_000).unwrap();
        assert!(!tracker.is_available(&prevout));
        assert!(tracker.is_locked_pending(&prevout));

        // Attempting RBF replacement while tx1 is Pending MUST FAIL!
        assert_eq!(
            tracker.submit_pending(tx2_conflict.clone(), 1_010),
            Err(ZcashError::NoRbfOutpointLocked {
                outpoint: prevout,
                locked_by_txid: txid1,
            })
        );

        // At height 1_040 (== expiry_height), tx1 is still eligible to be mined (not yet expired)
        assert!(tracker.advance_chain_height(1_040).is_empty());
        assert!(tracker.is_locked_pending(&prevout));

        // At height 1_041 (> expiry_height), tx1 automatically expires and releases `prevout`!
        let expired = tracker.advance_chain_height(1_041);
        assert_eq!(expired, vec![txid1]);
        assert_eq!(
            tracker.tx_status(&txid1),
            Some(TxStatus::Expired {
                expired_at_height: 1_041,
            })
        );
        assert!(!tracker.is_locked_pending(&prevout));
        assert!(tracker.is_available(&prevout));

        // Now submitting a fresh witness tx spending `prevout` at height 1_041 succeeds!
        let (tx_retry, _) = Nu8V7TxBuilder::new(1_080)
            .add_bonsai_input(prevout, 300_000, seed)
            .add_bonsai_carrier_output(195_000, dest_pkh)
            .add_opaque_opret(opret_2)
            .build_and_sign()
            .unwrap();
        let txid_retry = tracker.submit_pending(tx_retry, 1_041).unwrap();
        let block_hash = pure_hash(b"block-1042");
        tracker.confirm_tx(&txid_retry, 1_042, block_hash).unwrap();

        assert!(tracker.is_consumed(&prevout));
        assert!(!tracker.is_available(&prevout));
        // Newly created PQ Bonsai carrier output (txid_retry, vout=0) is now quarantined & available!
        assert!(tracker.is_available(&ZcashOutpoint {
            txid: txid_retry,
            vout: 0,
        }));
    }

    #[test]
    fn confirmation_depth_tier_evaluator() {
        let policy = ConfirmationPolicy::default();
        let pending = TxStatus::Pending {
            submitted_height: 500,
            expiry_height: 540,
        };
        assert_eq!(
            policy.evaluate_tx_status(&pending, 505),
            Some((0, ConfirmationTier::Unconfirmed))
        );

        let confirmed = TxStatus::Confirmed {
            confirmed_height: 500,
            block_hash: [0xaa; 32],
        };
        // Tip = 500 -> 1 confirmation -> Fast
        assert_eq!(
            policy.evaluate_tx_status(&confirmed, 500),
            Some((1, ConfirmationTier::Fast))
        );
        // Tip = 504 -> 5 confirmations -> Fast
        assert_eq!(
            policy.evaluate_tx_status(&confirmed, 504),
            Some((5, ConfirmationTier::Fast))
        );
        // Tip = 505 -> 6 confirmations -> Standard
        assert_eq!(
            policy.evaluate_tx_status(&confirmed, 505),
            Some((6, ConfirmationTier::Standard))
        );
        // Tip = 522 -> 23 confirmations -> Standard
        assert_eq!(
            policy.evaluate_tx_status(&confirmed, 522),
            Some((23, ConfirmationTier::Standard))
        );
        // Tip = 523 -> 24 confirmations -> Final
        assert_eq!(
            policy.evaluate_tx_status(&confirmed, 523),
            Some((24, ConfirmationTier::Final))
        );

        let expired = TxStatus::Expired {
            expired_at_height: 541,
        };
        assert_eq!(policy.evaluate_tx_status(&expired, 550), None);
    }

    #[test]
    fn frozen_nu8_v7_bonsai_opret_fixture_validation() {
        let fixture_json = include_str!("../../../fixtures/zcash_nu8_v7_bonsai_opret.json");
        let parsed = parse_and_validate_fixture_json(fixture_json)
            .expect("frozen NU8 v7 Bonsai + 32B OP_RETURN fixture must validate");

        let (canonical_tx, canonical_fee, canonical_koala) = build_canonical_nu8_v7_fixture();
        assert_eq!(parsed.network, "zcash-nu8-testnet");
        assert_eq!(parsed.version, 7);
        assert_eq!(parsed.expiry_height, 3_100_040);
        assert_eq!(parsed.txid, canonical_tx.txid());
        assert_eq!(parsed.wtxid, canonical_tx.wtxid());
        assert_eq!(parsed.koala_limbs, canonical_koala.limbs);
        assert_eq!(parsed.serialized_size_bytes, 15_783);
        assert_eq!(parsed.serialized_size_bytes, canonical_fee.serialized_tx_bytes);
        assert_eq!(parsed.zip317_rev3_fee_zat, 105_000);
        assert_eq!(parsed.undiscounted_fee_zat, 525_000);

        // Byte-exact check against rendered JSON
        let expected_json = render_fixture_json(&canonical_tx, &canonical_fee, &canonical_koala);
        assert_eq!(fixture_json, expected_json);
    }

    #[test]
    fn live_mined_nu8_v6_testnet_opret_fixture_validation() {
        let fixture_json = include_str!("../../../fixtures/zcash_nu8_testnet_live_opret.json");

        // Extract raw_tx_hex and opret_hex without adding serde/json deps.
        let extract_str = |key: &str| -> String {
            let needle = format!("\"{}\": \"", key);
            let start = fixture_json
                .find(&needle)
                .expect("fixture must contain key")
                + needle.len();
            let end = fixture_json[start..]
                .find('"')
                .expect("closing quote")
                + start;
            fixture_json[start..end].to_string()
        };

        let raw_hex = extract_str("raw_tx_hex");
        let expected_opret_hex = extract_str("opret_hex");
        let raw = decode_hex(&raw_hex).expect("valid raw_tx_hex");
        assert_eq!(raw.len(), 250, "real mined NU8 v6 tx is 250 bytes");

        // Verify Zcash NU8 v6 header, version_group_id, and live testnet consensus_branch_id.
        let header = u32::from_le_bytes(raw[0..4].try_into().unwrap());
        let vgid = u32::from_le_bytes(raw[4..8].try_into().unwrap());
        let branch_id = u32::from_le_bytes(raw[8..12].try_into().unwrap());
        let expiry_height = u32::from_le_bytes(raw[16..20].try_into().unwrap());
        assert_eq!(header, 0x8000_0006);
        assert_eq!(vgid, 0xD884_B698);
        assert_eq!(branch_id, 0x42E1_3092);
        assert_eq!(expiry_height, 4_766_067);

        // Parse transparent vin + vout from v6 wire layout and check unique 32B OP_RETURN.
        let mut cur = 20usize;
        let n_vin = read_compact_size(&raw, &mut cur).expect("n_vin");
        assert_eq!(n_vin, 1);
        cur += 32 + 4; // prevout
        let sig_len = read_compact_size(&raw, &mut cur).expect("scriptSig len");
        cur += sig_len + 4; // scriptSig + sequence

        let n_vout = read_compact_size(&raw, &mut cur).expect("n_vout");
        assert_eq!(n_vout, 2);

        let mut oprets: Vec<[u8; 32]> = Vec::new();
        for i in 0..n_vout {
            let value = u64::from_le_bytes(raw[cur..cur + 8].try_into().unwrap());
            cur += 8;
            let spk_len = read_compact_size(&raw, &mut cur).expect("scriptPubKey len");
            let spk = &raw[cur..cur + spk_len];
            cur += spk_len;
            if i == 0 {
                assert_eq!(value, 12_485_000);
                assert_eq!(spk.len(), 25); // P2PKH carrier change
            } else {
                assert_eq!(value, 0);
                assert_eq!(spk.len(), 34);
                assert_eq!(spk[0], 0x6a); // OP_RETURN
                assert_eq!(spk[1], 0x20); // PUSH 32
                let mut payload = [0u8; 32];
                payload.copy_from_slice(&spk[2..34]);
                oprets.push(payload);
            }
        }
        // Empty Sapling (0, 0), empty Orchard (0), empty Ironwood (0).
        assert_eq!(&raw[cur..], &[0x00, 0x00, 0x00, 0x00]);
        assert_eq!(oprets.len(), 1);
        assert_eq!(encode_hex(&oprets[0]), expected_opret_hex);

        // Unpack 32B OP_RETURN via fc-boundary and verify exact MintAir KoalaBear limbs.
        let unpacked = unpack_koala_root(&oprets[0]).expect("canonical KoalaBear root");
        assert_eq!(
            unpacked.limbs,
            [
                438598706, 384898116, 1113906314, 859913500, 463047260, 1117608598, 486957685,
                691332478
            ]
        );
        assert_eq!(pack_koala_root(&unpacked), Some(oprets[0]));
    }
}
