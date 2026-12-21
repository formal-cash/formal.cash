#![no_std]
#![forbid(unsafe_code)]

//! Pure `#![no_std]`, zero-dependency, Aeneas-friendly boundary codec & parser
//! matching Phase 1 Lean 4 specifications byte-for-byte:
//! - `FormalCash/HashCall.lean` (`u32_le`, `u64_le`, `encode_bytes`, `encode_list`, `HashCall`)
//! - `FormalCash/Spec/ZcashV7.lean` (`CoinKind`, `valid_carrier_output`, `extract_unique_opret`,
//!   `KOALABEAR_P`, `pack_koala_root`, `unpack_koala_root`, `Seal`, `is_sorted_unique`,
//!   `merkle_map_root`, `verify_merkle_proof`)

extern crate alloc;

pub mod pcd;
pub mod settlement;

use alloc::string::String;
use alloc::vec::Vec;

/// Deterministic pure 256-bit sponge hash (`fn(&[u8]) -> [u8; 32]`) shared
/// between `fc-boundary` and `FormalCash/Spec/Vectors.lean` for differential vector testing.
pub fn pure_hash(data: &[u8]) -> Hash32 {
    let mut s0: u64 = 0x4643_5f56_4543_5f30;
    let mut s1: u64 = 0x4643_5f56_4543_5f31;
    let mut s2: u64 = 0x4643_5f56_4543_5f32;
    let mut s3: u64 = (data.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);

    let mut idx: usize = 0;
    while idx < data.len() {
        let shift = ((idx & 7) * 8) as u32;
        let step_mix = ((idx as u64).wrapping_add(1)).wrapping_mul(0x517c_c1b7_2722_0a95);
        let lane_in = ((data[idx] as u64) << shift) ^ step_mix;
        s0 ^= lane_in;
        let p = pure_permute(s0, s1, s2, s3);
        s0 = p.0;
        s1 = p.1;
        s2 = p.2;
        s3 = p.3;
        idx += 1;
    }

    s3 ^= 0xff ^ ((data.len() as u64) << 32);
    let p1 = pure_permute(s0, s1, s2, s3);
    let p2 = pure_permute(p1.0, p1.1, p1.2, p1.3);

    let mut out = [0u8; 32];
    let w0 = u64_le(p2.0);
    let w1 = u64_le(p2.1);
    let w2 = u64_le(p2.2);
    let w3 = u64_le(p2.3);
    let mut k: usize = 0;
    while k < 8 {
        out[k] = w0[k];
        out[8 + k] = w1[k];
        out[16 + k] = w2[k];
        out[24 + k] = w3[k];
        k += 1;
    }
    out
}

const fn pure_permute(mut s0: u64, mut s1: u64, mut s2: u64, mut s3: u64) -> (u64, u64, u64, u64) {
    let mut r: usize = 0;
    while r < 4 {
        s0 = s0.wrapping_add(s1);
        s1 = s1.rotate_left(13) ^ s0;
        s0 = s0.rotate_left(32);

        s2 = s2.wrapping_add(s3);
        s3 = s3.rotate_left(17) ^ s2;

        s0 = s0.wrapping_add(s3);
        s3 = s3.rotate_left(21) ^ s0;

        s2 = s2.wrapping_add(s1);
        s1 = s1.rotate_left(15) ^ s2;
        s2 = s2.rotate_left(32);
        r += 1;
    }
    (s0, s1, s2, s3)
}

/// Fixed-size 32-byte digest matching `FormalCash.Hash32`.
pub type Hash32 = [u8; 32];

/// Canonical all-zero 32-byte digest (`Hash32.zero`).
pub const ZERO_HASH32: Hash32 = [0u8; 32];

/// Maximum variable-length slice / list element count (`< 2^32`, i.e. `<= u32::MAX`).
pub const MAX_U32_LEN: usize = u32::MAX as usize;

/// `HashCall` 1-byte domain separator tags (`0x01`..`0x07`).
pub const DOMAIN_NOTE: u8 = 0x01;
pub const DOMAIN_SEAL: u8 = 0x02;
pub const DOMAIN_OPRET: u8 = 0x03;
pub const DOMAIN_BODY: u8 = 0x04;
pub const DOMAIN_MERKLE_LEAF: u8 = 0x05;
pub const DOMAIN_MERKLE_NODE: u8 = 0x06;
pub const DOMAIN_MINT_SEAL: u8 = 0x07;

/// KoalaBear prime `p = 2^31 - 2^24 + 1 = 2_130_706_433`.
pub const KOALABEAR_P: u32 = 2_130_706_433;

// ============================================================================
// Canonical Little-Endian & Length-Prefixed Codecs (`FormalCash/HashCall.lean`)
// ============================================================================

/// Canonical 4-byte little-endian encoding of a `u32` (`u32LeBytes`).
pub const fn u32_le(x: u32) -> [u8; 4] {
    x.to_le_bytes()
}

/// Decode 4 little-endian bytes into a `u32` (`decodeU32Le`).
pub const fn decode_u32_le(bytes: [u8; 4]) -> u32 {
    u32::from_le_bytes(bytes)
}

/// Canonical 8-byte little-endian encoding of a `u64` (`u64LeBytes`).
pub const fn u64_le(x: u64) -> [u8; 8] {
    x.to_le_bytes()
}

/// Decode 8 little-endian bytes into a `u64`.
pub const fn decode_u64_le(bytes: [u8; 8]) -> u64 {
    u64::from_le_bytes(bytes)
}

/// Append a slice byte-by-byte with explicit index bounds (Aeneas-friendly).
fn push_slice(out: &mut Vec<u8>, slice: &[u8]) {
    let mut i: usize = 0;
    while i < slice.len() {
        out.push(slice[i]);
        i += 1;
    }
}

/// Canonical length-prefixed byte slice encoding (`u32 LE length || bytes`),
/// matching `FormalCash.encodeBytes`. Returns `None` if `bs.len() > u32::MAX`.
pub fn encode_bytes(bs: &[u8]) -> Option<Vec<u8>> {
    if bs.len() > MAX_U32_LEN {
        return None;
    }
    let len_u32 = bs.len() as u32;
    let mut out = Vec::with_capacity(4 + bs.len());
    let prefix = u32_le(len_u32);
    push_slice(&mut out, &prefix);
    push_slice(&mut out, bs);
    Some(out)
}

/// Canonical length-prefixed list encoding (`u32 LE count || concat(enc(elem))`),
/// matching `FormalCash.encodeList`. Returns `None` if `xs.len() > u32::MAX`.
pub fn encode_list<T>(xs: &[T], enc: fn(&T) -> Vec<u8>) -> Option<Vec<u8>> {
    if xs.len() > MAX_U32_LEN {
        return None;
    }
    let count_u32 = xs.len() as u32;
    let mut out = Vec::new();
    let prefix = u32_le(count_u32);
    push_slice(&mut out, &prefix);
    let mut i: usize = 0;
    while i < xs.len() {
        let encoded_elem = enc(&xs[i]);
        push_slice(&mut out, &encoded_elem);
        i += 1;
    }
    Some(out)
}

/// Specialized `encodeList Hash32.toBytes` avoiding intermediate per-item allocations.
pub fn encode_hash32_list(xs: &[Hash32]) -> Option<Vec<u8>> {
    if xs.len() > MAX_U32_LEN {
        return None;
    }
    let count_u32 = xs.len() as u32;
    let mut out = Vec::with_capacity(4 + xs.len() * 32);
    let prefix = u32_le(count_u32);
    push_slice(&mut out, &prefix);
    let mut i: usize = 0;
    while i < xs.len() {
        push_slice(&mut out, &xs[i]);
        i += 1;
    }
    Some(out)
}

// ============================================================================
// Typed `HashCall` Domains (`FormalCash/HashCall.lean`)
// ============================================================================

/// Typed hash-domain abstraction matching `FormalCash.HashCall` byte-for-byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HashCall {
    /// `0x01`: Note commitment binding asset, amount, blinded seal, auth/policy, and nonce.
    Note {
        asset_id: Hash32,
        amount: u64,
        owner_seal: Hash32,
        auth_tag: u8,
        policy_payload: Vec<u8>,
        nonce: Hash32,
    },
    /// `0x02`: Blinded seal commitment over a Zcash NU8 outpoint, coin kind, and blinding factor.
    Seal {
        txid: Hash32,
        vout: u32,
        coin_kind_tag: u8,
        blinding: Hash32,
    },
    /// `0x03`: Domain-separated opaque 32-byte `OP_RETURN` commitment.
    Opret {
        version: u32,
        merkle_root: Hash32,
    },
    /// `0x04`: Deterministic transition body digest (no free `tx_digest` field).
    Body {
        genesis_id: Hash32,
        asset_id: Hash32,
        input_commitments: Vec<Hash32>,
        output_commitments: Vec<Hash32>,
        burn_amount: u64,
        block_height: u64,
    },
    /// `0x05`: Sorted `assetId -> txDigest` Merkle map leaf commitment.
    MerkleLeaf {
        asset_id: Hash32,
        tx_digest: Hash32,
    },
    /// `0x06`: Binary Merkle map internal node commitment.
    MerkleNode {
        left: Hash32,
        right: Hash32,
    },
    /// `0x07`: Rolling Mint-Authority Seal state commitment.
    MintSeal {
        genesis_id: Hash32,
        asset_id: Hash32,
        cap: u64,
        total_minted: u64,
        mint_nonce: u64,
        carrier_seal: Hash32,
    },
}

impl HashCall {
    /// Distinct 1-byte domain separator tag (`0x01`..`0x07`).
    pub const fn domain_tag(&self) -> u8 {
        match self {
            HashCall::Note { .. } => DOMAIN_NOTE,
            HashCall::Seal { .. } => DOMAIN_SEAL,
            HashCall::Opret { .. } => DOMAIN_OPRET,
            HashCall::Body { .. } => DOMAIN_BODY,
            HashCall::MerkleLeaf { .. } => DOMAIN_MERKLE_LEAF,
            HashCall::MerkleNode { .. } => DOMAIN_MERKLE_NODE,
            HashCall::MintSeal { .. } => DOMAIN_MINT_SEAL,
        }
    }

    /// Executable `GoodHashCall` / `GoodSeed` well-formedness check.
    /// Since `Hash32` is `[u8; 32]` by type, only variable-length `u32` bounds remain.
    pub fn is_good(&self) -> bool {
        match self {
            HashCall::Note { policy_payload, .. } => policy_payload.len() <= MAX_U32_LEN,
            HashCall::Body {
                input_commitments,
                output_commitments,
                ..
            } => {
                input_commitments.len() <= MAX_U32_LEN
                    && output_commitments.len() <= MAX_U32_LEN
            }
            HashCall::Seal { .. }
            | HashCall::Opret { .. }
            | HashCall::MerkleLeaf { .. }
            | HashCall::MerkleNode { .. }
            | HashCall::MintSeal { .. } => true,
        }
    }

    /// Checked canonical byte encoder returning `None` if `!self.is_good()`.
    pub fn try_encode(&self) -> Option<Vec<u8>> {
        match self {
            HashCall::Note {
                asset_id,
                amount,
                owner_seal,
                auth_tag,
                policy_payload,
                nonce,
            } => {
                let encoded_policy = encode_bytes(policy_payload)?;
                let mut out = Vec::with_capacity(1 + 32 + 8 + 32 + 1 + encoded_policy.len() + 32);
                out.push(DOMAIN_NOTE);
                push_slice(&mut out, asset_id);
                push_slice(&mut out, &u64_le(*amount));
                push_slice(&mut out, owner_seal);
                out.push(*auth_tag);
                push_slice(&mut out, &encoded_policy);
                push_slice(&mut out, nonce);
                Some(out)
            }
            HashCall::Seal {
                txid,
                vout,
                coin_kind_tag,
                blinding,
            } => {
                let mut out = Vec::with_capacity(70);
                out.push(DOMAIN_SEAL);
                push_slice(&mut out, txid);
                push_slice(&mut out, &u32_le(*vout));
                out.push(*coin_kind_tag);
                push_slice(&mut out, blinding);
                Some(out)
            }
            HashCall::Opret {
                version,
                merkle_root,
            } => {
                let mut out = Vec::with_capacity(37);
                out.push(DOMAIN_OPRET);
                push_slice(&mut out, &u32_le(*version));
                push_slice(&mut out, merkle_root);
                Some(out)
            }
            HashCall::Body {
                genesis_id,
                asset_id,
                input_commitments,
                output_commitments,
                burn_amount,
                block_height,
            } => {
                let enc_in = encode_hash32_list(input_commitments)?;
                let enc_out = encode_hash32_list(output_commitments)?;
                let mut out =
                    Vec::with_capacity(1 + 32 + 32 + enc_in.len() + enc_out.len() + 8 + 8);
                out.push(DOMAIN_BODY);
                push_slice(&mut out, genesis_id);
                push_slice(&mut out, asset_id);
                push_slice(&mut out, &enc_in);
                push_slice(&mut out, &enc_out);
                push_slice(&mut out, &u64_le(*burn_amount));
                push_slice(&mut out, &u64_le(*block_height));
                Some(out)
            }
            HashCall::MerkleLeaf {
                asset_id,
                tx_digest,
            } => {
                let mut out = Vec::with_capacity(65);
                out.push(DOMAIN_MERKLE_LEAF);
                push_slice(&mut out, asset_id);
                push_slice(&mut out, tx_digest);
                Some(out)
            }
            HashCall::MerkleNode { left, right } => {
                let mut out = Vec::with_capacity(65);
                out.push(DOMAIN_MERKLE_NODE);
                push_slice(&mut out, left);
                push_slice(&mut out, right);
                Some(out)
            }
            HashCall::MintSeal {
                genesis_id,
                asset_id,
                cap,
                total_minted,
                mint_nonce,
                carrier_seal,
            } => {
                let mut out = Vec::with_capacity(121);
                out.push(DOMAIN_MINT_SEAL);
                push_slice(&mut out, genesis_id);
                push_slice(&mut out, asset_id);
                push_slice(&mut out, &u64_le(*cap));
                push_slice(&mut out, &u64_le(*total_minted));
                push_slice(&mut out, &u64_le(*mint_nonce));
                push_slice(&mut out, carrier_seal);
                Some(out)
            }
        }
    }

    /// Canonical byte encoder matching `FormalCash.HashCall.encode`.
    /// Uses `u32` saturating/truncating length only if `len > u32::MAX` (impossible on 32-bit,
    /// and rejected by `is_good()` / `try_encode()`).
    pub fn encode(&self) -> Vec<u8> {
        match self.try_encode() {
            Some(bytes) => bytes,
            None => Vec::new(),
        }
    }
}

/// Evaluate a typed `HashCall` using an injected 32-byte hash oracle (`H.eval (HashCall.encode c)`).
pub fn eval_hash_call(call: &HashCall, hash_fn: fn(&[u8]) -> Hash32) -> Hash32 {
    let encoded = call.encode();
    hash_fn(&encoded)
}

// ============================================================================
// Zcash NU8 v7 Outputs, ZIP 273 PQ Check & Opaque 32B OP_RETURN (`ZcashV7.lean`)
// ============================================================================

/// ZIP 273 / ZIP 248 transparent output coin kind discriminator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CoinKind {
    LegacyEcdsa,
    PqBonsai,
}

impl CoinKind {
    /// Canonical 1-byte tag used inside blinded seal commitments (`0x00` or `0x01`).
    pub const fn to_tag(self) -> u8 {
        match self {
            CoinKind::LegacyEcdsa => 0x00,
            CoinKind::PqBonsai => 0x01,
        }
    }

    /// Decode a 1-byte tag into `CoinKind`.
    pub const fn from_tag(tag: u8) -> Option<CoinKind> {
        match tag {
            0x00 => Some(CoinKind::LegacyEcdsa),
            0x01 => Some(CoinKind::PqBonsai),
            _ => None,
        }
    }
}

/// Exact Zcash L1 UTXO outpoint `(txid, vout)` (ZIP 333 index-0 quarantine key).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ZcashOutpoint {
    pub txid: Hash32,
    pub vout: u32,
}

/// Transparent value output or opaque `OP_RETURN` payload output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZcashOutputKind {
    Transparent { coin_kind: CoinKind, value_zat: u64 },
    OpReturn { data: Vec<u8> },
}

/// A single Zcash v7 transaction output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZcashOutput {
    pub vout: u32,
    pub kind: ZcashOutputKind,
}

/// Strict ZIP 273 PQ Bonsai carrier validation (`isValidCarrierOutput` in `ZcashV7.lean`).
/// Rejects `CoinKind::LegacyEcdsa` and `ZcashOutputKind::OpReturn`.
pub fn valid_carrier_output(out: &ZcashOutput) -> bool {
    matches!(
        out.kind,
        ZcashOutputKind::Transparent {
            coin_kind: CoinKind::PqBonsai,
            ..
        }
    )
}

/// Helper verifying a fixed 32-byte `OP_RETURN` slice length.
pub fn is_valid_opret_len(bytes: &[u8]) -> bool {
    bytes.len() == 32
}

/// Opaque 32-byte `OP_RETURN` uniqueness extractor (`extractUniqueOpret` in `ZcashV7.lean`).
/// Returns `Some(hash)` iff there is **exactly one** `OP_RETURN` output and its
/// payload is **exactly 32 bytes**; rejects 0, >= 2, or non-32-byte `OP_RETURN` outputs.
pub fn extract_unique_opret(outputs: &[ZcashOutput]) -> Option<Hash32> {
    let mut found: Option<Hash32> = None;
    let mut i: usize = 0;
    while i < outputs.len() {
        if let ZcashOutputKind::OpReturn { data } = &outputs[i].kind {
            if found.is_some() {
                // Reject >= 2 OP_RETURN outputs even if later ones have invalid lengths.
                return None;
            }
            if data.len() != 32 {
                // Reject wrong-length OP_RETURN output.
                return None;
            }
            let mut arr = [0u8; 32];
            let mut j: usize = 0;
            while j < 32 {
                arr[j] = data[j];
                j += 1;
            }
            found = Some(arr);
        }
        i += 1;
    }
    found
}

/// Unblinded single-use seal anchored to a Zcash NU8 outpoint (`FormalCash.Spec.Seal`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Seal {
    pub outpoint: ZcashOutpoint,
    pub coin_kind: CoinKind,
    pub blinding: Hash32,
}

impl Seal {
    /// Strict ZIP 273 PQ Bonsai carrier check (`Seal.isValidPq`).
    pub const fn is_valid_pq(&self) -> bool {
        matches!(self.coin_kind, CoinKind::PqBonsai)
    }

    /// Typed `HashCall::Seal` committing to this seal (`sealHashCall`).
    pub const fn to_hash_call(&self) -> HashCall {
        HashCall::Seal {
            txid: self.outpoint.txid,
            vout: self.outpoint.vout,
            coin_kind_tag: self.coin_kind.to_tag(),
            blinding: self.blinding,
        }
    }

    /// Compute blinded seal digest under `hash_fn`.
    pub fn blinded(&self, hash_fn: fn(&[u8]) -> Hash32) -> Hash32 {
        eval_hash_call(&self.to_hash_call(), hash_fn)
    }
}

// ============================================================================
// Packed 8 x 31-bit KoalaBear Poseidon2 Root Codec (`ZcashV7.lean`)
// ============================================================================

/// 8-limb KoalaBear Poseidon2 digest (31 bits/limb, packed as 8 x 4-byte LE = 32 bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KoalaRoot {
    pub limbs: [u32; 8],
}

impl KoalaRoot {
    /// Canonical KoalaBear root check: every limb strictly `< KOALABEAR_P`.
    pub fn is_canonical(&self) -> bool {
        let mut i: usize = 0;
        while i < 8 {
            if self.limbs[i] >= KOALABEAR_P {
                return false;
            }
            i += 1;
        }
        true
    }
}

/// Pack a canonical 8-limb KoalaBear root into an opaque 32-byte `Hash32` (`packKoalaRoot`).
/// Returns `None` if any limb is `>= KOALABEAR_P` (which includes any non-zero top bit).
pub fn pack_koala_root(root: &KoalaRoot) -> Option<Hash32> {
    if !root.is_canonical() {
        return None;
    }
    let mut out = [0u8; 32];
    let mut i: usize = 0;
    while i < 8 {
        let le = u32_le(root.limbs[i]);
        let base = i * 4;
        out[base] = le[0];
        out[base + 1] = le[1];
        out[base + 2] = le[2];
        out[base + 3] = le[3];
        i += 1;
    }
    Some(out)
}

/// Unpack an opaque 32-byte `Hash32` into a canonical 8-limb KoalaBear root (`unpackKoalaRoot`).
/// Rejects any limb `>= KOALABEAR_P` (including non-zero top bit `>= 0x8000_0000`).
pub fn unpack_koala_root(bytes: &Hash32) -> Option<KoalaRoot> {
    let mut limbs = [0u32; 8];
    let mut i: usize = 0;
    while i < 8 {
        let base = i * 4;
        let limb = decode_u32_le([
            bytes[base],
            bytes[base + 1],
            bytes[base + 2],
            bytes[base + 3],
        ]);
        if limb >= KOALABEAR_P {
            return None;
        }
        limbs[i] = limb;
        i += 1;
    }
    Some(KoalaRoot { limbs })
}

// ============================================================================
// Sorted `assetId -> txDigest` Merkle Map (`ZcashV7.lean`)
// ============================================================================

/// Single entry in a Zcash witness transaction's `assetId -> txDigest` Merkle map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MerkleEntry {
    pub asset_id: Hash32,
    pub tx_digest: Hash32,
}

/// Strict lexicographic ordering on byte slices matching `FormalCash.Spec.bytesLt`.
pub fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    a.len() < b.len()
}

/// Checks that Merkle entries have strictly ascending (hence unique) `asset_id` keys.
pub fn is_sorted_unique(entries: &[MerkleEntry]) -> bool {
    if entries.len() <= 1 {
        return true;
    }
    let mut i: usize = 0;
    while i + 1 < entries.len() {
        if !bytes_lt(&entries[i].asset_id, &entries[i + 1].asset_id) {
            return false;
        }
        i += 1;
    }
    true
}

/// Encode `HashCall::MerkleLeaf` directly into a 65-byte stack buffer.
fn hash_merkle_leaf(
    asset_id: &Hash32,
    tx_digest: &Hash32,
    hash_fn: fn(&[u8]) -> Hash32,
) -> Hash32 {
    let mut buf = [0u8; 65];
    buf[0] = DOMAIN_MERKLE_LEAF;
    let mut i: usize = 0;
    while i < 32 {
        buf[1 + i] = asset_id[i];
        buf[33 + i] = tx_digest[i];
        i += 1;
    }
    hash_fn(&buf)
}

/// Encode `HashCall::MerkleNode` directly into a 65-byte stack buffer.
fn hash_merkle_node(left: &Hash32, right: &Hash32, hash_fn: fn(&[u8]) -> Hash32) -> Hash32 {
    let mut buf = [0u8; 65];
    buf[0] = DOMAIN_MERKLE_NODE;
    let mut i: usize = 0;
    while i < 32 {
        buf[1 + i] = left[i];
        buf[33 + i] = right[i];
        i += 1;
    }
    hash_fn(&buf)
}

/// Balanced binary Merkle tree root over `entries` (`merkleMapRoot` in `ZcashV7.lean`).
pub fn merkle_map_root(entries: &[MerkleEntry], hash_fn: fn(&[u8]) -> Hash32) -> Hash32 {
    if entries.is_empty() {
        ZERO_HASH32
    } else if entries.len() == 1 {
        hash_merkle_leaf(&entries[0].asset_id, &entries[0].tx_digest, hash_fn)
    } else {
        let mid = entries.len() / 2;
        let left = merkle_map_root(&entries[..mid], hash_fn);
        let right = merkle_map_root(&entries[mid..], hash_fn);
        hash_merkle_node(&left, &right, hash_fn)
    }
}

/// Sibling position in a Merkle authentication path (`FormalCash.Spec.MerkleSide`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MerkleSide {
    /// Sibling hash is on the left: `Node(sibling, current)`.
    Left,
    /// Sibling hash is on the right: `Node(current, sibling)`.
    Right,
}

/// Single step `(side, sibling_hash)` in a leaf-to-root Merkle inclusion proof.
pub type MerkleProofStep = (MerkleSide, Hash32);

/// Build a leaf-to-root Merkle authentication path for `entries[index]`.
pub fn build_merkle_proof(
    entries: &[MerkleEntry],
    index: usize,
    hash_fn: fn(&[u8]) -> Hash32,
) -> Option<Vec<MerkleProofStep>> {
    if entries.is_empty() || index >= entries.len() {
        return None;
    }
    if entries.len() == 1 {
        return Some(Vec::new());
    }
    let mid = entries.len() / 2;
    if index < mid {
        let mut sub = build_merkle_proof(&entries[..mid], index, hash_fn)?;
        let right_root = merkle_map_root(&entries[mid..], hash_fn);
        sub.push((MerkleSide::Right, right_root));
        Some(sub)
    } else {
        let mut sub = build_merkle_proof(&entries[mid..], index - mid, hash_fn)?;
        let left_root = merkle_map_root(&entries[..mid], hash_fn);
        sub.push((MerkleSide::Left, left_root));
        Some(sub)
    }
}

/// Verify a Merkle inclusion proof against `root` (`verifyMerkleProof` in `ZcashV7.lean`).
pub fn verify_merkle_proof(
    root: &Hash32,
    entry: &MerkleEntry,
    proof: &[MerkleProofStep],
    hash_fn: fn(&[u8]) -> Hash32,
) -> bool {
    let mut cur = hash_merkle_leaf(&entry.asset_id, &entry.tx_digest, hash_fn);
    let mut i: usize = 0;
    while i < proof.len() {
        let (side, sibling) = &proof[i];
        cur = match side {
            MerkleSide::Left => hash_merkle_node(sibling, &cur, hash_fn),
            MerkleSide::Right => hash_merkle_node(&cur, sibling, hash_fn),
        };
        i += 1;
    }
    cur == *root
}

// ============================================================================
// Pure Hex Helpers (shared across vectors, fixtures, and workspace crates)
// ============================================================================

const HEX_CHARS: [u8; 16] = *b"0123456789abcdef";

/// Encode a byte slice as lowercase hexadecimal.
pub fn encode_hex(bytes: &[u8]) -> String {
    let mut out = Vec::with_capacity(bytes.len() * 2);
    let mut i: usize = 0;
    while i < bytes.len() {
        let b = bytes[i];
        out.push(HEX_CHARS[(b >> 4) as usize]);
        out.push(HEX_CHARS[(b & 0x0f) as usize]);
        i += 1;
    }
    let mut s = String::with_capacity(out.len());
    let mut j: usize = 0;
    while j < out.len() {
        s.push(out[j] as char);
        j += 1;
    }
    s
}

fn hex_nibble(b: u8) -> Option<u8> {
    if b >= b'0' && b <= b'9' {
        Some(b - b'0')
    } else if b >= b'a' && b <= b'f' {
        Some(b - b'a' + 10)
    } else if b >= b'A' && b <= b'F' {
        Some(b - b'A' + 10)
    } else {
        None
    }
}

/// Decode an even-length hexadecimal string into bytes.
pub fn decode_hex(s: &str) -> Option<Vec<u8>> {
    let raw = s.as_bytes();
    if raw.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(raw.len() / 2);
    let mut i: usize = 0;
    while i < raw.len() {
        let hi = hex_nibble(raw[i])?;
        let lo = hex_nibble(raw[i + 1])?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Some(out)
}

/// Decode a 64-character hexadecimal string into a `Hash32`.
pub fn decode_hash32_hex(s: &str) -> Option<Hash32> {
    let bytes = decode_hex(s)?;
    if bytes.len() != 32 {
        return None;
    }
    let mut arr = [0u8; 32];
    let mut i: usize = 0;
    while i < 32 {
        arr[i] = bytes[i];
        i += 1;
    }
    Some(arr)
}

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn sample_hash(seed: u8) -> Hash32 {
        let mut h = [0u8; 32];
        let mut i: usize = 0;
        while i < 32 {
            h[i] = seed.wrapping_add((i as u8).wrapping_mul(7));
            i += 1;
        }
        h
    }

    #[test]
    fn phase0_opret_len_check() {
        assert!(is_valid_opret_len(&[0u8; 32]));
        assert!(!is_valid_opret_len(&[0u8; 31]));
    }

    #[test]
    fn pure_hash_determinism_and_avalanche() {
        let h_empty = pure_hash(b"");
        let h_abc = pure_hash(b"abc");
        let h_abd = pure_hash(b"abd");
        assert_ne!(h_empty, ZERO_HASH32);
        assert_ne!(h_empty, h_abc);
        assert_ne!(h_abc, h_abd);
        assert_eq!(h_abc, pure_hash(b"abc"));
    }

    #[test]
    fn hash_call_domains_and_lengths() {
        let h1 = sample_hash(1);
        let h2 = sample_hash(2);
        let h3 = sample_hash(3);

        let calls = [
            HashCall::Note {
                asset_id: h1,
                amount: 1000,
                owner_seal: h2,
                auth_tag: 0x01,
                policy_payload: vec![0xaa, 0xbb, 0xcc],
                nonce: h3,
            },
            HashCall::Seal {
                txid: h1,
                vout: 0,
                coin_kind_tag: CoinKind::PqBonsai.to_tag(),
                blinding: h2,
            },
            HashCall::Opret {
                version: 1,
                merkle_root: h1,
            },
            HashCall::Body {
                genesis_id: h1,
                asset_id: h2,
                input_commitments: vec![h1, h2],
                output_commitments: vec![h3],
                burn_amount: 50,
                block_height: 123_456,
            },
            HashCall::MerkleLeaf {
                asset_id: h1,
                tx_digest: h2,
            },
            HashCall::MerkleNode {
                left: h1,
                right: h2,
            },
            HashCall::MintSeal {
                genesis_id: h1,
                asset_id: h2,
                cap: 1_000_000,
                total_minted: 5_000,
                mint_nonce: 1,
                carrier_seal: h3,
            },
        ];

        for (idx, call) in calls.iter().enumerate() {
            assert!(call.is_good());
            let enc = call.encode();
            assert_eq!(enc[0], (idx as u8) + 1);
            assert_eq!(enc[0], call.domain_tag());
            for (jdx, other) in calls.iter().enumerate() {
                if idx != jdx {
                    assert_ne!(enc, other.encode());
                }
            }
        }
    }

    #[test]
    fn extract_unique_opret_rejects_zero_dual_and_wrong_len() {
        let valid_payload = sample_hash(0x42);
        let pq_out = ZcashOutput {
            vout: 0,
            kind: ZcashOutputKind::Transparent {
                coin_kind: CoinKind::PqBonsai,
                value_zat: 10_000,
            },
        };
        let ecdsa_out = ZcashOutput {
            vout: 1,
            kind: ZcashOutputKind::Transparent {
                coin_kind: CoinKind::LegacyEcdsa,
                value_zat: 10_000,
            },
        };
        assert!(valid_carrier_output(&pq_out));
        assert!(!valid_carrier_output(&ecdsa_out));

        let opret_32 = ZcashOutput {
            vout: 2,
            kind: ZcashOutputKind::OpReturn {
                data: valid_payload.to_vec(),
            },
        };
        assert!(!valid_carrier_output(&opret_32));

        // Valid unique 32-byte OP_RETURN
        assert_eq!(
            extract_unique_opret(&[pq_out.clone(), opret_32.clone()]),
            Some(valid_payload)
        );
        // 0 OP_RETURNs -> None
        assert_eq!(extract_unique_opret(&[pq_out.clone(), ecdsa_out]), None);
        // 2 OP_RETURNs -> None
        assert_eq!(
            extract_unique_opret(&[pq_out.clone(), opret_32.clone(), opret_32]),
            None
        );
        // Wrong lengths (31 and 33 bytes) -> None
        let opret_31 = ZcashOutput {
            vout: 1,
            kind: ZcashOutputKind::OpReturn {
                data: vec![0x11; 31],
            },
        };
        let opret_33 = ZcashOutput {
            vout: 1,
            kind: ZcashOutputKind::OpReturn {
                data: vec![0x11; 33],
            },
        };
        assert_eq!(extract_unique_opret(&[pq_out.clone(), opret_31]), None);
        assert_eq!(extract_unique_opret(&[pq_out, opret_33]), None);
    }

    #[test]
    fn koala_root_pack_unpack_bounds() {
        let root = KoalaRoot {
            limbs: [0, 1, 42, 123_456, 999_999, 2_000_000_000, KOALABEAR_P - 2, KOALABEAR_P - 1],
        };
        let packed = pack_koala_root(&root).expect("canonical root must pack");
        let unpacked = unpack_koala_root(&packed).expect("packed bytes must unpack");
        assert_eq!(unpacked, root);

        // Limb == KOALABEAR_P must fail both pack and unpack
        let mut bad_p = root;
        bad_p.limbs[3] = KOALABEAR_P;
        assert_eq!(pack_koala_root(&bad_p), None);
        let mut raw_p = packed;
        let p_le = u32_le(KOALABEAR_P);
        raw_p[12..16].copy_from_slice(&p_le);
        assert_eq!(unpack_koala_root(&raw_p), None);

        // Non-zero top bit (0x8000_0000) must fail both pack and unpack
        let mut bad_top = root;
        bad_top.limbs[7] = 0x8000_0000;
        assert_eq!(pack_koala_root(&bad_top), None);
        let mut raw_top = packed;
        raw_top[31] |= 0x80;
        assert_eq!(unpack_koala_root(&raw_top), None);
    }

    #[test]
    fn merkle_map_sorted_and_proof_tampering() {
        let entries = [
            MerkleEntry {
                asset_id: sample_hash(1),
                tx_digest: sample_hash(101),
            },
            MerkleEntry {
                asset_id: sample_hash(2),
                tx_digest: sample_hash(102),
            },
            MerkleEntry {
                asset_id: sample_hash(3),
                tx_digest: sample_hash(103),
            },
            MerkleEntry {
                asset_id: sample_hash(4),
                tx_digest: sample_hash(104),
            },
            MerkleEntry {
                asset_id: sample_hash(5),
                tx_digest: sample_hash(105),
            },
        ];
        assert!(is_sorted_unique(&entries));
        let root = merkle_map_root(&entries, pure_hash);

        for idx in 0..entries.len() {
            let proof = build_merkle_proof(&entries, idx, pure_hash).unwrap();
            assert!(verify_merkle_proof(&root, &entries[idx], &proof, pure_hash));

            // Mutate tx_digest -> must reject
            let mut wrong_entry = entries[idx];
            wrong_entry.tx_digest[0] ^= 0x01;
            assert!(!verify_merkle_proof(&root, &wrong_entry, &proof, pure_hash));

            // Mutate sibling or side -> must reject
            let mut flipped_side = proof.clone();
            flipped_side[0].0 = match flipped_side[0].0 {
                MerkleSide::Left => MerkleSide::Right,
                MerkleSide::Right => MerkleSide::Left,
            };
            assert!(!verify_merkle_proof(&root, &entries[idx], &flipped_side, pure_hash));

            let mut mutated_sib = proof;
            mutated_sib[0].1[31] ^= 0x80;
            assert!(!verify_merkle_proof(&root, &entries[idx], &mutated_sib, pure_hash));
        }
    }

    fn parse_output_spec(spec: &str) -> ZcashOutput {
        let parts: Vec<&str> = spec.split(':').collect();
        assert_eq!(parts.len(), 3, "invalid output spec: {spec}");
        let vout: u32 = parts[0].parse().unwrap();
        let kind = match parts[1] {
            "PQ" => ZcashOutputKind::Transparent {
                coin_kind: CoinKind::PqBonsai,
                value_zat: parts[2].parse().unwrap(),
            },
            "ECDSA" => ZcashOutputKind::Transparent {
                coin_kind: CoinKind::LegacyEcdsa,
                value_zat: parts[2].parse().unwrap(),
            },
            "OPRET" => ZcashOutputKind::OpReturn {
                data: decode_hex(parts[2]).unwrap(),
            },
            other => panic!("unknown output kind {other}"),
        };
        ZcashOutput { vout, kind }
    }

    fn parse_entries_spec(spec: &str) -> Vec<MerkleEntry> {
        if spec == "-" || spec.is_empty() {
            return Vec::new();
        }
        spec.split(';')
            .map(|item| {
                let kv: Vec<&str> = item.split(':').collect();
                assert_eq!(kv.len(), 2);
                MerkleEntry {
                    asset_id: decode_hash32_hex(kv[0]).unwrap(),
                    tx_digest: decode_hash32_hex(kv[1]).unwrap(),
                }
            })
            .collect()
    }

    fn parse_proof_spec(spec: &str) -> Vec<MerkleProofStep> {
        if spec == "-" || spec.is_empty() {
            return Vec::new();
        }
        spec.split(';')
            .map(|item| {
                let kv: Vec<&str> = item.split(':').collect();
                assert_eq!(kv.len(), 2);
                let side = match kv[0] {
                    "L" => MerkleSide::Left,
                    "R" => MerkleSide::Right,
                    other => panic!("unknown side {other}"),
                };
                (side, decode_hash32_hex(kv[1]).unwrap())
            })
            .collect()
    }

    #[test]
    fn lean_vectors_byte_for_byte_differential() {
        let fixture = include_str!("../../../fixtures/lean_vectors.txt");
        let mut checked_lines: usize = 0;
        let mut seen_domains = [false; 7];

        for raw_line in fixture.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let cols: Vec<&str> = line.split('|').collect();
            match cols[0] {
                "PURE_HASH" => {
                    let msg = decode_hex(cols[1]).unwrap();
                    let expected = decode_hash32_hex(cols[2]).unwrap();
                    assert_eq!(pure_hash(&msg), expected, "PURE_HASH mismatch on {line}");
                    checked_lines += 1;
                }
                "HASHCALL" => {
                    let domain = cols[1];
                    let (call, expected_tag, expected_enc_hex, expected_dig_hex) = match domain {
                        "note" => {
                            let call = HashCall::Note {
                                asset_id: decode_hash32_hex(cols[2]).unwrap(),
                                amount: cols[3].parse().unwrap(),
                                owner_seal: decode_hash32_hex(cols[4]).unwrap(),
                                auth_tag: cols[5].parse().unwrap(),
                                policy_payload: decode_hex(cols[6]).unwrap(),
                                nonce: decode_hash32_hex(cols[7]).unwrap(),
                            };
                            (call, cols[8].parse::<u8>().unwrap(), cols[9], cols[10])
                        }
                        "seal" => {
                            let call = HashCall::Seal {
                                txid: decode_hash32_hex(cols[2]).unwrap(),
                                vout: cols[3].parse().unwrap(),
                                coin_kind_tag: cols[4].parse().unwrap(),
                                blinding: decode_hash32_hex(cols[5]).unwrap(),
                            };
                            (call, cols[6].parse::<u8>().unwrap(), cols[7], cols[8])
                        }
                        "opret" => {
                            let call = HashCall::Opret {
                                version: cols[2].parse().unwrap(),
                                merkle_root: decode_hash32_hex(cols[3]).unwrap(),
                            };
                            (call, cols[4].parse::<u8>().unwrap(), cols[5], cols[6])
                        }
                        "body" => {
                            let ins = if cols[4] == "-" {
                                Vec::new()
                            } else {
                                cols[4]
                                    .split(',')
                                    .map(|h| decode_hash32_hex(h).unwrap())
                                    .collect()
                            };
                            let outs = if cols[5] == "-" {
                                Vec::new()
                            } else {
                                cols[5]
                                    .split(',')
                                    .map(|h| decode_hash32_hex(h).unwrap())
                                    .collect()
                            };
                            let call = HashCall::Body {
                                genesis_id: decode_hash32_hex(cols[2]).unwrap(),
                                asset_id: decode_hash32_hex(cols[3]).unwrap(),
                                input_commitments: ins,
                                output_commitments: outs,
                                burn_amount: cols[6].parse().unwrap(),
                                block_height: cols[7].parse().unwrap(),
                            };
                            (call, cols[8].parse::<u8>().unwrap(), cols[9], cols[10])
                        }
                        "merkle_leaf" => {
                            let call = HashCall::MerkleLeaf {
                                asset_id: decode_hash32_hex(cols[2]).unwrap(),
                                tx_digest: decode_hash32_hex(cols[3]).unwrap(),
                            };
                            (call, cols[4].parse::<u8>().unwrap(), cols[5], cols[6])
                        }
                        "merkle_node" => {
                            let call = HashCall::MerkleNode {
                                left: decode_hash32_hex(cols[2]).unwrap(),
                                right: decode_hash32_hex(cols[3]).unwrap(),
                            };
                            (call, cols[4].parse::<u8>().unwrap(), cols[5], cols[6])
                        }
                        "mint_seal" => {
                            let call = HashCall::MintSeal {
                                genesis_id: decode_hash32_hex(cols[2]).unwrap(),
                                asset_id: decode_hash32_hex(cols[3]).unwrap(),
                                cap: cols[4].parse().unwrap(),
                                total_minted: cols[5].parse().unwrap(),
                                mint_nonce: cols[6].parse().unwrap(),
                                carrier_seal: decode_hash32_hex(cols[7]).unwrap(),
                            };
                            (call, cols[8].parse::<u8>().unwrap(), cols[9], cols[10])
                        }
                        other => panic!("unknown HASHCALL domain {other}"),
                    };
                    seen_domains[(expected_tag - 1) as usize] = true;
                    assert_eq!(call.domain_tag(), expected_tag);
                    let enc = call.encode();
                    assert_eq!(encode_hex(&enc), expected_enc_hex, "encode mismatch on {line}");
                    let dig = eval_hash_call(&call, pure_hash);
                    assert_eq!(encode_hex(&dig), expected_dig_hex, "digest mismatch on {line}");
                    checked_lines += 1;
                }
                "KOALA_PACK" => {
                    let limb_vec: Vec<u32> =
                        cols[1].split(',').map(|s| s.parse().unwrap()).collect();
                    assert_eq!(limb_vec.len(), 8);
                    let mut limbs = [0u32; 8];
                    limbs.copy_from_slice(&limb_vec);
                    let got = pack_koala_root(&KoalaRoot { limbs });
                    if cols[2] == "NONE" {
                        assert_eq!(got, None, "expected NONE on {line}");
                    } else {
                        let exp = decode_hash32_hex(cols[2]).unwrap();
                        assert_eq!(got, Some(exp), "KOALA_PACK mismatch on {line}");
                    }
                    checked_lines += 1;
                }
                "KOALA_UNPACK" => {
                    let raw = decode_hash32_hex(cols[1]).unwrap();
                    let got = unpack_koala_root(&raw);
                    if cols[2] == "NONE" {
                        assert_eq!(got, None, "expected NONE on {line}");
                    } else {
                        let limb_vec: Vec<u32> =
                            cols[2].split(',').map(|s| s.parse().unwrap()).collect();
                        let mut limbs = [0u32; 8];
                        limbs.copy_from_slice(&limb_vec);
                        assert_eq!(got, Some(KoalaRoot { limbs }), "KOALA_UNPACK mismatch on {line}");
                    }
                    checked_lines += 1;
                }
                "CARRIER_CHECK" => {
                    let out = parse_output_spec(cols[1]);
                    let expected: bool = cols[2].parse().unwrap();
                    assert_eq!(valid_carrier_output(&out), expected, "CARRIER_CHECK on {line}");
                    checked_lines += 1;
                }
                "OPRET_EXTRACT" => {
                    let outs: Vec<ZcashOutput> = if cols[1] == "-" {
                        Vec::new()
                    } else {
                        cols[1].split(';').map(parse_output_spec).collect()
                    };
                    let got = extract_unique_opret(&outs);
                    if cols[2] == "NONE" {
                        assert_eq!(got, None, "expected NONE on {line}");
                    } else {
                        assert_eq!(got, Some(decode_hash32_hex(cols[2]).unwrap()));
                    }
                    checked_lines += 1;
                }
                "MERKLE_SORTED" => {
                    let entries = parse_entries_spec(cols[1]);
                    let expected: bool = cols[2].parse().unwrap();
                    assert_eq!(is_sorted_unique(&entries), expected, "MERKLE_SORTED on {line}");
                    checked_lines += 1;
                }
                "MERKLE_ROOT" => {
                    let entries = parse_entries_spec(cols[1]);
                    let expected = decode_hash32_hex(cols[2]).unwrap();
                    assert_eq!(
                        merkle_map_root(&entries, pure_hash),
                        expected,
                        "MERKLE_ROOT on {line}"
                    );
                    checked_lines += 1;
                }
                "MERKLE_PROOF" => {
                    let root = decode_hash32_hex(cols[1]).unwrap();
                    let kv: Vec<&str> = cols[2].split(':').collect();
                    let entry = MerkleEntry {
                        asset_id: decode_hash32_hex(kv[0]).unwrap(),
                        tx_digest: decode_hash32_hex(kv[1]).unwrap(),
                    };
                    let proof = parse_proof_spec(cols[3]);
                    let expected: bool = cols[4].parse().unwrap();
                    assert_eq!(
                        verify_merkle_proof(&root, &entry, &proof, pure_hash),
                        expected,
                        "MERKLE_PROOF on {line}"
                    );
                    checked_lines += 1;
                }
                // Cross-checked in `fc-csv` and `fc-air` differential tests as well
                "POLICY_ENCODE" | "VESTING_MATH" | "AIR_SPEC" => {}
                other => panic!("unexpected vector type: {other}"),
            }
        }

        assert!(
            seen_domains.iter().all(|&b| b),
            "all 7 HashCall domains must be covered"
        );
        assert!(checked_lines >= 130, "expected >= 130 checked vectors, got {checked_lines}");
    }

    #[test]
    fn randomized_adversarial_mutation_properties() {
        let mut rng_state: u64 = 0xCAFE_BABE_1234_5678;
        let mut next_u64 = || -> u64 {
            rng_state ^= rng_state << 13;
            rng_state ^= rng_state >> 7;
            rng_state ^= rng_state << 17;
            rng_state
        };

        for round in 0..128usize {
            // 1. Randomized KoalaRoot roundtrip + out-of-range / top-bit adversarial mutations
            let mut limbs = [0u32; 8];
            for item in &mut limbs {
                *item = (next_u64() as u32) % KOALABEAR_P;
            }
            let root = KoalaRoot { limbs };
            let packed = pack_koala_root(&root).unwrap();
            assert_eq!(unpack_koala_root(&packed), Some(root));

            let bad_idx = round % 8;
            let mut over_p = root;
            over_p.limbs[bad_idx] = KOALABEAR_P + ((next_u64() as u32) % 10_000);
            assert_eq!(pack_koala_root(&over_p), None);

            let mut raw_top = packed;
            raw_top[bad_idx * 4 + 3] |= 0x80;
            assert_eq!(unpack_koala_root(&raw_top), None);

            // 2. Randomized sorted Merkle map + single-bit proof tampering rejection
            let count = (round % 7) + 1;
            let mut entries = Vec::with_capacity(count);
            for k in 0..count {
                let mut asset_id = [0u8; 32];
                asset_id[0] = (k as u8) + 1;
                asset_id[1..9].copy_from_slice(&u64_le(next_u64()));
                let mut tx_digest = [0u8; 32];
                tx_digest[0..8].copy_from_slice(&u64_le(next_u64()));
                tx_digest[8..16].copy_from_slice(&u64_le(next_u64()));
                entries.push(MerkleEntry {
                    asset_id,
                    tx_digest,
                });
            }
            assert!(is_sorted_unique(&entries));
            let mroot = merkle_map_root(&entries, pure_hash);
            let target = round % count;
            let proof = build_merkle_proof(&entries, target, pure_hash).unwrap();
            assert!(verify_merkle_proof(&mroot, &entries[target], &proof, pure_hash));

            // Flip 1 random bit in root -> must fail
            let mut bad_root = mroot;
            let bit_pos = (next_u64() as usize) % 256;
            bad_root[bit_pos / 8] ^= 1u8 << (bit_pos % 8);
            assert!(!verify_merkle_proof(
                &bad_root,
                &entries[target],
                &proof,
                pure_hash
            ));
        }
    }
}
