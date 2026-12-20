//! Post-Quantum Authenticated Consignment Backup (`PqSpongeAead` + IETF X-Wing Envelope).
//!
//! Cryptographic construction (`#![forbid(unsafe_code)]`, zero external network dependencies):
//! - **Permutation**: Standard 24-round NIST FIPS 202 `Keccak-f[1600]` (1600-bit state, verified
//!   against official NIST FIPS 202 SHA3-256 Known-Answer Tests).
//! - **Security Margins**:
//!   - Duplex rate `R = 128` bytes (1024 bits), capacity `C = 72` bytes (**576-bit capacity** ->
//!     > 256-bit classical and post-quantum sponge security against state recovery & forgery).
//!   - **256-bit master key** (`[u8; 32]`) + **256-bit KDF salt** (`[u8; 32]`) -> domain-separated
//!     `enc_key` (256-bit) and `mac_subkey` (256-bit).
//!   - **192-bit extended nonce** (`[u8; 24]`).
//!   - **256-bit MAC tag** (`[u8; 32]`), verified in **constant time** before releasing any
//!     decrypted plaintext.
//! - **Key Encapsulation Modes (`KemEnvelope`)**:
//!   1. `Symmetric256`: Zero-lattice default for **self-backup** (seed-derived 256-bit key +
//!      Keccak Duplex AEAD; pure symmetric/hash assumption matching Bonsai & Poseidon2).
//!   2. `XWing`: Real **IETF X-Wing (`X25519 + FIPS 203 ML-KEM-768`)** hybrid post-quantum KEM
//!      (`1,216 B` public key, `1,120 B` ciphertext, `32 B` compact seed secret key) using audited
//!      `ml-kem` + `x25519-dalek` crates for **public-key wallet-to-wallet consignment delivery**
//!      and **cold-key backup**, aligned with Zcash's Tachyon/Epoch PQ note-encryption direction.

use fc_boundary::{Hash32, u64_le};
use ml_kem::{
    Ciphertext as MlKemCiphertext, Decapsulate, DecapsulationKey, EncapsulationKey, KeyExport,
    MlKem768, array::Array,
};
use serde::{Deserialize, Serialize};
use x25519_dalek::{PublicKey as X25519PublicKey, StaticSecret as X25519StaticSecret};

pub const BACKUP_BLOB_MAGIC: [u8; 4] = *b"FCBK";
pub const BACKUP_BLOB_VERSION: u16 = 2;
pub const MAX_BACKUP_BLOB_BYTES: usize = 32 * 1024 * 1024;

/// Standard FIPS 203 ML-KEM-768 encapsulation key byte length.
pub const ML_KEM_768_EK_LEN: usize = 1_184;
/// Standard FIPS 203 ML-KEM-768 ciphertext byte length.
pub const ML_KEM_768_CT_LEN: usize = 1_088;
/// X25519 public key / ephemeral ciphertext byte length.
pub const X25519_KEY_LEN: usize = 32;
/// IETF X-Wing (`X25519 + ML-KEM-768`) public key length (`1,184 + 32 = 1,216 B`).
pub const XWING_PK_LEN: usize = ML_KEM_768_EK_LEN + X25519_KEY_LEN;
/// IETF X-Wing compact decapsulation seed length (`32 B`, expanded via `SHAKE256`).
pub const XWING_SK_LEN: usize = 32;
/// IETF X-Wing ciphertext length (`1,088 + 32 = 1,120 B`).
pub const XWING_CT_LEN: usize = ML_KEM_768_CT_LEN + X25519_KEY_LEN;
/// IETF `draft-connolly-cfrg-xwing-kem` Section 5.1 combiner label (`\./^\`, 6 bytes).
pub const XWING_LABEL: [u8; 6] = [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c];

/// Duplex AEAD rate in bytes (1024 bits; remaining 576 bits are capacity + frame domain byte).
const DUPLEX_RATE: usize = 128;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BackupError {
    SizeLimitExceeded(usize),
    EncodeFailed(String),
    DecodeFailed(String),
    BadMagic([u8; 4]),
    UnsupportedVersion(u16),
    MissingKemProvider,
    UnexpectedKemEnvelope,
    InvalidKemKeyLength(usize),
    InvalidKemPublicKey,
    InvalidKemCiphertextLength(usize),
    RngFailed,
    AuthenticationFailed,
}

// ============================================================================
// Standard NIST FIPS 202 Keccak-f[1600] Permutation (24 Rounds)
// ============================================================================

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const KECCAK_PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

const KECCAK_ROT: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

/// Standard 24-round NIST FIPS 202 `Keccak-f[1600]` permutation over `[u64; 25]`.
pub fn keccak_f1600(st: &mut [u64; 25]) {
    for &rc in &KECCAK_RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = st[x] ^ st[x + 5] ^ st[x + 10] ^ st[x + 15] ^ st[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                st[x + 5 * y] ^= d;
            }
        }

        // Rho and Pi
        let mut cur = st[1];
        for t in 0..24 {
            let dst = KECCAK_PI[t];
            let tmp = st[dst];
            st[dst] = cur.rotate_left(KECCAK_ROT[t]);
            cur = tmp;
        }

        // Chi
        for y in 0..5 {
            let base = 5 * y;
            let row = [st[base], st[base + 1], st[base + 2], st[base + 3], st[base + 4]];
            for x in 0..5 {
                st[base + x] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]);
            }
        }

        // Iota
        st[0] ^= rc;
    }
}

/// Standard NIST FIPS 202 SHA3-256 (`rate = 136`, `capacity = 64`, domain suffix `0x06`).
pub fn sha3_256(data: &[u8]) -> [u8; 32] {
    const RATE: usize = 136;
    let mut st = [0u64; 25];
    let mut chunks = data.chunks_exact(RATE);
    for block in &mut chunks {
        xor_bytes_into_state(&mut st, block);
        keccak_f1600(&mut st);
    }
    let rem = chunks.remainder();
    let mut last = [0u8; RATE];
    last[..rem.len()].copy_from_slice(rem);
    last[rem.len()] ^= 0x06;
    last[RATE - 1] ^= 0x80;
    xor_bytes_into_state(&mut st, &last);
    keccak_f1600(&mut st);

    let mut out = [0u8; 32];
    squeeze_bytes_from_state(&st, &mut out);
    out
}

/// Standard NIST FIPS 202 `SHAKE256(msg, 96)` XOF used by IETF X-Wing `ExpandDecapsulationKey`.
pub fn shake256_96(msg: &[u8]) -> [u8; 96] {
    const RATE: usize = 136; // 1088-bit rate for SHAKE256
    let mut st = [0u64; 25];
    let mut offset = 0usize;
    while offset + RATE <= msg.len() {
        xor_bytes_into_state(&mut st, &msg[offset..offset + RATE]);
        keccak_f1600(&mut st);
        offset += RATE;
    }
    let mut last = [0u8; RATE];
    let rem = &msg[offset..];
    last[..rem.len()].copy_from_slice(rem);
    last[rem.len()] ^= 0x1f;
    last[RATE - 1] ^= 0x80;
    xor_bytes_into_state(&mut st, &last);
    keccak_f1600(&mut st);

    let mut out = [0u8; 96];
    squeeze_bytes_from_state(&st, &mut out);
    out
}

#[inline]
fn xor_byte_at(st: &mut [u64; 25], byte_idx: usize, val: u8) {
    let lane = byte_idx / 8;
    let shift = (byte_idx % 8) * 8;
    st[lane] ^= (val as u64) << shift;
}

#[inline]
fn get_byte_at(st: &[u64; 25], byte_idx: usize) -> u8 {
    let lane = byte_idx / 8;
    let shift = (byte_idx % 8) * 8;
    ((st[lane] >> shift) & 0xff) as u8
}

#[inline]
fn xor_bytes_into_state(st: &mut [u64; 25], bytes: &[u8]) {
    for (idx, &b) in bytes.iter().enumerate() {
        xor_byte_at(st, idx, b);
    }
}

#[inline]
fn squeeze_bytes_from_state(st: &[u64; 25], out: &mut [u8]) {
    for (idx, slot) in out.iter_mut().enumerate() {
        *slot = get_byte_at(st, idx);
    }
}

/// Constant-time 32-byte tag equality check (zero data-dependent branches).
#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff: u8 = 0;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

// ============================================================================
// IETF X-Wing (`X25519 + FIPS 203 ML-KEM-768`) Hybrid Post-Quantum KEM
// ============================================================================

/// Key encapsulation mode carried in the authenticated backup header.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum KemEnvelope {
    /// Zero-lattice default for **self-backup**: direct 256-bit seed-derived key + 256-bit KDF salt.
    Symmetric256 { kdf_salt: [u8; 32] },
    /// Real **IETF X-Wing (`X25519 + FIPS 203 ML-KEM-768`)** (`1,120`-byte ciphertext) for
    /// public-key wallet-to-wallet consignment delivery and cold-key backup.
    XWing {
        kdf_salt: [u8; 32],
        recipient_pk_fingerprint: [u8; 32],
        kem_ciphertext: Vec<u8>,
    },
}

/// Real IETF X-Wing (`draft-connolly-cfrg-xwing-kem`: `X25519 + ML-KEM-768`) keypair & KEM.
#[derive(Clone, Copy, Debug)]
pub struct XWingKem;

impl XWingKem {
    /// Generate a fresh X-Wing keypair `(pk: 1,216 B, sk_seed: 32 B)` using the OS CSPRNG.
    pub fn generate_keypair() -> Result<(Vec<u8>, [u8; XWING_SK_LEN]), BackupError> {
        let mut sk_seed = [0u8; XWING_SK_LEN];
        getrandom::getrandom(&mut sk_seed).map_err(|_| BackupError::RngFailed)?;
        Ok((Self::keygen_from_seed(&sk_seed), sk_seed))
    }

    /// Deterministic IETF X-Wing `GenerateKeyPairDerand(sk_seed)`:
    /// expands `SHAKE256(sk_seed, 96)` -> `(d: 32 B, z: 32 B, sk_X: 32 B)` and returns
    /// `pk = ek_M (1,184 B) || pk_X (32 B)` (`1,216 B`).
    pub fn keygen_from_seed(sk_seed: &[u8; XWING_SK_LEN]) -> Vec<u8> {
        let expanded = shake256_96(sk_seed);
        let mlkem_seed: [u8; 64] = expanded[0..64].try_into().expect("64-byte ML-KEM seed");
        let x25519_sk_bytes: [u8; 32] = expanded[64..96].try_into().expect("32-byte X25519 sk");

        let dk_m = DecapsulationKey::<MlKem768>::from_seed(Array(mlkem_seed));
        let ek_m_bytes = dk_m.encapsulation_key().to_bytes();

        let sk_x = X25519StaticSecret::from(x25519_sk_bytes);
        let pk_x = X25519PublicKey::from(&sk_x);

        let mut pk = Vec::with_capacity(XWING_PK_LEN);
        pk.extend_from_slice(ek_m_bytes.as_slice());
        pk.extend_from_slice(pk_x.as_bytes());
        pk
    }

    /// IETF X-Wing `Combiner(ss_M, ss_X, ct_X, pk_X) = SHA3-256(ss_M || ss_X || ct_X || pk_X || \./^\)`.
    fn combiner(ss_m: &[u8; 32], ss_x: &[u8; 32], ct_x: &[u8; 32], pk_x: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 32 + 32 + 32 + 32 + 6];
        buf[0..32].copy_from_slice(ss_m);
        buf[32..64].copy_from_slice(ss_x);
        buf[64..96].copy_from_slice(ct_x);
        buf[96..128].copy_from_slice(pk_x);
        buf[128..134].copy_from_slice(&XWING_LABEL);
        sha3_256(&buf)
    }

    /// Encapsulate to an X-Wing public key (`1,216 B`) using the OS CSPRNG.
    pub fn encaps(pk: &[u8]) -> Result<(Vec<u8>, [u8; 32]), BackupError> {
        let mut eseed = [0u8; 64];
        getrandom::getrandom(&mut eseed).map_err(|_| BackupError::RngFailed)?;
        Self::encaps_derand(pk, &eseed)
    }

    /// Deterministic IETF X-Wing `EncapsulateDerand(pk, eseed)`:
    /// `m = eseed[0..32]` (ML-KEM-768 coins), `ek_X = eseed[32..64]` (X25519 ephemeral secret).
    pub fn encaps_derand(pk: &[u8], eseed: &[u8; 64]) -> Result<(Vec<u8>, [u8; 32]), BackupError> {
        if pk.len() != XWING_PK_LEN {
            return Err(BackupError::InvalidKemKeyLength(pk.len()));
        }
        let ek_m_raw: [u8; ML_KEM_768_EK_LEN] = pk[0..ML_KEM_768_EK_LEN]
            .try_into()
            .expect("1184-byte ek_M");
        let pk_x_raw: [u8; X25519_KEY_LEN] = pk[ML_KEM_768_EK_LEN..XWING_PK_LEN]
            .try_into()
            .expect("32-byte pk_X");

        // Validates canonical ML-KEM-768 modulus per FIPS 203 Section 7.2
        let ek_m = EncapsulationKey::<MlKem768>::new(&Array(ek_m_raw))
            .map_err(|_| BackupError::InvalidKemPublicKey)?;
        let m_coins: [u8; 32] = eseed[0..32].try_into().expect("32-byte m");
        let (ct_m, ss_m) = ek_m.encapsulate_deterministic(&Array(m_coins));

        let ek_x_bytes: [u8; 32] = eseed[32..64].try_into().expect("32-byte ek_X");
        let ek_x = X25519StaticSecret::from(ek_x_bytes);
        let ct_x = X25519PublicKey::from(&ek_x);
        let pk_x = X25519PublicKey::from(pk_x_raw);
        let ss_x = ek_x.diffie_hellman(&pk_x);

        let ss_m_arr: [u8; 32] = ss_m.as_slice().try_into().expect("32-byte ss_M");
        let ss = Self::combiner(&ss_m_arr, ss_x.as_bytes(), ct_x.as_bytes(), &pk_x_raw);

        let mut ct = Vec::with_capacity(XWING_CT_LEN);
        ct.extend_from_slice(ct_m.as_slice());
        ct.extend_from_slice(ct_x.as_bytes());
        Ok((ct, ss))
    }

    /// IETF X-Wing `Decapsulate(ct, sk_seed)` returning the 32-byte hybrid shared secret.
    pub fn decaps(sk_seed: &[u8; XWING_SK_LEN], ct: &[u8]) -> Result<[u8; 32], BackupError> {
        if ct.len() != XWING_CT_LEN {
            return Err(BackupError::InvalidKemCiphertextLength(ct.len()));
        }
        let expanded = shake256_96(sk_seed);
        let mlkem_seed: [u8; 64] = expanded[0..64].try_into().expect("64-byte ML-KEM seed");
        let x25519_sk_bytes: [u8; 32] = expanded[64..96].try_into().expect("32-byte X25519 sk");

        let dk_m = DecapsulationKey::<MlKem768>::from_seed(Array(mlkem_seed));
        let sk_x = X25519StaticSecret::from(x25519_sk_bytes);
        let pk_x = X25519PublicKey::from(&sk_x);

        let ct_m_raw: [u8; ML_KEM_768_CT_LEN] = ct[0..ML_KEM_768_CT_LEN]
            .try_into()
            .expect("1088-byte ct_M");
        let ct_x_raw: [u8; X25519_KEY_LEN] = ct[ML_KEM_768_CT_LEN..XWING_CT_LEN]
            .try_into()
            .expect("32-byte ct_X");

        let ct_m: MlKemCiphertext<MlKem768> = Array(ct_m_raw);
        let ss_m = dk_m.decapsulate(&ct_m);
        let ct_x = X25519PublicKey::from(ct_x_raw);
        let ss_x = sk_x.diffie_hellman(&ct_x);

        let ss_m_arr: [u8; 32] = ss_m.as_slice().try_into().expect("32-byte ss_M");
        Ok(Self::combiner(
            &ss_m_arr,
            ss_x.as_bytes(),
            &ct_x_raw,
            pk_x.as_bytes(),
        ))
    }
}

/// Derive deterministic 256-bit `(enc_key, mac_subkey)` from `master_key`, optional ML-KEM-768
/// `kem_shared_secret`, and `kdf_salt`.
pub fn derive_backup_subkeys(
    master_key: &[u8; 32],
    kem_shared_secret: Option<&[u8; 32]>,
    kdf_salt: &[u8; 32],
) -> ([u8; 32], [u8; 32]) {
    let mut st = [0u64; 25];
    xor_bytes_into_state(&mut st, b"FC-PQ-BACKUP-KDF-V01");
    for i in 0..32 {
        xor_byte_at(&mut st, 24 + i, master_key[i]);
        xor_byte_at(&mut st, 56 + i, kdf_salt[i]);
    }
    match kem_shared_secret {
        Some(ss) => {
            xor_byte_at(&mut st, 88, 0x02);
            for i in 0..32 {
                xor_byte_at(&mut st, 89 + i, ss[i]);
            }
        }
        None => {
            xor_byte_at(&mut st, 88, 0x01);
        }
    }
    keccak_f1600(&mut st);

    let mut enc_key = [0u8; 32];
    let mut mac_subkey = [0u8; 32];
    squeeze_bytes_from_state(&st, &mut enc_key);
    keccak_f1600(&mut st);
    squeeze_bytes_from_state(&st, &mut mac_subkey);
    (enc_key, mac_subkey)
}

/// Derive a deterministic 256-bit KDF salt from `(nonce, master_key_domain)` without burning
/// the AEAD key directly.
fn derive_kdf_salt(nonce: &[u8; 24], caller_ad: &[u8]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(24 + 24 + caller_ad.len());
    buf.extend_from_slice(b"FC-PQ-BACKUP-KDF-SALT-01");
    buf.extend_from_slice(nonce);
    buf.extend_from_slice(caller_ad);
    sha3_256(&buf)
}

// ============================================================================
// Post-Quantum Duplex SpongeWrap AEAD (`PqSpongeAead`)
// ============================================================================

fn init_duplex_state(
    enc_key: &[u8; 32],
    nonce: &[u8; 24],
    ad_len: usize,
    msg_len: usize,
) -> [u64; 25] {
    let mut st = [0u64; 25];
    xor_bytes_into_state(&mut st, b"FC-DUPLEX-AEAD-V1");
    for i in 0..32 {
        xor_byte_at(&mut st, 24 + i, enc_key[i]);
    }
    for i in 0..24 {
        xor_byte_at(&mut st, 56 + i, nonce[i]);
    }
    let ad_le = u64_le(ad_len as u64);
    let msg_le = u64_le(msg_len as u64);
    for i in 0..8 {
        xor_byte_at(&mut st, 80 + i, ad_le[i]);
        xor_byte_at(&mut st, 88 + i, msg_le[i]);
    }
    xor_byte_at(&mut st, DUPLEX_RATE, 0x10);
    keccak_f1600(&mut st);
    st
}

fn absorb_associated_data(st: &mut [u64; 25], ad: &[u8]) {
    let mut chunks = ad.chunks_exact(DUPLEX_RATE);
    for blk in &mut chunks {
        xor_bytes_into_state(st, blk);
        xor_byte_at(st, DUPLEX_RATE, 0x01);
        keccak_f1600(st);
    }
    let rem = chunks.remainder();
    xor_bytes_into_state(st, rem);
    xor_byte_at(st, rem.len(), 0x80);
    xor_byte_at(st, DUPLEX_RATE, 0x81);
    keccak_f1600(st);
}

fn finalize_duplex_tag(st: &mut [u64; 25], mac_subkey: &[u8; 32]) -> [u8; 32] {
    xor_bytes_into_state(st, mac_subkey);
    xor_byte_at(st, DUPLEX_RATE, 0xFF);
    keccak_f1600(st);
    keccak_f1600(st);
    let mut tag = [0u8; 32];
    squeeze_bytes_from_state(st, &mut tag);
    tag
}

/// Raw Duplex SpongeWrap AEAD seal (`256-bit enc_key`, `256-bit mac_subkey`, `192-bit nonce`).
pub fn duplex_aead_seal(
    enc_key: &[u8; 32],
    mac_subkey: &[u8; 32],
    nonce: &[u8; 24],
    associated_data: &[u8],
    plaintext: &[u8],
) -> (Vec<u8>, [u8; 32]) {
    let mut st = init_duplex_state(enc_key, nonce, associated_data.len(), plaintext.len());
    absorb_associated_data(&mut st, associated_data);

    let mut ciphertext = Vec::with_capacity(plaintext.len());
    let mut ks = [0u8; DUPLEX_RATE];
    let mut chunks = plaintext.chunks_exact(DUPLEX_RATE);

    for pt_blk in &mut chunks {
        squeeze_bytes_from_state(&st, &mut ks);
        for i in 0..DUPLEX_RATE {
            ciphertext.push(pt_blk[i] ^ ks[i]);
        }
        // Duplex plaintext absorption + frame domain byte 0x02
        xor_bytes_into_state(&mut st, pt_blk);
        xor_byte_at(&mut st, DUPLEX_RATE, 0x02);
        keccak_f1600(&mut st);
    }

    let rem = chunks.remainder();
    squeeze_bytes_from_state(&st, &mut ks);
    for i in 0..rem.len() {
        ciphertext.push(rem[i] ^ ks[i]);
    }
    xor_bytes_into_state(&mut st, rem);
    xor_byte_at(&mut st, rem.len(), 0x80);
    xor_byte_at(&mut st, DUPLEX_RATE, 0x82);
    keccak_f1600(&mut st);

    let tag = finalize_duplex_tag(&mut st, mac_subkey);
    (ciphertext, tag)
}

/// Raw Duplex SpongeWrap AEAD open with constant-time 256-bit tag verification.
/// Zeroizes and discards candidate plaintext if authentication fails.
pub fn duplex_aead_open(
    enc_key: &[u8; 32],
    mac_subkey: &[u8; 32],
    nonce: &[u8; 24],
    associated_data: &[u8],
    ciphertext: &[u8],
    expected_tag: &[u8; 32],
) -> Result<Vec<u8>, BackupError> {
    let mut st = init_duplex_state(enc_key, nonce, associated_data.len(), ciphertext.len());
    absorb_associated_data(&mut st, associated_data);

    let mut plaintext = Vec::with_capacity(ciphertext.len());
    let mut ks = [0u8; DUPLEX_RATE];
    let mut chunks = ciphertext.chunks_exact(DUPLEX_RATE);

    for ct_blk in &mut chunks {
        squeeze_bytes_from_state(&st, &mut ks);
        let mut pt_blk = [0u8; DUPLEX_RATE];
        for i in 0..DUPLEX_RATE {
            pt_blk[i] = ct_blk[i] ^ ks[i];
            plaintext.push(pt_blk[i]);
        }
        xor_bytes_into_state(&mut st, &pt_blk);
        xor_byte_at(&mut st, DUPLEX_RATE, 0x02);
        keccak_f1600(&mut st);
    }

    let rem = chunks.remainder();
    squeeze_bytes_from_state(&st, &mut ks);
    for i in 0..rem.len() {
        let pt_byte = rem[i] ^ ks[i];
        plaintext.push(pt_byte);
        xor_byte_at(&mut st, i, pt_byte);
    }
    xor_byte_at(&mut st, rem.len(), 0x80);
    xor_byte_at(&mut st, DUPLEX_RATE, 0x82);
    keccak_f1600(&mut st);

    let computed_tag = finalize_duplex_tag(&mut st, mac_subkey);
    if !ct_eq_32(&computed_tag, expected_tag) {
        for b in &mut plaintext {
            *b = 0;
        }
        return Err(BackupError::AuthenticationFailed);
    }
    Ok(plaintext)
}

// ============================================================================
// Versioned `EncryptedWalletBackup` Wire Container
// ============================================================================

/// Self-contained versioned encrypted wallet/consignment backup blob.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EncryptedWalletBackup {
    pub magic: [u8; 4],
    pub version: u16,
    pub kem_envelope: KemEnvelope,
    pub nonce: [u8; 24],
    pub ciphertext: Vec<u8>,
    pub tag: [u8; 32],
}

impl EncryptedWalletBackup {
    /// Compute canonical domain-separated AEAD Associated Data binding the full backup
    /// header (`magic`, `version`, `kem_envelope`, `nonce`) AND caller `associated_data`
    /// (such as the 32-byte `wallet_id`).
    fn compute_bound_ad(
        version: u16,
        kem_envelope: &KemEnvelope,
        nonce: &[u8; 24],
        caller_ad: &[u8],
    ) -> Result<Vec<u8>, BackupError> {
        let env_bytes = postcard::to_allocvec(kem_envelope)
            .map_err(|e| BackupError::EncodeFailed(e.to_string()))?;
        let mut bound = Vec::with_capacity(16 + env_bytes.len() + 24 + 8 + caller_ad.len());
        bound.extend_from_slice(&BACKUP_BLOB_MAGIC);
        bound.extend_from_slice(&version.to_le_bytes());
        bound.extend_from_slice(&u64_le(env_bytes.len() as u64));
        bound.extend_from_slice(&env_bytes);
        bound.extend_from_slice(nonce);
        bound.extend_from_slice(&u64_le(caller_ad.len() as u64));
        bound.extend_from_slice(caller_ad);
        Ok(bound)
    }

    pub fn to_bytes(&self) -> Result<Vec<u8>, BackupError> {
        let bytes =
            postcard::to_allocvec(self).map_err(|e| BackupError::EncodeFailed(e.to_string()))?;
        if bytes.len() > MAX_BACKUP_BLOB_BYTES {
            return Err(BackupError::SizeLimitExceeded(bytes.len()));
        }
        Ok(bytes)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BackupError> {
        if bytes.len() > MAX_BACKUP_BLOB_BYTES {
            return Err(BackupError::SizeLimitExceeded(bytes.len()));
        }
        let blob: Self =
            postcard::from_bytes(bytes).map_err(|e| BackupError::DecodeFailed(e.to_string()))?;
        if blob.magic != BACKUP_BLOB_MAGIC {
            return Err(BackupError::BadMagic(blob.magic));
        }
        if blob.version != BACKUP_BLOB_VERSION {
            return Err(BackupError::UnsupportedVersion(blob.version));
        }
        Ok(blob)
    }
}

/// Encrypt `plaintext` with a 256-bit `master_key`, 192-bit `nonce`, and `associated_data`
/// (`KemEnvelope::Symmetric256`).
pub fn encrypt_backup_blob(
    plaintext: &[u8],
    master_key: &Hash32,
    nonce: &[u8; 24],
    associated_data: &[u8],
) -> Result<Vec<u8>, BackupError> {
    let kdf_salt = derive_kdf_salt(nonce, associated_data);
    let kem_envelope = KemEnvelope::Symmetric256 { kdf_salt };
    let (enc_key, mac_subkey) = derive_backup_subkeys(master_key, None, &kdf_salt);
    let bound_ad = EncryptedWalletBackup::compute_bound_ad(
        BACKUP_BLOB_VERSION,
        &kem_envelope,
        nonce,
        associated_data,
    )?;
    let (ciphertext, tag) = duplex_aead_seal(&enc_key, &mac_subkey, nonce, &bound_ad, plaintext);
    let backup = EncryptedWalletBackup {
        magic: BACKUP_BLOB_MAGIC,
        version: BACKUP_BLOB_VERSION,
        kem_envelope,
        nonce: *nonce,
        ciphertext,
        tag,
    };
    backup.to_bytes()
}

/// Authenticate and decrypt a `Symmetric256` `EncryptedWalletBackup` blob.
pub fn decrypt_backup_blob(
    blob_bytes: &[u8],
    master_key: &Hash32,
    associated_data: &[u8],
) -> Result<Vec<u8>, BackupError> {
    let backup = EncryptedWalletBackup::from_bytes(blob_bytes)?;
    let kdf_salt = match &backup.kem_envelope {
        KemEnvelope::Symmetric256 { kdf_salt } => kdf_salt,
        KemEnvelope::XWing { .. } => return Err(BackupError::MissingKemProvider),
    };
    let (enc_key, mac_subkey) = derive_backup_subkeys(master_key, None, kdf_salt);
    let bound_ad = EncryptedWalletBackup::compute_bound_ad(
        backup.version,
        &backup.kem_envelope,
        &backup.nonce,
        associated_data,
    )?;
    duplex_aead_open(
        &enc_key,
        &mac_subkey,
        &backup.nonce,
        &bound_ad,
        &backup.ciphertext,
        &backup.tag,
    )
}

/// Encrypt `plaintext` using **IETF X-Wing (`X25519 + ML-KEM-768`)** + optional 256-bit
/// symmetric root key (`master_key = None` for pure public-key wallet-to-wallet consignment
/// delivery; `master_key = Some(k)` for defense-in-depth cold-key backup).
pub fn encrypt_xwing_backup_blob(
    plaintext: &[u8],
    master_key: Option<&Hash32>,
    recipient_xwing_pk: &[u8],
    nonce: &[u8; 24],
    associated_data: &[u8],
) -> Result<Vec<u8>, BackupError> {
    let (kem_ciphertext, kem_ss) = XWingKem::encaps(recipient_xwing_pk)?;
    seal_xwing_with_kem(
        plaintext,
        master_key,
        recipient_xwing_pk,
        kem_ciphertext,
        &kem_ss,
        nonce,
        associated_data,
    )
}

/// Deterministic variant of [`encrypt_xwing_backup_blob`] taking explicit 64-byte X-Wing
/// encapsulation coins `eseed` (for reproducible tests and KATs).
pub fn encrypt_xwing_backup_blob_derand(
    plaintext: &[u8],
    master_key: Option<&Hash32>,
    recipient_xwing_pk: &[u8],
    eseed: &[u8; 64],
    nonce: &[u8; 24],
    associated_data: &[u8],
) -> Result<Vec<u8>, BackupError> {
    let (kem_ciphertext, kem_ss) = XWingKem::encaps_derand(recipient_xwing_pk, eseed)?;
    seal_xwing_with_kem(
        plaintext,
        master_key,
        recipient_xwing_pk,
        kem_ciphertext,
        &kem_ss,
        nonce,
        associated_data,
    )
}

fn seal_xwing_with_kem(
    plaintext: &[u8],
    master_key: Option<&Hash32>,
    recipient_xwing_pk: &[u8],
    kem_ciphertext: Vec<u8>,
    kem_ss: &[u8; 32],
    nonce: &[u8; 24],
    associated_data: &[u8],
) -> Result<Vec<u8>, BackupError> {
    if kem_ciphertext.len() != XWING_CT_LEN {
        return Err(BackupError::InvalidKemCiphertextLength(kem_ciphertext.len()));
    }
    let kdf_salt = derive_kdf_salt(nonce, associated_data);
    let recipient_pk_fingerprint = sha3_256(recipient_xwing_pk);
    let kem_envelope = KemEnvelope::XWing {
        kdf_salt,
        recipient_pk_fingerprint,
        kem_ciphertext,
    };
    let root_key = master_key.copied().unwrap_or([0u8; 32]);
    let (enc_key, mac_subkey) = derive_backup_subkeys(&root_key, Some(kem_ss), &kdf_salt);
    let bound_ad = EncryptedWalletBackup::compute_bound_ad(
        BACKUP_BLOB_VERSION,
        &kem_envelope,
        nonce,
        associated_data,
    )?;
    let (ciphertext, tag) = duplex_aead_seal(&enc_key, &mac_subkey, nonce, &bound_ad, plaintext);
    let backup = EncryptedWalletBackup {
        magic: BACKUP_BLOB_MAGIC,
        version: BACKUP_BLOB_VERSION,
        kem_envelope,
        nonce: *nonce,
        ciphertext,
        tag,
    };
    backup.to_bytes()
}

/// Authenticate, decapsulate, and decrypt an **IETF X-Wing (`X25519 + ML-KEM-768`)** backup
/// or wallet-to-wallet consignment blob.
pub fn decrypt_xwing_backup_blob(
    blob_bytes: &[u8],
    master_key: Option<&Hash32>,
    recipient_xwing_sk: &[u8; XWING_SK_LEN],
    associated_data: &[u8],
) -> Result<Vec<u8>, BackupError> {
    let backup = EncryptedWalletBackup::from_bytes(blob_bytes)?;
    let (kdf_salt, kem_ciphertext) = match &backup.kem_envelope {
        KemEnvelope::XWing {
            kdf_salt,
            kem_ciphertext,
            ..
        } => (kdf_salt, kem_ciphertext),
        KemEnvelope::Symmetric256 { .. } => return Err(BackupError::UnexpectedKemEnvelope),
    };
    let kem_ss = XWingKem::decaps(recipient_xwing_sk, kem_ciphertext)?;
    let root_key = master_key.copied().unwrap_or([0u8; 32]);
    let (enc_key, mac_subkey) = derive_backup_subkeys(&root_key, Some(&kem_ss), kdf_salt);
    let bound_ad = EncryptedWalletBackup::compute_bound_ad(
        backup.version,
        &backup.kem_envelope,
        &backup.nonce,
        associated_data,
    )?;
    duplex_aead_open(
        &enc_key,
        &mac_subkey,
        &backup.nonce,
        &bound_ad,
        &backup.ciphertext,
        &backup.tag,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use fc_boundary::encode_hex;

    #[test]
    fn keccak_f1600_matches_official_nist_fips202_sha3_256_kats() {
        // NIST FIPS 202 official KAT #1: SHA3-256("")
        let empty = sha3_256(b"");
        assert_eq!(
            encode_hex(&empty),
            "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
        );
        // NIST FIPS 202 official KAT #2: SHA3-256("abc")
        let abc = sha3_256(b"abc");
        assert_eq!(
            encode_hex(&abc),
            "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
        );
        // Multi-block (> 136 bytes) NIST KAT: 200 bytes of 0xA3
        let long = vec![0xA3u8; 200];
        let long_digest = sha3_256(&long);
        assert_eq!(
            encode_hex(&long_digest),
            "79f38adec5c20307a98ef76e8324afbfd46cfd81b22e3973c65fa1bd9de31787"
        );
    }

    #[test]
    fn duplex_aead_roundtrip_and_strict_tamper_rejection() {
        let key = sha3_256(b"wallet-backup-master-key-01");
        let wrong_key = sha3_256(b"wallet-backup-wrong-key-99");
        let nonce = [0x42u8; 24];
        let wallet_id_ad = sha3_256(b"wallet-id-alice-001");
        let wrong_wallet_ad = sha3_256(b"wallet-id-mallory-002");

        // Multi-block payload (> 128 bytes)
        let mut payload = Vec::new();
        for i in 0..400u32 {
            payload.extend_from_slice(&i.to_le_bytes());
        }

        let blob = encrypt_backup_blob(&payload, &key, &nonce, &wallet_id_ad)
            .expect("encrypt backup blob");
        let recovered =
            decrypt_backup_blob(&blob, &key, &wallet_id_ad).expect("decrypt backup blob");
        assert_eq!(recovered, payload);

        // 1. Tampered ciphertext bit MUST fail authentication!
        let mut parsed = EncryptedWalletBackup::from_bytes(&blob).unwrap();
        let mid_ct = parsed.ciphertext.len() / 2;
        parsed.ciphertext[mid_ct] ^= 0x01;
        let bad_ct = parsed.to_bytes().unwrap();
        assert_eq!(
            decrypt_backup_blob(&bad_ct, &key, &wallet_id_ad),
            Err(BackupError::AuthenticationFailed)
        );

        // 2. Tampered 256-bit MAC tag bit MUST fail authentication!
        let mut bad_tag_struct = EncryptedWalletBackup::from_bytes(&blob).unwrap();
        bad_tag_struct.tag[31] ^= 0x80;
        let bad_tag = bad_tag_struct.to_bytes().unwrap();
        assert_eq!(
            decrypt_backup_blob(&bad_tag, &key, &wallet_id_ad),
            Err(BackupError::AuthenticationFailed)
        );

        // 3. Tampered associated data (wrong wallet_id) MUST fail authentication!
        assert_eq!(
            decrypt_backup_blob(&blob, &key, &wrong_wallet_ad),
            Err(BackupError::AuthenticationFailed)
        );

        // 4. Wrong 256-bit master key MUST fail authentication!
        assert_eq!(
            decrypt_backup_blob(&blob, &wrong_key, &wallet_id_ad),
            Err(BackupError::AuthenticationFailed)
        );

        // 5. Tampered envelope nonce MUST fail authentication!
        let mut bad_nonce_struct = EncryptedWalletBackup::from_bytes(&blob).unwrap();
        bad_nonce_struct.nonce[0] ^= 0x01;
        let bad_nonce = bad_nonce_struct.to_bytes().unwrap();
        assert_eq!(
            decrypt_backup_blob(&bad_nonce, &key, &wallet_id_ad),
            Err(BackupError::AuthenticationFailed)
        );
    }

    #[test]
    fn xwing_hybrid_kem_roundtrip_and_tamper_rejection() {
        let key = sha3_256(b"xwing-cold-backup-root-key");
        let (pk, sk) = XWingKem::generate_keypair().expect("OS-RNG X-Wing keygen");
        let (_, wrong_sk) = XWingKem::generate_keypair().expect("OS-RNG wrong X-Wing keygen");
        assert_eq!(pk.len(), XWING_PK_LEN);
        assert_eq!(sk.len(), XWING_SK_LEN);

        let nonce = [0x77u8; 24];
        let ad = b"wallet-xwing-v2";
        let secret_consignment = b"shielded-folded-consignment-secret-state-bytes";

        // 1. Pure public-key X-Wing wallet-to-wallet consignment delivery (`master_key = None`)
        let p2p_blob =
            encrypt_xwing_backup_blob(secret_consignment, None, &pk, &nonce, ad)
                .expect("X-Wing public-key consignment seal");
        assert_eq!(
            decrypt_backup_blob(&p2p_blob, &key, ad),
            Err(BackupError::MissingKemProvider)
        );
        let p2p_opened = decrypt_xwing_backup_blob(&p2p_blob, None, &sk, ad)
            .expect("X-Wing public-key consignment open");
        assert_eq!(p2p_opened, secret_consignment);

        // 2. Cold-key X-Wing + 256-bit symmetric backup (`master_key = Some(&key)`)
        let cold_blob =
            encrypt_xwing_backup_blob(secret_consignment, Some(&key), &pk, &nonce, ad)
                .expect("X-Wing cold-backup seal");
        let cold_opened = decrypt_xwing_backup_blob(&cold_blob, Some(&key), &sk, ad)
            .expect("X-Wing cold-backup open");
        assert_eq!(cold_opened, secret_consignment);

        // Wrong X-Wing decapsulation seed MUST fail authentication!
        assert_eq!(
            decrypt_xwing_backup_blob(&p2p_blob, None, &wrong_sk, ad),
            Err(BackupError::AuthenticationFailed)
        );

        // Corrupted ML-KEM-768 ciphertext byte (index 500) MUST fail!
        let mut tampered_mlkem = EncryptedWalletBackup::from_bytes(&p2p_blob).unwrap();
        if let KemEnvelope::XWing { kem_ciphertext, .. } = &mut tampered_mlkem.kem_envelope {
            assert_eq!(kem_ciphertext.len(), XWING_CT_LEN);
            kem_ciphertext[500] ^= 0x01;
        }
        assert_eq!(
            decrypt_xwing_backup_blob(&tampered_mlkem.to_bytes().unwrap(), None, &sk, ad),
            Err(BackupError::AuthenticationFailed)
        );

        // Corrupted X25519 ephemeral public key byte (index 1100) MUST fail!
        let mut tampered_x25519 = EncryptedWalletBackup::from_bytes(&p2p_blob).unwrap();
        if let KemEnvelope::XWing { kem_ciphertext, .. } = &mut tampered_x25519.kem_envelope {
            kem_ciphertext[ML_KEM_768_CT_LEN + 12] ^= 0x01;
        }
        assert_eq!(
            decrypt_xwing_backup_blob(&tampered_x25519.to_bytes().unwrap(), None, &sk, ad),
            Err(BackupError::AuthenticationFailed)
        );

        // Invalid ML-KEM-768 public key (all 0xFF fails FIPS 203 modulus validation) MUST fail!
        let bad_pk = vec![0xffu8; XWING_PK_LEN];
        assert_eq!(
            encrypt_xwing_backup_blob(secret_consignment, None, &bad_pk, &nonce, ad),
            Err(BackupError::InvalidKemPublicKey)
        );
    }
}
