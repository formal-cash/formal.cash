//! Real Poseidon2-16 permutation over KoalaBear (`P = 2^31 - 2^24 + 1 = 2_130_706_433`),
//! matching Plonky3 `0.9.0-rc.2` (`p3_koala_bear::default_koalabear_poseidon2_16`) **bit-for-bit**:
//! - Width `t = 16` (`rate = 8`, `capacity = 8`, `digest = 8`)
//! - S-box degree `d = 3` (`x^3`, `gcd(3, P - 1) = 1`)
//! - External rounds: `R_F = 8` (4 initial + 4 terminal), `MDSMat4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]`
//! - Internal rounds: `R_P = 20`, diffusion `1 + Diag(V)` with Plonky3's exact KoalaBear16 diagonal `V`
//! - Round constants: exact Grain LFSR constants from `p3-koala-bear 0.9.0-rc.2`
//!
//! Also provides generic `FieldExpr` linear layers and reusable 29-row-per-permutation
//! AIR schedule builders shared by `TransferAir`, `MintAir`, and `PolicyAir`.

use crate::builder::{AirBuilder, FieldExpr, TraceMatrix};
use crate::field::Kb;

pub const POSEIDON2_WIDTH: usize = 16;
pub const POSEIDON2_RATE: usize = 8;
pub const POSEIDON2_CAPACITY: usize = 8;
pub const POSEIDON2_DIGEST: usize = 8;
pub const POSEIDON2_HALF_FULL_ROUNDS: usize = 4;
pub const POSEIDON2_PARTIAL_ROUNDS: usize = 20;
pub const POSEIDON2_TOTAL_ROUNDS: usize =
    2 * POSEIDON2_HALF_FULL_ROUNDS + POSEIDON2_PARTIAL_ROUNDS; // 28

/// Number of trace rows occupied by one full 28-round Poseidon2-16 permutation
/// (row `0` = input, transitions `0->1 .. 27->28` = 28 rounds, row `28` = output).
pub const ROWS_PER_PERM: usize = POSEIDON2_TOTAL_ROUNDS + 1; // 29

// ============================================================================
// Domain Separation Tags (matching FormalCash HashCall + Policy Covenants)
// ============================================================================

pub const AIR_DOMAIN_NOTE: u32 = 0x01;
pub const AIR_DOMAIN_SEAL: u32 = 0x02;
pub const AIR_DOMAIN_OPRET: u32 = 0x03;
pub const AIR_DOMAIN_MINT_SEAL: u32 = 0x07;
pub const AIR_DOMAIN_VESTING_POLICY: u32 = 0x11;
pub const AIR_DOMAIN_HTLC_POLICY: u32 = 0x12;
pub const AIR_DOMAIN_HTLC_PREIMAGE: u32 = 0x13;
pub const AIR_DOMAIN_FOLD_CHILD: u32 = 0x21;
pub const AIR_DOMAIN_FOLD_STEP: u32 = 0x22;
pub const AIR_DOMAIN_FOLD_CLAIM: u32 = 0x23;

/// ZIP 273 PQ Bonsai coin kind tag (strictly `1`; legacy ECDSA `0` is forbidden).
pub const COIN_KIND_PQ_TAG: u32 = 1;

/// Step type tags embedded in `OP_RETURN` capacity lane 1 so Transfer / Mint / Policy
/// `OP_RETURN` digests are domain-disjoint.
pub const STEP_TAG_TRANSFER: u32 = 1;
pub const STEP_TAG_MINT: u32 = 2;
pub const STEP_TAG_POLICY: u32 = 3;
pub const STEP_TAG_FOLD: u32 = 4;

// ============================================================================
// Exact Plonky3 0.9.0-rc.2 KoalaBear Width-16 Round Constants & Diagonal
// ============================================================================

pub const RC_16_EXTERNAL_INITIAL: [[u32; 16]; 4] = [
    [
        0x7ee56a48, 0x11367045, 0x12e41941, 0x7ebbc12b, 0x1970b7d5, 0x662b60e8, 0x3e4990c6,
        0x679f91f5, 0x350813bb, 0x00874ad4, 0x28a0081a, 0x18fa5872, 0x5f25b071, 0x5e5d5998,
        0x5e6fd3e7, 0x5b2e2660,
    ],
    [
        0x6f1837bf, 0x3fe6182b, 0x1edd7ac5, 0x57470d00, 0x43d486d5, 0x1982c70f, 0x0ea53af9,
        0x61d6165b, 0x51639c00, 0x2dec352c, 0x2950e531, 0x2d2cb947, 0x08256cef, 0x1a0109f6,
        0x1f51faf3, 0x5cef1c62,
    ],
    [
        0x3d65e50e, 0x33d91626, 0x133d5a1e, 0x0ff49b0d, 0x38900cd1, 0x2c22cc3f, 0x28852bb2,
        0x06c65a02, 0x7b2cf7bc, 0x68016e1a, 0x15e16bc0, 0x5248149a, 0x6dd212a0, 0x18d6830a,
        0x5001be82, 0x64dac34e,
    ],
    [
        0x5902b287, 0x426583a0, 0x0c921632, 0x3fe028a5, 0x245f8e49, 0x43bb297e, 0x7873dbd9,
        0x3cc987df, 0x286bb4ce, 0x640a8dcd, 0x512a8e36, 0x03a4cf55, 0x481837a2, 0x03d6da84,
        0x73726ac7, 0x760e7fdf,
    ],
];

pub const RC_16_EXTERNAL_FINAL: [[u32; 16]; 4] = [
    [
        0x43e7dc24, 0x259a5d61, 0x27e85a3b, 0x1b9133fa, 0x343e5628, 0x485cd4c2, 0x16e269f5,
        0x165b60c6, 0x25f683d9, 0x124f81f9, 0x174331f9, 0x77344dc5, 0x5a821dba, 0x5fc4177f,
        0x54153bf5, 0x5e3f1194,
    ],
    [
        0x3bdbf191, 0x088c84a3, 0x68256c9b, 0x3c90bbc6, 0x6846166a, 0x03f4238d, 0x463335fb,
        0x5e3d3551, 0x6e59ae6f, 0x32d06cc0, 0x596293f3, 0x6c87edb2, 0x08fc60b5, 0x34bcca80,
        0x24f007f3, 0x62731c6f,
    ],
    [
        0x1e1db6c6, 0x0ca409bb, 0x585c1e78, 0x56e94edc, 0x16d22734, 0x18e11467, 0x7b2c3730,
        0x770075e4, 0x35d1b18c, 0x22be3db5, 0x4fb1fbb7, 0x477cb3ed, 0x7d5311c6, 0x5b62ae7d,
        0x559c5fa8, 0x77f15048,
    ],
    [
        0x3211570b, 0x490fef6a, 0x77ec311f, 0x2247171b, 0x4e0ac711, 0x2edf69c9, 0x3b5a8850,
        0x65809421, 0x5619b4aa, 0x362019a7, 0x6bf9d4ed, 0x5b413dff, 0x617e181e, 0x5e7ab57b,
        0x33ad7833, 0x3466c7ca,
    ],
];

pub const RC_16_INTERNAL: [u32; 20] = [
    0x54dfeb5d, 0x7d40afd6, 0x722cb316, 0x106a4573, 0x45a7ccdb, 0x44061375, 0x154077a5, 0x45744faa,
    0x4eb5e5ee, 0x3794e83f, 0x47c7093c, 0x5694903c, 0x69cb6299, 0x373df84c, 0x46a0df58, 0x46b8758a,
    0x3241ebcb, 0x0b09d233, 0x1af42357, 0x1e66cec2,
];

/// Exact Plonky3 KoalaBear width-16 internal layer diagonal vector `V`:
/// `[-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/8, 1/2^24, -1/2^8, -1/8, -1/16, -1/2^24]`.
pub const INTERNAL_DIAG_16: [Kb; 16] = [
    Kb::from_i64(-2),
    Kb::ONE,
    Kb::TWO,
    Kb::inv_two_pow(1),
    Kb::THREE,
    Kb::FOUR,
    Kb::inv_two_pow(1).neg_const(),
    Kb::from_i64(-3),
    Kb::from_i64(-4),
    Kb::inv_two_pow(8),
    Kb::inv_two_pow(3),
    Kb::inv_two_pow(24),
    Kb::inv_two_pow(8).neg_const(),
    Kb::inv_two_pow(3).neg_const(),
    Kb::inv_two_pow(4).neg_const(),
    Kb::inv_two_pow(24).neg_const(),
];

// ============================================================================
// Generic Poseidon2-16 Linear Layers (Works on Both Concrete Kb & AirBuilder::Expr)
// ============================================================================

/// Apply Plonky3's `MDSMat4`:
/// `[[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]`
/// to a 4-element slice.
#[inline]
pub fn apply_mat4<E: FieldExpr>(x: &mut [E; 4]) {
    let t01 = x[0].add(&x[1]);
    let t23 = x[2].add(&x[3]);
    let t0123 = t01.add(&t23);
    let t01123 = t0123.add(&x[1]);
    let t01233 = t0123.add(&x[3]);
    let x0_2 = x[0].double();
    let x2_2 = x[2].double();

    let new3 = t01233.add(&x0_2);
    let new1 = t01123.add(&x2_2);
    let new0 = t01123.add(&t01);
    let new2 = t01233.add(&t23);

    x[0] = new0;
    x[1] = new1;
    x[2] = new2;
    x[3] = new3;
}

/// Apply Plonky3's external light MDS matrix `mds_light_permutation` for width 16.
pub fn mds_light_16<E: FieldExpr>(state: &mut [E; 16]) {
    for chunk_idx in 0..4 {
        let base = chunk_idx * 4;
        let mut chunk = [
            state[base].clone(),
            state[base + 1].clone(),
            state[base + 2].clone(),
            state[base + 3].clone(),
        ];
        apply_mat4(&mut chunk);
        state[base] = chunk[0].clone();
        state[base + 1] = chunk[1].clone();
        state[base + 2] = chunk[2].clone();
        state[base + 3] = chunk[3].clone();
    }

    let sums = [
        state[0].add(&state[4]).add(&state[8]).add(&state[12]),
        state[1].add(&state[5]).add(&state[9]).add(&state[13]),
        state[2].add(&state[6]).add(&state[10]).add(&state[14]),
        state[3].add(&state[7]).add(&state[11]).add(&state[15]),
    ];

    for i in 0..16 {
        state[i] = state[i].add(&sums[i & 3]);
    }
}

/// Apply Plonky3's KoalaBear width-16 internal linear layer: `s -> (1 + Diag(V)) * s`.
pub fn internal_linear_16<E: FieldExpr>(state: &mut [E; 16]) {
    let mut sum = state[0].clone();
    for item in &state[1..] {
        sum = sum.add(item);
    }
    for i in 0..16 {
        state[i] = state[i].scale(INTERNAL_DIAG_16[i]).add(&sum);
    }
}

/// Apply one initial external round (with preceding `mds_light_16` folded into round 0)
/// generically over `FieldExpr` — degree 3!
pub fn poseidon2_first_ext_round<E: FieldExpr>(state: &[E; 16], rc: &[E; 16]) -> [E; 16] {
    let mut s = state.clone();
    mds_light_16(&mut s);
    for i in 0..16 {
        s[i] = s[i].add(&rc[i]).cube();
    }
    mds_light_16(&mut s);
    s
}

/// Apply one standard external full round generically over `FieldExpr` — degree 3!
pub fn poseidon2_ext_round<E: FieldExpr>(state: &[E; 16], rc: &[E; 16]) -> [E; 16] {
    let mut s: [E; 16] = core::array::from_fn(|i| state[i].add(&rc[i]).cube());
    mds_light_16(&mut s);
    s
}

/// Apply one internal partial round generically over `FieldExpr` — degree 3!
pub fn poseidon2_int_round<E: FieldExpr>(state: &[E; 16], rc0: &E) -> [E; 16] {
    let mut s = state.clone();
    s[0] = s[0].add(rc0).cube();
    internal_linear_16(&mut s);
    s
}

/// Execute the full 28-round Plonky3 `default_koalabear_poseidon2_16` permutation natively.
pub fn poseidon2_permute(state: &mut [Kb; 16]) {
    let rc0: [Kb; 16] = core::array::from_fn(|i| Kb::new(RC_16_EXTERNAL_INITIAL[0][i]));
    *state = poseidon2_first_ext_round(state, &rc0);

    for r in 1..POSEIDON2_HALF_FULL_ROUNDS {
        let rc: [Kb; 16] = core::array::from_fn(|i| Kb::new(RC_16_EXTERNAL_INITIAL[r][i]));
        *state = poseidon2_ext_round(state, &rc);
    }
    for &rc_u32 in &RC_16_INTERNAL {
        let rc0 = Kb::new(rc_u32);
        *state = poseidon2_int_round(state, &rc0);
    }
    for r in 0..POSEIDON2_HALF_FULL_ROUNDS {
        let rc: [Kb; 16] = core::array::from_fn(|i| Kb::new(RC_16_EXTERNAL_FINAL[r][i]));
        *state = poseidon2_ext_round(state, &rc);
    }
}

/// Single-permutation Poseidon2-16 compression returning the first 8 limbs.
pub fn poseidon2_compress(mut state: [Kb; 16]) -> [Kb; 8] {
    poseidon2_permute(&mut state);
    core::array::from_fn(|i| state[i])
}

/// Multi-block Poseidon2-16 sponge (rate 8, capacity 8):
/// initializes `[blocks[0], cap]`, permutes, then for each subsequent block adds into rate `0..8`
/// and permutes again, returning the final `state[0..8]`.
pub fn poseidon2_sponge_blocks(blocks: &[[Kb; 8]], cap: [Kb; 8]) -> [Kb; 8] {
    assert!(!blocks.is_empty(), "sponge requires at least one 8-limb block");
    let mut state = [Kb::ZERO; 16];
    state[..8].copy_from_slice(&blocks[0]);
    state[8..16].copy_from_slice(&cap);
    poseidon2_permute(&mut state);
    for block in &blocks[1..] {
        for j in 0..8 {
            state[j] += block[j];
        }
        poseidon2_permute(&mut state);
    }
    core::array::from_fn(|i| state[i])
}

// ============================================================================
// Reusable Protocol Commitment Helpers (Exact Match to In-Circuit Sponges)
// ============================================================================

/// Blinded seal commitment (`AIR_DOMAIN_SEAL`, strictly binds `COIN_KIND_PQ_TAG = 1`).
pub fn poseidon2_seal(txid: [Kb; 8], vout_limbs: [Kb; 2], blinding: [Kb; 4]) -> [Kb; 8] {
    let mut state = [Kb::ZERO; 16];
    state[0] = Kb::new(AIR_DOMAIN_SEAL);
    state[1..9].copy_from_slice(&txid);
    state[9] = vout_limbs[0];
    state[10] = vout_limbs[1];
    state[11] = Kb::new(COIN_KIND_PQ_TAG);
    state[12..16].copy_from_slice(&blinding);
    poseidon2_compress(state)
}

/// Unconditional note commitment (`AIR_DOMAIN_NOTE`, 2-perm sponge).
pub fn poseidon2_note(
    asset_id: [Kb; 8],
    amount_limbs: [Kb; 4],
    owner_seal: [Kb; 8],
    nonce: [Kb; 3],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_NOTE),
        amount_limbs[0],
        amount_limbs[1],
        amount_limbs[2],
        amount_limbs[3],
        nonce[0],
        nonce[1],
        nonce[2],
    ];
    poseidon2_sponge_blocks(&[asset_id, owner_seal], cap)
}

/// Policy-bound note commitment (`AIR_DOMAIN_NOTE`, 3-perm sponge absorbing `policy_hash`).
pub fn poseidon2_policy_note(
    asset_id: [Kb; 8],
    amount_limbs: [Kb; 4],
    owner_seal: [Kb; 8],
    nonce: [Kb; 3],
    policy_hash: [Kb; 8],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_NOTE),
        amount_limbs[0],
        amount_limbs[1],
        amount_limbs[2],
        amount_limbs[3],
        nonce[0],
        nonce[1],
        nonce[2],
    ];
    poseidon2_sponge_blocks(&[asset_id, owner_seal, policy_hash], cap)
}

/// Rolling Mint-Authority Seal commitment (`AIR_DOMAIN_MINT_SEAL`, 3-perm sponge).
pub fn poseidon2_mint_seal(
    asset_id: [Kb; 8],
    cap_limbs: [Kb; 4],
    total_minted_limbs: [Kb; 4],
    nonce_limbs: [Kb; 4],
    carrier_seal: [Kb; 8],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_MINT_SEAL),
        cap_limbs[0],
        cap_limbs[1],
        cap_limbs[2],
        cap_limbs[3],
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    let block1 = [
        total_minted_limbs[0],
        total_minted_limbs[1],
        total_minted_limbs[2],
        total_minted_limbs[3],
        nonce_limbs[0],
        nonce_limbs[1],
        nonce_limbs[2],
        nonce_limbs[3],
    ];
    poseidon2_sponge_blocks(&[asset_id, block1, carrier_seal], cap)
}

/// Vesting policy commitment (`AIR_DOMAIN_VESTING_POLICY`, 2-perm sponge).
pub fn poseidon2_vesting_policy(
    grant_id: [Kb; 8],
    cliff_limbs: [Kb; 4],
    end_limbs: [Kb; 4],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_VESTING_POLICY),
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    let block1 = [
        cliff_limbs[0],
        cliff_limbs[1],
        cliff_limbs[2],
        cliff_limbs[3],
        end_limbs[0],
        end_limbs[1],
        end_limbs[2],
        end_limbs[3],
    ];
    poseidon2_sponge_blocks(&[grant_id, block1], cap)
}

/// HTLC policy commitment (`AIR_DOMAIN_HTLC_POLICY`, 2-perm sponge).
pub fn poseidon2_htlc_policy(hashlock: [Kb; 8], timeout_limbs: [Kb; 4]) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_HTLC_POLICY),
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    let block1 = [
        timeout_limbs[0],
        timeout_limbs[1],
        timeout_limbs[2],
        timeout_limbs[3],
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    poseidon2_sponge_blocks(&[hashlock, block1], cap)
}

/// HTLC preimage hash (`AIR_DOMAIN_HTLC_PREIMAGE`, 1-perm compression).
pub fn poseidon2_htlc_preimage(preimage: [Kb; 8]) -> [Kb; 8] {
    let mut state = [Kb::ZERO; 16];
    state[0] = Kb::new(AIR_DOMAIN_HTLC_PREIMAGE);
    state[1..9].copy_from_slice(&preimage);
    poseidon2_compress(state)
}

/// Domain-separated child slot recursion digest (`AIR_DOMAIN_FOLD_CHILD`, 3-perm sponge)
/// binding `(vk_digest, child_claim_digest, child_whir_transcript_digest)`.
pub fn poseidon2_fold_child(
    vk_digest: [Kb; 8],
    claim_digest: [Kb; 8],
    transcript_digest: [Kb; 8],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_FOLD_CHILD),
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    poseidon2_sponge_blocks(&[vk_digest, claim_digest, transcript_digest], cap)
}

/// Domain-separated current step recursion digest (`AIR_DOMAIN_FOLD_STEP`, 3-perm sponge)
/// binding `(step_kind, step_vk_digest, step_opret_root, step_whir_transcript_digest)`.
pub fn poseidon2_fold_step(
    step_kind: u32,
    step_vk_digest: [Kb; 8],
    step_opret_root: [Kb; 8],
    step_transcript_digest: [Kb; 8],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_FOLD_STEP),
        Kb::new(step_kind),
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    poseidon2_sponge_blocks(
        &[step_vk_digest, step_opret_root, step_transcript_digest],
        cap,
    )
}

/// Domain-separated `pcd_claim_digest` (`AIR_DOMAIN_FOLD_CLAIM`, 7-perm sponge)
/// binding `(asset_id, fold_vk_root, flags, cur_depth, total_minted, total_burned, cap,
/// child0_slot_digest, child1_slot_digest, step_digest)` — hiding all intermediate hops.
#[allow(clippy::too_many_arguments)]
pub fn poseidon2_fold_claim(
    asset_id: [Kb; 8],
    fold_vk_root: [Kb; 8],
    flags: Kb,
    cur_depth_limbs: [Kb; 4],
    total_minted_limbs: [Kb; 4],
    total_burned_limbs: [Kb; 4],
    cap_limbs: [Kb; 4],
    child0_slot_digest: [Kb; 8],
    child1_slot_digest: [Kb; 8],
    step_digest: [Kb; 8],
) -> [Kb; 8] {
    let cap = [
        Kb::new(AIR_DOMAIN_FOLD_CLAIM),
        flags,
        cur_depth_limbs[0],
        cur_depth_limbs[1],
        cur_depth_limbs[2],
        cur_depth_limbs[3],
        Kb::ZERO,
        Kb::ZERO,
    ];
    let acc_block = [
        total_minted_limbs[0],
        total_minted_limbs[1],
        total_minted_limbs[2],
        total_minted_limbs[3],
        total_burned_limbs[0],
        total_burned_limbs[1],
        total_burned_limbs[2],
        total_burned_limbs[3],
    ];
    let cap_block = [
        cap_limbs[0],
        cap_limbs[1],
        cap_limbs[2],
        cap_limbs[3],
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
        Kb::ZERO,
    ];
    poseidon2_sponge_blocks(
        &[
            asset_id,
            fold_vk_root,
            child0_slot_digest,
            child1_slot_digest,
            step_digest,
            acc_block,
            cap_block,
        ],
        cap,
    )
}

// ============================================================================
// Shared 29-Row-Per-Permutation Preprocessed Schedule & Trace Filler
// ============================================================================

/// Common preprocessed column offsets at the start of every step AIR's preprocessed trace:
/// - `0`: `is_first_ext` (1 on round 0 of each permutation: folds initial MDS + ext round 0)
/// - `1`: `is_ext` (1 on rounds 1..=3 and 24..=27 of each permutation)
/// - `2`: `is_int` (1 on rounds 4..=23 of each permutation)
/// - `3`: `is_carry` (1 on rows `0 .. active_rows - 1`: carries witness columns unchanged)
/// - `4`: `is_pad` (1 on rows `active_rows .. height`: forces EVERY main column to 0)
/// - `5..21`: `rc[0..16]` (exact Plonky3 KoalaBear Poseidon2-16 round constants for current row)
/// - `21..`: AIR-specific call start/absorb/end selectors
pub const PREP_IS_FIRST_EXT: usize = 0;
pub const PREP_IS_EXT: usize = 1;
pub const PREP_IS_INT: usize = 2;
pub const PREP_IS_CARRY: usize = 3;
pub const PREP_IS_PAD: usize = 4;
pub const PREP_RC_START: usize = 5;
pub const PREP_BASE_WIDTH: usize = 21;

/// Populate the base preprocessed columns (`0..21`) for `num_perms` back-to-back
/// 29-row Poseidon2-16 permutations starting at row 0.
pub fn fill_base_prep_schedule(prep: &mut TraceMatrix, num_perms: usize) {
    let active_rows = num_perms * ROWS_PER_PERM;
    assert!(active_rows <= prep.height);

    // Carry witness columns across all active rows `0 .. active_rows - 1`.
    for row in 0..active_rows.saturating_sub(1) {
        prep.set(row, PREP_IS_CARRY, Kb::ONE);
    }

    // Pad remaining rows `active_rows .. height` to strictly zero.
    for row in active_rows..prep.height {
        prep.set(row, PREP_IS_PAD, Kb::ONE);
    }

    // Populate Poseidon2-16 round selectors and exact round constants for each permutation.
    for p in 0..num_perms {
        let base = p * ROWS_PER_PERM;
        // Round 0: initial MDS + external initial round 0
        prep.set(base, PREP_IS_FIRST_EXT, Kb::ONE);
        for j in 0..16 {
            prep.set(base, PREP_RC_START + j, Kb::new(RC_16_EXTERNAL_INITIAL[0][j]));
        }
        // Rounds 1..=3: external initial rounds 1..=3
        for r in 1..4 {
            prep.set(base + r, PREP_IS_EXT, Kb::ONE);
            for j in 0..16 {
                prep.set(
                    base + r,
                    PREP_RC_START + j,
                    Kb::new(RC_16_EXTERNAL_INITIAL[r][j]),
                );
            }
        }
        // Rounds 4..=23: 20 internal partial rounds
        for r in 0..20 {
            prep.set(base + 4 + r, PREP_IS_INT, Kb::ONE);
            prep.set(base + 4 + r, PREP_RC_START, Kb::new(RC_16_INTERNAL[r]));
        }
        // Rounds 24..=27: external final rounds 0..=3
        for r in 0..4 {
            prep.set(base + 24 + r, PREP_IS_EXT, Kb::ONE);
            for j in 0..16 {
                prep.set(
                    base + 24 + r,
                    PREP_RC_START + j,
                    Kb::new(RC_16_EXTERNAL_FINAL[r][j]),
                );
            }
        }
        // Row `base + 28` holds the permutation output (no round transition out of it).
    }
}

/// Populate the 29 rows of one Poseidon2-16 permutation into `trace` columns
/// `state_col..state_col + 16`, starting at `start_row`, returning the final 16-limb state.
pub fn fill_poseidon2_perm_rows(
    trace: &mut TraceMatrix,
    start_row: usize,
    state_col: usize,
    mut state: [Kb; 16],
) -> [Kb; 16] {
    for j in 0..16 {
        trace.set(start_row, state_col + j, state[j]);
    }
    // Round 0 (initial MDS + ext round 0)
    let rc0: [Kb; 16] = core::array::from_fn(|j| Kb::new(RC_16_EXTERNAL_INITIAL[0][j]));
    state = poseidon2_first_ext_round(&state, &rc0);
    for j in 0..16 {
        trace.set(start_row + 1, state_col + j, state[j]);
    }
    // Rounds 1..=3 (ext initial)
    for r in 1..4 {
        let rc: [Kb; 16] = core::array::from_fn(|j| Kb::new(RC_16_EXTERNAL_INITIAL[r][j]));
        state = poseidon2_ext_round(&state, &rc);
        for j in 0..16 {
            trace.set(start_row + 1 + r, state_col + j, state[j]);
        }
    }
    // Rounds 4..=23 (20 internal)
    for (r, &rc_u32) in RC_16_INTERNAL.iter().enumerate() {
        let rc = Kb::new(rc_u32);
        state = poseidon2_int_round(&state, &rc);
        for j in 0..16 {
            trace.set(start_row + 5 + r, state_col + j, state[j]);
        }
    }
    // Rounds 24..=27 (ext final)
    for r in 0..4 {
        let rc: [Kb; 16] = core::array::from_fn(|j| Kb::new(RC_16_EXTERNAL_FINAL[r][j]));
        state = poseidon2_ext_round(&state, &rc);
        for j in 0..16 {
            trace.set(start_row + 25 + r, state_col + j, state[j]);
        }
    }
    state
}

/// Fill a multi-block Poseidon2-16 sponge (1 permutation per block, back-to-back) into `trace`
/// starting at `start_row`, returning `(digest, next_start_row)`.
pub fn fill_poseidon2_sponge_rows(
    trace: &mut TraceMatrix,
    start_row: usize,
    state_col: usize,
    blocks: &[[Kb; 8]],
    cap: [Kb; 8],
) -> ([Kb; 8], usize) {
    assert!(!blocks.is_empty());
    let mut state = [Kb::ZERO; 16];
    state[..8].copy_from_slice(&blocks[0]);
    state[8..16].copy_from_slice(&cap);
    state = fill_poseidon2_perm_rows(trace, start_row, state_col, state);
    let mut cur_row = start_row + ROWS_PER_PERM;
    for block in &blocks[1..] {
        for j in 0..8 {
            state[j] += block[j];
        }
        state = fill_poseidon2_perm_rows(trace, cur_row, state_col, state);
        cur_row += ROWS_PER_PERM;
    }
    (core::array::from_fn(|i| state[i]), cur_row)
}

/// Emit all Poseidon2-16 round transition constraints, witness-carry constraints, and
/// padding-zeroing constraints for any step AIR using the standard base preprocessed layout.
///
/// Max constraint degree: **4** (`prep_selector * (x^3)`).
pub fn assert_base_schedule_constraints<B: AirBuilder>(
    builder: &mut B,
    state_col: usize,
    num_main_cols: usize,
) {
    let is_first_ext = builder.prep_local(PREP_IS_FIRST_EXT);
    let is_ext = builder.prep_local(PREP_IS_EXT);
    let is_int = builder.prep_local(PREP_IS_INT);
    let is_carry = builder.prep_local(PREP_IS_CARRY);
    let is_pad = builder.prep_local(PREP_IS_PAD);

    let local_state: [B::Expr; 16] = core::array::from_fn(|j| builder.main_local(state_col + j));
    let next_state: [B::Expr; 16] = core::array::from_fn(|j| builder.main_next(state_col + j));
    let rc: [B::Expr; 16] = core::array::from_fn(|j| builder.prep_local(PREP_RC_START + j));

    // 1. Initial MDS + external round 0 transition (degree 4)
    let first_ext_out = poseidon2_first_ext_round(&local_state, &rc);
    for j in 0..16 {
        builder.assert_eq_when("p2_first_ext_round", &is_first_ext, &next_state[j], &first_ext_out[j]);
    }

    // 2. Remaining external full rounds (degree 4)
    let ext_out = poseidon2_ext_round(&local_state, &rc);
    for j in 0..16 {
        builder.assert_eq_when("p2_ext_round", &is_ext, &next_state[j], &ext_out[j]);
    }

    // 3. Internal partial rounds (degree 4)
    let int_out = poseidon2_int_round(&local_state, &rc[0]);
    for j in 0..16 {
        builder.assert_eq_when("p2_int_round", &is_int, &next_state[j], &int_out[j]);
    }

    // 4. Witness carry across active rows: every non-Poseidon2 column stays constant across active rows (degree 2)
    for col in 0..num_main_cols {
        if col >= state_col && col < state_col + 16 {
            continue;
        }
        let cur = builder.main_local(col);
        let nxt = builder.main_next(col);
        builder.assert_eq_when("witness_carry", &is_carry, &nxt, &cur);
    }

    // 5. Padding zeroing: every main column (including Poseidon2 state) is strictly 0 on pad rows (degree 2)
    for col in 0..num_main_cols {
        let cur = builder.main_local(col);
        builder.assert_zero_when("pad_zero", &is_pad, cur);
    }
}

/// Emit a sponge-absorb transition on row `end_of_prev_perm` (`prep_sel == 1`):
/// `next_state[0..8] == local_state[0..8] + block[0..8]` and
/// `next_state[8..16] == local_state[8..16]`.
pub fn assert_sponge_absorb<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    prep_sel_col: usize,
    state_col: usize,
    block: &[B::Expr; 8],
) {
    let sel = builder.prep_local(prep_sel_col);
    for j in 0..8 {
        let expected = builder.main_local(state_col + j).add(&block[j]);
        let nxt = builder.main_next(state_col + j);
        builder.assert_eq_when(name, &sel, &nxt, &expected);
    }
    for j in 8..16 {
        let expected = builder.main_local(state_col + j);
        let nxt = builder.main_next(state_col + j);
        builder.assert_eq_when(name, &sel, &nxt, &expected);
    }
}

/// Emit a Poseidon2 call-start binding on `prep_sel_col`: `local_state[j] == expected[j]` for `j in 0..16`.
pub fn assert_perm_input<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    prep_sel_col: usize,
    state_col: usize,
    expected: &[B::Expr; 16],
) {
    let sel = builder.prep_local(prep_sel_col);
    for j in 0..16 {
        let actual = builder.main_local(state_col + j);
        builder.assert_eq_when(name, &sel, &actual, &expected[j]);
    }
}

/// Emit a Poseidon2 call-end digest binding on `prep_sel_col`: `local_state[j] == expected[j]` for `j in 0..8`.
pub fn assert_perm_digest<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    prep_sel_col: usize,
    state_col: usize,
    expected: &[B::Expr; 8],
) {
    let sel = builder.prep_local(prep_sel_col);
    for j in 0..8 {
        let actual = builder.main_local(state_col + j);
        builder.assert_eq_when(name, &sel, &actual, &expected[j]);
    }
}

/// Emit a conditionally-gated Poseidon2 call-end digest binding:
/// `sel * gate * (local_state[j] - expected[j]) == 0` for `j in 0..8` (degree 3).
pub fn assert_perm_digest_when<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    prep_sel_col: usize,
    gate: &B::Expr,
    state_col: usize,
    expected: &[B::Expr; 8],
) {
    let cond = builder.prep_local(prep_sel_col).mul(gate);
    for j in 0..8 {
        let actual = builder.main_local(state_col + j);
        builder.assert_eq_when(name, &cond, &actual, &expected[j]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Official Known-Answer Test vector straight from Plonky3 `0.9.0-rc.2`
    /// (`p3-koala-bear/src/poseidon2.rs::test_default_koalabear_poseidon2_width_16`).
    /// Proves our zero-dep Poseidon2-16 matches Plonky3 `default_koalabear_poseidon2_16()` bit-for-bit!
    #[test]
    fn matches_plonky3_0_9_koalabear_poseidon2_16_kat() {
        let mut state: [Kb; 16] = [
            894848333, 1437655012, 1200606629, 1690012884, 71131202, 1749206695, 1717947831,
            120589055, 19776022, 42382981, 1831865506, 724844064, 171220207, 1299207443, 227047920,
            1783754913,
        ]
        .map(Kb::new);

        let expected: [Kb; 16] = [
            1934285469, 604889435, 133449501, 1026180808, 1830659359, 176667110, 1391183747,
            351743874, 1238264085, 1292768839, 2023573270, 1201586780, 1360691759, 1230682461,
            748270449, 651545025,
        ]
        .map(Kb::new);

        poseidon2_permute(&mut state);
        assert_eq!(state, expected);
    }

    #[test]
    fn trace_filler_matches_native_poseidon2_permute() {
        let input: [Kb; 16] = core::array::from_fn(|i| Kb::new((i as u32 + 1) * 12345));
        let mut expected = input;
        poseidon2_permute(&mut expected);

        let mut trace = TraceMatrix::zeros(32, 16);
        let out = fill_poseidon2_perm_rows(&mut trace, 0, 0, input);
        assert_eq!(out, expected);
        for j in 0..16 {
            assert_eq!(trace.get(28, j), expected[j]);
        }
    }
}
