//! `PolicyAir`: Cliff Vesting (`mode = 0`) + HTLC (`mode = 1`) step AIR over KoalaBear Poseidon2-16.
//!
//! Enforces:
//! - Boolean `mode` public input (`0` = Cliff Vesting, `1` = HTLC).
//! - Exact 64-bit value conservation `in0 + in1 == out0 + out1 + burn` (`in0 + in1 < 2^64`)
//!   with `"range_u16"` LogUp bus checks, non-zero active amounts, and distinct input seals
//!   (`in1_active => in_seal0 != in_seal1`, preventing `Nodup` duplicate-input attacks).
//! - **Cliff Vesting (`mode = 0`)**:
//!   - `grant_id`, `cliff_height`, and `end_height` continuity across all inputs and the
//!     locked continuation output `out0` (bound into Poseidon2 `policy_hash` & note commitments).
//!   - Aggregated multi-input unvested requirement (`out0_amount >= required_unvested`),
//!     preventing multi-input vesting drain:
//!     - `block_height < cliff_height`: `required_unvested == in0 + in1` (zero drain!).
//!     - `block_height >= end_height`: `required_unvested == 0`.
//!     - `cliff_height <= block_height < end_height`: exact 128-bit Euclidean division
//!       `total_in * (block_height - cliff) == vested * (end - cliff) + rem`, `0 <= rem < end - cliff`,
//!       `required_unvested == total_in - vested`, using base-256 limbs checked via `"range_u16"`!
//! - **HTLC (`mode = 1`)**:
//!   - Mutually exclusive boolean flags `is_claim + is_refund == 1`:
//!     - `is_claim == 1`: Poseidon2-16(`DOMAIN_HTLC_PREIMAGE`, `preimage`) == `hashlock`.
//!     - `is_refund == 1`: `block_height >= timeout_height` (exact 64-bit non-negative difference).
//! - Packed 32-byte `OP_RETURN` root public input binding `asset_id`, `mode`, `burn`,
//!   `block_height`, and all input/output note commitments.

use crate::builder::{
    AirBuilder, FieldExpr, StepAir, TraceMatrix, assert_conservation_2in_2out_burn,
    assert_digest_neq_when, assert_u64_active_nonzero, assert_u64_add_no_overflow,
    assert_u64_add_plus_one_no_overflow, compute_conservation_witness, compute_digest_neq_witness,
    compute_u64_add_carries, send_u8_range, send_u16_range,
};
use crate::field::{
    Kb, digest_to_opret_bytes, u32_to_u16_limbs, u64_to_u8_limbs, u64_to_u16_limbs,
};
use crate::poseidon2::{
    AIR_DOMAIN_HTLC_POLICY, AIR_DOMAIN_HTLC_PREIMAGE, AIR_DOMAIN_NOTE, AIR_DOMAIN_OPRET,
    AIR_DOMAIN_SEAL, AIR_DOMAIN_VESTING_POLICY, COIN_KIND_PQ_TAG, PREP_BASE_WIDTH, ROWS_PER_PERM,
    STEP_TAG_POLICY, assert_base_schedule_constraints, assert_perm_digest, assert_perm_digest_when,
    assert_perm_input, assert_sponge_absorb, fill_base_prep_schedule, fill_poseidon2_perm_rows,
    fill_poseidon2_sponge_rows, poseidon2_htlc_policy, poseidon2_htlc_preimage, poseidon2_note,
    poseidon2_policy_note, poseidon2_seal, poseidon2_sponge_blocks, poseidon2_vesting_policy,
};
use fc_boundary::Hash32;

// ============================================================================
// Public Input Layout (41 KoalaBear elements)
// ============================================================================

pub const POLICY_PUB_ASSET_ID: usize = 0; // 8
pub const POLICY_PUB_OPRET_ROOT: usize = 8; // 8
pub const POLICY_PUB_IN_SEAL0: usize = 16; // 8
pub const POLICY_PUB_IN_SEAL1: usize = 24; // 8
pub const POLICY_PUB_BURN_LIMBS: usize = 32; // 4
pub const POLICY_PUB_BLOCK_HEIGHT: usize = 36; // 4
pub const POLICY_PUB_MODE: usize = 40; // 1 (0 = vesting, 1 = htlc)
pub const POLICY_NUM_PUBLIC: usize = 41;

// ============================================================================
// Main Trace Column Layout (369 columns)
// ============================================================================

const COL_P2_STATE: usize = 0; // 16

// Input/output note & seal openings
const COL_IN0_TXID: usize = 16; // 8
const COL_IN0_VOUT: usize = 24; // 2
const COL_IN0_BLINDING: usize = 26; // 4
const COL_IN0_NONCE: usize = 30; // 3

const COL_IN1_TXID: usize = 33; // 8
const COL_IN1_VOUT: usize = 41; // 2
const COL_IN1_BLINDING: usize = 43; // 4
const COL_IN1_NONCE: usize = 47; // 3

const COL_OUT0_SEAL: usize = 50; // 8
const COL_OUT0_NONCE: usize = 58; // 3
const COL_OUT1_SEAL: usize = 61; // 8
const COL_OUT1_NONCE: usize = 69; // 3

// Amounts & conservation
const COL_IN0_LIMBS: usize = 72; // 4
const COL_IN1_LIMBS: usize = 76; // 4
const COL_OUT0_LIMBS: usize = 80; // 4
const COL_OUT1_LIMBS: usize = 84; // 4
const COL_SUM_LIMBS: usize = 88; // 4 (also total_in = in0 + in1 since cin[3] == 0)

const COL_IN1_ACTIVE: usize = 92; // 1
const COL_OUT0_ACTIVE: usize = 93; // 1
const COL_OUT1_ACTIVE: usize = 94; // 1

const COL_CIN: usize = 95; // 4
const COL_COUT: usize = 99; // 4

const COL_IN0_INV_SUM: usize = 103; // 1
const COL_IN1_INV_SUM: usize = 104; // 1
const COL_OUT0_INV_SUM: usize = 105; // 1
const COL_OUT1_INV_SUM: usize = 106; // 1

const COL_SEAL_EQ: usize = 107; // 8
const COL_SEAL_DIFF_INV: usize = 115; // 8
const COL_SEAL_NEQ_INV: usize = 123; // 1

// Note & policy commitments
const COL_POLICY_HASH: usize = 124; // 8
const COL_IN0_NOTE_COMM: usize = 132; // 8
const COL_IN1_NOTE_COMM: usize = 140; // 8
const COL_OUT0_NOTE_COMM: usize = 148; // 8
const COL_OUT1_NOTE_COMM: usize = 156; // 8

// Policy regime selectors (5 mutually exclusive booleans summing to 1)
const COL_BEFORE_CLIFF: usize = 164; // 1
const COL_IN_LINEAR: usize = 165; // 1
const COL_AFTER_END: usize = 166; // 1
const COL_IS_CLAIM: usize = 167; // 1
const COL_IS_REFUND: usize = 168; // 1

// Vesting parameters (zeroed when mode == 1)
const COL_GRANT_ID: usize = 169; // 8
const COL_CLIFF_LIMBS: usize = 177; // 4
const COL_END_LIMBS: usize = 181; // 4

// HTLC parameters (zeroed when mode == 0)
const COL_HASHLOCK: usize = 185; // 8
const COL_TIMEOUT_LIMBS: usize = 193; // 4
const COL_PREIMAGE: usize = 197; // 8 (zeroed when is_claim == 0)

// HTLC refund difference: timeout + diff_timeout == block_height (zeroed when is_refund == 0)
const COL_DIFF_TIMEOUT: usize = 205; // 4
const COL_C_TIMEOUT: usize = 209; // 3

// Vesting before_cliff difference: block_height + 1 + diff_cliff == cliff (zeroed when before_cliff == 0)
const COL_DIFF_CLIFF: usize = 212; // 4
const COL_C_CLIFF: usize = 216; // 3

// Vesting after_end difference: end + diff_end == block_height (zeroed when after_end == 0)
const COL_DIFF_END: usize = 219; // 4
const COL_C_END: usize = 223; // 3

// Vesting locked continuation check: required_unvested + excess_locked == out0 (zeroed when mode == 1)
const COL_REQ_UNVESTED: usize = 226; // 4
const COL_EXCESS_LOCKED: usize = 230; // 4
const COL_C_LOCK: usize = 234; // 3

// Linear vesting 64-bit witnesses (zeroed when in_linear == 0)
const COL_ELAPSED: usize = 237; // 4
const COL_REM_BLOCKS: usize = 241; // 4
const COL_DURATION: usize = 245; // 4
const COL_VESTED: usize = 249; // 4
const COL_REM: usize = 253; // 4
const COL_DIFF_REM: usize = 257; // 4

const COL_C_ELAPSED: usize = 261; // 3 (cliff + elapsed == block_height)
const COL_C_REM_BLOCKS: usize = 264; // 3 (block_height + 1 + rem_blocks == end)
const COL_C_DURATION: usize = 267; // 3 (elapsed + 1 + rem_blocks == duration)
const COL_C_REM_LT: usize = 270; // 3 (rem + 1 + diff_rem == duration)
const COL_C_UNVESTED: usize = 273; // 3 (req_unvested + vested == total_in)

// Base-256 byte decompositions for exact 64x64=128-bit multiplication (total_in * elapsed == vested * duration + rem)
const COL_TOTAL_B: usize = 276; // 8 (always matches sum_limbs)
const COL_ELAPSED_B: usize = 284; // 8 (zeroed when in_linear == 0)
const COL_VESTED_B: usize = 292; // 8 (zeroed when in_linear == 0)
const COL_DUR_B: usize = 300; // 8 (zeroed when in_linear == 0)
const COL_REM_B: usize = 308; // 8 (zeroed when in_linear == 0)
const COL_PROD_B: usize = 316; // 16 (zeroed when in_linear == 0)
const COL_MUL_CARRY_L: usize = 332; // 15 (zeroed when in_linear == 0)
const COL_MUL_CARRY_R: usize = 347; // 15 (zeroed when in_linear == 0)

// Vesting schedule well-formedness: cliff_height + schedule_span == end_height (zeroed when mode == 1)
const COL_SCHEDULE_SPAN: usize = 362; // 4
const COL_C_SCHEDULE_SPAN: usize = 366; // 3

pub const POLICY_MAIN_WIDTH: usize = 369;

// ============================================================================
// Poseidon2 Schedule: 22 Permutations = 638 Active Rows -> Height = 1024 (2^10)
// ============================================================================

pub const POLICY_NUM_PERMS: usize = 22;
pub const POLICY_ACTIVE_ROWS: usize = POLICY_NUM_PERMS * ROWS_PER_PERM; // 638
pub const POLICY_HEIGHT: usize = 1024;

const ROW_PREIMAGE: usize = 0; // perm 0 (1)
const ROW_POLICY_HASH: usize = ROWS_PER_PERM; // perms 1..2 (2)
const ROW_IN0_SEAL: usize = 3 * ROWS_PER_PERM; // perm 3 (1)
const ROW_IN1_SEAL: usize = 4 * ROWS_PER_PERM; // perm 4 (1)
const ROW_IN0_NOTE: usize = 5 * ROWS_PER_PERM; // perms 5..7 (3)
const ROW_IN1_NOTE: usize = 8 * ROWS_PER_PERM; // perms 8..10 (3)
const ROW_OUT0_NOTE: usize = 11 * ROWS_PER_PERM; // perms 11..13 (3)
const ROW_OUT1_NOTE: usize = 14 * ROWS_PER_PERM; // perms 14..15 (2)
const ROW_OPRET: usize = 16 * ROWS_PER_PERM; // perms 16..21 (6)

// Preprocessed call selector columns (appended after PREP_BASE_WIDTH = 21):
const PREP_START_PREIMAGE: usize = PREP_BASE_WIDTH;
const PREP_END_PREIMAGE: usize = PREP_BASE_WIDTH + 1;

const PREP_START_POLICY: usize = PREP_BASE_WIDTH + 2;
const PREP_ABSORB_POLICY: usize = PREP_BASE_WIDTH + 3;
const PREP_END_POLICY: usize = PREP_BASE_WIDTH + 4;

const PREP_START_IN0_SEAL: usize = PREP_BASE_WIDTH + 5;
const PREP_END_IN0_SEAL: usize = PREP_BASE_WIDTH + 6;
const PREP_START_IN1_SEAL: usize = PREP_BASE_WIDTH + 7;
const PREP_END_IN1_SEAL: usize = PREP_BASE_WIDTH + 8;

const PREP_START_IN0_NOTE: usize = PREP_BASE_WIDTH + 9;
const PREP_ABSORB_IN0_SEAL: usize = PREP_BASE_WIDTH + 10;
const PREP_ABSORB_IN0_POL: usize = PREP_BASE_WIDTH + 11;
const PREP_END_IN0_NOTE: usize = PREP_BASE_WIDTH + 12;

const PREP_START_IN1_NOTE: usize = PREP_BASE_WIDTH + 13;
const PREP_ABSORB_IN1_SEAL: usize = PREP_BASE_WIDTH + 14;
const PREP_ABSORB_IN1_POL: usize = PREP_BASE_WIDTH + 15;
const PREP_END_IN1_NOTE: usize = PREP_BASE_WIDTH + 16;

const PREP_START_OUT0_NOTE: usize = PREP_BASE_WIDTH + 17;
const PREP_ABSORB_OUT0_SEAL: usize = PREP_BASE_WIDTH + 18;
const PREP_ABSORB_OUT0_POL: usize = PREP_BASE_WIDTH + 19;
const PREP_END_OUT0_NOTE: usize = PREP_BASE_WIDTH + 20;

const PREP_START_OUT1_NOTE: usize = PREP_BASE_WIDTH + 21;
const PREP_ABSORB_OUT1_SEAL: usize = PREP_BASE_WIDTH + 22;
const PREP_END_OUT1_NOTE: usize = PREP_BASE_WIDTH + 23;

const PREP_START_OPRET: usize = PREP_BASE_WIDTH + 24;
const PREP_ABSORB_OPRET_META: usize = PREP_BASE_WIDTH + 25;
const PREP_ABSORB_OPRET_IN0: usize = PREP_BASE_WIDTH + 26;
const PREP_ABSORB_OPRET_IN1: usize = PREP_BASE_WIDTH + 27;
const PREP_ABSORB_OPRET_OUT0: usize = PREP_BASE_WIDTH + 28;
const PREP_ABSORB_OPRET_OUT1: usize = PREP_BASE_WIDTH + 29;
const PREP_END_OPRET: usize = PREP_BASE_WIDTH + 30;

pub const POLICY_PREP_WIDTH: usize = PREP_BASE_WIDTH + 31; // 52

// ============================================================================
// Witness & Instance Structs
// ============================================================================

/// Mode-specific policy parameters & satisfaction witness for `PolicyAir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyModeWitness {
    /// Cliff + linear vesting covenant (`mode = 0`).
    /// `out0` is the locked vesting continuation note carrying the identical `(grant_id, cliff, end)`.
    Vesting {
        grant_id: [Kb; 8],
        cliff_height: u64,
        end_height: u64,
    },
    /// HTLC covenant (`mode = 1`): either claim with `Some(preimage)` or refund (`None`) after `timeout_height`.
    Htlc {
        hashlock: [Kb; 8],
        timeout_height: u64,
        claim_preimage: Option<[Kb; 8]>,
    },
}

/// Complete witness for a `PolicyAir` step (Cliff Vesting or HTLC).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyWitness {
    pub asset_id: [Kb; 8],
    pub block_height: u64,
    pub in0: crate::transfer::TransferInputNote,
    pub in1: Option<crate::transfer::TransferInputNote>,
    /// In Vesting mode (`mode = 0`), `out0` is the locked vesting continuation output.
    /// In HTLC mode (`mode = 1`), `out0` is an unconditional output.
    pub out0: Option<crate::transfer::TransferOutputNote>,
    /// Unconditional claimed/change output.
    pub out1: Option<crate::transfer::TransferOutputNote>,
    pub burn: u64,
    pub policy: PolicyModeWitness,
}

/// Generated `PolicyAir` instance (trace + public inputs + packed 32-byte `OP_RETURN`).
#[derive(Clone, Debug)]
pub struct PolicyInstance {
    pub trace: TraceMatrix,
    pub public_values: Vec<Kb>,
    pub policy_hash: [Kb; 8],
    pub opret_root: [Kb; 8],
    pub opret_bytes: Hash32,
}

/// Cliff Vesting + HTLC policy step AIR over KoalaBear Poseidon2-16.
#[derive(Clone, Copy, Debug, Default)]
pub struct PolicyAir;

/// Compute exact base-256 product bytes and carries for `a * b + add_rem` (`a, b, add_rem < 2^64`).
fn compute_u64_mul_add_base256(a: u64, b: u64, add_rem: u64) -> ([Kb; 16], [Kb; 15]) {
    let ab = u64_to_u8_limbs(a);
    let bb = u64_to_u8_limbs(b);
    let rb = u64_to_u8_limbs(add_rem);
    let mut prod = [Kb::ZERO; 16];
    let mut carries = [Kb::ZERO; 15];
    let mut carry: u64 = 0;
    for k in 0..16 {
        let mut acc = carry;
        for i in 0..8 {
            if k >= i && k - i < 8 {
                let j = k - i;
                acc += (ab[i].as_u32() as u64) * (bb[j].as_u32() as u64);
            }
        }
        if k < 8 {
            acc += rb[k].as_u32() as u64;
        }
        prod[k] = Kb::from_u64(acc & 0xff);
        carry = acc >> 8;
        if k < 15 {
            carries[k] = Kb::from_u64(carry);
        } else {
            debug_assert_eq!(carry, 0);
        }
    }
    (prod, carries)
}

impl PolicyAir {
    /// Generate an honest `PolicyAir` trace & public inputs from `PolicyWitness`.
    pub fn build_trace(witness: &PolicyWitness) -> Result<PolicyInstance, &'static str> {
        if witness.in0.amount == 0 {
            return Err("in0 amount must be > 0");
        }
        let in1_active = witness.in1.is_some();
        let out0_active = witness.out0.is_some();
        let out1_active = witness.out1.is_some();

        let in1_amount = witness.in1.as_ref().map_or(0, |n| n.amount);
        let out0_amount = witness.out0.as_ref().map_or(0, |n| n.amount);
        let out1_amount = witness.out1.as_ref().map_or(0, |n| n.amount);

        if in1_active && in1_amount == 0 {
            return Err("active in1 amount must be > 0");
        }
        if out0_active && out0_amount == 0 {
            return Err("active out0 amount must be > 0");
        }
        if out1_active && out1_amount == 0 {
            return Err("active out1 amount must be > 0");
        }

        let total_in = witness
            .in0
            .amount
            .checked_add(in1_amount)
            .ok_or("policy total_in overflowed u64")?;

        let (sum_limbs, cin, cout) = compute_conservation_witness(
            witness.in0.amount,
            in1_amount,
            out0_amount,
            out1_amount,
            witness.burn,
        )
        .ok_or("policy conservation violated: in0 + in1 != out0 + out1 + burn")?;
        debug_assert_eq!(cin[3], Kb::ZERO);
        debug_assert_eq!(cout[3], Kb::ZERO);

        let in0_vout = u32_to_u16_limbs(witness.in0.vout);
        let in_seal0 = poseidon2_seal(witness.in0.txid, in0_vout, witness.in0.blinding);
        let (in1_txid, in1_vout, in1_blinding, in1_nonce, in_seal1) = match &witness.in1 {
            Some(n) => {
                let v = u32_to_u16_limbs(n.vout);
                let s = poseidon2_seal(n.txid, v, n.blinding);
                (n.txid, v, n.blinding, n.nonce, s)
            }
            None => (
                [Kb::ZERO; 8],
                [Kb::ZERO; 2],
                [Kb::ZERO; 4],
                [Kb::ZERO; 3],
                [Kb::ZERO; 8],
            ),
        };
        let (seal_eq, seal_diff_inv, seal_neq_inv) =
            compute_digest_neq_witness(in1_active, &in_seal0, &in_seal1)
                .ok_or("duplicate input seals: in_seal0 == in_seal1")?;

        let (out0_seal, out0_nonce) = match &witness.out0 {
            Some(n) => (n.owner_seal, n.nonce),
            None => ([Kb::ZERO; 8], [Kb::ZERO; 3]),
        };
        let (out1_seal, out1_nonce) = match &witness.out1 {
            Some(n) => (n.owner_seal, n.nonce),
            None => ([Kb::ZERO; 8], [Kb::ZERO; 3]),
        };

        let in0_limbs = u64_to_u16_limbs(witness.in0.amount);
        let in1_limbs = u64_to_u16_limbs(in1_amount);
        let out0_limbs = u64_to_u16_limbs(out0_amount);
        let out1_limbs = u64_to_u16_limbs(out1_amount);
        let burn_limbs = u64_to_u16_limbs(witness.burn);
        let height_limbs = u64_to_u16_limbs(witness.block_height);
        let total_b = u64_to_u8_limbs(total_in);

        let in0_inv_sum = (in0_limbs[0] + in0_limbs[1] + in0_limbs[2] + in0_limbs[3])
            .inv()
            .unwrap();
        let in1_inv_sum = if in1_active {
            (in1_limbs[0] + in1_limbs[1] + in1_limbs[2] + in1_limbs[3])
                .inv()
                .unwrap()
        } else {
            Kb::ZERO
        };
        let out0_inv_sum = if out0_active {
            (out0_limbs[0] + out0_limbs[1] + out0_limbs[2] + out0_limbs[3])
                .inv()
                .unwrap()
        } else {
            Kb::ZERO
        };
        let out1_inv_sum = if out1_active {
            (out1_limbs[0] + out1_limbs[1] + out1_limbs[2] + out1_limbs[3])
                .inv()
                .unwrap()
        } else {
            Kb::ZERO
        };

        // Mode-specific witness fields (all inactive mode fields canonically zeroed!)
        let mode: Kb;
        let mut before_cliff = Kb::ZERO;
        let mut in_linear = Kb::ZERO;
        let mut after_end = Kb::ZERO;
        let mut is_claim = Kb::ZERO;
        let mut is_refund = Kb::ZERO;

        let mut grant_id = [Kb::ZERO; 8];
        let mut cliff_limbs = [Kb::ZERO; 4];
        let mut end_limbs = [Kb::ZERO; 4];

        let mut hashlock = [Kb::ZERO; 8];
        let mut timeout_limbs = [Kb::ZERO; 4];
        let mut preimage = [Kb::ZERO; 8];

        let mut diff_timeout = [Kb::ZERO; 4];
        let mut c_timeout = [Kb::ZERO; 3];

        let mut diff_cliff = [Kb::ZERO; 4];
        let mut c_cliff = [Kb::ZERO; 3];

        let mut diff_end = [Kb::ZERO; 4];
        let mut c_end = [Kb::ZERO; 3];

        let mut req_unvested_limbs = [Kb::ZERO; 4];
        let mut excess_locked_limbs = [Kb::ZERO; 4];
        let mut c_lock = [Kb::ZERO; 3];

        let mut elapsed_limbs = [Kb::ZERO; 4];
        let mut rem_blocks_limbs = [Kb::ZERO; 4];
        let mut dur_limbs = [Kb::ZERO; 4];
        let mut vested_limbs = [Kb::ZERO; 4];
        let mut rem_limbs = [Kb::ZERO; 4];
        let mut diff_rem_limbs = [Kb::ZERO; 4];

        let mut c_elapsed = [Kb::ZERO; 3];
        let mut c_rem_blocks = [Kb::ZERO; 3];
        let mut c_duration = [Kb::ZERO; 3];
        let mut c_rem_lt = [Kb::ZERO; 3];
        let mut c_unvested = [Kb::ZERO; 3];

        let mut elapsed_b = [Kb::ZERO; 8];
        let mut vested_b = [Kb::ZERO; 8];
        let mut dur_b = [Kb::ZERO; 8];
        let mut rem_b = [Kb::ZERO; 8];
        let mut prod_b = [Kb::ZERO; 16];
        let mut mul_carry_l = [Kb::ZERO; 15];
        let mut mul_carry_r = [Kb::ZERO; 15];
        let mut schedule_span_limbs = [Kb::ZERO; 4];
        let mut c_schedule_span = [Kb::ZERO; 3];

        let policy_hash: [Kb; 8];

        match &witness.policy {
            PolicyModeWitness::Vesting {
                grant_id: gid,
                cliff_height,
                end_height,
            } => {
                let schedule_span = end_height
                    .checked_sub(*cliff_height)
                    .ok_or("vesting schedule invalid: cliff_height > end_height")?;
                let (chk_span, cs) = compute_u64_add_carries(*cliff_height, schedule_span, 0)
                    .ok_or("schedule_span carry failed")?;
                debug_assert_eq!(chk_span, *end_height);
                schedule_span_limbs = u64_to_u16_limbs(schedule_span);
                c_schedule_span = cs;

                mode = Kb::ZERO;
                grant_id = *gid;
                cliff_limbs = u64_to_u16_limbs(*cliff_height);
                end_limbs = u64_to_u16_limbs(*end_height);
                policy_hash = poseidon2_vesting_policy(grant_id, cliff_limbs, end_limbs);

                let required_unvested: u64 = if witness.block_height < *cliff_height {
                    before_cliff = Kb::ONE;
                    let dc = *cliff_height - witness.block_height - 1;
                    let (chk, c) = compute_u64_add_carries(witness.block_height, dc, 1)
                        .ok_or("before_cliff diff failed")?;
                    debug_assert_eq!(chk, *cliff_height);
                    diff_cliff = u64_to_u16_limbs(dc);
                    c_cliff = c;
                    total_in
                } else if witness.block_height >= *end_height {
                    after_end = Kb::ONE;
                    let de = witness.block_height - *end_height;
                    let (chk, c) = compute_u64_add_carries(*end_height, de, 0)
                        .ok_or("after_end diff failed")?;
                    debug_assert_eq!(chk, witness.block_height);
                    diff_end = u64_to_u16_limbs(de);
                    c_end = c;
                    0
                } else {
                    in_linear = Kb::ONE;
                    let elapsed = witness.block_height - *cliff_height;
                    let rem_blocks = *end_height - witness.block_height - 1;
                    let duration = *end_height - *cliff_height;
                    debug_assert!(duration > 0);
                    debug_assert_eq!(elapsed + 1 + rem_blocks, duration);

                    let (_, ce) = compute_u64_add_carries(*cliff_height, elapsed, 0)
                        .ok_or("elapsed carry failed")?;
                    let (_, crb) = compute_u64_add_carries(witness.block_height, rem_blocks, 1)
                        .ok_or("rem_blocks carry failed")?;
                    let (_, cd) = compute_u64_add_carries(elapsed, rem_blocks, 1)
                        .ok_or("duration carry failed")?;

                    let num = (total_in as u128) * (elapsed as u128);
                    let den = duration as u128;
                    let vested = (num / den) as u64;
                    let rem = (num % den) as u64;
                    let diff_rem = duration - rem - 1;
                    let req = total_in - vested;

                    let (_, crlt) = compute_u64_add_carries(rem, diff_rem, 1)
                        .ok_or("rem < duration carry failed")?;
                    let (_, cu) = compute_u64_add_carries(req, vested, 0)
                        .ok_or("unvested + vested carry failed")?;

                    let (pl, cl) = compute_u64_mul_add_base256(total_in, elapsed, 0);
                    let (pr, cr) = compute_u64_mul_add_base256(vested, duration, rem);
                    debug_assert_eq!(pl, pr);

                    elapsed_limbs = u64_to_u16_limbs(elapsed);
                    rem_blocks_limbs = u64_to_u16_limbs(rem_blocks);
                    dur_limbs = u64_to_u16_limbs(duration);
                    vested_limbs = u64_to_u16_limbs(vested);
                    rem_limbs = u64_to_u16_limbs(rem);
                    diff_rem_limbs = u64_to_u16_limbs(diff_rem);

                    c_elapsed = ce;
                    c_rem_blocks = crb;
                    c_duration = cd;
                    c_rem_lt = crlt;
                    c_unvested = cu;

                    elapsed_b = u64_to_u8_limbs(elapsed);
                    vested_b = u64_to_u8_limbs(vested);
                    dur_b = u64_to_u8_limbs(duration);
                    rem_b = u64_to_u8_limbs(rem);
                    prod_b = pl;
                    mul_carry_l = cl;
                    mul_carry_r = cr;
                    req
                };

                if out0_amount < required_unvested {
                    return Err("vesting underlocked: out0_amount < required_unvested");
                }
                let excess = out0_amount - required_unvested;
                let (_, cl) = compute_u64_add_carries(required_unvested, excess, 0)
                    .ok_or("lock carry failed")?;
                req_unvested_limbs = u64_to_u16_limbs(required_unvested);
                excess_locked_limbs = u64_to_u16_limbs(excess);
                c_lock = cl;
            }
            PolicyModeWitness::Htlc {
                hashlock: hl,
                timeout_height,
                claim_preimage,
            } => {
                mode = Kb::ONE;
                hashlock = *hl;
                timeout_limbs = u64_to_u16_limbs(*timeout_height);
                policy_hash = poseidon2_htlc_policy(hashlock, timeout_limbs);

                match claim_preimage {
                    Some(pre) => {
                        let computed = poseidon2_htlc_preimage(*pre);
                        if computed != hashlock {
                            return Err("HTLC claim preimage does not match hashlock");
                        }
                        is_claim = Kb::ONE;
                        preimage = *pre;
                    }
                    None => {
                        if witness.block_height < *timeout_height {
                            return Err("HTLC refund attempted before timeout_height");
                        }
                        is_refund = Kb::ONE;
                        let dt = witness.block_height - *timeout_height;
                        let (_, ct) = compute_u64_add_carries(*timeout_height, dt, 0)
                            .ok_or("timeout diff carry failed")?;
                        diff_timeout = u64_to_u16_limbs(dt);
                        c_timeout = ct;
                    }
                }
            }
        }

        // Compute note commitments and OP_RETURN root.
        let in0_note_comm = poseidon2_policy_note(
            witness.asset_id,
            in0_limbs,
            in_seal0,
            witness.in0.nonce,
            policy_hash,
        );
        let in1_note_comm = poseidon2_policy_note(
            witness.asset_id,
            in1_limbs,
            in_seal1,
            in1_nonce,
            policy_hash,
        );
        let out0_policy_hash = if mode.is_zero() {
            policy_hash
        } else {
            [Kb::ZERO; 8]
        };
        let out0_note_comm = poseidon2_policy_note(
            witness.asset_id,
            out0_limbs,
            out0_seal,
            out0_nonce,
            out0_policy_hash,
        );
        let out1_note_comm = poseidon2_note(witness.asset_id, out1_limbs, out1_seal, out1_nonce);

        let flags = Kb::new(
            (in1_active as u32)
                | ((out0_active as u32) << 1)
                | ((out1_active as u32) << 2)
                | ((is_claim == Kb::ONE) as u32) << 3,
        );
        let opret_cap = [
            Kb::new(AIR_DOMAIN_OPRET),
            Kb::new(STEP_TAG_POLICY),
            mode,
            flags,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
        ];
        let meta_block = [
            burn_limbs[0],
            burn_limbs[1],
            burn_limbs[2],
            burn_limbs[3],
            height_limbs[0],
            height_limbs[1],
            height_limbs[2],
            height_limbs[3],
        ];
        let opret_root = poseidon2_sponge_blocks(
            &[
                witness.asset_id,
                meta_block,
                in0_note_comm,
                in1_note_comm,
                out0_note_comm,
                out1_note_comm,
            ],
            opret_cap,
        );
        let opret_bytes = digest_to_opret_bytes(opret_root);

        // Populate witness columns across all active rows `0..POLICY_ACTIVE_ROWS`.
        let mut trace = TraceMatrix::zeros(POLICY_HEIGHT, POLICY_MAIN_WIDTH);
        for row in 0..POLICY_ACTIVE_ROWS {
            let r = trace.row_mut(row);
            r[COL_IN0_TXID..COL_IN0_TXID + 8].copy_from_slice(&witness.in0.txid);
            r[COL_IN0_VOUT..COL_IN0_VOUT + 2].copy_from_slice(&in0_vout);
            r[COL_IN0_BLINDING..COL_IN0_BLINDING + 4].copy_from_slice(&witness.in0.blinding);
            r[COL_IN0_NONCE..COL_IN0_NONCE + 3].copy_from_slice(&witness.in0.nonce);

            r[COL_IN1_TXID..COL_IN1_TXID + 8].copy_from_slice(&in1_txid);
            r[COL_IN1_VOUT..COL_IN1_VOUT + 2].copy_from_slice(&in1_vout);
            r[COL_IN1_BLINDING..COL_IN1_BLINDING + 4].copy_from_slice(&in1_blinding);
            r[COL_IN1_NONCE..COL_IN1_NONCE + 3].copy_from_slice(&in1_nonce);

            r[COL_OUT0_SEAL..COL_OUT0_SEAL + 8].copy_from_slice(&out0_seal);
            r[COL_OUT0_NONCE..COL_OUT0_NONCE + 3].copy_from_slice(&out0_nonce);
            r[COL_OUT1_SEAL..COL_OUT1_SEAL + 8].copy_from_slice(&out1_seal);
            r[COL_OUT1_NONCE..COL_OUT1_NONCE + 3].copy_from_slice(&out1_nonce);

            r[COL_IN0_LIMBS..COL_IN0_LIMBS + 4].copy_from_slice(&in0_limbs);
            r[COL_IN1_LIMBS..COL_IN1_LIMBS + 4].copy_from_slice(&in1_limbs);
            r[COL_OUT0_LIMBS..COL_OUT0_LIMBS + 4].copy_from_slice(&out0_limbs);
            r[COL_OUT1_LIMBS..COL_OUT1_LIMBS + 4].copy_from_slice(&out1_limbs);
            r[COL_SUM_LIMBS..COL_SUM_LIMBS + 4].copy_from_slice(&sum_limbs);

            r[COL_IN1_ACTIVE] = Kb::new(in1_active as u32);
            r[COL_OUT0_ACTIVE] = Kb::new(out0_active as u32);
            r[COL_OUT1_ACTIVE] = Kb::new(out1_active as u32);

            r[COL_CIN..COL_CIN + 4].copy_from_slice(&cin);
            r[COL_COUT..COL_COUT + 4].copy_from_slice(&cout);

            r[COL_IN0_INV_SUM] = in0_inv_sum;
            r[COL_IN1_INV_SUM] = in1_inv_sum;
            r[COL_OUT0_INV_SUM] = out0_inv_sum;
            r[COL_OUT1_INV_SUM] = out1_inv_sum;

            r[COL_SEAL_EQ..COL_SEAL_EQ + 8].copy_from_slice(&seal_eq);
            r[COL_SEAL_DIFF_INV..COL_SEAL_DIFF_INV + 8].copy_from_slice(&seal_diff_inv);
            r[COL_SEAL_NEQ_INV] = seal_neq_inv;

            r[COL_POLICY_HASH..COL_POLICY_HASH + 8].copy_from_slice(&policy_hash);
            r[COL_IN0_NOTE_COMM..COL_IN0_NOTE_COMM + 8].copy_from_slice(&in0_note_comm);
            r[COL_IN1_NOTE_COMM..COL_IN1_NOTE_COMM + 8].copy_from_slice(&in1_note_comm);
            r[COL_OUT0_NOTE_COMM..COL_OUT0_NOTE_COMM + 8].copy_from_slice(&out0_note_comm);
            r[COL_OUT1_NOTE_COMM..COL_OUT1_NOTE_COMM + 8].copy_from_slice(&out1_note_comm);

            r[COL_BEFORE_CLIFF] = before_cliff;
            r[COL_IN_LINEAR] = in_linear;
            r[COL_AFTER_END] = after_end;
            r[COL_IS_CLAIM] = is_claim;
            r[COL_IS_REFUND] = is_refund;

            r[COL_GRANT_ID..COL_GRANT_ID + 8].copy_from_slice(&grant_id);
            r[COL_CLIFF_LIMBS..COL_CLIFF_LIMBS + 4].copy_from_slice(&cliff_limbs);
            r[COL_END_LIMBS..COL_END_LIMBS + 4].copy_from_slice(&end_limbs);

            r[COL_HASHLOCK..COL_HASHLOCK + 8].copy_from_slice(&hashlock);
            r[COL_TIMEOUT_LIMBS..COL_TIMEOUT_LIMBS + 4].copy_from_slice(&timeout_limbs);
            r[COL_PREIMAGE..COL_PREIMAGE + 8].copy_from_slice(&preimage);

            r[COL_DIFF_TIMEOUT..COL_DIFF_TIMEOUT + 4].copy_from_slice(&diff_timeout);
            r[COL_C_TIMEOUT..COL_C_TIMEOUT + 3].copy_from_slice(&c_timeout);

            r[COL_DIFF_CLIFF..COL_DIFF_CLIFF + 4].copy_from_slice(&diff_cliff);
            r[COL_C_CLIFF..COL_C_CLIFF + 3].copy_from_slice(&c_cliff);

            r[COL_DIFF_END..COL_DIFF_END + 4].copy_from_slice(&diff_end);
            r[COL_C_END..COL_C_END + 3].copy_from_slice(&c_end);

            r[COL_REQ_UNVESTED..COL_REQ_UNVESTED + 4].copy_from_slice(&req_unvested_limbs);
            r[COL_EXCESS_LOCKED..COL_EXCESS_LOCKED + 4].copy_from_slice(&excess_locked_limbs);
            r[COL_C_LOCK..COL_C_LOCK + 3].copy_from_slice(&c_lock);

            r[COL_ELAPSED..COL_ELAPSED + 4].copy_from_slice(&elapsed_limbs);
            r[COL_REM_BLOCKS..COL_REM_BLOCKS + 4].copy_from_slice(&rem_blocks_limbs);
            r[COL_DURATION..COL_DURATION + 4].copy_from_slice(&dur_limbs);
            r[COL_VESTED..COL_VESTED + 4].copy_from_slice(&vested_limbs);
            r[COL_REM..COL_REM + 4].copy_from_slice(&rem_limbs);
            r[COL_DIFF_REM..COL_DIFF_REM + 4].copy_from_slice(&diff_rem_limbs);

            r[COL_C_ELAPSED..COL_C_ELAPSED + 3].copy_from_slice(&c_elapsed);
            r[COL_C_REM_BLOCKS..COL_C_REM_BLOCKS + 3].copy_from_slice(&c_rem_blocks);
            r[COL_C_DURATION..COL_C_DURATION + 3].copy_from_slice(&c_duration);
            r[COL_C_REM_LT..COL_C_REM_LT + 3].copy_from_slice(&c_rem_lt);
            r[COL_C_UNVESTED..COL_C_UNVESTED + 3].copy_from_slice(&c_unvested);

            r[COL_TOTAL_B..COL_TOTAL_B + 8].copy_from_slice(&total_b);
            r[COL_ELAPSED_B..COL_ELAPSED_B + 8].copy_from_slice(&elapsed_b);
            r[COL_VESTED_B..COL_VESTED_B + 8].copy_from_slice(&vested_b);
            r[COL_DUR_B..COL_DUR_B + 8].copy_from_slice(&dur_b);
            r[COL_REM_B..COL_REM_B + 8].copy_from_slice(&rem_b);
            r[COL_PROD_B..COL_PROD_B + 16].copy_from_slice(&prod_b);
            r[COL_MUL_CARRY_L..COL_MUL_CARRY_L + 15].copy_from_slice(&mul_carry_l);
            r[COL_MUL_CARRY_R..COL_MUL_CARRY_R + 15].copy_from_slice(&mul_carry_r);
            r[COL_SCHEDULE_SPAN..COL_SCHEDULE_SPAN + 4].copy_from_slice(&schedule_span_limbs);
            r[COL_C_SCHEDULE_SPAN..COL_C_SCHEDULE_SPAN + 3].copy_from_slice(&c_schedule_span);
        }

        // Populate all 22 Poseidon2-16 permutations into columns `0..16`.
        // Call 0: HTLC preimage hash
        let mut s_pre = [Kb::ZERO; 16];
        s_pre[0] = Kb::new(AIR_DOMAIN_HTLC_PREIMAGE);
        s_pre[1..9].copy_from_slice(&preimage);
        let _ = fill_poseidon2_perm_rows(&mut trace, ROW_PREIMAGE, COL_P2_STATE, s_pre);

        // Call 1: Policy hash (mode-dispatched 2-perm sponge)
        let (pol_block0, pol_block1, pol_dom) = if mode.is_zero() {
            let b1 = [
                cliff_limbs[0],
                cliff_limbs[1],
                cliff_limbs[2],
                cliff_limbs[3],
                end_limbs[0],
                end_limbs[1],
                end_limbs[2],
                end_limbs[3],
            ];
            (grant_id, b1, Kb::new(AIR_DOMAIN_VESTING_POLICY))
        } else {
            let b1 = [
                timeout_limbs[0],
                timeout_limbs[1],
                timeout_limbs[2],
                timeout_limbs[3],
                Kb::ZERO,
                Kb::ZERO,
                Kb::ZERO,
                Kb::ZERO,
            ];
            (hashlock, b1, Kb::new(AIR_DOMAIN_HTLC_POLICY))
        };
        let pol_cap = [
            pol_dom,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_POLICY_HASH,
            COL_P2_STATE,
            &[pol_block0, pol_block1],
            pol_cap,
        );
        debug_assert_eq!(d, policy_hash);

        // Calls 2 & 3: Input seals
        let mut s_in0 = [Kb::ZERO; 16];
        s_in0[0] = Kb::new(AIR_DOMAIN_SEAL);
        s_in0[1..9].copy_from_slice(&witness.in0.txid);
        s_in0[9..11].copy_from_slice(&in0_vout);
        s_in0[11] = Kb::new(COIN_KIND_PQ_TAG);
        s_in0[12..16].copy_from_slice(&witness.in0.blinding);
        let _ = fill_poseidon2_perm_rows(&mut trace, ROW_IN0_SEAL, COL_P2_STATE, s_in0);

        let mut s_in1 = [Kb::ZERO; 16];
        s_in1[0] = Kb::new(AIR_DOMAIN_SEAL);
        s_in1[1..9].copy_from_slice(&in1_txid);
        s_in1[9..11].copy_from_slice(&in1_vout);
        s_in1[11] = Kb::new(COIN_KIND_PQ_TAG);
        s_in1[12..16].copy_from_slice(&in1_blinding);
        let _ = fill_poseidon2_perm_rows(&mut trace, ROW_IN1_SEAL, COL_P2_STATE, s_in1);

        // Calls 4..7: Note commitments
        let cap_in0 = [
            Kb::new(AIR_DOMAIN_NOTE),
            in0_limbs[0],
            in0_limbs[1],
            in0_limbs[2],
            in0_limbs[3],
            witness.in0.nonce[0],
            witness.in0.nonce[1],
            witness.in0.nonce[2],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_IN0_NOTE,
            COL_P2_STATE,
            &[witness.asset_id, in_seal0, policy_hash],
            cap_in0,
        );
        debug_assert_eq!(d, in0_note_comm);

        let cap_in1 = [
            Kb::new(AIR_DOMAIN_NOTE),
            in1_limbs[0],
            in1_limbs[1],
            in1_limbs[2],
            in1_limbs[3],
            in1_nonce[0],
            in1_nonce[1],
            in1_nonce[2],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_IN1_NOTE,
            COL_P2_STATE,
            &[witness.asset_id, in_seal1, policy_hash],
            cap_in1,
        );
        debug_assert_eq!(d, in1_note_comm);

        let cap_out0 = [
            Kb::new(AIR_DOMAIN_NOTE),
            out0_limbs[0],
            out0_limbs[1],
            out0_limbs[2],
            out0_limbs[3],
            out0_nonce[0],
            out0_nonce[1],
            out0_nonce[2],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OUT0_NOTE,
            COL_P2_STATE,
            &[witness.asset_id, out0_seal, out0_policy_hash],
            cap_out0,
        );
        debug_assert_eq!(d, out0_note_comm);

        let cap_out1 = [
            Kb::new(AIR_DOMAIN_NOTE),
            out1_limbs[0],
            out1_limbs[1],
            out1_limbs[2],
            out1_limbs[3],
            out1_nonce[0],
            out1_nonce[1],
            out1_nonce[2],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OUT1_NOTE,
            COL_P2_STATE,
            &[witness.asset_id, out1_seal],
            cap_out1,
        );
        debug_assert_eq!(d, out1_note_comm);

        // Call 8: OP_RETURN root 6-perm sponge
        let (d, end_row) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OPRET,
            COL_P2_STATE,
            &[
                witness.asset_id,
                meta_block,
                in0_note_comm,
                in1_note_comm,
                out0_note_comm,
                out1_note_comm,
            ],
            opret_cap,
        );
        debug_assert_eq!(d, opret_root);
        debug_assert_eq!(end_row, POLICY_ACTIVE_ROWS);

        let mut public_values = Vec::with_capacity(POLICY_NUM_PUBLIC);
        public_values.extend_from_slice(&witness.asset_id);
        public_values.extend_from_slice(&opret_root);
        public_values.extend_from_slice(&in_seal0);
        public_values.extend_from_slice(&in_seal1);
        public_values.extend_from_slice(&burn_limbs);
        public_values.extend_from_slice(&height_limbs);
        public_values.push(mode);

        Ok(PolicyInstance {
            trace,
            public_values,
            policy_hash,
            opret_root,
            opret_bytes,
        })
    }
}

impl StepAir for PolicyAir {
    fn name(&self) -> &'static str {
        "PolicyAir"
    }
    fn height(&self) -> usize {
        POLICY_HEIGHT
    }
    fn num_main_cols(&self) -> usize {
        POLICY_MAIN_WIDTH
    }
    fn num_prep_cols(&self) -> usize {
        POLICY_PREP_WIDTH
    }
    fn num_public_values(&self) -> usize {
        POLICY_NUM_PUBLIC
    }

    fn preprocessed_trace(&self) -> TraceMatrix {
        let mut prep = TraceMatrix::zeros(POLICY_HEIGHT, POLICY_PREP_WIDTH);
        fill_base_prep_schedule(&mut prep, POLICY_NUM_PERMS);

        prep.set(ROW_PREIMAGE, PREP_START_PREIMAGE, Kb::ONE);
        prep.set(ROW_PREIMAGE + ROWS_PER_PERM - 1, PREP_END_PREIMAGE, Kb::ONE);

        prep.set(ROW_POLICY_HASH, PREP_START_POLICY, Kb::ONE);
        prep.set(ROW_POLICY_HASH + ROWS_PER_PERM - 1, PREP_ABSORB_POLICY, Kb::ONE);
        prep.set(ROW_POLICY_HASH + 2 * ROWS_PER_PERM - 1, PREP_END_POLICY, Kb::ONE);

        prep.set(ROW_IN0_SEAL, PREP_START_IN0_SEAL, Kb::ONE);
        prep.set(ROW_IN0_SEAL + ROWS_PER_PERM - 1, PREP_END_IN0_SEAL, Kb::ONE);

        prep.set(ROW_IN1_SEAL, PREP_START_IN1_SEAL, Kb::ONE);
        prep.set(ROW_IN1_SEAL + ROWS_PER_PERM - 1, PREP_END_IN1_SEAL, Kb::ONE);

        prep.set(ROW_IN0_NOTE, PREP_START_IN0_NOTE, Kb::ONE);
        prep.set(ROW_IN0_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_IN0_SEAL, Kb::ONE);
        prep.set(ROW_IN0_NOTE + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_IN0_POL, Kb::ONE);
        prep.set(ROW_IN0_NOTE + 3 * ROWS_PER_PERM - 1, PREP_END_IN0_NOTE, Kb::ONE);

        prep.set(ROW_IN1_NOTE, PREP_START_IN1_NOTE, Kb::ONE);
        prep.set(ROW_IN1_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_IN1_SEAL, Kb::ONE);
        prep.set(ROW_IN1_NOTE + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_IN1_POL, Kb::ONE);
        prep.set(ROW_IN1_NOTE + 3 * ROWS_PER_PERM - 1, PREP_END_IN1_NOTE, Kb::ONE);

        prep.set(ROW_OUT0_NOTE, PREP_START_OUT0_NOTE, Kb::ONE);
        prep.set(ROW_OUT0_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_OUT0_SEAL, Kb::ONE);
        prep.set(ROW_OUT0_NOTE + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_OUT0_POL, Kb::ONE);
        prep.set(ROW_OUT0_NOTE + 3 * ROWS_PER_PERM - 1, PREP_END_OUT0_NOTE, Kb::ONE);

        prep.set(ROW_OUT1_NOTE, PREP_START_OUT1_NOTE, Kb::ONE);
        prep.set(ROW_OUT1_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_OUT1_SEAL, Kb::ONE);
        prep.set(ROW_OUT1_NOTE + 2 * ROWS_PER_PERM - 1, PREP_END_OUT1_NOTE, Kb::ONE);

        prep.set(ROW_OPRET, PREP_START_OPRET, Kb::ONE);
        prep.set(ROW_OPRET + ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_META, Kb::ONE);
        prep.set(ROW_OPRET + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_IN0, Kb::ONE);
        prep.set(ROW_OPRET + 3 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_IN1, Kb::ONE);
        prep.set(ROW_OPRET + 4 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_OUT0, Kb::ONE);
        prep.set(ROW_OPRET + 5 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_OUT1, Kb::ONE);
        prep.set(ROW_OPRET + 6 * ROWS_PER_PERM - 1, PREP_END_OPRET, Kb::ONE);

        prep
    }

    fn eval<B: AirBuilder>(&self, builder: &mut B) {
        // 1. Base Poseidon2-16 rounds, witness carries, and padding zeroing.
        assert_base_schedule_constraints(builder, COL_P2_STATE, POLICY_MAIN_WIDTH);

        let is_first = builder.is_first_row();
        let one = B::Expr::one();
        let c256 = B::Expr::from_u32(256);

        // Public inputs (degree 0)
        let asset_id: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(POLICY_PUB_ASSET_ID + j));
        let opret_root: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(POLICY_PUB_OPRET_ROOT + j));
        let in_seal0: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(POLICY_PUB_IN_SEAL0 + j));
        let in_seal1: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(POLICY_PUB_IN_SEAL1 + j));
        let burn_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(POLICY_PUB_BURN_LIMBS + k));
        let height_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(POLICY_PUB_BLOCK_HEIGHT + k));
        let mode = builder.public_value(POLICY_PUB_MODE);
        let not_mode = one.sub(&mode); // degree 0!

        // Boolean mode & mutually exclusive regime selectors
        builder.assert_bool_when("policy_mode_bool", &is_first, &mode);

        let before_cliff = builder.main_local(COL_BEFORE_CLIFF);
        let in_linear = builder.main_local(COL_IN_LINEAR);
        let after_end = builder.main_local(COL_AFTER_END);
        let is_claim = builder.main_local(COL_IS_CLAIM);
        let is_refund = builder.main_local(COL_IS_REFUND);

        builder.assert_bool_when("before_cliff_bool", &is_first, &before_cliff);
        builder.assert_bool_when("in_linear_bool", &is_first, &in_linear);
        builder.assert_bool_when("after_end_bool", &is_first, &after_end);
        builder.assert_bool_when("is_claim_bool", &is_first, &is_claim);
        builder.assert_bool_when("is_refund_bool", &is_first, &is_refund);

        // Vesting regimes sum to (1 - mode); HTLC regimes sum to mode.
        let vest_sum = before_cliff.add(&in_linear).add(&after_end);
        builder.assert_eq_when("vesting_regime_partition", &is_first, &vest_sum, &not_mode);
        let htlc_sum = is_claim.add(&is_refund);
        builder.assert_eq_when("htlc_regime_partition", &is_first, &htlc_sum, &mode);

        // Amounts & conservation
        let in0_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_IN0_LIMBS + k));
        let in1_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_IN1_LIMBS + k));
        let out0_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_OUT0_LIMBS + k));
        let out1_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_OUT1_LIMBS + k));
        let sum_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_SUM_LIMBS + k));

        let in1_active = builder.main_local(COL_IN1_ACTIVE);
        let out0_active = builder.main_local(COL_OUT0_ACTIVE);
        let out1_active = builder.main_local(COL_OUT1_ACTIVE);
        builder.assert_bool_when("in1_active_bool", &is_first, &in1_active);
        builder.assert_bool_when("out0_active_bool", &is_first, &out0_active);
        builder.assert_bool_when("out1_active_bool", &is_first, &out1_active);

        let cin: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_CIN + k));
        let cout: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_COUT + k));

        assert_conservation_2in_2out_burn(
            builder,
            &is_first,
            &in0_limbs,
            &in1_limbs,
            &out0_limbs,
            &out1_limbs,
            &burn_limbs,
            &sum_limbs,
            &cin,
            &cout,
        );
        // Enforce total_in = in0 + in1 < 2^64 (top carry strictly 0) so `sum_limbs` is exact total_in.
        builder.assert_zero_when("policy_total_in_no_overflow", &is_first, cin[3].clone());

        // Positivity & canonical inactive zeroing
        assert_u64_active_nonzero(
            builder,
            "in0_nonzero",
            &is_first,
            &one,
            &in0_limbs,
            &builder.main_local(COL_IN0_INV_SUM),
        );
        assert_u64_active_nonzero(
            builder,
            "in1_nonzero",
            &is_first,
            &in1_active,
            &in1_limbs,
            &builder.main_local(COL_IN1_INV_SUM),
        );
        assert_u64_active_nonzero(
            builder,
            "out0_nonzero",
            &is_first,
            &out0_active,
            &out0_limbs,
            &builder.main_local(COL_OUT0_INV_SUM),
        );
        assert_u64_active_nonzero(
            builder,
            "out1_nonzero",
            &is_first,
            &out1_active,
            &out1_limbs,
            &builder.main_local(COL_OUT1_INV_SUM),
        );

        let in1_inactive = one.sub(&in1_active);
        for j in 0..8 {
            builder.assert_zero_when("in1_inactive_seal", &is_first, in1_inactive.mul(&in_seal1[j]));
            builder.assert_zero_when(
                "in1_inactive_txid",
                &is_first,
                in1_inactive.mul(&builder.main_local(COL_IN1_TXID + j)),
            );
        }
        for k in 0..2 {
            builder.assert_zero_when(
                "in1_inactive_vout",
                &is_first,
                in1_inactive.mul(&builder.main_local(COL_IN1_VOUT + k)),
            );
        }
        for k in 0..4 {
            builder.assert_zero_when(
                "in1_inactive_blinding",
                &is_first,
                in1_inactive.mul(&builder.main_local(COL_IN1_BLINDING + k)),
            );
        }
        for k in 0..3 {
            builder.assert_zero_when(
                "in1_inactive_nonce",
                &is_first,
                in1_inactive.mul(&builder.main_local(COL_IN1_NONCE + k)),
            );
        }

        let out0_inactive = one.sub(&out0_active);
        for j in 0..8 {
            builder.assert_zero_when(
                "out0_inactive_seal",
                &is_first,
                out0_inactive.mul(&builder.main_local(COL_OUT0_SEAL + j)),
            );
        }
        for k in 0..3 {
            builder.assert_zero_when(
                "out0_inactive_nonce",
                &is_first,
                out0_inactive.mul(&builder.main_local(COL_OUT0_NONCE + k)),
            );
        }

        let out1_inactive = one.sub(&out1_active);
        for j in 0..8 {
            builder.assert_zero_when(
                "out1_inactive_seal",
                &is_first,
                out1_inactive.mul(&builder.main_local(COL_OUT1_SEAL + j)),
            );
        }
        for k in 0..3 {
            builder.assert_zero_when(
                "out1_inactive_nonce",
                &is_first,
                out1_inactive.mul(&builder.main_local(COL_OUT1_NONCE + k)),
            );
        }

        // Distinct input seals (prevents duplicate-input attack in both Vesting & HTLC!)
        let seal_eq: [B::Expr; 8] = core::array::from_fn(|j| builder.main_local(COL_SEAL_EQ + j));
        let seal_diff_inv: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_SEAL_DIFF_INV + j));
        assert_digest_neq_when(
            builder,
            &is_first,
            &in1_active,
            &in_seal0,
            &in_seal1,
            &seal_eq,
            &seal_diff_inv,
            &builder.main_local(COL_SEAL_NEQ_INV),
        );

        // Policy-specific fields
        let grant_id: [B::Expr; 8] = core::array::from_fn(|j| builder.main_local(COL_GRANT_ID + j));
        let cliff_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_CLIFF_LIMBS + k));
        let end_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_END_LIMBS + k));

        let hashlock: [B::Expr; 8] = core::array::from_fn(|j| builder.main_local(COL_HASHLOCK + j));
        let timeout_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_TIMEOUT_LIMBS + k));
        let preimage: [B::Expr; 8] = core::array::from_fn(|j| builder.main_local(COL_PREIMAGE + j));

        let diff_timeout: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_DIFF_TIMEOUT + k));
        let c_timeout: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(COL_C_TIMEOUT + k));

        let diff_cliff: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_DIFF_CLIFF + k));
        let c_cliff: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_CLIFF + k));

        let diff_end: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_DIFF_END + k));
        let c_end: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_END + k));

        let req_unvested: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_REQ_UNVESTED + k));
        let excess_locked: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_EXCESS_LOCKED + k));
        let c_lock: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_LOCK + k));

        let elapsed: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_ELAPSED + k));
        let rem_blocks: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_REM_BLOCKS + k));
        let duration: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_DURATION + k));
        let vested: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_VESTED + k));
        let rem: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_REM + k));
        let diff_rem: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_DIFF_REM + k));

        let c_elapsed: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(COL_C_ELAPSED + k));
        let c_rem_blocks: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(COL_C_REM_BLOCKS + k));
        let c_duration: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(COL_C_DURATION + k));
        let c_rem_lt: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_REM_LT + k));
        let c_unvested: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(COL_C_UNVESTED + k));

        let total_b: [B::Expr; 8] = core::array::from_fn(|k| builder.main_local(COL_TOTAL_B + k));
        let elapsed_b: [B::Expr; 8] =
            core::array::from_fn(|k| builder.main_local(COL_ELAPSED_B + k));
        let vested_b: [B::Expr; 8] = core::array::from_fn(|k| builder.main_local(COL_VESTED_B + k));
        let dur_b: [B::Expr; 8] = core::array::from_fn(|k| builder.main_local(COL_DUR_B + k));
        let rem_b: [B::Expr; 8] = core::array::from_fn(|k| builder.main_local(COL_REM_B + k));
        let prod_b: [B::Expr; 16] = core::array::from_fn(|k| builder.main_local(COL_PROD_B + k));
        let mul_carry_l: [B::Expr; 15] =
            core::array::from_fn(|k| builder.main_local(COL_MUL_CARRY_L + k));
        let mul_carry_r: [B::Expr; 15] =
            core::array::from_fn(|k| builder.main_local(COL_MUL_CARRY_R + k));
        let schedule_span: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_SCHEDULE_SPAN + k));
        let c_schedule_span: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(COL_C_SCHEDULE_SPAN + k));

        // 2. Range checks on the shared `"range_u16"` LogUp bus (all 16-bit limbs + u8 byte limbs).
        for limbs in [
            &in0_limbs,
            &in1_limbs,
            &out0_limbs,
            &out1_limbs,
            &burn_limbs,
            &height_limbs,
            &sum_limbs,
            &cliff_limbs,
            &end_limbs,
            &schedule_span,
            &timeout_limbs,
            &diff_timeout,
            &diff_cliff,
            &diff_end,
            &req_unvested,
            &excess_locked,
            &elapsed,
            &rem_blocks,
            &duration,
            &vested,
            &rem,
            &diff_rem,
        ] {
            for limb in limbs {
                send_u16_range(builder, &is_first, limb);
            }
        }
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN0_VOUT));
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN0_VOUT + 1));
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN1_VOUT));
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN1_VOUT + 1));

        // u8 range checks via `"range_u16"` (`x` and `256*x` both in `[0, 65535]`).
        for bytes in [&total_b, &elapsed_b, &vested_b, &dur_b, &rem_b] {
            for b in bytes {
                send_u8_range(builder, &is_first, b);
            }
        }
        for b in &prod_b {
            send_u8_range(builder, &is_first, b);
        }
        for c in &mul_carry_l {
            send_u16_range(builder, &is_first, c);
        }
        for c in &mul_carry_r {
            send_u16_range(builder, &is_first, c);
        }

        // 3. Mode-exclusive canonical zeroing (eliminates ALL unconstrained cells in inactive modes!).
        let is_first_vest = is_first.mul(&not_mode); // degree 1
        let is_first_htlc = is_first.mul(&mode); // degree 1

        // When mode == 1 (HTLC), zero all vesting-only fields:
        for j in 0..8 {
            builder.assert_zero_when("htlc_zeros_grant", &is_first_htlc, grant_id[j].clone());
        }
        for k in 0..4 {
            builder.assert_zero_when("htlc_zeros_cliff", &is_first_htlc, cliff_limbs[k].clone());
            builder.assert_zero_when("htlc_zeros_end", &is_first_htlc, end_limbs[k].clone());
            builder.assert_zero_when("htlc_zeros_schedule_span", &is_first_htlc, schedule_span[k].clone());
            builder.assert_zero_when("htlc_zeros_req", &is_first_htlc, req_unvested[k].clone());
            builder.assert_zero_when("htlc_zeros_excess", &is_first_htlc, excess_locked[k].clone());
        }
        for k in 0..3 {
            builder.assert_zero_when("htlc_zeros_c_lock", &is_first_htlc, c_lock[k].clone());
            builder.assert_zero_when(
                "htlc_zeros_c_schedule_span",
                &is_first_htlc,
                c_schedule_span[k].clone(),
            );
        }

        // When mode == 0 (Vesting), zero all HTLC-only fields:
        for j in 0..8 {
            builder.assert_zero_when("vest_zeros_hashlock", &is_first_vest, hashlock[j].clone());
        }
        for k in 0..4 {
            builder.assert_zero_when("vest_zeros_timeout", &is_first_vest, timeout_limbs[k].clone());
        }

        // Regime-specific zeroing:
        let not_claim = one.sub(&is_claim);
        for j in 0..8 {
            builder.assert_zero_when("non_claim_zeros_preimage", &is_first, not_claim.mul(&preimage[j]));
        }

        let not_refund = one.sub(&is_refund);
        for k in 0..4 {
            builder.assert_zero_when(
                "non_refund_zeros_diff_timeout",
                &is_first,
                not_refund.mul(&diff_timeout[k]),
            );
        }
        for k in 0..3 {
            builder.assert_zero_when(
                "non_refund_zeros_c_timeout",
                &is_first,
                not_refund.mul(&c_timeout[k]),
            );
        }

        let not_before_cliff = one.sub(&before_cliff);
        for k in 0..4 {
            builder.assert_zero_when(
                "non_before_cliff_zeros_diff",
                &is_first,
                not_before_cliff.mul(&diff_cliff[k]),
            );
        }
        for k in 0..3 {
            builder.assert_zero_when(
                "non_before_cliff_zeros_c",
                &is_first,
                not_before_cliff.mul(&c_cliff[k]),
            );
        }

        let not_after_end = one.sub(&after_end);
        for k in 0..4 {
            builder.assert_zero_when(
                "non_after_end_zeros_diff",
                &is_first,
                not_after_end.mul(&diff_end[k]),
            );
        }
        for k in 0..3 {
            builder.assert_zero_when(
                "non_after_end_zeros_c",
                &is_first,
                not_after_end.mul(&c_end[k]),
            );
        }

        let not_linear = one.sub(&in_linear);
        for limbs in [&elapsed, &rem_blocks, &duration, &vested, &rem, &diff_rem] {
            for x in limbs {
                builder.assert_zero_when("non_linear_zeros_u64", &is_first, not_linear.mul(x));
            }
        }
        for carries in [&c_elapsed, &c_rem_blocks, &c_duration, &c_rem_lt, &c_unvested] {
            for c in carries {
                builder.assert_zero_when("non_linear_zeros_carry", &is_first, not_linear.mul(c));
            }
        }
        for bytes in [&elapsed_b, &vested_b, &dur_b, &rem_b] {
            for b in bytes {
                builder.assert_zero_when("non_linear_zeros_byte", &is_first, not_linear.mul(b));
            }
        }
        for b in &prod_b {
            builder.assert_zero_when("non_linear_zeros_prod", &is_first, not_linear.mul(b));
        }
        for c in &mul_carry_l {
            builder.assert_zero_when("non_linear_zeros_mul_cl", &is_first, not_linear.mul(c));
        }
        for c in &mul_carry_r {
            builder.assert_zero_when("non_linear_zeros_mul_cr", &is_first, not_linear.mul(c));
        }

        // 4. HTLC refund inequality: when is_refund == 1, timeout_height + diff_timeout == block_height.
        let cond_refund = is_first.mul(&is_refund); // degree 2
        assert_u64_add_no_overflow(
            builder,
            "htlc_refund_timeout",
            &cond_refund,
            &timeout_limbs,
            &diff_timeout,
            &height_limbs,
            &c_timeout,
        );

        // 5. Vesting regime arithmetic:
        // 5a. before_cliff: block_height + 1 + diff_cliff == cliff AND req_unvested == total_in
        let cond_before = is_first.mul(&before_cliff); // degree 2
        assert_u64_add_plus_one_no_overflow(
            builder,
            "vest_before_cliff_lt",
            &cond_before,
            &height_limbs,
            &diff_cliff,
            &cliff_limbs,
            &c_cliff,
        );
        for k in 0..4 {
            builder.assert_eq_when(
                "vest_before_cliff_req",
                &cond_before,
                &req_unvested[k],
                &sum_limbs[k],
            );
        }

        // 5b. after_end: end + diff_end == block_height AND req_unvested == 0
        let cond_after = is_first.mul(&after_end); // degree 2
        assert_u64_add_no_overflow(
            builder,
            "vest_after_end_ge",
            &cond_after,
            &end_limbs,
            &diff_end,
            &height_limbs,
            &c_end,
        );
        for k in 0..4 {
            builder.assert_zero_when("vest_after_end_req", &cond_after, req_unvested[k].clone());
        }

        // 5c. in_linear: exact cliff <= height < end and 128-bit Euclidean vesting division
        let cond_linear = is_first.mul(&in_linear); // degree 2
        assert_u64_add_no_overflow(
            builder,
            "vest_linear_elapsed",
            &cond_linear,
            &cliff_limbs,
            &elapsed,
            &height_limbs,
            &c_elapsed,
        );
        assert_u64_add_plus_one_no_overflow(
            builder,
            "vest_linear_rem_blocks",
            &cond_linear,
            &height_limbs,
            &rem_blocks,
            &end_limbs,
            &c_rem_blocks,
        );
        assert_u64_add_plus_one_no_overflow(
            builder,
            "vest_linear_duration",
            &cond_linear,
            &elapsed,
            &rem_blocks,
            &duration,
            &c_duration,
        );
        assert_u64_add_plus_one_no_overflow(
            builder,
            "vest_linear_rem_lt_dur",
            &cond_linear,
            &rem,
            &diff_rem,
            &duration,
            &c_rem_lt,
        );
        assert_u64_add_no_overflow(
            builder,
            "vest_linear_req_plus_vested",
            &cond_linear,
            &req_unvested,
            &vested,
            &sum_limbs,
            &c_unvested,
        );

        // Byte-to-u16 recombination (holds unconditionally on row 0 since inactive bytes & u16s are 0!).
        for k in 0..4 {
            let t_re = total_b[2 * k].add(&c256.mul(&total_b[2 * k + 1]));
            builder.assert_eq_when("byte_recomp_total", &is_first, &sum_limbs[k], &t_re);

            let e_re = elapsed_b[2 * k].add(&c256.mul(&elapsed_b[2 * k + 1]));
            builder.assert_eq_when("byte_recomp_elapsed", &is_first, &elapsed[k], &e_re);

            let v_re = vested_b[2 * k].add(&c256.mul(&vested_b[2 * k + 1]));
            builder.assert_eq_when("byte_recomp_vested", &is_first, &vested[k], &v_re);

            let d_re = dur_b[2 * k].add(&c256.mul(&dur_b[2 * k + 1]));
            builder.assert_eq_when("byte_recomp_dur", &is_first, &duration[k], &d_re);

            let r_re = rem_b[2 * k].add(&c256.mul(&rem_b[2 * k + 1]));
            builder.assert_eq_when("byte_recomp_rem", &is_first, &rem[k], &r_re);
        }

        // Exact 128-bit base-256 multiplication: total_in * elapsed == prod == vested * duration + rem
        // Holds unconditionally on row 0 (when in_linear == 0, all non-total factors/prod/carries are 0 -> 0 == 0!).
        // Max degree: 3 (`is_first * (b_i * b_j)`).
        for k in 0..16 {
            let mut conv_l = B::Expr::zero();
            let mut conv_r = B::Expr::zero();
            for i in 0..8 {
                if k >= i && k - i < 8 {
                    let j = k - i;
                    conv_l = conv_l.add(&total_b[i].mul(&elapsed_b[j]));
                    conv_r = conv_r.add(&vested_b[i].mul(&dur_b[j]));
                }
            }
            if k < 8 {
                conv_r = conv_r.add(&rem_b[k]);
            }
            if k > 0 {
                conv_l = conv_l.add(&mul_carry_l[k - 1]);
                conv_r = conv_r.add(&mul_carry_r[k - 1]);
            }
            let rhs_l = if k < 15 {
                prod_b[k].add(&c256.mul(&mul_carry_l[k]))
            } else {
                prod_b[k].clone()
            };
            let rhs_r = if k < 15 {
                prod_b[k].add(&c256.mul(&mul_carry_r[k]))
            } else {
                prod_b[k].clone()
            };
            builder.assert_eq_when("vest_mul_lhs", &is_first, &conv_l, &rhs_l);
            builder.assert_eq_when("vest_mul_rhs", &is_first, &conv_r, &rhs_r);
        }

        // 5d. Aggregated locked continuation check: when mode == 0, req_unvested + excess_locked == out0_limbs.
        assert_u64_add_no_overflow(
            builder,
            "vest_locked_out_ge_req",
            &is_first_vest,
            &req_unvested,
            &excess_locked,
            &out0_limbs,
            &c_lock,
        );

        // 5e. Vesting schedule well-formedness: when mode == 0, cliff_height + schedule_span == end_height.
        assert_u64_add_no_overflow(
            builder,
            "vest_schedule_cliff_le_end",
            &is_first_vest,
            &cliff_limbs,
            &schedule_span,
            &end_limbs,
            &c_schedule_span,
        );

        // 6. Poseidon2-16 call bindings (22 permutations).
        // Call 0: HTLC preimage hash -> when is_claim == 1, output MUST equal hashlock!
        let preimage_in: [B::Expr; 16] = [
            B::Expr::from_u32(AIR_DOMAIN_HTLC_PREIMAGE),
            preimage[0].clone(),
            preimage[1].clone(),
            preimage[2].clone(),
            preimage[3].clone(),
            preimage[4].clone(),
            preimage[5].clone(),
            preimage[6].clone(),
            preimage[7].clone(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        assert_perm_input(
            builder,
            "htlc_preimage_input",
            PREP_START_PREIMAGE,
            COL_P2_STATE,
            &preimage_in,
        );
        assert_perm_digest_when(
            builder,
            "htlc_preimage_output",
            PREP_END_PREIMAGE,
            &is_claim,
            COL_P2_STATE,
            &hashlock,
        );

        // Call 1: Policy hash (mode-selected 2-perm sponge)
        let policy_hash: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_POLICY_HASH + j));
        let pol_dom = not_mode
            .mul(&B::Expr::from_u32(AIR_DOMAIN_VESTING_POLICY))
            .add(&mode.mul(&B::Expr::from_u32(AIR_DOMAIN_HTLC_POLICY)));
        let pol_init: [B::Expr; 16] = [
            not_mode.mul(&grant_id[0]).add(&mode.mul(&hashlock[0])),
            not_mode.mul(&grant_id[1]).add(&mode.mul(&hashlock[1])),
            not_mode.mul(&grant_id[2]).add(&mode.mul(&hashlock[2])),
            not_mode.mul(&grant_id[3]).add(&mode.mul(&hashlock[3])),
            not_mode.mul(&grant_id[4]).add(&mode.mul(&hashlock[4])),
            not_mode.mul(&grant_id[5]).add(&mode.mul(&hashlock[5])),
            not_mode.mul(&grant_id[6]).add(&mode.mul(&hashlock[6])),
            not_mode.mul(&grant_id[7]).add(&mode.mul(&hashlock[7])),
            pol_dom,
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        let pol_block1: [B::Expr; 8] = [
            not_mode.mul(&cliff_limbs[0]).add(&mode.mul(&timeout_limbs[0])),
            not_mode.mul(&cliff_limbs[1]).add(&mode.mul(&timeout_limbs[1])),
            not_mode.mul(&cliff_limbs[2]).add(&mode.mul(&timeout_limbs[2])),
            not_mode.mul(&cliff_limbs[3]).add(&mode.mul(&timeout_limbs[3])),
            not_mode.mul(&end_limbs[0]),
            not_mode.mul(&end_limbs[1]),
            not_mode.mul(&end_limbs[2]),
            not_mode.mul(&end_limbs[3]),
        ];
        assert_perm_input(builder, "policy_hash_input", PREP_START_POLICY, COL_P2_STATE, &pol_init);
        assert_sponge_absorb(
            builder,
            "policy_hash_absorb",
            PREP_ABSORB_POLICY,
            COL_P2_STATE,
            &pol_block1,
        );
        assert_perm_digest(
            builder,
            "policy_hash_output",
            PREP_END_POLICY,
            COL_P2_STATE,
            &policy_hash,
        );

        // Calls 2 & 3: Input blinded seal openings
        let in0_seal_in: [B::Expr; 16] = [
            B::Expr::from_u32(AIR_DOMAIN_SEAL),
            builder.main_local(COL_IN0_TXID),
            builder.main_local(COL_IN0_TXID + 1),
            builder.main_local(COL_IN0_TXID + 2),
            builder.main_local(COL_IN0_TXID + 3),
            builder.main_local(COL_IN0_TXID + 4),
            builder.main_local(COL_IN0_TXID + 5),
            builder.main_local(COL_IN0_TXID + 6),
            builder.main_local(COL_IN0_TXID + 7),
            builder.main_local(COL_IN0_VOUT),
            builder.main_local(COL_IN0_VOUT + 1),
            B::Expr::from_u32(COIN_KIND_PQ_TAG),
            builder.main_local(COL_IN0_BLINDING),
            builder.main_local(COL_IN0_BLINDING + 1),
            builder.main_local(COL_IN0_BLINDING + 2),
            builder.main_local(COL_IN0_BLINDING + 3),
        ];
        assert_perm_input(builder, "in0_seal_input", PREP_START_IN0_SEAL, COL_P2_STATE, &in0_seal_in);
        assert_perm_digest(builder, "in0_seal_output", PREP_END_IN0_SEAL, COL_P2_STATE, &in_seal0);

        let in1_seal_in: [B::Expr; 16] = [
            B::Expr::from_u32(AIR_DOMAIN_SEAL),
            builder.main_local(COL_IN1_TXID),
            builder.main_local(COL_IN1_TXID + 1),
            builder.main_local(COL_IN1_TXID + 2),
            builder.main_local(COL_IN1_TXID + 3),
            builder.main_local(COL_IN1_TXID + 4),
            builder.main_local(COL_IN1_TXID + 5),
            builder.main_local(COL_IN1_TXID + 6),
            builder.main_local(COL_IN1_TXID + 7),
            builder.main_local(COL_IN1_VOUT),
            builder.main_local(COL_IN1_VOUT + 1),
            B::Expr::from_u32(COIN_KIND_PQ_TAG),
            builder.main_local(COL_IN1_BLINDING),
            builder.main_local(COL_IN1_BLINDING + 1),
            builder.main_local(COL_IN1_BLINDING + 2),
            builder.main_local(COL_IN1_BLINDING + 3),
        ];
        assert_perm_input(builder, "in1_seal_input", PREP_START_IN1_SEAL, COL_P2_STATE, &in1_seal_in);
        assert_perm_digest_when(
            builder,
            "in1_seal_output",
            PREP_END_IN1_SEAL,
            &in1_active,
            COL_P2_STATE,
            &in_seal1,
        );

        // Calls 4..7: Note commitments
        let in0_note_comm: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_IN0_NOTE_COMM + j));
        let in1_note_comm: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_IN1_NOTE_COMM + j));
        let out0_note_comm: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_OUT0_NOTE_COMM + j));
        let out1_note_comm: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_OUT1_NOTE_COMM + j));
        let out0_seal: [B::Expr; 8] = core::array::from_fn(|j| builder.main_local(COL_OUT0_SEAL + j));
        let out1_seal: [B::Expr; 8] = core::array::from_fn(|j| builder.main_local(COL_OUT1_SEAL + j));

        let make_note_init = |b: &B, limbs: &[B::Expr; 4], nonce_col: usize| -> [B::Expr; 16] {
            [
                asset_id[0].clone(),
                asset_id[1].clone(),
                asset_id[2].clone(),
                asset_id[3].clone(),
                asset_id[4].clone(),
                asset_id[5].clone(),
                asset_id[6].clone(),
                asset_id[7].clone(),
                B::Expr::from_u32(AIR_DOMAIN_NOTE),
                limbs[0].clone(),
                limbs[1].clone(),
                limbs[2].clone(),
                limbs[3].clone(),
                b.main_local(nonce_col),
                b.main_local(nonce_col + 1),
                b.main_local(nonce_col + 2),
            ]
        };

        let in0_note_init = make_note_init(builder, &in0_limbs, COL_IN0_NONCE);
        assert_perm_input(builder, "in0_note_input", PREP_START_IN0_NOTE, COL_P2_STATE, &in0_note_init);
        assert_sponge_absorb(builder, "in0_note_seal", PREP_ABSORB_IN0_SEAL, COL_P2_STATE, &in_seal0);
        assert_sponge_absorb(builder, "in0_note_pol", PREP_ABSORB_IN0_POL, COL_P2_STATE, &policy_hash);
        assert_perm_digest(builder, "in0_note_output", PREP_END_IN0_NOTE, COL_P2_STATE, &in0_note_comm);

        let in1_note_init = make_note_init(builder, &in1_limbs, COL_IN1_NONCE);
        assert_perm_input(builder, "in1_note_input", PREP_START_IN1_NOTE, COL_P2_STATE, &in1_note_init);
        assert_sponge_absorb(builder, "in1_note_seal", PREP_ABSORB_IN1_SEAL, COL_P2_STATE, &in_seal1);
        assert_sponge_absorb(builder, "in1_note_pol", PREP_ABSORB_IN1_POL, COL_P2_STATE, &policy_hash);
        assert_perm_digest(builder, "in1_note_output", PREP_END_IN1_NOTE, COL_P2_STATE, &in1_note_comm);

        // out0 carries identical `policy_hash` in Vesting mode (`mode == 0`) and `0` in HTLC mode (`mode == 1`).
        let out0_pol: [B::Expr; 8] = core::array::from_fn(|j| not_mode.mul(&policy_hash[j]));
        let out0_note_init = make_note_init(builder, &out0_limbs, COL_OUT0_NONCE);
        assert_perm_input(builder, "out0_note_input", PREP_START_OUT0_NOTE, COL_P2_STATE, &out0_note_init);
        assert_sponge_absorb(builder, "out0_note_seal", PREP_ABSORB_OUT0_SEAL, COL_P2_STATE, &out0_seal);
        assert_sponge_absorb(builder, "out0_note_pol", PREP_ABSORB_OUT0_POL, COL_P2_STATE, &out0_pol);
        assert_perm_digest(builder, "out0_note_output", PREP_END_OUT0_NOTE, COL_P2_STATE, &out0_note_comm);

        let out1_note_init = make_note_init(builder, &out1_limbs, COL_OUT1_NONCE);
        assert_perm_input(builder, "out1_note_input", PREP_START_OUT1_NOTE, COL_P2_STATE, &out1_note_init);
        assert_sponge_absorb(builder, "out1_note_seal", PREP_ABSORB_OUT1_SEAL, COL_P2_STATE, &out1_seal);
        assert_perm_digest(builder, "out1_note_output", PREP_END_OUT1_NOTE, COL_P2_STATE, &out1_note_comm);

        // Call 8: OP_RETURN root 6-perm sponge -> must equal public opret_root
        let flags = in1_active
            .add(&out0_active.scale(Kb::TWO))
            .add(&out1_active.scale(Kb::FOUR))
            .add(&is_claim.scale(Kb::new(8)));
        let opret_init: [B::Expr; 16] = [
            asset_id[0].clone(),
            asset_id[1].clone(),
            asset_id[2].clone(),
            asset_id[3].clone(),
            asset_id[4].clone(),
            asset_id[5].clone(),
            asset_id[6].clone(),
            asset_id[7].clone(),
            B::Expr::from_u32(AIR_DOMAIN_OPRET),
            B::Expr::from_u32(STEP_TAG_POLICY),
            mode,
            flags,
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        let meta_block: [B::Expr; 8] = [
            burn_limbs[0].clone(),
            burn_limbs[1].clone(),
            burn_limbs[2].clone(),
            burn_limbs[3].clone(),
            height_limbs[0].clone(),
            height_limbs[1].clone(),
            height_limbs[2].clone(),
            height_limbs[3].clone(),
        ];
        assert_perm_input(builder, "opret_input", PREP_START_OPRET, COL_P2_STATE, &opret_init);
        assert_sponge_absorb(builder, "opret_absorb_meta", PREP_ABSORB_OPRET_META, COL_P2_STATE, &meta_block);
        assert_sponge_absorb(builder, "opret_absorb_in0", PREP_ABSORB_OPRET_IN0, COL_P2_STATE, &in0_note_comm);
        assert_sponge_absorb(builder, "opret_absorb_in1", PREP_ABSORB_OPRET_IN1, COL_P2_STATE, &in1_note_comm);
        assert_sponge_absorb(builder, "opret_absorb_out0", PREP_ABSORB_OPRET_OUT0, COL_P2_STATE, &out0_note_comm);
        assert_sponge_absorb(builder, "opret_absorb_out1", PREP_ABSORB_OPRET_OUT1, COL_P2_STATE, &out1_note_comm);
        assert_perm_digest(builder, "opret_output", PREP_END_OPRET, COL_P2_STATE, &opret_root);
    }
}
