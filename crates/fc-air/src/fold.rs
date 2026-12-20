//! `FoldAir`: Non-uniform PQ-PCD DAG folding AIR over KoalaBear Poseidon2-16.
//!
//! Supports:
//! - 0-child (genesis mint base case: `child0_active = 0, child1_active = 0`)
//! - 1-child (linear chain hop: `child0_active = 1, child1_active = 0`)
//! - 2-child (2-to-1 binary DAG merge: `child0_active = 1, child1_active = 1`)
//!
//! Enforces:
//! - Boolean `child0_active`, `child1_active` and canonical ordering (`child1_active => child0_active`).
//! - Canonical zeroing of ALL inactive child slot columns (modeled on `zhabu-hydrogen`'s
//!   `RecursionVmAir`), with zero unconstrained slack cells.
//! - Domain-separated Poseidon2-16 recursion digests binding each active child's
//!   `(vk_digest, child_claim_digest, child_whir_transcript_digest)` and the current step's
//!   `(step_kind, step_vk_digest, step_opret_root, step_whir_transcript_digest)` into the
//!   constant-size output `pcd_claim_digest` — hiding all intermediate hops!
//! - Distinct child claims when both slots are active
//!   (`child0_active && child1_active => child0_claim_digest != child1_claim_digest` via `IsZero`
//!   gadget, preventing double-folding the same child proof!).
//! - Monotonic DAG depth (`cur_depth = max(child0_depth, child1_depth) + 1`, exact 64-bit limb
//!   comparison + `"range_u16"`).
//! - Exact 64-bit DAG conservation & cap:
//!   `total_minted = child0_minted + child1_minted + step_minted <= cap` and
//!   `total_burned = child0_burned + child1_burned + step_burned` (via 4x16-bit limbs on
//!   `"range_u16"`, zero modular wraparound).
//! - Constant-size public inputs (`FOLD_NUM_PUBLIC = 48`):
//!   `[asset_id(8), cur_opret_root(8), pcd_claim_digest(8), fold_vk_root(8),
//!     cur_depth(4), total_minted(4), total_burned(4), cap(4)]`.

use crate::builder::{
    AirBuilder, FieldExpr, StepAir, TraceMatrix, assert_digest_neq_when, assert_u64_active_nonzero,
    assert_u64_add_no_overflow, assert_u64_add_plus_one_no_overflow, compute_digest_neq_witness,
    compute_u64_add_carries, send_u16_range,
};
use crate::field::{Kb, digest_to_opret_bytes, u64_to_u16_limbs};
use crate::poseidon2::{
    AIR_DOMAIN_FOLD_CHILD, AIR_DOMAIN_FOLD_CLAIM, AIR_DOMAIN_FOLD_STEP, PREP_BASE_WIDTH,
    ROWS_PER_PERM, STEP_TAG_MINT, STEP_TAG_POLICY, STEP_TAG_TRANSFER,
    assert_base_schedule_constraints, assert_perm_digest, assert_perm_digest_when,
    assert_perm_input, assert_sponge_absorb, fill_base_prep_schedule, fill_poseidon2_sponge_rows,
    poseidon2_fold_child, poseidon2_fold_claim, poseidon2_fold_step,
};
use fc_boundary::Hash32;

// ============================================================================
// Public Input Layout (48 KoalaBear elements — constant independent of depth)
// ============================================================================

pub const FOLD_PUB_ASSET_ID: usize = 0; // 8
pub const FOLD_PUB_OPRET_ROOT: usize = 8; // 8
pub const FOLD_PUB_PCD_CLAIM_DIGEST: usize = 16; // 8
pub const FOLD_PUB_FOLD_VK_ROOT: usize = 24; // 8
pub const FOLD_PUB_CUR_DEPTH: usize = 32; // 4
pub const FOLD_PUB_TOTAL_MINTED: usize = 36; // 4
pub const FOLD_PUB_TOTAL_BURNED: usize = 40; // 4
pub const FOLD_PUB_CAP: usize = 44; // 4
pub const FOLD_NUM_PUBLIC: usize = 48;

// ============================================================================
// Main Trace Column Layout (203 columns)
// ============================================================================

const COL_P2_STATE: usize = 0; // 16

pub const FOLD_COL_CHILD0_ACTIVE: usize = 16; // 1
pub const FOLD_COL_CHILD1_ACTIVE: usize = 17; // 1

pub const FOLD_COL_CHILD0_VK_DIGEST: usize = 18; // 8
pub const FOLD_COL_CHILD0_CLAIM_DIGEST: usize = 26; // 8
pub const FOLD_COL_CHILD0_TRANSCRIPT_DIGEST: usize = 34; // 8
pub const FOLD_COL_CHILD0_SLOT_DIGEST: usize = 42; // 8
pub const FOLD_COL_CHILD0_DEPTH: usize = 50; // 4
pub const FOLD_COL_CHILD0_MINTED: usize = 54; // 4
pub const FOLD_COL_CHILD0_BURNED: usize = 58; // 4
pub const FOLD_COL_CHILD0_DEPTH_INV_SUM: usize = 62; // 1

pub const FOLD_COL_CHILD1_VK_DIGEST: usize = 63; // 8
pub const FOLD_COL_CHILD1_CLAIM_DIGEST: usize = 71; // 8
pub const FOLD_COL_CHILD1_TRANSCRIPT_DIGEST: usize = 79; // 8
pub const FOLD_COL_CHILD1_SLOT_DIGEST: usize = 87; // 8
pub const FOLD_COL_CHILD1_DEPTH: usize = 95; // 4
pub const FOLD_COL_CHILD1_MINTED: usize = 99; // 4
pub const FOLD_COL_CHILD1_BURNED: usize = 103; // 4
pub const FOLD_COL_CHILD1_DEPTH_INV_SUM: usize = 107; // 1

pub const FOLD_COL_CHILD_EQ: usize = 108; // 8
pub const FOLD_COL_CHILD_DIFF_INV: usize = 116; // 8
pub const FOLD_COL_CHILD_NEQ_INV: usize = 124; // 1

pub const FOLD_COL_STEP_KIND: usize = 125; // 1 (1=Mint, 2=Transfer, 3=Policy)
pub const FOLD_COL_IS_STEP_MINT: usize = 126; // 1
pub const FOLD_COL_IS_STEP_TRANSFER: usize = 127; // 1
pub const FOLD_COL_IS_STEP_POLICY: usize = 128; // 1
pub const FOLD_COL_STEP_VK_DIGEST: usize = 129; // 8
pub const FOLD_COL_STEP_TRANSCRIPT_DIGEST: usize = 137; // 8
pub const FOLD_COL_STEP_DIGEST: usize = 145; // 8
pub const FOLD_COL_STEP_MINTED: usize = 153; // 4
pub const FOLD_COL_STEP_BURNED: usize = 157; // 4

pub const FOLD_COL_DEPTH_CHOOSE_C1: usize = 161; // 1
pub const FOLD_COL_MAX_DEPTH: usize = 162; // 4
pub const FOLD_COL_DEPTH_DIFF: usize = 166; // 4
pub const FOLD_COL_C_DEPTH_CMP: usize = 170; // 3
pub const FOLD_COL_C_CUR_DEPTH: usize = 173; // 3

pub const FOLD_COL_SUM_CHILDREN_MINTED: usize = 176; // 4
pub const FOLD_COL_C_MINT_CHILDREN: usize = 180; // 3
pub const FOLD_COL_C_MINT_TOTAL: usize = 183; // 3
pub const FOLD_COL_REMAINING_CAP: usize = 186; // 4
pub const FOLD_COL_C_CAP: usize = 190; // 3

pub const FOLD_COL_SUM_CHILDREN_BURNED: usize = 193; // 4
pub const FOLD_COL_C_BURN_CHILDREN: usize = 197; // 3
pub const FOLD_COL_C_BURN_TOTAL: usize = 200; // 3

pub const FOLD_MAIN_WIDTH: usize = 203;

// ============================================================================
// Poseidon2 Schedule: 16 Permutations = 464 Active Rows -> Height = 512 (2^9)
// ============================================================================

pub const FOLD_NUM_PERMS: usize = 16;
pub const FOLD_ACTIVE_ROWS: usize = FOLD_NUM_PERMS * ROWS_PER_PERM; // 464
pub const FOLD_HEIGHT: usize = 512;

const ROW_CHILD0: usize = 0; // perms 0..2 (3 perms)
const ROW_CHILD1: usize = 3 * ROWS_PER_PERM; // perms 3..5 (3 perms)
const ROW_STEP: usize = 6 * ROWS_PER_PERM; // perms 6..8 (3 perms)
const ROW_CLAIM: usize = 9 * ROWS_PER_PERM; // perms 9..15 (7 perms)

const PREP_START_CHILD0: usize = PREP_BASE_WIDTH;
const PREP_ABSORB_CHILD0_CLAIM: usize = PREP_BASE_WIDTH + 1;
const PREP_ABSORB_CHILD0_TRANSCRIPT: usize = PREP_BASE_WIDTH + 2;
const PREP_END_CHILD0: usize = PREP_BASE_WIDTH + 3;

const PREP_START_CHILD1: usize = PREP_BASE_WIDTH + 4;
const PREP_ABSORB_CHILD1_CLAIM: usize = PREP_BASE_WIDTH + 5;
const PREP_ABSORB_CHILD1_TRANSCRIPT: usize = PREP_BASE_WIDTH + 6;
const PREP_END_CHILD1: usize = PREP_BASE_WIDTH + 7;

const PREP_START_STEP: usize = PREP_BASE_WIDTH + 8;
const PREP_ABSORB_STEP_OPRET: usize = PREP_BASE_WIDTH + 9;
const PREP_ABSORB_STEP_TRANSCRIPT: usize = PREP_BASE_WIDTH + 10;
const PREP_END_STEP: usize = PREP_BASE_WIDTH + 11;

const PREP_START_CLAIM: usize = PREP_BASE_WIDTH + 12;
const PREP_ABSORB_CLAIM_VK: usize = PREP_BASE_WIDTH + 13;
const PREP_ABSORB_CLAIM_C0: usize = PREP_BASE_WIDTH + 14;
const PREP_ABSORB_CLAIM_C1: usize = PREP_BASE_WIDTH + 15;
const PREP_ABSORB_CLAIM_STEP: usize = PREP_BASE_WIDTH + 16;
const PREP_ABSORB_CLAIM_ACC: usize = PREP_BASE_WIDTH + 17;
const PREP_ABSORB_CLAIM_CAP: usize = PREP_BASE_WIDTH + 18;
const PREP_END_CLAIM: usize = PREP_BASE_WIDTH + 19;

pub const FOLD_PREP_WIDTH: usize = PREP_BASE_WIDTH + 20; // 41

// ============================================================================
// Witness & Instance Structs
// ============================================================================

/// Active child fold proof witness consumed by `FoldAir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldChildWitness {
    pub vk_digest: [Kb; 8],
    pub claim_digest: [Kb; 8],
    pub transcript_digest: [Kb; 8],
    pub depth: u64,
    pub total_minted: u64,
    pub total_burned: u64,
}

/// Current base step proof witness folded into this `FoldAir` node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldStepWitness {
    /// Step AIR tag: `1` = Transfer (`STEP_TAG_TRANSFER`), `2` = Mint (`STEP_TAG_MINT`), `3` = Policy (`STEP_TAG_POLICY`).
    pub step_kind: u32,
    pub step_vk_digest: [Kb; 8],
    pub step_opret_root: [Kb; 8],
    pub step_transcript_digest: [Kb; 8],
    pub step_minted: u64,
    pub step_burned: u64,
}

/// Complete high-level witness for a 0-child, 1-child, or 2-child `FoldAir` step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldWitness {
    pub asset_id: [Kb; 8],
    pub fold_vk_root: [Kb; 8],
    pub cap: u64,
    pub child0: Option<FoldChildWitness>,
    pub child1: Option<FoldChildWitness>,
    pub step: FoldStepWitness,
}

/// Generated `FoldAir` instance (trace + 48 public inputs + `pcd_claim_digest` + packed 32B `OP_RETURN`).
#[derive(Clone, Debug)]
pub struct FoldInstance {
    pub trace: TraceMatrix,
    pub public_values: Vec<Kb>,
    pub opret_root: [Kb; 8],
    pub opret_bytes: Hash32,
    pub pcd_claim_digest: [Kb; 8],
    pub cur_depth: u64,
    pub total_minted: u64,
    pub total_burned: u64,
}

/// Non-uniform PQ-PCD DAG folding KoalaBear Poseidon2-16 step AIR.
#[derive(Clone, Copy, Debug, Default)]
pub struct FoldAir;

fn compute_max_depth_witness(
    child1_active: bool,
    c0_depth: u64,
    c1_depth: u64,
) -> Option<(bool, u64, u64, [Kb; 3])> {
    if !child1_active {
        // When child1 is inactive, c1_depth == 0 so c0_depth >= c1_depth always holds.
        return Some((false, c0_depth, c0_depth, [Kb::ZERO; 3]));
    }
    let choose_c1 = c1_depth > c0_depth;
    let max_depth = if choose_c1 { c1_depth } else { c0_depth };
    let smaller = if choose_c1 { c0_depth } else { c1_depth };
    let init_carry = u64::from(choose_c1);
    let diff = max_depth - smaller - init_carry;
    let (check, carries) = compute_u64_add_carries(smaller, diff, init_carry)?;
    debug_assert_eq!(check, max_depth);
    Some((choose_c1, max_depth, diff, carries))
}

impl FoldAir {
    /// Generate an honest `FoldAir` trace and 48-element constant-size public inputs.
    pub fn build_trace(witness: &FoldWitness) -> Result<FoldInstance, &'static str> {
        if witness.child0.is_none() && witness.child1.is_some() {
            return Err("canonical child ordering violated: child1 requires child0");
        }

        let child0_active = witness.child0.is_some();
        let child1_active = witness.child1.is_some();

        let (is_step_mint, is_step_transfer, is_step_policy) = match witness.step.step_kind {
            STEP_TAG_MINT => {
                if witness.step.step_burned != 0 {
                    return Err("mint step cannot burn");
                }
                (true, false, false)
            }
            STEP_TAG_TRANSFER => {
                if witness.step.step_minted != 0 {
                    return Err("transfer step cannot mint");
                }
                (false, true, false)
            }
            STEP_TAG_POLICY => {
                if witness.step.step_minted != 0 {
                    return Err("policy step cannot mint");
                }
                (false, false, true)
            }
            _ => return Err("invalid step_kind (expected STEP_TAG_TRANSFER=1, STEP_TAG_MINT=2, STEP_TAG_POLICY=3)"),
        };

        let (
            c0_vk,
            c0_claim,
            c0_trans,
            c0_slot,
            c0_depth,
            c0_minted,
            c0_burned,
            c0_depth_inv_sum,
        ) = match &witness.child0 {
            Some(c) => {
                if c.depth == 0 {
                    return Err("active child0 depth must be >= 1");
                }
                let depth_limbs = u64_to_u16_limbs(c.depth);
                let inv_sum = (depth_limbs[0] + depth_limbs[1] + depth_limbs[2] + depth_limbs[3])
                    .inv()
                    .unwrap();
                let slot = poseidon2_fold_child(c.vk_digest, c.claim_digest, c.transcript_digest);
                (
                    c.vk_digest,
                    c.claim_digest,
                    c.transcript_digest,
                    slot,
                    c.depth,
                    c.total_minted,
                    c.total_burned,
                    inv_sum,
                )
            }
            None => (
                [Kb::ZERO; 8],
                [Kb::ZERO; 8],
                [Kb::ZERO; 8],
                [Kb::ZERO; 8],
                0,
                0,
                0,
                Kb::ZERO,
            ),
        };

        let (
            c1_vk,
            c1_claim,
            c1_trans,
            c1_slot,
            c1_depth,
            c1_minted,
            c1_burned,
            c1_depth_inv_sum,
        ) = match &witness.child1 {
            Some(c) => {
                if c.depth == 0 {
                    return Err("active child1 depth must be >= 1");
                }
                let depth_limbs = u64_to_u16_limbs(c.depth);
                let inv_sum = (depth_limbs[0] + depth_limbs[1] + depth_limbs[2] + depth_limbs[3])
                    .inv()
                    .unwrap();
                let slot = poseidon2_fold_child(c.vk_digest, c.claim_digest, c.transcript_digest);
                (
                    c.vk_digest,
                    c.claim_digest,
                    c.transcript_digest,
                    slot,
                    c.depth,
                    c.total_minted,
                    c.total_burned,
                    inv_sum,
                )
            }
            None => (
                [Kb::ZERO; 8],
                [Kb::ZERO; 8],
                [Kb::ZERO; 8],
                [Kb::ZERO; 8],
                0,
                0,
                0,
                Kb::ZERO,
            ),
        };

        let (child_eq, child_diff_inv, child_neq_inv) =
            compute_digest_neq_witness(child1_active, &c0_claim, &c1_claim)
                .ok_or("duplicate child claim digest: cannot double-fold same child proof")?;

        let (depth_choose_c1, max_depth, depth_diff, c_depth_cmp) =
            compute_max_depth_witness(child1_active, c0_depth, c1_depth)
                .ok_or("depth comparison carry computation failed")?;
        let (cur_depth, c_cur_depth) =
            compute_u64_add_carries(max_depth, 0, 1).ok_or("cur_depth overflowed u64")?;

        let (sum_children_minted, c_mint_children) =
            compute_u64_add_carries(c0_minted, c1_minted, 0)
                .ok_or("children minted sum overflowed u64")?;
        let (total_minted, c_mint_total) =
            compute_u64_add_carries(sum_children_minted, witness.step.step_minted, 0)
                .ok_or("total_minted overflowed u64")?;
        if total_minted > witness.cap {
            return Err("total_minted exceeds asset lifetime cap");
        }
        let remaining_cap = witness.cap - total_minted;
        let (cap_check, c_cap) = compute_u64_add_carries(total_minted, remaining_cap, 0)
            .ok_or("cap carry computation failed")?;
        debug_assert_eq!(cap_check, witness.cap);

        let (sum_children_burned, c_burn_children) =
            compute_u64_add_carries(c0_burned, c1_burned, 0)
                .ok_or("children burned sum overflowed u64")?;
        let (total_burned, c_burn_total) =
            compute_u64_add_carries(sum_children_burned, witness.step.step_burned, 0)
                .ok_or("total_burned overflowed u64")?;

        let c0_depth_limbs = u64_to_u16_limbs(c0_depth);
        let c0_minted_limbs = u64_to_u16_limbs(c0_minted);
        let c0_burned_limbs = u64_to_u16_limbs(c0_burned);
        let c1_depth_limbs = u64_to_u16_limbs(c1_depth);
        let c1_minted_limbs = u64_to_u16_limbs(c1_minted);
        let c1_burned_limbs = u64_to_u16_limbs(c1_burned);

        let step_minted_limbs = u64_to_u16_limbs(witness.step.step_minted);
        let step_burned_limbs = u64_to_u16_limbs(witness.step.step_burned);
        let max_depth_limbs = u64_to_u16_limbs(max_depth);
        let depth_diff_limbs = u64_to_u16_limbs(depth_diff);
        let cur_depth_limbs = u64_to_u16_limbs(cur_depth);

        let sum_children_minted_limbs = u64_to_u16_limbs(sum_children_minted);
        let total_minted_limbs = u64_to_u16_limbs(total_minted);
        let remaining_cap_limbs = u64_to_u16_limbs(remaining_cap);
        let cap_limbs = u64_to_u16_limbs(witness.cap);
        let sum_children_burned_limbs = u64_to_u16_limbs(sum_children_burned);
        let total_burned_limbs = u64_to_u16_limbs(total_burned);

        let step_digest = poseidon2_fold_step(
            witness.step.step_kind,
            witness.step.step_vk_digest,
            witness.step.step_opret_root,
            witness.step.step_transcript_digest,
        );

        let flags = Kb::new((child0_active as u32) + 2 * (child1_active as u32));
        let pcd_claim_digest = poseidon2_fold_claim(
            witness.asset_id,
            witness.fold_vk_root,
            flags,
            cur_depth_limbs,
            total_minted_limbs,
            total_burned_limbs,
            cap_limbs,
            c0_slot,
            c1_slot,
            step_digest,
        );

        let opret_root = witness.step.step_opret_root;
        let opret_bytes = digest_to_opret_bytes(opret_root);

        let mut trace = TraceMatrix::zeros(FOLD_HEIGHT, FOLD_MAIN_WIDTH);
        for row in 0..FOLD_ACTIVE_ROWS {
            let r = trace.row_mut(row);
            r[FOLD_COL_CHILD0_ACTIVE] = Kb::new(child0_active as u32);
            r[FOLD_COL_CHILD1_ACTIVE] = Kb::new(child1_active as u32);

            r[FOLD_COL_CHILD0_VK_DIGEST..FOLD_COL_CHILD0_VK_DIGEST + 8].copy_from_slice(&c0_vk);
            r[FOLD_COL_CHILD0_CLAIM_DIGEST..FOLD_COL_CHILD0_CLAIM_DIGEST + 8]
                .copy_from_slice(&c0_claim);
            r[FOLD_COL_CHILD0_TRANSCRIPT_DIGEST..FOLD_COL_CHILD0_TRANSCRIPT_DIGEST + 8]
                .copy_from_slice(&c0_trans);
            r[FOLD_COL_CHILD0_SLOT_DIGEST..FOLD_COL_CHILD0_SLOT_DIGEST + 8]
                .copy_from_slice(&c0_slot);
            r[FOLD_COL_CHILD0_DEPTH..FOLD_COL_CHILD0_DEPTH + 4].copy_from_slice(&c0_depth_limbs);
            r[FOLD_COL_CHILD0_MINTED..FOLD_COL_CHILD0_MINTED + 4]
                .copy_from_slice(&c0_minted_limbs);
            r[FOLD_COL_CHILD0_BURNED..FOLD_COL_CHILD0_BURNED + 4]
                .copy_from_slice(&c0_burned_limbs);
            r[FOLD_COL_CHILD0_DEPTH_INV_SUM] = c0_depth_inv_sum;

            r[FOLD_COL_CHILD1_VK_DIGEST..FOLD_COL_CHILD1_VK_DIGEST + 8].copy_from_slice(&c1_vk);
            r[FOLD_COL_CHILD1_CLAIM_DIGEST..FOLD_COL_CHILD1_CLAIM_DIGEST + 8]
                .copy_from_slice(&c1_claim);
            r[FOLD_COL_CHILD1_TRANSCRIPT_DIGEST..FOLD_COL_CHILD1_TRANSCRIPT_DIGEST + 8]
                .copy_from_slice(&c1_trans);
            r[FOLD_COL_CHILD1_SLOT_DIGEST..FOLD_COL_CHILD1_SLOT_DIGEST + 8]
                .copy_from_slice(&c1_slot);
            r[FOLD_COL_CHILD1_DEPTH..FOLD_COL_CHILD1_DEPTH + 4].copy_from_slice(&c1_depth_limbs);
            r[FOLD_COL_CHILD1_MINTED..FOLD_COL_CHILD1_MINTED + 4]
                .copy_from_slice(&c1_minted_limbs);
            r[FOLD_COL_CHILD1_BURNED..FOLD_COL_CHILD1_BURNED + 4]
                .copy_from_slice(&c1_burned_limbs);
            r[FOLD_COL_CHILD1_DEPTH_INV_SUM] = c1_depth_inv_sum;

            r[FOLD_COL_CHILD_EQ..FOLD_COL_CHILD_EQ + 8].copy_from_slice(&child_eq);
            r[FOLD_COL_CHILD_DIFF_INV..FOLD_COL_CHILD_DIFF_INV + 8]
                .copy_from_slice(&child_diff_inv);
            r[FOLD_COL_CHILD_NEQ_INV] = child_neq_inv;

            r[FOLD_COL_STEP_KIND] = Kb::new(witness.step.step_kind);
            r[FOLD_COL_IS_STEP_MINT] = Kb::new(is_step_mint as u32);
            r[FOLD_COL_IS_STEP_TRANSFER] = Kb::new(is_step_transfer as u32);
            r[FOLD_COL_IS_STEP_POLICY] = Kb::new(is_step_policy as u32);
            r[FOLD_COL_STEP_VK_DIGEST..FOLD_COL_STEP_VK_DIGEST + 8]
                .copy_from_slice(&witness.step.step_vk_digest);
            r[FOLD_COL_STEP_TRANSCRIPT_DIGEST..FOLD_COL_STEP_TRANSCRIPT_DIGEST + 8]
                .copy_from_slice(&witness.step.step_transcript_digest);
            r[FOLD_COL_STEP_DIGEST..FOLD_COL_STEP_DIGEST + 8].copy_from_slice(&step_digest);
            r[FOLD_COL_STEP_MINTED..FOLD_COL_STEP_MINTED + 4].copy_from_slice(&step_minted_limbs);
            r[FOLD_COL_STEP_BURNED..FOLD_COL_STEP_BURNED + 4].copy_from_slice(&step_burned_limbs);

            r[FOLD_COL_DEPTH_CHOOSE_C1] = Kb::new(depth_choose_c1 as u32);
            r[FOLD_COL_MAX_DEPTH..FOLD_COL_MAX_DEPTH + 4].copy_from_slice(&max_depth_limbs);
            r[FOLD_COL_DEPTH_DIFF..FOLD_COL_DEPTH_DIFF + 4].copy_from_slice(&depth_diff_limbs);
            r[FOLD_COL_C_DEPTH_CMP..FOLD_COL_C_DEPTH_CMP + 3].copy_from_slice(&c_depth_cmp);
            r[FOLD_COL_C_CUR_DEPTH..FOLD_COL_C_CUR_DEPTH + 3].copy_from_slice(&c_cur_depth);

            r[FOLD_COL_SUM_CHILDREN_MINTED..FOLD_COL_SUM_CHILDREN_MINTED + 4]
                .copy_from_slice(&sum_children_minted_limbs);
            r[FOLD_COL_C_MINT_CHILDREN..FOLD_COL_C_MINT_CHILDREN + 3]
                .copy_from_slice(&c_mint_children);
            r[FOLD_COL_C_MINT_TOTAL..FOLD_COL_C_MINT_TOTAL + 3].copy_from_slice(&c_mint_total);
            r[FOLD_COL_REMAINING_CAP..FOLD_COL_REMAINING_CAP + 4]
                .copy_from_slice(&remaining_cap_limbs);
            r[FOLD_COL_C_CAP..FOLD_COL_C_CAP + 3].copy_from_slice(&c_cap);

            r[FOLD_COL_SUM_CHILDREN_BURNED..FOLD_COL_SUM_CHILDREN_BURNED + 4]
                .copy_from_slice(&sum_children_burned_limbs);
            r[FOLD_COL_C_BURN_CHILDREN..FOLD_COL_C_BURN_CHILDREN + 3]
                .copy_from_slice(&c_burn_children);
            r[FOLD_COL_C_BURN_TOTAL..FOLD_COL_C_BURN_TOTAL + 3].copy_from_slice(&c_burn_total);
        }

        // Populate all 16 Poseidon2-16 permutations into columns `0..16`.
        let child_cap = [
            Kb::new(AIR_DOMAIN_FOLD_CHILD),
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
        ];
        let (d0, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_CHILD0,
            COL_P2_STATE,
            &[c0_vk, c0_claim, c0_trans],
            child_cap,
        );
        if child0_active {
            debug_assert_eq!(d0, c0_slot);
        }

        let (d1, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_CHILD1,
            COL_P2_STATE,
            &[c1_vk, c1_claim, c1_trans],
            child_cap,
        );
        if child1_active {
            debug_assert_eq!(d1, c1_slot);
        }

        let step_cap = [
            Kb::new(AIR_DOMAIN_FOLD_STEP),
            Kb::new(witness.step.step_kind),
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
        ];
        let (ds, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_STEP,
            COL_P2_STATE,
            &[
                witness.step.step_vk_digest,
                opret_root,
                witness.step.step_transcript_digest,
            ],
            step_cap,
        );
        debug_assert_eq!(ds, step_digest);

        let claim_cap = [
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
        let (dc, end_row) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_CLAIM,
            COL_P2_STATE,
            &[
                witness.asset_id,
                witness.fold_vk_root,
                c0_slot,
                c1_slot,
                step_digest,
                acc_block,
                cap_block,
            ],
            claim_cap,
        );
        debug_assert_eq!(dc, pcd_claim_digest);
        debug_assert_eq!(end_row, FOLD_ACTIVE_ROWS);

        let mut public_values = Vec::with_capacity(FOLD_NUM_PUBLIC);
        public_values.extend_from_slice(&witness.asset_id);
        public_values.extend_from_slice(&opret_root);
        public_values.extend_from_slice(&pcd_claim_digest);
        public_values.extend_from_slice(&witness.fold_vk_root);
        public_values.extend_from_slice(&cur_depth_limbs);
        public_values.extend_from_slice(&total_minted_limbs);
        public_values.extend_from_slice(&total_burned_limbs);
        public_values.extend_from_slice(&cap_limbs);
        debug_assert_eq!(public_values.len(), FOLD_NUM_PUBLIC);

        Ok(FoldInstance {
            trace,
            public_values,
            opret_root,
            opret_bytes,
            pcd_claim_digest,
            cur_depth,
            total_minted,
            total_burned,
        })
    }
}

impl StepAir for FoldAir {
    fn name(&self) -> &'static str {
        "FoldAir"
    }
    fn height(&self) -> usize {
        FOLD_HEIGHT
    }
    fn num_main_cols(&self) -> usize {
        FOLD_MAIN_WIDTH
    }
    fn num_prep_cols(&self) -> usize {
        FOLD_PREP_WIDTH
    }
    fn num_public_values(&self) -> usize {
        FOLD_NUM_PUBLIC
    }

    fn preprocessed_trace(&self) -> TraceMatrix {
        let mut prep = TraceMatrix::zeros(FOLD_HEIGHT, FOLD_PREP_WIDTH);
        fill_base_prep_schedule(&mut prep, FOLD_NUM_PERMS);

        prep.set(ROW_CHILD0, PREP_START_CHILD0, Kb::ONE);
        prep.set(ROW_CHILD0 + ROWS_PER_PERM - 1, PREP_ABSORB_CHILD0_CLAIM, Kb::ONE);
        prep.set(ROW_CHILD0 + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_CHILD0_TRANSCRIPT, Kb::ONE);
        prep.set(ROW_CHILD0 + 3 * ROWS_PER_PERM - 1, PREP_END_CHILD0, Kb::ONE);

        prep.set(ROW_CHILD1, PREP_START_CHILD1, Kb::ONE);
        prep.set(ROW_CHILD1 + ROWS_PER_PERM - 1, PREP_ABSORB_CHILD1_CLAIM, Kb::ONE);
        prep.set(ROW_CHILD1 + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_CHILD1_TRANSCRIPT, Kb::ONE);
        prep.set(ROW_CHILD1 + 3 * ROWS_PER_PERM - 1, PREP_END_CHILD1, Kb::ONE);

        prep.set(ROW_STEP, PREP_START_STEP, Kb::ONE);
        prep.set(ROW_STEP + ROWS_PER_PERM - 1, PREP_ABSORB_STEP_OPRET, Kb::ONE);
        prep.set(ROW_STEP + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_STEP_TRANSCRIPT, Kb::ONE);
        prep.set(ROW_STEP + 3 * ROWS_PER_PERM - 1, PREP_END_STEP, Kb::ONE);

        prep.set(ROW_CLAIM, PREP_START_CLAIM, Kb::ONE);
        prep.set(ROW_CLAIM + ROWS_PER_PERM - 1, PREP_ABSORB_CLAIM_VK, Kb::ONE);
        prep.set(ROW_CLAIM + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_CLAIM_C0, Kb::ONE);
        prep.set(ROW_CLAIM + 3 * ROWS_PER_PERM - 1, PREP_ABSORB_CLAIM_C1, Kb::ONE);
        prep.set(ROW_CLAIM + 4 * ROWS_PER_PERM - 1, PREP_ABSORB_CLAIM_STEP, Kb::ONE);
        prep.set(ROW_CLAIM + 5 * ROWS_PER_PERM - 1, PREP_ABSORB_CLAIM_ACC, Kb::ONE);
        prep.set(ROW_CLAIM + 6 * ROWS_PER_PERM - 1, PREP_ABSORB_CLAIM_CAP, Kb::ONE);
        prep.set(ROW_CLAIM + 7 * ROWS_PER_PERM - 1, PREP_END_CLAIM, Kb::ONE);

        prep
    }

    fn eval<B: AirBuilder>(&self, builder: &mut B) {
        // 1. Base Poseidon2-16 round transitions, witness carries, and padding zeroing.
        assert_base_schedule_constraints(builder, COL_P2_STATE, FOLD_MAIN_WIDTH);

        let is_first = builder.is_first_row();
        let one = B::Expr::one();
        let base16 = B::Expr::from_kb(Kb::new(65_536));

        // Public inputs (degree 0)
        let asset_id: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(FOLD_PUB_ASSET_ID + j));
        let cur_opret_root: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(FOLD_PUB_OPRET_ROOT + j));
        let pcd_claim_digest: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(FOLD_PUB_PCD_CLAIM_DIGEST + j));
        let fold_vk_root: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(FOLD_PUB_FOLD_VK_ROOT + j));
        let cur_depth: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(FOLD_PUB_CUR_DEPTH + k));
        let total_minted: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(FOLD_PUB_TOTAL_MINTED + k));
        let total_burned: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(FOLD_PUB_TOTAL_BURNED + k));
        let cap: [B::Expr; 4] = core::array::from_fn(|k| builder.public_value(FOLD_PUB_CAP + k));

        // Child slot activation flags + canonical ordering (`child1_active => child0_active`)
        let child0_active = builder.main_local(FOLD_COL_CHILD0_ACTIVE);
        let child1_active = builder.main_local(FOLD_COL_CHILD1_ACTIVE);
        let child0_inactive = one.sub(&child0_active);
        let child1_inactive = one.sub(&child1_active);

        builder.assert_bool_when("child0_active_bool", &is_first, &child0_active);
        builder.assert_bool_when("child1_active_bool", &is_first, &child1_active);
        builder.assert_zero_when(
            "child_active_canonical_order",
            &is_first,
            child1_active.mul(&child0_inactive),
        );

        // Child 0/1 slot columns
        let c0_vk: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD0_VK_DIGEST + j));
        let c0_claim: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD0_CLAIM_DIGEST + j));
        let c0_trans: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD0_TRANSCRIPT_DIGEST + j));
        let c0_slot: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD0_SLOT_DIGEST + j));
        let c0_depth: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_CHILD0_DEPTH + k));
        let c0_minted: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_CHILD0_MINTED + k));
        let c0_burned: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_CHILD0_BURNED + k));

        let c1_vk: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD1_VK_DIGEST + j));
        let c1_claim: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD1_CLAIM_DIGEST + j));
        let c1_trans: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD1_TRANSCRIPT_DIGEST + j));
        let c1_slot: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD1_SLOT_DIGEST + j));
        let c1_depth: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_CHILD1_DEPTH + k));
        let c1_minted: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_CHILD1_MINTED + k));
        let c1_burned: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_CHILD1_BURNED + k));

        // Canonical zeroing of ALL inactive child slot columns (modeled on RecursionVmAir)
        for j in 0..8 {
            builder.assert_zero_when("child0_inactive_vk", &is_first, child0_inactive.mul(&c0_vk[j]));
            builder.assert_zero_when(
                "child0_inactive_claim",
                &is_first,
                child0_inactive.mul(&c0_claim[j]),
            );
            builder.assert_zero_when(
                "child0_inactive_trans",
                &is_first,
                child0_inactive.mul(&c0_trans[j]),
            );
            builder.assert_zero_when(
                "child0_inactive_slot",
                &is_first,
                child0_inactive.mul(&c0_slot[j]),
            );

            builder.assert_zero_when("child1_inactive_vk", &is_first, child1_inactive.mul(&c1_vk[j]));
            builder.assert_zero_when(
                "child1_inactive_claim",
                &is_first,
                child1_inactive.mul(&c1_claim[j]),
            );
            builder.assert_zero_when(
                "child1_inactive_trans",
                &is_first,
                child1_inactive.mul(&c1_trans[j]),
            );
            builder.assert_zero_when(
                "child1_inactive_slot",
                &is_first,
                child1_inactive.mul(&c1_slot[j]),
            );
        }
        for k in 0..4 {
            builder.assert_zero_when(
                "child0_inactive_minted",
                &is_first,
                child0_inactive.mul(&c0_minted[k]),
            );
            builder.assert_zero_when(
                "child0_inactive_burned",
                &is_first,
                child0_inactive.mul(&c0_burned[k]),
            );
            builder.assert_zero_when(
                "child1_inactive_minted",
                &is_first,
                child1_inactive.mul(&c1_minted[k]),
            );
            builder.assert_zero_when(
                "child1_inactive_burned",
                &is_first,
                child1_inactive.mul(&c1_burned[k]),
            );
        }

        // Active child depth must be >= 1, and inactive child depth + inv_sum == 0.
        assert_u64_active_nonzero(
            builder,
            "child0_depth_nonzero",
            &is_first,
            &child0_active,
            &c0_depth,
            &builder.main_local(FOLD_COL_CHILD0_DEPTH_INV_SUM),
        );
        assert_u64_active_nonzero(
            builder,
            "child1_depth_nonzero",
            &is_first,
            &child1_active,
            &c1_depth,
            &builder.main_local(FOLD_COL_CHILD1_DEPTH_INV_SUM),
        );

        // Distinct child claims when both slots are active (`child1_active => child0_claim != child1_claim`).
        let child_eq: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD_EQ + j));
        let child_diff_inv: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_CHILD_DIFF_INV + j));
        assert_digest_neq_when(
            builder,
            &is_first,
            &child1_active,
            &c0_claim,
            &c1_claim,
            &child_eq,
            &child_diff_inv,
            &builder.main_local(FOLD_COL_CHILD_NEQ_INV),
        );

        // Current step kind selectors (`1 = Transfer`, `2 = Mint`, `3 = Policy`)
        let step_kind = builder.main_local(FOLD_COL_STEP_KIND);
        let is_step_mint = builder.main_local(FOLD_COL_IS_STEP_MINT);
        let is_step_transfer = builder.main_local(FOLD_COL_IS_STEP_TRANSFER);
        let is_step_policy = builder.main_local(FOLD_COL_IS_STEP_POLICY);

        builder.assert_bool_when("step_is_mint_bool", &is_first, &is_step_mint);
        builder.assert_bool_when("step_is_transfer_bool", &is_first, &is_step_transfer);
        builder.assert_bool_when("step_is_policy_bool", &is_first, &is_step_policy);
        builder.assert_eq_when(
            "step_kind_partition",
            &is_first,
            &is_step_mint.add(&is_step_transfer).add(&is_step_policy),
            &one,
        );
        let expected_step_kind = is_step_transfer
            .scale(Kb::new(STEP_TAG_TRANSFER))
            .add(&is_step_mint.scale(Kb::new(STEP_TAG_MINT)))
            .add(&is_step_policy.scale(Kb::new(STEP_TAG_POLICY)));
        builder.assert_eq_when("step_kind_tag_match", &is_first, &step_kind, &expected_step_kind);

        let step_vk: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_STEP_VK_DIGEST + j));
        let step_trans: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_STEP_TRANSCRIPT_DIGEST + j));
        let step_digest: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(FOLD_COL_STEP_DIGEST + j));
        let step_minted: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_STEP_MINTED + k));
        let step_burned: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_STEP_BURNED + k));

        // Non-mint steps cannot mint; mint steps cannot burn.
        let not_step_mint = one.sub(&is_step_mint);
        for k in 0..4 {
            builder.assert_zero_when(
                "non_mint_step_minted_zero",
                &is_first,
                not_step_mint.mul(&step_minted[k]),
            );
            builder.assert_zero_when(
                "mint_step_burned_zero",
                &is_first,
                is_step_mint.mul(&step_burned[k]),
            );
        }

        // Depth witnesses & intermediates
        let depth_choose_c1 = builder.main_local(FOLD_COL_DEPTH_CHOOSE_C1);
        let max_depth: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_MAX_DEPTH + k));
        let depth_diff: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_DEPTH_DIFF + k));
        let c_depth_cmp: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_DEPTH_CMP + k));
        let c_cur_depth: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_CUR_DEPTH + k));

        let sum_children_minted: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_SUM_CHILDREN_MINTED + k));
        let c_mint_children: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_MINT_CHILDREN + k));
        let c_mint_total: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_MINT_TOTAL + k));
        let remaining_cap: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_REMAINING_CAP + k));
        let c_cap: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_CAP + k));

        let sum_children_burned: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_SUM_CHILDREN_BURNED + k));
        let c_burn_children: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_BURN_CHILDREN + k));
        let c_burn_total: [B::Expr; 3] =
            core::array::from_fn(|k| builder.main_local(FOLD_COL_C_BURN_TOTAL + k));

        // 2. Range checks on `"range_u16"` for all 64-bit limbs (17 x 4 = 68 lookups).
        for limbs in [
            &cur_depth,
            &total_minted,
            &total_burned,
            &cap,
            &c0_depth,
            &c0_minted,
            &c0_burned,
            &c1_depth,
            &c1_minted,
            &c1_burned,
            &step_minted,
            &step_burned,
            &max_depth,
            &depth_diff,
            &sum_children_minted,
            &remaining_cap,
            &sum_children_burned,
        ] {
            for limb in limbs {
                send_u16_range(builder, &is_first, limb);
            }
        }

        // 3. Monotonic DAG depth: cur_depth == max(c0_depth, c1_depth) + 1
        builder.assert_bool_when("depth_choose_c1_bool", &is_first, &depth_choose_c1);
        builder.assert_zero_when(
            "depth_choose_c1_inactive",
            &is_first,
            child1_inactive.mul(&depth_choose_c1),
        );
        for c in &c_depth_cmp {
            builder.assert_bool_when("depth_cmp_carry_bool", &is_first, c);
        }
        for k in 0..4 {
            // max_depth[k] == c0_depth[k] + depth_choose_c1 * (c1_depth[k] - c0_depth[k])
            let expected_max = c0_depth[k].add(&depth_choose_c1.mul(&c1_depth[k].sub(&c0_depth[k])));
            builder.assert_eq_when("depth_max_select", &is_first, &max_depth[k], &expected_max);

            // smaller[k] == c1_depth[k] + depth_choose_c1 * (c0_depth[k] - c1_depth[k])
            let smaller = c1_depth[k].add(&depth_choose_c1.mul(&c0_depth[k].sub(&c1_depth[k])));
            let lhs = if k == 0 {
                smaller.add(&depth_diff[k]).add(&depth_choose_c1)
            } else {
                smaller.add(&depth_diff[k]).add(&c_depth_cmp[k - 1])
            };
            let rhs = if k < 3 {
                max_depth[k].add(&base16.mul(&c_depth_cmp[k]))
            } else {
                max_depth[k].clone()
            };
            builder.assert_eq_when("depth_cmp_order", &is_first, &lhs, &rhs);
        }
        let zeros4 = [
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        assert_u64_add_plus_one_no_overflow(
            builder,
            "cur_depth_inc",
            &is_first,
            &max_depth,
            &zeros4,
            &cur_depth,
            &c_cur_depth,
        );

        // 4. Exact 64-bit DAG conservation & cap:
        //    total_minted == c0_minted + c1_minted + step_minted <= cap
        //    total_burned == c0_burned + c1_burned + step_burned
        assert_u64_add_no_overflow(
            builder,
            "fold_mint_children_add",
            &is_first,
            &c0_minted,
            &c1_minted,
            &sum_children_minted,
            &c_mint_children,
        );
        assert_u64_add_no_overflow(
            builder,
            "fold_mint_total_add",
            &is_first,
            &sum_children_minted,
            &step_minted,
            &total_minted,
            &c_mint_total,
        );
        assert_u64_add_no_overflow(
            builder,
            "fold_cap_bound",
            &is_first,
            &total_minted,
            &remaining_cap,
            &cap,
            &c_cap,
        );
        assert_u64_add_no_overflow(
            builder,
            "fold_burn_children_add",
            &is_first,
            &c0_burned,
            &c1_burned,
            &sum_children_burned,
            &c_burn_children,
        );
        assert_u64_add_no_overflow(
            builder,
            "fold_burn_total_add",
            &is_first,
            &sum_children_burned,
            &step_burned,
            &total_burned,
            &c_burn_total,
        );

        // 5. Domain-separated Poseidon2-16 recursion digests.
        // Call 0: child0_slot_digest (3 perms)
        let make_child_init = |vk: &[B::Expr; 8]| -> [B::Expr; 16] {
            [
                vk[0].clone(),
                vk[1].clone(),
                vk[2].clone(),
                vk[3].clone(),
                vk[4].clone(),
                vk[5].clone(),
                vk[6].clone(),
                vk[7].clone(),
                B::Expr::from_u32(AIR_DOMAIN_FOLD_CHILD),
                B::Expr::zero(),
                B::Expr::zero(),
                B::Expr::zero(),
                B::Expr::zero(),
                B::Expr::zero(),
                B::Expr::zero(),
                B::Expr::zero(),
            ]
        };

        let c0_init = make_child_init(&c0_vk);
        assert_perm_input(builder, "child0_slot_input", PREP_START_CHILD0, COL_P2_STATE, &c0_init);
        assert_sponge_absorb(
            builder,
            "child0_absorb_claim",
            PREP_ABSORB_CHILD0_CLAIM,
            COL_P2_STATE,
            &c0_claim,
        );
        assert_sponge_absorb(
            builder,
            "child0_absorb_transcript",
            PREP_ABSORB_CHILD0_TRANSCRIPT,
            COL_P2_STATE,
            &c0_trans,
        );
        assert_perm_digest_when(
            builder,
            "child0_slot_output",
            PREP_END_CHILD0,
            &child0_active,
            COL_P2_STATE,
            &c0_slot,
        );

        // Call 1: child1_slot_digest (3 perms)
        let c1_init = make_child_init(&c1_vk);
        assert_perm_input(builder, "child1_slot_input", PREP_START_CHILD1, COL_P2_STATE, &c1_init);
        assert_sponge_absorb(
            builder,
            "child1_absorb_claim",
            PREP_ABSORB_CHILD1_CLAIM,
            COL_P2_STATE,
            &c1_claim,
        );
        assert_sponge_absorb(
            builder,
            "child1_absorb_transcript",
            PREP_ABSORB_CHILD1_TRANSCRIPT,
            COL_P2_STATE,
            &c1_trans,
        );
        assert_perm_digest_when(
            builder,
            "child1_slot_output",
            PREP_END_CHILD1,
            &child1_active,
            COL_P2_STATE,
            &c1_slot,
        );

        // Call 2: step_digest (3 perms)
        let step_init: [B::Expr; 16] = [
            step_vk[0].clone(),
            step_vk[1].clone(),
            step_vk[2].clone(),
            step_vk[3].clone(),
            step_vk[4].clone(),
            step_vk[5].clone(),
            step_vk[6].clone(),
            step_vk[7].clone(),
            B::Expr::from_u32(AIR_DOMAIN_FOLD_STEP),
            step_kind,
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        assert_perm_input(builder, "step_digest_input", PREP_START_STEP, COL_P2_STATE, &step_init);
        assert_sponge_absorb(
            builder,
            "step_absorb_opret",
            PREP_ABSORB_STEP_OPRET,
            COL_P2_STATE,
            &cur_opret_root,
        );
        assert_sponge_absorb(
            builder,
            "step_absorb_transcript",
            PREP_ABSORB_STEP_TRANSCRIPT,
            COL_P2_STATE,
            &step_trans,
        );
        assert_perm_digest(builder, "step_digest_output", PREP_END_STEP, COL_P2_STATE, &step_digest);

        // Call 3: pcd_claim_digest (7 perms) -> must match public `pcd_claim_digest`
        let flags = child0_active.add(&child1_active.scale(Kb::TWO));
        let claim_init: [B::Expr; 16] = [
            asset_id[0].clone(),
            asset_id[1].clone(),
            asset_id[2].clone(),
            asset_id[3].clone(),
            asset_id[4].clone(),
            asset_id[5].clone(),
            asset_id[6].clone(),
            asset_id[7].clone(),
            B::Expr::from_u32(AIR_DOMAIN_FOLD_CLAIM),
            flags,
            cur_depth[0].clone(),
            cur_depth[1].clone(),
            cur_depth[2].clone(),
            cur_depth[3].clone(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        let acc_block: [B::Expr; 8] = [
            total_minted[0].clone(),
            total_minted[1].clone(),
            total_minted[2].clone(),
            total_minted[3].clone(),
            total_burned[0].clone(),
            total_burned[1].clone(),
            total_burned[2].clone(),
            total_burned[3].clone(),
        ];
        let cap_block: [B::Expr; 8] = [
            cap[0].clone(),
            cap[1].clone(),
            cap[2].clone(),
            cap[3].clone(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        assert_perm_input(builder, "pcd_claim_input", PREP_START_CLAIM, COL_P2_STATE, &claim_init);
        assert_sponge_absorb(
            builder,
            "pcd_claim_absorb_vk",
            PREP_ABSORB_CLAIM_VK,
            COL_P2_STATE,
            &fold_vk_root,
        );
        assert_sponge_absorb(
            builder,
            "pcd_claim_absorb_c0",
            PREP_ABSORB_CLAIM_C0,
            COL_P2_STATE,
            &c0_slot,
        );
        assert_sponge_absorb(
            builder,
            "pcd_claim_absorb_c1",
            PREP_ABSORB_CLAIM_C1,
            COL_P2_STATE,
            &c1_slot,
        );
        assert_sponge_absorb(
            builder,
            "pcd_claim_absorb_step",
            PREP_ABSORB_CLAIM_STEP,
            COL_P2_STATE,
            &step_digest,
        );
        assert_sponge_absorb(
            builder,
            "pcd_claim_absorb_acc",
            PREP_ABSORB_CLAIM_ACC,
            COL_P2_STATE,
            &acc_block,
        );
        assert_sponge_absorb(
            builder,
            "pcd_claim_absorb_cap",
            PREP_ABSORB_CLAIM_CAP,
            COL_P2_STATE,
            &cap_block,
        );
        assert_perm_digest(
            builder,
            "pcd_claim_output",
            PREP_END_CLAIM,
            COL_P2_STATE,
            &pcd_claim_digest,
        );
    }
}
