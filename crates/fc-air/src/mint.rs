//! `MintAir`: Rolling Mint-Authority Seal continuity + monotonic nonce + lifetime cap
//! over KoalaBear Poseidon2-16.
//!
//! Enforces:
//! - Rolling Mint-Authority Seal continuity (`old_mint_seal` -> `new_mint_seal`) via real 28-round
//!   Poseidon2-16 commitments over `(asset_id, cap, total_minted, mint_nonce, carrier_seal)`.
//! - PQ Bonsai carrier opening of `old_carrier_seal` (strictly binding `COIN_KIND_PQ_TAG = 1`).
//! - Monotonic 64-bit nonce: `new_nonce == old_nonce + 1` (no `u64` wraparound).
//! - Lifetime supply cap: `new_total_minted == old_total_minted + mint_amount` AND
//!   `new_total_minted + remaining_cap == cap` (all 64-bit values range-checked via 4 × 16-bit
//!   limbs on the `"range_u16"` LogUp bus so KoalaBear wraparound / overflow is impossible!).
//! - Strict positivity: `mint_amount > 0`.
//! - Minted output note commitment + packed 32-byte `OP_RETURN` root public input.

use crate::builder::{
    AirBuilder, FieldExpr, StepAir, TraceMatrix, assert_u64_active_nonzero,
    assert_u64_add_no_overflow, assert_u64_add_plus_one_no_overflow, compute_u64_add_carries,
    send_u16_range,
};
use crate::field::{Kb, digest_to_opret_bytes, u32_to_u16_limbs, u64_to_u16_limbs};
use crate::poseidon2::{
    AIR_DOMAIN_MINT_SEAL, AIR_DOMAIN_NOTE, AIR_DOMAIN_OPRET, AIR_DOMAIN_SEAL, COIN_KIND_PQ_TAG,
    PREP_BASE_WIDTH, ROWS_PER_PERM, STEP_TAG_MINT, assert_base_schedule_constraints,
    assert_perm_digest, assert_perm_input, assert_sponge_absorb, fill_base_prep_schedule,
    fill_poseidon2_perm_rows, fill_poseidon2_sponge_rows, poseidon2_mint_seal, poseidon2_note,
    poseidon2_seal, poseidon2_sponge_blocks,
};
use fc_boundary::Hash32;

// ============================================================================
// Public Input Layout (36 KoalaBear elements)
// ============================================================================

pub const MINT_PUB_ASSET_ID: usize = 0; // 8
pub const MINT_PUB_OPRET_ROOT: usize = 8; // 8
pub const MINT_PUB_OLD_MINT_SEAL: usize = 16; // 8
pub const MINT_PUB_NEW_MINT_SEAL: usize = 24; // 8
pub const MINT_PUB_CAP_LIMBS: usize = 32; // 4
pub const MINT_NUM_PUBLIC: usize = 36;

// ============================================================================
// Main Trace Column Layout (100 columns)
// ============================================================================

const COL_P2_STATE: usize = 0; // 16

const COL_OLD_TXID: usize = 16; // 8
const COL_OLD_VOUT: usize = 24; // 2
const COL_OLD_BLINDING: usize = 26; // 4
const COL_OLD_CARRIER_SEAL: usize = 30; // 8
const COL_NEW_CARRIER_SEAL: usize = 38; // 8

const COL_OUT_OWNER_SEAL: usize = 46; // 8
const COL_OUT_NONCE: usize = 54; // 3
const COL_OUT_NOTE_COMM: usize = 57; // 8

const COL_OLD_TOTAL: usize = 65; // 4
const COL_MINT_AMOUNT: usize = 69; // 4
const COL_NEW_TOTAL: usize = 73; // 4
const COL_REMAINING_CAP: usize = 77; // 4
const COL_OLD_NONCE: usize = 81; // 4
const COL_NEW_NONCE: usize = 85; // 4

const COL_C_TOTAL: usize = 89; // 3
const COL_C_CAP: usize = 92; // 3
const COL_C_NONCE: usize = 95; // 3
const COL_AMOUNT_INV_SUM: usize = 98; // 1

pub const MINT_MAIN_WIDTH: usize = 99;

// ============================================================================
// Poseidon2 Schedule: 13 Permutations = 377 Active Rows -> Height = 512 (2^9)
// ============================================================================

pub const MINT_NUM_PERMS: usize = 13;
pub const MINT_ACTIVE_ROWS: usize = MINT_NUM_PERMS * ROWS_PER_PERM; // 377
pub const MINT_HEIGHT: usize = 512;

const ROW_OLD_CARRIER: usize = 0; // perm 0 (1 perm)
const ROW_OLD_MINT: usize = ROWS_PER_PERM; // perms 1..3 (3 perms)
const ROW_NEW_MINT: usize = 4 * ROWS_PER_PERM; // perms 4..6 (3 perms)
const ROW_OUT_NOTE: usize = 7 * ROWS_PER_PERM; // perms 7..8 (2 perms)
const ROW_OPRET: usize = 9 * ROWS_PER_PERM; // perms 9..12 (4 perms)

const PREP_START_OLD_CARRIER: usize = PREP_BASE_WIDTH;
const PREP_END_OLD_CARRIER: usize = PREP_BASE_WIDTH + 1;

const PREP_START_OLD_MINT: usize = PREP_BASE_WIDTH + 2;
const PREP_ABSORB_OLD_MINT_STATE: usize = PREP_BASE_WIDTH + 3;
const PREP_ABSORB_OLD_MINT_CARRIER: usize = PREP_BASE_WIDTH + 4;
const PREP_END_OLD_MINT: usize = PREP_BASE_WIDTH + 5;

const PREP_START_NEW_MINT: usize = PREP_BASE_WIDTH + 6;
const PREP_ABSORB_NEW_MINT_STATE: usize = PREP_BASE_WIDTH + 7;
const PREP_ABSORB_NEW_MINT_CARRIER: usize = PREP_BASE_WIDTH + 8;
const PREP_END_NEW_MINT: usize = PREP_BASE_WIDTH + 9;

const PREP_START_OUT_NOTE: usize = PREP_BASE_WIDTH + 10;
const PREP_ABSORB_OUT_NOTE: usize = PREP_BASE_WIDTH + 11;
const PREP_END_OUT_NOTE: usize = PREP_BASE_WIDTH + 12;

const PREP_START_OPRET: usize = PREP_BASE_WIDTH + 13;
const PREP_ABSORB_OPRET_OLD: usize = PREP_BASE_WIDTH + 14;
const PREP_ABSORB_OPRET_NEW: usize = PREP_BASE_WIDTH + 15;
const PREP_ABSORB_OPRET_NOTE: usize = PREP_BASE_WIDTH + 16;
const PREP_END_OPRET: usize = PREP_BASE_WIDTH + 17;

pub const MINT_PREP_WIDTH: usize = PREP_BASE_WIDTH + 18; // 39

// ============================================================================
// Witness & Instance Structs
// ============================================================================

/// High-level witness for a single rolling Mint-Authority Seal step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintWitness {
    pub asset_id: [Kb; 8],
    pub cap: u64,
    pub old_total_minted: u64,
    pub mint_amount: u64,
    pub old_nonce: u64,
    pub old_carrier_txid: [Kb; 8],
    pub old_carrier_vout: u32,
    pub old_carrier_blinding: [Kb; 4],
    pub new_carrier_seal: [Kb; 8],
    pub out_owner_seal: [Kb; 8],
    pub out_nonce: [Kb; 3],
}

/// Generated `MintAir` instance (trace + public inputs + packed 32-byte `OP_RETURN`).
#[derive(Clone, Debug)]
pub struct MintInstance {
    pub trace: TraceMatrix,
    pub public_values: Vec<Kb>,
    pub old_mint_seal: [Kb; 8],
    pub new_mint_seal: [Kb; 8],
    pub opret_root: [Kb; 8],
    pub opret_bytes: Hash32,
}

/// Rolling Mint-Authority Seal step AIR over KoalaBear Poseidon2-16.
#[derive(Clone, Copy, Debug, Default)]
pub struct MintAir;

impl MintAir {
    /// Generate an honest `MintAir` trace & public inputs from `MintWitness`.
    pub fn build_trace(witness: &MintWitness) -> Result<MintInstance, &'static str> {
        if witness.mint_amount == 0 {
            return Err("mint_amount must be > 0");
        }
        let (new_total, c_total) =
            compute_u64_add_carries(witness.old_total_minted, witness.mint_amount, 0)
                .ok_or("mint total overflowed u64")?;
        if new_total > witness.cap {
            return Err("mint exceeds lifetime cap");
        }
        let remaining_cap = witness.cap - new_total;
        let (cap_check, c_cap) = compute_u64_add_carries(new_total, remaining_cap, 0)
            .ok_or("cap carry computation failed")?;
        debug_assert_eq!(cap_check, witness.cap);

        let (new_nonce, c_nonce) = compute_u64_add_carries(witness.old_nonce, 0, 1)
            .ok_or("mint nonce overflowed u64")?;

        let cap_limbs = u64_to_u16_limbs(witness.cap);
        let old_total_limbs = u64_to_u16_limbs(witness.old_total_minted);
        let mint_amount_limbs = u64_to_u16_limbs(witness.mint_amount);
        let new_total_limbs = u64_to_u16_limbs(new_total);
        let remaining_cap_limbs = u64_to_u16_limbs(remaining_cap);
        let old_nonce_limbs = u64_to_u16_limbs(witness.old_nonce);
        let new_nonce_limbs = u64_to_u16_limbs(new_nonce);
        let old_vout_limbs = u32_to_u16_limbs(witness.old_carrier_vout);

        let amount_inv_sum = (mint_amount_limbs[0]
            + mint_amount_limbs[1]
            + mint_amount_limbs[2]
            + mint_amount_limbs[3])
            .inv()
            .unwrap();

        let old_carrier_seal = poseidon2_seal(
            witness.old_carrier_txid,
            old_vout_limbs,
            witness.old_carrier_blinding,
        );
        let old_mint_seal = poseidon2_mint_seal(
            witness.asset_id,
            cap_limbs,
            old_total_limbs,
            old_nonce_limbs,
            old_carrier_seal,
        );
        let new_mint_seal = poseidon2_mint_seal(
            witness.asset_id,
            cap_limbs,
            new_total_limbs,
            new_nonce_limbs,
            witness.new_carrier_seal,
        );
        let out_note_comm = poseidon2_note(
            witness.asset_id,
            mint_amount_limbs,
            witness.out_owner_seal,
            witness.out_nonce,
        );

        let opret_cap = [
            Kb::new(AIR_DOMAIN_OPRET),
            Kb::new(STEP_TAG_MINT),
            cap_limbs[0],
            cap_limbs[1],
            cap_limbs[2],
            cap_limbs[3],
            Kb::ZERO,
            Kb::ZERO,
        ];
        let opret_root = poseidon2_sponge_blocks(
            &[witness.asset_id, old_mint_seal, new_mint_seal, out_note_comm],
            opret_cap,
        );
        let opret_bytes = digest_to_opret_bytes(opret_root);

        let mut trace = TraceMatrix::zeros(MINT_HEIGHT, MINT_MAIN_WIDTH);
        for row in 0..MINT_ACTIVE_ROWS {
            let r = trace.row_mut(row);
            r[COL_OLD_TXID..COL_OLD_TXID + 8].copy_from_slice(&witness.old_carrier_txid);
            r[COL_OLD_VOUT..COL_OLD_VOUT + 2].copy_from_slice(&old_vout_limbs);
            r[COL_OLD_BLINDING..COL_OLD_BLINDING + 4]
                .copy_from_slice(&witness.old_carrier_blinding);
            r[COL_OLD_CARRIER_SEAL..COL_OLD_CARRIER_SEAL + 8].copy_from_slice(&old_carrier_seal);
            r[COL_NEW_CARRIER_SEAL..COL_NEW_CARRIER_SEAL + 8]
                .copy_from_slice(&witness.new_carrier_seal);

            r[COL_OUT_OWNER_SEAL..COL_OUT_OWNER_SEAL + 8].copy_from_slice(&witness.out_owner_seal);
            r[COL_OUT_NONCE..COL_OUT_NONCE + 3].copy_from_slice(&witness.out_nonce);
            r[COL_OUT_NOTE_COMM..COL_OUT_NOTE_COMM + 8].copy_from_slice(&out_note_comm);

            r[COL_OLD_TOTAL..COL_OLD_TOTAL + 4].copy_from_slice(&old_total_limbs);
            r[COL_MINT_AMOUNT..COL_MINT_AMOUNT + 4].copy_from_slice(&mint_amount_limbs);
            r[COL_NEW_TOTAL..COL_NEW_TOTAL + 4].copy_from_slice(&new_total_limbs);
            r[COL_REMAINING_CAP..COL_REMAINING_CAP + 4].copy_from_slice(&remaining_cap_limbs);
            r[COL_OLD_NONCE..COL_OLD_NONCE + 4].copy_from_slice(&old_nonce_limbs);
            r[COL_NEW_NONCE..COL_NEW_NONCE + 4].copy_from_slice(&new_nonce_limbs);

            r[COL_C_TOTAL..COL_C_TOTAL + 3].copy_from_slice(&c_total);
            r[COL_C_CAP..COL_C_CAP + 3].copy_from_slice(&c_cap);
            r[COL_C_NONCE..COL_C_NONCE + 3].copy_from_slice(&c_nonce);
            r[COL_AMOUNT_INV_SUM] = amount_inv_sum;
        }

        // Populate all 13 Poseidon2-16 permutations into columns `0..16`.
        let mut s_carrier = [Kb::ZERO; 16];
        s_carrier[0] = Kb::new(AIR_DOMAIN_SEAL);
        s_carrier[1..9].copy_from_slice(&witness.old_carrier_txid);
        s_carrier[9..11].copy_from_slice(&old_vout_limbs);
        s_carrier[11] = Kb::new(COIN_KIND_PQ_TAG);
        s_carrier[12..16].copy_from_slice(&witness.old_carrier_blinding);
        let _ = fill_poseidon2_perm_rows(&mut trace, ROW_OLD_CARRIER, COL_P2_STATE, s_carrier);

        let mint_cap = [
            Kb::new(AIR_DOMAIN_MINT_SEAL),
            cap_limbs[0],
            cap_limbs[1],
            cap_limbs[2],
            cap_limbs[3],
            Kb::ZERO,
            Kb::ZERO,
            Kb::ZERO,
        ];
        let old_state_block = [
            old_total_limbs[0],
            old_total_limbs[1],
            old_total_limbs[2],
            old_total_limbs[3],
            old_nonce_limbs[0],
            old_nonce_limbs[1],
            old_nonce_limbs[2],
            old_nonce_limbs[3],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OLD_MINT,
            COL_P2_STATE,
            &[witness.asset_id, old_state_block, old_carrier_seal],
            mint_cap,
        );
        debug_assert_eq!(d, old_mint_seal);

        let new_state_block = [
            new_total_limbs[0],
            new_total_limbs[1],
            new_total_limbs[2],
            new_total_limbs[3],
            new_nonce_limbs[0],
            new_nonce_limbs[1],
            new_nonce_limbs[2],
            new_nonce_limbs[3],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_NEW_MINT,
            COL_P2_STATE,
            &[witness.asset_id, new_state_block, witness.new_carrier_seal],
            mint_cap,
        );
        debug_assert_eq!(d, new_mint_seal);

        let note_cap = [
            Kb::new(AIR_DOMAIN_NOTE),
            mint_amount_limbs[0],
            mint_amount_limbs[1],
            mint_amount_limbs[2],
            mint_amount_limbs[3],
            witness.out_nonce[0],
            witness.out_nonce[1],
            witness.out_nonce[2],
        ];
        let (d, _) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OUT_NOTE,
            COL_P2_STATE,
            &[witness.asset_id, witness.out_owner_seal],
            note_cap,
        );
        debug_assert_eq!(d, out_note_comm);

        let (d, end_row) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OPRET,
            COL_P2_STATE,
            &[witness.asset_id, old_mint_seal, new_mint_seal, out_note_comm],
            opret_cap,
        );
        debug_assert_eq!(d, opret_root);
        debug_assert_eq!(end_row, MINT_ACTIVE_ROWS);

        let mut public_values = Vec::with_capacity(MINT_NUM_PUBLIC);
        public_values.extend_from_slice(&witness.asset_id);
        public_values.extend_from_slice(&opret_root);
        public_values.extend_from_slice(&old_mint_seal);
        public_values.extend_from_slice(&new_mint_seal);
        public_values.extend_from_slice(&cap_limbs);

        Ok(MintInstance {
            trace,
            public_values,
            old_mint_seal,
            new_mint_seal,
            opret_root,
            opret_bytes,
        })
    }
}

impl StepAir for MintAir {
    fn name(&self) -> &'static str {
        "MintAir"
    }
    fn height(&self) -> usize {
        MINT_HEIGHT
    }
    fn num_main_cols(&self) -> usize {
        MINT_MAIN_WIDTH
    }
    fn num_prep_cols(&self) -> usize {
        MINT_PREP_WIDTH
    }
    fn num_public_values(&self) -> usize {
        MINT_NUM_PUBLIC
    }

    fn preprocessed_trace(&self) -> TraceMatrix {
        let mut prep = TraceMatrix::zeros(MINT_HEIGHT, MINT_PREP_WIDTH);
        fill_base_prep_schedule(&mut prep, MINT_NUM_PERMS);

        prep.set(ROW_OLD_CARRIER, PREP_START_OLD_CARRIER, Kb::ONE);
        prep.set(ROW_OLD_CARRIER + ROWS_PER_PERM - 1, PREP_END_OLD_CARRIER, Kb::ONE);

        prep.set(ROW_OLD_MINT, PREP_START_OLD_MINT, Kb::ONE);
        prep.set(ROW_OLD_MINT + ROWS_PER_PERM - 1, PREP_ABSORB_OLD_MINT_STATE, Kb::ONE);
        prep.set(ROW_OLD_MINT + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_OLD_MINT_CARRIER, Kb::ONE);
        prep.set(ROW_OLD_MINT + 3 * ROWS_PER_PERM - 1, PREP_END_OLD_MINT, Kb::ONE);

        prep.set(ROW_NEW_MINT, PREP_START_NEW_MINT, Kb::ONE);
        prep.set(ROW_NEW_MINT + ROWS_PER_PERM - 1, PREP_ABSORB_NEW_MINT_STATE, Kb::ONE);
        prep.set(ROW_NEW_MINT + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_NEW_MINT_CARRIER, Kb::ONE);
        prep.set(ROW_NEW_MINT + 3 * ROWS_PER_PERM - 1, PREP_END_NEW_MINT, Kb::ONE);

        prep.set(ROW_OUT_NOTE, PREP_START_OUT_NOTE, Kb::ONE);
        prep.set(ROW_OUT_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_OUT_NOTE, Kb::ONE);
        prep.set(ROW_OUT_NOTE + 2 * ROWS_PER_PERM - 1, PREP_END_OUT_NOTE, Kb::ONE);

        prep.set(ROW_OPRET, PREP_START_OPRET, Kb::ONE);
        prep.set(ROW_OPRET + ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_OLD, Kb::ONE);
        prep.set(ROW_OPRET + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_NEW, Kb::ONE);
        prep.set(ROW_OPRET + 3 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_NOTE, Kb::ONE);
        prep.set(ROW_OPRET + 4 * ROWS_PER_PERM - 1, PREP_END_OPRET, Kb::ONE);

        prep
    }

    fn eval<B: AirBuilder>(&self, builder: &mut B) {
        // 1. Base Poseidon2-16 rounds, witness carries, and padding zeroing.
        assert_base_schedule_constraints(builder, COL_P2_STATE, MINT_MAIN_WIDTH);

        let is_first = builder.is_first_row();
        let one = B::Expr::one();

        let asset_id: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(MINT_PUB_ASSET_ID + j));
        let opret_root: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(MINT_PUB_OPRET_ROOT + j));
        let old_mint_seal: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(MINT_PUB_OLD_MINT_SEAL + j));
        let new_mint_seal: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(MINT_PUB_NEW_MINT_SEAL + j));
        let cap_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(MINT_PUB_CAP_LIMBS + k));

        let old_total: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_OLD_TOTAL + k));
        let mint_amount: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_MINT_AMOUNT + k));
        let new_total: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_NEW_TOTAL + k));
        let remaining_cap: [B::Expr; 4] =
            core::array::from_fn(|k| builder.main_local(COL_REMAINING_CAP + k));
        let old_nonce: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_OLD_NONCE + k));
        let new_nonce: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_NEW_NONCE + k));

        let c_total: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_TOTAL + k));
        let c_cap: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_CAP + k));
        let c_nonce: [B::Expr; 3] = core::array::from_fn(|k| builder.main_local(COL_C_NONCE + k));

        // 2. Range checks on `"range_u16"` for all 64-bit limbs and vout.
        for limbs in [
            &cap_limbs,
            &old_total,
            &mint_amount,
            &new_total,
            &remaining_cap,
            &old_nonce,
            &new_nonce,
        ] {
            for limb in limbs {
                send_u16_range(builder, &is_first, limb);
            }
        }
        send_u16_range(builder, &is_first, &builder.main_local(COL_OLD_VOUT));
        send_u16_range(builder, &is_first, &builder.main_local(COL_OLD_VOUT + 1));

        // 3. Lifetime cap & monotonic nonce arithmetic (exact 64-bit, zero overflow).
        // new_total == old_total + mint_amount (no 64-bit wraparound)
        assert_u64_add_no_overflow(
            builder,
            "mint_total_add",
            &is_first,
            &old_total,
            &mint_amount,
            &new_total,
            &c_total,
        );
        // cap == new_total + remaining_cap (proves new_total <= cap over Z!)
        assert_u64_add_no_overflow(
            builder,
            "mint_cap_check",
            &is_first,
            &new_total,
            &remaining_cap,
            &cap_limbs,
            &c_cap,
        );
        // new_nonce == old_nonce + 1 (monotonic nonce, no 64-bit wraparound)
        let zeros4 = [
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        assert_u64_add_plus_one_no_overflow(
            builder,
            "mint_nonce_inc",
            &is_first,
            &old_nonce,
            &zeros4,
            &new_nonce,
            &c_nonce,
        );
        // mint_amount > 0
        assert_u64_active_nonzero(
            builder,
            "mint_amount_nonzero",
            &is_first,
            &one,
            &mint_amount,
            &builder.main_local(COL_AMOUNT_INV_SUM),
        );

        // 4. Poseidon2-16 commitments.
        let old_carrier_seal: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_OLD_CARRIER_SEAL + j));
        let new_carrier_seal: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_NEW_CARRIER_SEAL + j));
        let out_owner_seal: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_OUT_OWNER_SEAL + j));
        let out_note_comm: [B::Expr; 8] =
            core::array::from_fn(|j| builder.main_local(COL_OUT_NOTE_COMM + j));

        // Call 0: old_carrier_seal opening (PQ Bonsai carrier)
        let carrier_in: [B::Expr; 16] = [
            B::Expr::from_u32(AIR_DOMAIN_SEAL),
            builder.main_local(COL_OLD_TXID),
            builder.main_local(COL_OLD_TXID + 1),
            builder.main_local(COL_OLD_TXID + 2),
            builder.main_local(COL_OLD_TXID + 3),
            builder.main_local(COL_OLD_TXID + 4),
            builder.main_local(COL_OLD_TXID + 5),
            builder.main_local(COL_OLD_TXID + 6),
            builder.main_local(COL_OLD_TXID + 7),
            builder.main_local(COL_OLD_VOUT),
            builder.main_local(COL_OLD_VOUT + 1),
            B::Expr::from_u32(COIN_KIND_PQ_TAG),
            builder.main_local(COL_OLD_BLINDING),
            builder.main_local(COL_OLD_BLINDING + 1),
            builder.main_local(COL_OLD_BLINDING + 2),
            builder.main_local(COL_OLD_BLINDING + 3),
        ];
        assert_perm_input(
            builder,
            "old_carrier_input",
            PREP_START_OLD_CARRIER,
            COL_P2_STATE,
            &carrier_in,
        );
        assert_perm_digest(
            builder,
            "old_carrier_output",
            PREP_END_OLD_CARRIER,
            COL_P2_STATE,
            &old_carrier_seal,
        );

        // Call 1 & 2: old_mint_seal & new_mint_seal 3-perm sponges
        let mint_init: [B::Expr; 16] = [
            asset_id[0].clone(),
            asset_id[1].clone(),
            asset_id[2].clone(),
            asset_id[3].clone(),
            asset_id[4].clone(),
            asset_id[5].clone(),
            asset_id[6].clone(),
            asset_id[7].clone(),
            B::Expr::from_u32(AIR_DOMAIN_MINT_SEAL),
            cap_limbs[0].clone(),
            cap_limbs[1].clone(),
            cap_limbs[2].clone(),
            cap_limbs[3].clone(),
            B::Expr::zero(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        let old_state_block: [B::Expr; 8] = [
            old_total[0].clone(),
            old_total[1].clone(),
            old_total[2].clone(),
            old_total[3].clone(),
            old_nonce[0].clone(),
            old_nonce[1].clone(),
            old_nonce[2].clone(),
            old_nonce[3].clone(),
        ];
        assert_perm_input(builder, "old_mint_input", PREP_START_OLD_MINT, COL_P2_STATE, &mint_init);
        assert_sponge_absorb(
            builder,
            "old_mint_absorb_state",
            PREP_ABSORB_OLD_MINT_STATE,
            COL_P2_STATE,
            &old_state_block,
        );
        assert_sponge_absorb(
            builder,
            "old_mint_absorb_carrier",
            PREP_ABSORB_OLD_MINT_CARRIER,
            COL_P2_STATE,
            &old_carrier_seal,
        );
        assert_perm_digest(
            builder,
            "old_mint_output",
            PREP_END_OLD_MINT,
            COL_P2_STATE,
            &old_mint_seal,
        );

        let new_state_block: [B::Expr; 8] = [
            new_total[0].clone(),
            new_total[1].clone(),
            new_total[2].clone(),
            new_total[3].clone(),
            new_nonce[0].clone(),
            new_nonce[1].clone(),
            new_nonce[2].clone(),
            new_nonce[3].clone(),
        ];
        assert_perm_input(builder, "new_mint_input", PREP_START_NEW_MINT, COL_P2_STATE, &mint_init);
        assert_sponge_absorb(
            builder,
            "new_mint_absorb_state",
            PREP_ABSORB_NEW_MINT_STATE,
            COL_P2_STATE,
            &new_state_block,
        );
        assert_sponge_absorb(
            builder,
            "new_mint_absorb_carrier",
            PREP_ABSORB_NEW_MINT_CARRIER,
            COL_P2_STATE,
            &new_carrier_seal,
        );
        assert_perm_digest(
            builder,
            "new_mint_output",
            PREP_END_NEW_MINT,
            COL_P2_STATE,
            &new_mint_seal,
        );

        // Call 3: out_note_comm
        let note_init: [B::Expr; 16] = [
            asset_id[0].clone(),
            asset_id[1].clone(),
            asset_id[2].clone(),
            asset_id[3].clone(),
            asset_id[4].clone(),
            asset_id[5].clone(),
            asset_id[6].clone(),
            asset_id[7].clone(),
            B::Expr::from_u32(AIR_DOMAIN_NOTE),
            mint_amount[0].clone(),
            mint_amount[1].clone(),
            mint_amount[2].clone(),
            mint_amount[3].clone(),
            builder.main_local(COL_OUT_NONCE),
            builder.main_local(COL_OUT_NONCE + 1),
            builder.main_local(COL_OUT_NONCE + 2),
        ];
        assert_perm_input(builder, "mint_note_input", PREP_START_OUT_NOTE, COL_P2_STATE, &note_init);
        assert_sponge_absorb(
            builder,
            "mint_note_absorb",
            PREP_ABSORB_OUT_NOTE,
            COL_P2_STATE,
            &out_owner_seal,
        );
        assert_perm_digest(
            builder,
            "mint_note_output",
            PREP_END_OUT_NOTE,
            COL_P2_STATE,
            &out_note_comm,
        );

        // Call 4: OP_RETURN root 4-perm sponge -> must equal public opret_root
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
            B::Expr::from_u32(STEP_TAG_MINT),
            cap_limbs[0].clone(),
            cap_limbs[1].clone(),
            cap_limbs[2].clone(),
            cap_limbs[3].clone(),
            B::Expr::zero(),
            B::Expr::zero(),
        ];
        assert_perm_input(builder, "mint_opret_input", PREP_START_OPRET, COL_P2_STATE, &opret_init);
        assert_sponge_absorb(
            builder,
            "mint_opret_absorb_old",
            PREP_ABSORB_OPRET_OLD,
            COL_P2_STATE,
            &old_mint_seal,
        );
        assert_sponge_absorb(
            builder,
            "mint_opret_absorb_new",
            PREP_ABSORB_OPRET_NEW,
            COL_P2_STATE,
            &new_mint_seal,
        );
        assert_sponge_absorb(
            builder,
            "mint_opret_absorb_note",
            PREP_ABSORB_OPRET_NOTE,
            COL_P2_STATE,
            &out_note_comm,
        );
        assert_perm_digest(builder, "mint_opret_output", PREP_END_OPRET, COL_P2_STATE, &opret_root);
    }
}
