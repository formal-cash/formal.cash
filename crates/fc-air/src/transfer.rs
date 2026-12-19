//! `TransferAir`: 2-in / 2-out shielded spend + optional burn over KoalaBear Poseidon2-16.
//!
//! Enforces:
//! - Exact 64-bit value conservation `in0 + in1 == out0 + out1 + burn` via 4 × 16-bit limbs + carries
//!   (no KoalaBear 31-bit wraparound; exact over $\mathbb{Z}$ up to $2^{65} - 2$).
//! - Shared `"range_u16"` LogUp bus checks on all 64-bit amounts, sums, and `u32` vout limbs.
//! - Non-zero amount checks (`amount > 0`) for active notes and canonical zeroing for inactive slots.
//! - Distinct input seals (`in1_active => in_seal0 != in_seal1`, preventing `Nodup` duplicate-input attacks).
//! - Real 28-round Plonky3-compatible KoalaBear Poseidon2-16 permutations for:
//!   - Input 0 & Input 1 blinded-seal openings (strictly binding `COIN_KIND_PQ_TAG = 1`),
//!   - Input 0/1 & Output 0/1 note commitments,
//!   - `OP_RETURN` commitment root (8 KoalaBear limbs packed into 32 bytes via `fc_boundary::pack_koala_root`).

use crate::builder::{
    AirBuilder, FieldExpr, StepAir, TraceMatrix, assert_conservation_2in_2out_burn,
    assert_digest_neq_when, assert_u64_active_nonzero, compute_conservation_witness,
    compute_digest_neq_witness, send_u16_range,
};
use crate::field::{
    Kb, digest_to_opret_bytes, u32_to_u16_limbs, u64_to_u16_limbs,
};
use crate::poseidon2::{
    AIR_DOMAIN_NOTE, AIR_DOMAIN_OPRET, AIR_DOMAIN_SEAL, COIN_KIND_PQ_TAG, PREP_BASE_WIDTH,
    ROWS_PER_PERM, STEP_TAG_TRANSFER, assert_base_schedule_constraints, assert_perm_digest,
    assert_perm_digest_when, assert_perm_input, assert_sponge_absorb, fill_base_prep_schedule,
    fill_poseidon2_perm_rows, fill_poseidon2_sponge_rows, poseidon2_note, poseidon2_seal,
    poseidon2_sponge_blocks,
};
use fc_boundary::Hash32;

// ============================================================================
// Public Input Layout (36 KoalaBear elements)
// ============================================================================

pub const TRANSFER_PUB_ASSET_ID: usize = 0; // 8
pub const TRANSFER_PUB_OPRET_ROOT: usize = 8; // 8
pub const TRANSFER_PUB_IN_SEAL0: usize = 16; // 8
pub const TRANSFER_PUB_IN_SEAL1: usize = 24; // 8
pub const TRANSFER_PUB_BURN_LIMBS: usize = 32; // 4 (16-bit limbs: zero 31-bit wraparound for full u64!)
pub const TRANSFER_NUM_PUBLIC: usize = 36;

// ============================================================================
// Main Trace Column Layout (156 columns)
// ============================================================================

const COL_P2_STATE: usize = 0; // 16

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

const COL_IN0_LIMBS: usize = 72; // 4
const COL_IN1_LIMBS: usize = 76; // 4
const COL_OUT0_LIMBS: usize = 80; // 4
const COL_OUT1_LIMBS: usize = 84; // 4
const COL_SUM_LIMBS: usize = 88; // 4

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

const COL_IN0_NOTE_COMM: usize = 124; // 8
const COL_IN1_NOTE_COMM: usize = 132; // 8
const COL_OUT0_NOTE_COMM: usize = 140; // 8
const COL_OUT1_NOTE_COMM: usize = 148; // 8

pub const TRANSFER_MAIN_WIDTH: usize = 156;

// ============================================================================
// Poseidon2 Schedule: 15 Permutations = 435 Active Rows -> Height = 512 (2^9)
// ============================================================================

pub const TRANSFER_NUM_PERMS: usize = 15;
pub const TRANSFER_ACTIVE_ROWS: usize = TRANSFER_NUM_PERMS * ROWS_PER_PERM; // 435
pub const TRANSFER_HEIGHT: usize = 512;

// Permutation start row indices:
const ROW_IN0_SEAL: usize = 0; // perm 0 (1 perm)
const ROW_IN1_SEAL: usize = ROWS_PER_PERM; // perm 1 (1 perm)
const ROW_IN0_NOTE: usize = 2 * ROWS_PER_PERM; // perms 2..3 (2 perms)
const ROW_IN1_NOTE: usize = 4 * ROWS_PER_PERM; // perms 4..5 (2 perms)
const ROW_OUT0_NOTE: usize = 6 * ROWS_PER_PERM; // perms 6..7 (2 perms)
const ROW_OUT1_NOTE: usize = 8 * ROWS_PER_PERM; // perms 8..9 (2 perms)
const ROW_OPRET: usize = 10 * ROWS_PER_PERM; // perms 10..14 (5 perms)

// Preprocessed call selector columns (appended after PREP_BASE_WIDTH = 21):
const PREP_START_IN0_SEAL: usize = PREP_BASE_WIDTH;
const PREP_END_IN0_SEAL: usize = PREP_BASE_WIDTH + 1;
const PREP_START_IN1_SEAL: usize = PREP_BASE_WIDTH + 2;
const PREP_END_IN1_SEAL: usize = PREP_BASE_WIDTH + 3;

const PREP_START_IN0_NOTE: usize = PREP_BASE_WIDTH + 4;
const PREP_ABSORB_IN0_NOTE: usize = PREP_BASE_WIDTH + 5;
const PREP_END_IN0_NOTE: usize = PREP_BASE_WIDTH + 6;

const PREP_START_IN1_NOTE: usize = PREP_BASE_WIDTH + 7;
const PREP_ABSORB_IN1_NOTE: usize = PREP_BASE_WIDTH + 8;
const PREP_END_IN1_NOTE: usize = PREP_BASE_WIDTH + 9;

const PREP_START_OUT0_NOTE: usize = PREP_BASE_WIDTH + 10;
const PREP_ABSORB_OUT0_NOTE: usize = PREP_BASE_WIDTH + 11;
const PREP_END_OUT0_NOTE: usize = PREP_BASE_WIDTH + 12;

const PREP_START_OUT1_NOTE: usize = PREP_BASE_WIDTH + 13;
const PREP_ABSORB_OUT1_NOTE: usize = PREP_BASE_WIDTH + 14;
const PREP_END_OUT1_NOTE: usize = PREP_BASE_WIDTH + 15;

const PREP_START_OPRET: usize = PREP_BASE_WIDTH + 16;
const PREP_ABSORB_OPRET_IN0: usize = PREP_BASE_WIDTH + 17;
const PREP_ABSORB_OPRET_IN1: usize = PREP_BASE_WIDTH + 18;
const PREP_ABSORB_OPRET_OUT0: usize = PREP_BASE_WIDTH + 19;
const PREP_ABSORB_OPRET_OUT1: usize = PREP_BASE_WIDTH + 20;
const PREP_END_OPRET: usize = PREP_BASE_WIDTH + 21;

pub const TRANSFER_PREP_WIDTH: usize = PREP_BASE_WIDTH + 22; // 43

// ============================================================================
// Witness Input Structs
// ============================================================================

/// Witness opening for a single shielded input note spent in `TransferAir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransferInputNote {
    pub amount: u64,
    pub txid: [Kb; 8],
    pub vout: u32,
    pub blinding: [Kb; 4],
    pub nonce: [Kb; 3],
}

/// Output note created in `TransferAir`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransferOutputNote {
    pub amount: u64,
    pub owner_seal: [Kb; 8],
    pub nonce: [Kb; 3],
}

/// Complete high-level witness for a 2-in / 2-out (+ optional burn) shielded transfer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransferWitness {
    pub asset_id: [Kb; 8],
    pub in0: TransferInputNote,
    pub in1: Option<TransferInputNote>,
    pub out0: Option<TransferOutputNote>,
    pub out1: Option<TransferOutputNote>,
    pub burn: u64,
}

/// Generated `TransferAir` instance (trace + public inputs + packed 32-byte `OP_RETURN`).
#[derive(Clone, Debug)]
pub struct TransferInstance {
    pub trace: TraceMatrix,
    pub public_values: Vec<Kb>,
    pub opret_root: [Kb; 8],
    pub opret_bytes: Hash32,
}

/// 2-in / 2-out shielded transfer + burn KoalaBear Poseidon2 step AIR.
#[derive(Clone, Copy, Debug, Default)]
pub struct TransferAir;

impl TransferAir {
    /// Generate an honest witness trace and public inputs from `TransferWitness`.
    /// Returns `Err` if conservation, positivity, or distinct-input-seal invariants fail.
    pub fn build_trace(witness: &TransferWitness) -> Result<TransferInstance, &'static str> {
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

        let (sum_limbs, cin, cout) = compute_conservation_witness(
            witness.in0.amount,
            in1_amount,
            out0_amount,
            out1_amount,
            witness.burn,
        )
        .ok_or("transfer conservation violated: in0 + in1 != out0 + out1 + burn")?;

        let in0_vout = u32_to_u16_limbs(witness.in0.vout);
        let in_seal0 = poseidon2_seal(witness.in0.txid, in0_vout, witness.in0.blinding);

        let (in1_txid, in1_vout, in1_blinding, in1_nonce, in_seal1) = match &witness.in1 {
            Some(n) => {
                let v = u32_to_u16_limbs(n.vout);
                let s = poseidon2_seal(n.txid, v, n.blinding);
                (n.txid, v, n.blinding, n.nonce, s)
            }
            None => ([Kb::ZERO; 8], [Kb::ZERO; 2], [Kb::ZERO; 4], [Kb::ZERO; 3], [Kb::ZERO; 8]),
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

        let in0_note_comm = poseidon2_note(witness.asset_id, in0_limbs, in_seal0, witness.in0.nonce);
        let in1_note_comm = poseidon2_note(witness.asset_id, in1_limbs, in_seal1, in1_nonce);
        let out0_note_comm = poseidon2_note(witness.asset_id, out0_limbs, out0_seal, out0_nonce);
        let out1_note_comm = poseidon2_note(witness.asset_id, out1_limbs, out1_seal, out1_nonce);

        let flags = Kb::new(
            (in1_active as u32) | ((out0_active as u32) << 1) | ((out1_active as u32) << 2),
        );
        let opret_cap = [
            Kb::new(AIR_DOMAIN_OPRET),
            Kb::new(STEP_TAG_TRANSFER),
            burn_limbs[0],
            burn_limbs[1],
            burn_limbs[2],
            burn_limbs[3],
            flags,
            Kb::ZERO,
        ];
        let opret_root = poseidon2_sponge_blocks(
            &[
                witness.asset_id,
                in0_note_comm,
                in1_note_comm,
                out0_note_comm,
                out1_note_comm,
            ],
            opret_cap,
        );
        let opret_bytes = digest_to_opret_bytes(opret_root);

        // Populate witness columns across all active rows (0..TRANSFER_ACTIVE_ROWS).
        let mut trace = TraceMatrix::zeros(TRANSFER_HEIGHT, TRANSFER_MAIN_WIDTH);
        for row in 0..TRANSFER_ACTIVE_ROWS {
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

            r[COL_IN0_NOTE_COMM..COL_IN0_NOTE_COMM + 8].copy_from_slice(&in0_note_comm);
            r[COL_IN1_NOTE_COMM..COL_IN1_NOTE_COMM + 8].copy_from_slice(&in1_note_comm);
            r[COL_OUT0_NOTE_COMM..COL_OUT0_NOTE_COMM + 8].copy_from_slice(&out0_note_comm);
            r[COL_OUT1_NOTE_COMM..COL_OUT1_NOTE_COMM + 8].copy_from_slice(&out1_note_comm);
        }

        // Populate all 15 Poseidon2-16 permutation schedules into columns `0..16`.
        let mut s0 = [Kb::ZERO; 16];
        s0[0] = Kb::new(AIR_DOMAIN_SEAL);
        s0[1..9].copy_from_slice(&witness.in0.txid);
        s0[9..11].copy_from_slice(&in0_vout);
        s0[11] = Kb::new(COIN_KIND_PQ_TAG);
        s0[12..16].copy_from_slice(&witness.in0.blinding);
        let _ = fill_poseidon2_perm_rows(&mut trace, ROW_IN0_SEAL, COL_P2_STATE, s0);

        let mut s1 = [Kb::ZERO; 16];
        s1[0] = Kb::new(AIR_DOMAIN_SEAL);
        s1[1..9].copy_from_slice(&in1_txid);
        s1[9..11].copy_from_slice(&in1_vout);
        s1[11] = Kb::new(COIN_KIND_PQ_TAG);
        s1[12..16].copy_from_slice(&in1_blinding);
        let _ = fill_poseidon2_perm_rows(&mut trace, ROW_IN1_SEAL, COL_P2_STATE, s1);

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
            &[witness.asset_id, in_seal0],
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
            &[witness.asset_id, in_seal1],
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
            &[witness.asset_id, out0_seal],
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

        let (d, end_row) = fill_poseidon2_sponge_rows(
            &mut trace,
            ROW_OPRET,
            COL_P2_STATE,
            &[
                witness.asset_id,
                in0_note_comm,
                in1_note_comm,
                out0_note_comm,
                out1_note_comm,
            ],
            opret_cap,
        );
        debug_assert_eq!(d, opret_root);
        debug_assert_eq!(end_row, TRANSFER_ACTIVE_ROWS);

        let mut public_values = Vec::with_capacity(TRANSFER_NUM_PUBLIC);
        public_values.extend_from_slice(&witness.asset_id);
        public_values.extend_from_slice(&opret_root);
        public_values.extend_from_slice(&in_seal0);
        public_values.extend_from_slice(&in_seal1);
        public_values.extend_from_slice(&burn_limbs);

        Ok(TransferInstance {
            trace,
            public_values,
            opret_root,
            opret_bytes,
        })
    }
}

impl StepAir for TransferAir {
    fn name(&self) -> &'static str {
        "TransferAir"
    }
    fn height(&self) -> usize {
        TRANSFER_HEIGHT
    }
    fn num_main_cols(&self) -> usize {
        TRANSFER_MAIN_WIDTH
    }
    fn num_prep_cols(&self) -> usize {
        TRANSFER_PREP_WIDTH
    }
    fn num_public_values(&self) -> usize {
        TRANSFER_NUM_PUBLIC
    }

    fn preprocessed_trace(&self) -> TraceMatrix {
        let mut prep = TraceMatrix::zeros(TRANSFER_HEIGHT, TRANSFER_PREP_WIDTH);
        fill_base_prep_schedule(&mut prep, TRANSFER_NUM_PERMS);

        prep.set(ROW_IN0_SEAL, PREP_START_IN0_SEAL, Kb::ONE);
        prep.set(ROW_IN0_SEAL + ROWS_PER_PERM - 1, PREP_END_IN0_SEAL, Kb::ONE);

        prep.set(ROW_IN1_SEAL, PREP_START_IN1_SEAL, Kb::ONE);
        prep.set(ROW_IN1_SEAL + ROWS_PER_PERM - 1, PREP_END_IN1_SEAL, Kb::ONE);

        prep.set(ROW_IN0_NOTE, PREP_START_IN0_NOTE, Kb::ONE);
        prep.set(ROW_IN0_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_IN0_NOTE, Kb::ONE);
        prep.set(ROW_IN0_NOTE + 2 * ROWS_PER_PERM - 1, PREP_END_IN0_NOTE, Kb::ONE);

        prep.set(ROW_IN1_NOTE, PREP_START_IN1_NOTE, Kb::ONE);
        prep.set(ROW_IN1_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_IN1_NOTE, Kb::ONE);
        prep.set(ROW_IN1_NOTE + 2 * ROWS_PER_PERM - 1, PREP_END_IN1_NOTE, Kb::ONE);

        prep.set(ROW_OUT0_NOTE, PREP_START_OUT0_NOTE, Kb::ONE);
        prep.set(ROW_OUT0_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_OUT0_NOTE, Kb::ONE);
        prep.set(ROW_OUT0_NOTE + 2 * ROWS_PER_PERM - 1, PREP_END_OUT0_NOTE, Kb::ONE);

        prep.set(ROW_OUT1_NOTE, PREP_START_OUT1_NOTE, Kb::ONE);
        prep.set(ROW_OUT1_NOTE + ROWS_PER_PERM - 1, PREP_ABSORB_OUT1_NOTE, Kb::ONE);
        prep.set(ROW_OUT1_NOTE + 2 * ROWS_PER_PERM - 1, PREP_END_OUT1_NOTE, Kb::ONE);

        prep.set(ROW_OPRET, PREP_START_OPRET, Kb::ONE);
        prep.set(ROW_OPRET + ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_IN0, Kb::ONE);
        prep.set(ROW_OPRET + 2 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_IN1, Kb::ONE);
        prep.set(ROW_OPRET + 3 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_OUT0, Kb::ONE);
        prep.set(ROW_OPRET + 4 * ROWS_PER_PERM - 1, PREP_ABSORB_OPRET_OUT1, Kb::ONE);
        prep.set(ROW_OPRET + 5 * ROWS_PER_PERM - 1, PREP_END_OPRET, Kb::ONE);

        prep
    }

    fn eval<B: AirBuilder>(&self, builder: &mut B) {
        // 1. Base Poseidon2-16 round transitions, witness carries, and padding zeroing.
        assert_base_schedule_constraints(builder, COL_P2_STATE, TRANSFER_MAIN_WIDTH);

        let is_first = builder.is_first_row();
        let one = B::Expr::one();

        // Public inputs (degree 0)
        let asset_id: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(TRANSFER_PUB_ASSET_ID + j));
        let opret_root: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(TRANSFER_PUB_OPRET_ROOT + j));
        let in_seal0: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(TRANSFER_PUB_IN_SEAL0 + j));
        let in_seal1: [B::Expr; 8] =
            core::array::from_fn(|j| builder.public_value(TRANSFER_PUB_IN_SEAL1 + j));
        let burn_limbs: [B::Expr; 4] =
            core::array::from_fn(|k| builder.public_value(TRANSFER_PUB_BURN_LIMBS + k));

        // Local witness handles
        let in0_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_IN0_LIMBS + k));
        let in1_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_IN1_LIMBS + k));
        let out0_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_OUT0_LIMBS + k));
        let out1_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_OUT1_LIMBS + k));
        let sum_limbs: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_SUM_LIMBS + k));

        let in1_active = builder.main_local(COL_IN1_ACTIVE);
        let out0_active = builder.main_local(COL_OUT0_ACTIVE);
        let out1_active = builder.main_local(COL_OUT1_ACTIVE);

        let cin: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_CIN + k));
        let cout: [B::Expr; 4] = core::array::from_fn(|k| builder.main_local(COL_COUT + k));

        // 2. Row-0 accounting, range checks, conservation, non-zero & distinct-seal invariants.
        builder.assert_bool_when("in1_active_bool", &is_first, &in1_active);
        builder.assert_bool_when("out0_active_bool", &is_first, &out0_active);
        builder.assert_bool_when("out1_active_bool", &is_first, &out1_active);

        // Emit all 16-bit limbs onto the shared `"range_u16"` LogUp bus on row 0.
        for limbs in [&in0_limbs, &in1_limbs, &out0_limbs, &out1_limbs, &burn_limbs, &sum_limbs] {
            for limb in limbs {
                send_u16_range(builder, &is_first, limb);
            }
        }
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN0_VOUT));
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN0_VOUT + 1));
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN1_VOUT));
        send_u16_range(builder, &is_first, &builder.main_local(COL_IN1_VOUT + 1));

        // Exact 64-bit conservation over Z: in0 + in1 == out0 + out1 + burn.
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

        // Positivity checks (`amount > 0` for active notes; canonical 0 for inactive notes).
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

        // Canonical zeroing of inactive slot metadata (zero unconstrained slack cells).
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

        // Distinct input seals (`in1_active => in_seal0 != in_seal1`, preventing `Nodup` attack).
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

        // 3. Poseidon2-16 call bindings (inputs, sponge absorbs, and output digests).
        // Call 0: in0_seal opening (binds COIN_KIND_PQ_TAG = 1)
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

        // Call 1: in1_seal opening (output matched to public in_seal1 whenever in1_active == 1)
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

        // Calls 2..5: Note commitments (2-perm sponges)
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
        assert_sponge_absorb(builder, "in0_note_absorb", PREP_ABSORB_IN0_NOTE, COL_P2_STATE, &in_seal0);
        assert_perm_digest(builder, "in0_note_output", PREP_END_IN0_NOTE, COL_P2_STATE, &in0_note_comm);

        let in1_note_init = make_note_init(builder, &in1_limbs, COL_IN1_NONCE);
        assert_perm_input(builder, "in1_note_input", PREP_START_IN1_NOTE, COL_P2_STATE, &in1_note_init);
        assert_sponge_absorb(builder, "in1_note_absorb", PREP_ABSORB_IN1_NOTE, COL_P2_STATE, &in_seal1);
        assert_perm_digest(builder, "in1_note_output", PREP_END_IN1_NOTE, COL_P2_STATE, &in1_note_comm);

        let out0_note_init = make_note_init(builder, &out0_limbs, COL_OUT0_NONCE);
        assert_perm_input(builder, "out0_note_input", PREP_START_OUT0_NOTE, COL_P2_STATE, &out0_note_init);
        assert_sponge_absorb(builder, "out0_note_absorb", PREP_ABSORB_OUT0_NOTE, COL_P2_STATE, &out0_seal);
        assert_perm_digest(builder, "out0_note_output", PREP_END_OUT0_NOTE, COL_P2_STATE, &out0_note_comm);

        let out1_note_init = make_note_init(builder, &out1_limbs, COL_OUT1_NONCE);
        assert_perm_input(builder, "out1_note_input", PREP_START_OUT1_NOTE, COL_P2_STATE, &out1_note_init);
        assert_sponge_absorb(builder, "out1_note_absorb", PREP_ABSORB_OUT1_NOTE, COL_P2_STATE, &out1_seal);
        assert_perm_digest(builder, "out1_note_output", PREP_END_OUT1_NOTE, COL_P2_STATE, &out1_note_comm);

        // Call 6: OP_RETURN root 5-perm sponge -> must equal public opret_root
        let flags = in1_active
            .add(&out0_active.scale(Kb::TWO))
            .add(&out1_active.scale(Kb::FOUR));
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
            B::Expr::from_u32(STEP_TAG_TRANSFER),
            burn_limbs[0].clone(),
            burn_limbs[1].clone(),
            burn_limbs[2].clone(),
            burn_limbs[3].clone(),
            flags,
            B::Expr::zero(),
        ];
        assert_perm_input(builder, "opret_input", PREP_START_OPRET, COL_P2_STATE, &opret_init);
        assert_sponge_absorb(builder, "opret_absorb_in0", PREP_ABSORB_OPRET_IN0, COL_P2_STATE, &in0_note_comm);
        assert_sponge_absorb(builder, "opret_absorb_in1", PREP_ABSORB_OPRET_IN1, COL_P2_STATE, &in1_note_comm);
        assert_sponge_absorb(builder, "opret_absorb_out0", PREP_ABSORB_OPRET_OUT0, COL_P2_STATE, &out0_note_comm);
        assert_sponge_absorb(builder, "opret_absorb_out1", PREP_ABSORB_OPRET_OUT1, COL_P2_STATE, &out1_note_comm);
        assert_perm_digest(builder, "opret_output", PREP_END_OPRET, COL_P2_STATE, &opret_root);
    }
}
