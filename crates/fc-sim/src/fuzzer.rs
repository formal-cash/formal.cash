//! Fast, deterministic adversarial witness-mutation soundness fuzzer (`fc-sim fuzz`).
//!
//! Covers all 3 step AIRs (`TransferAir`, `MintAir`, `PolicyAir`) and all 14 execution regimes:
//! 1. Single-cell mutations (`+1`, `-1`, `=0`/non-zero toggle, random `[0, P)`) on active rows.
//! 2. Single-cell mutations (`+1`, `-1`, `=0`/non-zero toggle, random `[0, P)`) on padding rows.
//! 3. Public-input mutations (swapped `opret_root`, swapped `asset_id`, swapped `burn_limbs` /
//!    `cap_limbs` / `block_height`, swapped `in_seal` / `mint_seal`, toggled `mode`, limb tamper).
//! 4. Multi-cell / targeted semantic & column-wide attacks (column-wide witness tamper bypassing
//!    `witness_carry`, duplicate input seals, conservation imbalance, compensated `u16` range
//!    overflow, early vesting drain, early HTLC refund / wrong preimage, mint cap overflow).

use std::time::{Duration, Instant};

use fc_air::{Kb, P, fold};

use crate::checker::{
    LocalizedScenarioVerifier, LogUpInvTable, verify_trace_and_pub_full,
};
use crate::scenarios::{
    AirKind, PrecomputedPreps, PreparedScenario, build_positive_scenarios,
};

/// Default deterministic PRNG seed for reproducible 100k soundness fuzzing.
pub const DEFAULT_FUZZ_SEED: u64 = 0xFC51_0003_2026_1219;

/// Default iteration count for `fc-sim fuzz`.
pub const DEFAULT_FUZZ_ITERS: usize = 100_000;

/// Stride for live full-trace cross-checking of localized single-cell evaluations.
const FULL_TRACE_CROSSCHECK_STRIDE: usize = 512;

/// Zero-dependency deterministic `SplitMix64` PRNG.
#[derive(Clone, Debug)]
pub struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    #[inline]
    pub const fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { DEFAULT_FUZZ_SEED } else { seed },
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn gen_usize(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    /// Sample a KoalaBear element in `[0, P)` strictly different from `orig`.
    #[inline]
    pub fn gen_distinct_kb(&mut self, orig: Kb) -> Kb {
        // Sample in `1..P` and add to `orig` mod P -> uniform over `Kb \ {orig}`!
        let delta = 1 + (self.next_u64() % ((P - 1) as u64)) as u32;
        orig + Kb::from_canonical_u32(delta)
    }

    /// Sample a non-zero KoalaBear element in `[1, P)`.
    #[inline]
    pub fn gen_nonzero_kb(&mut self) -> Kb {
        let v = 1 + (self.next_u64() % ((P - 1) as u64)) as u32;
        Kb::from_canonical_u32(v)
    }
}

/// Configuration for `run_fuzz`.
#[derive(Clone, Copy, Debug)]
pub struct FuzzConfig {
    pub iters: usize,
    pub seed: u64,
}

impl Default for FuzzConfig {
    fn default() -> Self {
        Self {
            iters: DEFAULT_FUZZ_ITERS,
            seed: DEFAULT_FUZZ_SEED,
        }
    }
}

/// Detailed soundness report produced by `run_fuzz`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuzzReport {
    pub total_iters: usize,
    pub rejected_iters: usize,
    pub false_accepts: usize,
    pub active_single_cell_iters: usize,
    pub padding_single_cell_iters: usize,
    pub public_input_iters: usize,
    pub semantic_multi_cell_iters: usize,
    pub transfer_iters: usize,
    pub mint_iters: usize,
    pub policy_iters: usize,
    pub fold_iters: usize,
    pub full_trace_crosschecks: usize,
    pub crosscheck_mismatches: usize,
    pub elapsed: Duration,
    pub first_failure: Option<String>,
}

impl FuzzReport {
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.false_accepts == 0 && self.crosscheck_mismatches == 0 && self.first_failure.is_none()
    }
}

/// Apply one of the 4 single-cell mutation operators (`+1`, `-1`, `=0`/non-zero, random `[0, P)`),
/// guaranteeing `new_val != orig`.
#[inline]
fn mutate_cell_value(rng: &mut DeterministicRng, orig: Kb, op_kind: usize) -> Kb {
    let mutated = match op_kind & 3 {
        0 => orig + Kb::ONE,
        1 => orig - Kb::ONE,
        2 => {
            if !orig.is_zero() {
                Kb::ZERO
            } else {
                // Cell is already 0 (e.g. padding or inactive slot): inject non-zero `[1, P)`
                rng.gen_nonzero_kb()
            }
        }
        _ => rng.gen_distinct_kb(orig),
    };
    debug_assert_ne!(mutated, orig);
    mutated
}

/// Apply a targeted public-input mutation (`opret_root`, `asset_id`, `burn_limbs` / `cap_limbs` /
/// `block_height`, `in_seal` / `mint_seal`, `mode`, or single public element), guaranteeing
/// `work_pub != honest.public_values`.
fn apply_public_input_mutation(
    rng: &mut DeterministicRng,
    honest: &PreparedScenario,
    donor: &PreparedScenario,
    work_pub: &mut [Kb],
) -> &'static str {
    let variant = rng.gen_usize(6);
    let label = match variant {
        0 => {
            // Swapped opret_root (8..16)
            work_pub[8..16].copy_from_slice(&donor.opret_root);
            if work_pub[8..16] == honest.public_values[8..16] {
                work_pub[8] += Kb::ONE;
            }
            "swapped_opret_root"
        }
        1 => {
            // Swapped asset_id (0..8)
            work_pub[0..8].copy_from_slice(&donor.public_values[0..8]);
            if work_pub[0..8] == honest.public_values[0..8] {
                work_pub[0] += Kb::ONE;
            }
            "swapped_asset_id"
        }
        2 => {
            // Swapped / tampered burn_limbs (Transfer/Policy 32..36), cap_limbs (Mint 32..36),
            // or Fold accounting limbs (32..48: cur_depth/total_minted/total_burned/cap).
            if honest.kind == AirKind::Fold {
                let idx = 32 + rng.gen_usize(16);
                let op = rng.gen_usize(4);
                work_pub[idx] = mutate_cell_value(rng, work_pub[idx], op);
                "fold_accounting_or_depth_tamper"
            } else if donor.public_values.len() >= 36
                && donor.public_values[32..36] != honest.public_values[32..36]
            {
                work_pub[32..36].copy_from_slice(&donor.public_values[32..36]);
                "swapped_burn_or_cap_limbs"
            } else {
                // Inject either +1 or an out-of-range u16 value (>= 65536) into burn/cap limbs
                let idx = 32 + rng.gen_usize(4);
                if rng.next_u64() & 1 == 0 {
                    work_pub[idx] += Kb::ONE;
                } else {
                    work_pub[idx] = Kb::new(65_536 + (rng.gen_usize(100_000) as u32));
                }
                "swapped_burn_or_cap_limbs"
            }
        }
        3 => {
            // Swapped in_seal0 / in_seal1 (or old_mint_seal / new_mint_seal, or Fold pcd_claim_digest) (16..24, 24..32)
            if honest.kind == AirKind::Fold {
                let idx = 16 + rng.gen_usize(8);
                let op = rng.gen_usize(4);
                work_pub[idx] = mutate_cell_value(rng, work_pub[idx], op);
                "fold_pcd_claim_tamper"
            } else {
                if rng.next_u64() & 1 == 0
                    && honest.public_values[16..24] != honest.public_values[24..32]
                {
                    let mut tmp = [Kb::ZERO; 8];
                    tmp.copy_from_slice(&work_pub[16..24]);
                    work_pub.copy_within(24..32, 16);
                    work_pub[24..32].copy_from_slice(&tmp);
                } else {
                    work_pub[16..24].copy_from_slice(&donor.public_values[16..24]);
                    if work_pub[16..24] == honest.public_values[16..24] {
                        work_pub[16] = rng.gen_distinct_kb(work_pub[16]);
                    }
                }
                "swapped_in_seal"
            }
        }
        4 => {
            // Mode / block_height tamper on PolicyAir, fold_vk_root on FoldAir, or second seal tamper on Transfer/Mint
            if honest.kind == AirKind::Policy {
                if rng.next_u64() & 1 == 0 {
                    // Toggle mode (0 <-> 1) or set non-boolean mode (2)
                    let cur = work_pub[40];
                    work_pub[40] = if rng.next_u64() & 1 == 0 {
                        Kb::ONE - cur
                    } else {
                        Kb::TWO
                    };
                } else {
                    let idx = 36 + rng.gen_usize(4);
                    let op = rng.gen_usize(4);
                    work_pub[idx] = mutate_cell_value(rng, work_pub[idx], op);
                }
                "policy_mode_or_height_tamper"
            } else if honest.kind == AirKind::Fold {
                let idx = 24 + rng.gen_usize(8);
                let op = rng.gen_usize(4);
                work_pub[idx] = mutate_cell_value(rng, work_pub[idx], op);
                "fold_vk_root_tamper"
            } else {
                work_pub[24..32].copy_from_slice(&donor.public_values[8..16]);
                if work_pub[24..32] == honest.public_values[24..32] {
                    work_pub[24] += Kb::ONE;
                }
                "swapped_secondary_seal"
            }
        }
        _ => {
            // Arbitrary single public input field mutation (+1, -1, =0, random [0, P))
            let idx = rng.gen_usize(work_pub.len());
            let op = rng.gen_usize(4);
            work_pub[idx] = mutate_cell_value(rng, work_pub[idx], op);
            "single_public_element_tamper"
        }
    };
    debug_assert_ne!(work_pub, honest.public_values.as_slice());
    label
}

/// Apply a multi-cell / targeted semantic or column-wide witness attack across `0..active_rows`
/// (and `work_pub` where applicable), returning the attack description.
fn apply_semantic_multi_cell_attack(
    rng: &mut DeterministicRng,
    honest: &PreparedScenario,
    work_trace: &mut fc_air::TraceMatrix,
    work_pub: &mut [Kb],
) -> &'static str {
    let active = honest.active_rows;
    let width = honest.main_width;

    // 40% of Category D: column-wide active witness tamper across ALL `0..active_rows`,
    // completely satisfying `witness_carry` and directly stressing semantic/Poseidon2 bindings!
    if rng.gen_usize(5) < 2 {
        let col = 16 + rng.gen_usize(width - 16);
        let orig = work_trace.get(0, col);
        let op = rng.gen_usize(4);
        let new_val = mutate_cell_value(rng, orig, op);
        for row in 0..active {
            work_trace.set(row, col, new_val);
        }
        return "column_wide_witness_tamper";
    }

    match honest.kind {
        AirKind::Transfer => match rng.gen_usize(3) {
            0 => {
                // Duplicate input seals (`Nodup` attack): set in1 = in0, in_seal1 = in_seal0,
                // forge `seal_eq`, `seal_diff_inv`, `seal_neq_inv` across all active rows.
                work_pub.copy_within(16..24, 24);
                let forged_neq_inv = rng.gen_nonzero_kb();
                let forged_eq0 = if rng.next_u64() & 1 == 0 { Kb::ZERO } else { Kb::ONE };
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r.copy_within(16..33, 33); // copy in0 txid/vout/blinding/nonce -> in1
                    r.copy_within(72..76, 76); // copy in0_limbs -> in1_limbs
                    r[92] = Kb::ONE; // in1_active = 1
                    r[104] = r[103]; // in1_inv_sum = in0_inv_sum
                    for j in 0..8 {
                        r[107 + j] = if j == 0 { forged_eq0 } else { Kb::ONE };
                        r[115 + j] = Kb::ZERO;
                    }
                    r[123] = forged_neq_inv;
                }
                "transfer_duplicate_input_seals"
            }
            1 => {
                // Conservation imbalance (+delta or top-carry mismatch) across all active rows
                let delta = Kb::from_canonical_u32(1 + rng.gen_usize(1000) as u32);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    if rng.next_u64() & 1 == 0 {
                        r[80] += delta; // inflate out0_limbs[0]
                        let sum = r[80] + r[81] + r[82] + r[83];
                        r[93] = Kb::ONE; // out0_active = 1
                        r[105] = sum.inv_or_zero();
                    } else {
                        // Top-carry mismatch: cin[3] != cout[3]
                        r[98] = Kb::ONE - r[98];
                    }
                }
                "transfer_conservation_imbalance"
            }
            _ => {
                // Compensated u16 limb overflow: `limb0 += k * 65536`, carry `+= k` so linear
                // conservation mod P holds while `"range_u16"` LogUp bus catches `limb0 >= 65536`!
                let k = 1 + (rng.gen_usize(15) as u32);
                let overflow_delta = Kb::new(k * 65_536);
                let k_kb = Kb::new(k);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[72] += overflow_delta; // in0_limbs[0] >= 65536
                    r[95] += k_kb; // cin[0] += k so in0[0]+in1[0] == sum[0] + 65536*cin[0] holds!
                    let sum = r[72] + r[73] + r[74] + r[75];
                    r[103] = sum.inv_or_zero();
                }
                "transfer_u16_range_overflow"
            }
        },
        AirKind::Mint => match rng.gen_usize(3) {
            0 => {
                // Lifetime cap overflow: inflate mint_amount & new_total beyond cap, set
                // remaining_cap[0] = cap[0] - new_total[0] (mod P) so linear sum mod P holds!
                let extra = Kb::from_canonical_u32(1 + rng.gen_usize(500) as u32);
                let cap0 = work_pub[32];
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[69] = cap0 + extra; // mint_amount[0] > cap[0]
                    r[73] = r[65] + r[69]; // new_total[0]
                    r[77] = cap0 - r[73]; // modular negative remaining_cap[0] in [65536, P)!
                    let amt_sum = r[69] + r[70] + r[71] + r[72];
                    r[98] = amt_sum.inv_or_zero();
                }
                "mint_cap_overflow_mod_p"
            }
            1 => {
                // Nonce replay / non-monotonic nonce (`new_nonce = old_nonce`)
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r.copy_within(81..85, 85); // new_nonce = old_nonce
                    r[95] = Kb::ZERO;
                    r[96] = Kb::ZERO;
                    r[97] = Kb::ZERO;
                }
                "mint_nonce_replay"
            }
            _ => {
                // Compensated u16 range overflow on mint_amount[0] (`>= 65536`)
                let k = 1 + (rng.gen_usize(15) as u32);
                let overflow_delta = Kb::new(k * 65_536);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[69] += overflow_delta;
                    let amt_sum = r[69] + r[70] + r[71] + r[72];
                    r[98] = amt_sum.inv_or_zero();
                }
                "mint_u16_range_overflow"
            }
        },
        AirKind::Policy => match rng.gen_usize(5) {
            0 => {
                // Early vesting drain (shift value from locked `out0` to unlocked `out1` or forge regime)
                let delta = Kb::from_canonical_u32(1 + rng.gen_usize(100) as u32);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    if !r[164].is_zero() || !r[165].is_zero() {
                        // Vesting before_cliff or in_linear: drain `delta` from out0 -> out1
                        // and either underlock or spoof `after_end = 1`!
                        if rng.next_u64() & 1 == 0 {
                            r[80] -= delta; // out0_limbs[0] -= delta
                            r[84] += delta; // out1_limbs[0] += delta
                            r[94] = Kb::ONE; // out1_active = 1
                            r[105] = (r[80] + r[81] + r[82] + r[83]).inv_or_zero();
                            r[106] = (r[84] + r[85] + r[86] + r[87]).inv_or_zero();
                            r[226] -= delta; // forge req_unvested[0] -= delta
                        } else {
                            // Spoof `after_end = 1` before cliff/end!
                            r[164] = Kb::ZERO;
                            r[165] = Kb::ZERO;
                            r[166] = Kb::ONE;
                        }
                    } else {
                        // Spoof regime partition (`before_cliff + in_linear + after_end != 1 - mode`)
                        r[166] += Kb::ONE;
                    }
                }
                "policy_early_vesting_drain"
            }
            1 => {
                // Early HTLC refund (spoof `block_height < timeout_height` with modular negative diff_timeout)
                let delta = 1 + (rng.gen_usize(200) as u32);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    let timeout0 = r[193];
                    work_pub[36] = timeout0 - Kb::new(delta);
                    work_pub[37..40].copy_from_slice(&r[194..197]);
                    work_pub[40] = Kb::ONE; // mode = 1 (HTLC)
                    r[164] = Kb::ZERO;
                    r[165] = Kb::ZERO;
                    r[166] = Kb::ZERO;
                    r[167] = Kb::ZERO; // is_claim = 0
                    r[168] = Kb::ONE; // is_refund = 1
                    r[205] = Kb::new(P - delta); // modular negative diff_timeout[0]
                }
                "policy_early_htlc_refund"
            }
            2 => {
                // Duplicate input seals (`Nodup` multi-input vesting/HTLC drain attack)
                work_pub.copy_within(16..24, 24);
                let forged_neq_inv = rng.gen_nonzero_kb();
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r.copy_within(16..33, 33);
                    r.copy_within(72..76, 76);
                    r[92] = Kb::ONE;
                    r[104] = r[103];
                    r[123] = forged_neq_inv;
                }
                "policy_duplicate_input_seals"
            }
            3 => {
                // Conservation imbalance on PolicyAir
                let delta = Kb::from_canonical_u32(1 + rng.gen_usize(500) as u32);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[84] += delta; // inflate out1_limbs[0]
                    r[94] = Kb::ONE;
                    r[106] = (r[84] + r[85] + r[86] + r[87]).inv_or_zero();
                }
                "policy_conservation_imbalance"
            }
            _ => {
                // `u16` / `u8` range overflow on PolicyAir (either limb >= 65536 or byte limb >= 256)
                let use_u8_overflow = rng.next_u64() & 1 == 0;
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    if use_u8_overflow {
                        // Set total_b[0] += 256 and total_b[1] -= 1: `send_u8_range` checks `256 * x < 65536`!
                        r[276] += Kb::new(256);
                        r[277] -= Kb::ONE;
                    } else {
                        r[72] += Kb::new(65_536);
                        r[95] += Kb::ONE;
                    }
                }
                "policy_range_u16_or_u8_overflow"
            }
        },
        AirKind::Fold => match rng.gen_usize(5) {
            0 => {
                // Duplicate child claims double-fold attack
                let forged_neq_inv = rng.gen_nonzero_kb();
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[fold::FOLD_COL_CHILD0_ACTIVE] = Kb::ONE;
                    r[fold::FOLD_COL_CHILD1_ACTIVE] = Kb::ONE;
                    r.copy_within(
                        fold::FOLD_COL_CHILD0_CLAIM_DIGEST..fold::FOLD_COL_CHILD0_CLAIM_DIGEST + 8,
                        fold::FOLD_COL_CHILD1_CLAIM_DIGEST,
                    );
                    for j in 0..8 {
                        r[fold::FOLD_COL_CHILD_EQ + j] = Kb::ONE;
                        r[fold::FOLD_COL_CHILD_DIFF_INV + j] = Kb::ZERO;
                    }
                    r[fold::FOLD_COL_CHILD_NEQ_INV] = forged_neq_inv;
                }
                "fold_duplicate_child_claims"
            }
            1 => {
                // Inactive slot non-zeroing or canonical ordering violation
                let nz = rng.gen_nonzero_kb();
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    if r[fold::FOLD_COL_CHILD1_ACTIVE].is_zero() {
                        r[fold::FOLD_COL_CHILD1_CLAIM_DIGEST] = nz;
                    } else {
                        r[fold::FOLD_COL_CHILD0_ACTIVE] = Kb::ZERO;
                    }
                }
                "fold_inactive_slot_or_order_tamper"
            }
            2 => {
                // Depth non-monotonicity attack
                work_pub[fold::FOLD_PUB_CUR_DEPTH] -= Kb::ONE;
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[fold::FOLD_COL_C_CUR_DEPTH] = Kb::ZERO;
                }
                "fold_depth_non_monotonic"
            }
            3 => {
                // Cap overflow across merge with modular negative remaining_cap
                let extra = Kb::from_canonical_u32(1 + rng.gen_usize(500) as u32);
                let cap0 = work_pub[fold::FOLD_PUB_CAP];
                let new_total0 = cap0 + extra;
                work_pub[fold::FOLD_PUB_TOTAL_MINTED] = new_total0;
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[fold::FOLD_COL_STEP_MINTED] += extra;
                    r[fold::FOLD_COL_REMAINING_CAP] = cap0 - new_total0;
                }
                "fold_cap_overflow_mod_p"
            }
            _ => {
                // Out-of-range u16 limb on FoldAir
                let k = 1 + (rng.gen_usize(15) as u32);
                work_pub[fold::FOLD_PUB_TOTAL_BURNED] += Kb::new(k * 65_536);
                for row in 0..active {
                    let r = work_trace.row_mut(row);
                    r[fold::FOLD_COL_C_BURN_TOTAL] += Kb::new(k);
                }
                "fold_u16_range_overflow"
            }
        },
    }
}

/// Run `config.iters` deterministic adversarial witness mutations across all scenarios and AIRs.
pub fn run_fuzz(config: FuzzConfig) -> FuzzReport {
    let start = Instant::now();
    let preps = PrecomputedPreps::build();
    let inv_table = LogUpInvTable::build();

    let honest_scenarios = match build_positive_scenarios() {
        Ok(s) => s,
        Err(e) => {
            return FuzzReport {
                total_iters: 0,
                rejected_iters: 0,
                false_accepts: 0,
                active_single_cell_iters: 0,
                padding_single_cell_iters: 0,
                public_input_iters: 0,
                semantic_multi_cell_iters: 0,
                transfer_iters: 0,
                mint_iters: 0,
                policy_iters: 0,
                fold_iters: 0,
                full_trace_crosschecks: 0,
                crosscheck_mismatches: 0,
                elapsed: start.elapsed(),
                first_failure: Some(format!("failed to build honest scenarios: {e}")),
            };
        }
    };

    let num_scenarios = honest_scenarios.len();
    let mut verifiers = Vec::with_capacity(num_scenarios);
    let mut work_traces = Vec::with_capacity(num_scenarios);
    let mut work_pubs = Vec::with_capacity(num_scenarios);

    for scen in &honest_scenarios {
        match LocalizedScenarioVerifier::new(&preps, &inv_table, scen) {
            Ok(v) => verifiers.push(v),
            Err(err) => {
                return FuzzReport {
                    total_iters: 0,
                    rejected_iters: 0,
                    false_accepts: 0,
                    active_single_cell_iters: 0,
                    padding_single_cell_iters: 0,
                    public_input_iters: 0,
                    semantic_multi_cell_iters: 0,
                    transfer_iters: 0,
                    mint_iters: 0,
                    policy_iters: 0,
                    fold_iters: 0,
                    full_trace_crosschecks: 0,
                    crosscheck_mismatches: 0,
                    elapsed: start.elapsed(),
                    first_failure: Some(format!(
                        "honest scenario {} failed baseline verification: {err:?}",
                        scen.name
                    )),
                };
            }
        }
        work_traces.push(scen.trace.clone());
        work_pubs.push(scen.public_values.clone());
    }

    let mut rng = DeterministicRng::new(config.seed);

    let mut rejected_iters = 0usize;
    let mut false_accepts = 0usize;
    let mut active_single_cell_iters = 0usize;
    let mut padding_single_cell_iters = 0usize;
    let mut public_input_iters = 0usize;
    let mut semantic_multi_cell_iters = 0usize;
    let mut transfer_iters = 0usize;
    let mut mint_iters = 0usize;
    let mut policy_iters = 0usize;
    let mut fold_iters = 0usize;
    let mut full_trace_crosschecks = 0usize;
    let mut crosscheck_mismatches = 0usize;
    let mut first_failure: Option<String> = None;

    for iter in 0..config.iters {
        let scen_idx = (iter + rng.gen_usize(num_scenarios)) % num_scenarios;
        let honest = &honest_scenarios[scen_idx];
        match honest.kind {
            AirKind::Transfer => transfer_iters += 1,
            AirKind::Mint => mint_iters += 1,
            AirKind::Policy => policy_iters += 1,
            AirKind::Fold => fold_iters += 1,
        }

        // Deterministic category schedule (every 25 iterations: 18 active single-cell,
        // 5 padding single-cell, 1 public-input mutation, 1 multi-cell semantic attack).
        let slot = iter % 25;
        if slot < 23 {
            let is_active = slot < 18;
            let row = if is_active {
                active_single_cell_iters += 1;
                rng.gen_usize(honest.active_rows)
            } else {
                padding_single_cell_iters += 1;
                honest.active_rows + rng.gen_usize(honest.height - honest.active_rows)
            };
            let col = rng.gen_usize(honest.main_width);
            let op_kind = (iter / 25 + rng.gen_usize(4)) & 3;

            let orig = work_traces[scen_idx].get(row, col);
            let new_val = mutate_cell_value(&mut rng, orig, op_kind);
            work_traces[scen_idx].set(row, col, new_val);

            let local_res = verifiers[scen_idx].verify_single_row_mutation(
                &preps,
                &inv_table,
                &work_traces[scen_idx],
                &honest.public_values,
                row,
            );

            // Periodic full-trace equivalence verification inside the fuzz loop.
            if (active_single_cell_iters + padding_single_cell_iters) % FULL_TRACE_CROSSCHECK_STRIDE
                == 0
            {
                full_trace_crosschecks += 1;
                let full_res = verify_trace_and_pub_full(
                    &preps,
                    honest.kind,
                    &work_traces[scen_idx],
                    &honest.public_values,
                )
                .map(|_| ());
                if local_res != full_res {
                    crosscheck_mismatches += 1;
                    if first_failure.is_none() {
                        first_failure = Some(format!(
                            "crosscheck mismatch on {} (row={row}, col={col}): local={local_res:?} vs full={full_res:?}",
                            honest.name
                        ));
                    }
                }
            }

            // Restore cell in O(1)
            work_traces[scen_idx].set(row, col, orig);

            if local_res.is_err() {
                rejected_iters += 1;
            } else {
                false_accepts += 1;
                if first_failure.is_none() {
                    first_failure = Some(format!(
                        "FALSE ACCEPT on single-cell mutation: scenario={} ({}), row={row}, col={col}, orig={}, mutated={}",
                        honest.name,
                        honest.kind.air_name(),
                        orig.as_u32(),
                        new_val.as_u32()
                    ));
                }
            }
        } else if slot == 23 {
            // Category C: Public-input mutation (full-trace evaluation)
            public_input_iters += 1;
            let donor_idx = (scen_idx + 1 + rng.gen_usize(num_scenarios - 1)) % num_scenarios;
            let donor = &honest_scenarios[donor_idx];
            let label = apply_public_input_mutation(
                &mut rng,
                honest,
                donor,
                &mut work_pubs[scen_idx],
            );

            let res = verify_trace_and_pub_full(
                &preps,
                honest.kind,
                &honest.trace,
                &work_pubs[scen_idx],
            );

            // Restore public values
            work_pubs[scen_idx].copy_from_slice(&honest.public_values);

            if res.is_err() {
                rejected_iters += 1;
            } else {
                false_accepts += 1;
                if first_failure.is_none() {
                    first_failure = Some(format!(
                        "FALSE ACCEPT on public-input mutation ({label}): scenario={} ({})",
                        honest.name,
                        honest.kind.air_name()
                    ));
                }
            }
        } else {
            // Category D: Multi-cell / targeted semantic & column-wide attack (full-trace evaluation)
            semantic_multi_cell_iters += 1;
            let label = apply_semantic_multi_cell_attack(
                &mut rng,
                honest,
                &mut work_traces[scen_idx],
                &mut work_pubs[scen_idx],
            );

            let res = verify_trace_and_pub_full(
                &preps,
                honest.kind,
                &work_traces[scen_idx],
                &work_pubs[scen_idx],
            );

            // Restore active rows of `work_trace` and `work_pub` from immutable `honest`
            let active_cells = honest.active_rows * honest.main_width;
            work_traces[scen_idx].values[..active_cells]
                .copy_from_slice(&honest.trace.values[..active_cells]);
            work_pubs[scen_idx].copy_from_slice(&honest.public_values);

            if res.is_err() {
                rejected_iters += 1;
            } else {
                false_accepts += 1;
                if first_failure.is_none() {
                    first_failure = Some(format!(
                        "FALSE ACCEPT on semantic multi-cell attack ({label}): scenario={} ({})",
                        honest.name,
                        honest.kind.air_name()
                    ));
                }
            }
        }
    }

    FuzzReport {
        total_iters: config.iters,
        rejected_iters,
        false_accepts,
        active_single_cell_iters,
        padding_single_cell_iters,
        public_input_iters,
        semantic_multi_cell_iters,
        transfer_iters,
        mint_iters,
        policy_iters,
        fold_iters,
        full_trace_crosschecks,
        crosscheck_mismatches,
        elapsed: start.elapsed(),
        first_failure,
    }
}
