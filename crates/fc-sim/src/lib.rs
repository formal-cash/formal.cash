//! `fc-sim`: Zero-proving AIR witness generator, polynomial constraint + `"range_u16"` LogUp
//! bus verifier, canonical 32-byte `OP_RETURN` boundary checker, and 100k-iteration adversarial
//! witness-mutation soundness fuzzer for `formal_cash` (Phase 3).

#![forbid(unsafe_code)]

pub mod checker;
pub mod fuzzer;
pub mod scenarios;

pub use checker::{
    CheckConstraintsReport, LOGUP_ALPHA, LocalizedScenarioVerifier, LogUpInvTable,
    affected_rows_sorted, run_check_constraints, verify_opret_binding, verify_rows_for_kind,
    verify_scenario_full, verify_trace_and_pub_full,
};
pub use fuzzer::{
    DEFAULT_FUZZ_ITERS, DEFAULT_FUZZ_SEED, DeterministicRng, FuzzConfig, FuzzReport, run_fuzz,
};
pub use scenarios::{
    AirKind, PrecomputedPreps, PreparedScenario, build_positive_scenarios, precompute_preprocessed,
};

#[cfg(test)]
mod tests {
    use super::*;
    use fc_air::Kb;

    #[test]
    fn check_constraints_passes_all_positive_and_negative_scenarios() {
        let report = run_check_constraints();
        assert!(
            report.is_ok(),
            "check-constraints had failures: {:?}",
            report.failures
        );
        assert_eq!(report.positive_scenarios_passed, 18);
        assert_eq!(report.opret_bindings_verified, 18);
        assert!(report.negative_attacks_rejected >= 18);
        assert!(report.total_range_u16_lookups > 0);
    }

    /// Verify that `LocalizedScenarioVerifier::verify_single_row_mutation` (evaluating sorted
    /// `{r - 1, r, r + 1}` via `verify_rows_with_prep` + incremental `"range_u16"` LogUp delta)
    /// is 100% mathematically equivalent — including bit-for-bit identical `AirEvalError` values —
    /// to full-trace `verify_step_air_with_prep` across active, transition, boundary (`0`, `H-1`),
    /// padding, and LogUp range-overflow cells on all three AIRs (`TransferAir`, `MintAir`, `PolicyAir`).
    #[test]
    fn localized_row_verifier_matches_full_trace_verifier_bit_for_bit() {
        let preps = PrecomputedPreps::build();
        let inv_table = LogUpInvTable::build();
        let scenarios = build_positive_scenarios().expect("positive scenarios");

        // Test one representative scenario per step AIR: TransferAir, MintAir, PolicyAir, FoldAir.
        let selected_indices = [0usize, 5, 9, 14];
        for &idx in &selected_indices {
            let scen = &scenarios[idx];
            let mut localized =
                LocalizedScenarioVerifier::new(&preps, &inv_table, scen).expect("honest baseline");
            let mut trace = scen.trace.clone();

            // First confirm unmutated trace passes both verifiers identically.
            let local_ok = localized.verify_single_row_mutation(
                &preps,
                &inv_table,
                &trace,
                &scen.public_values,
                0,
            );
            let full_ok =
                verify_trace_and_pub_full(&preps, scen.kind, &trace, &scen.public_values)
                    .map(|_| ());
            assert_eq!(local_ok, Ok(()));
            assert_eq!(local_ok, full_ok);

            // Cover every structural row boundary:
            // - 0 (`is_first_row`, LogUp sends, wraparound from H-1)
            // - 1 (transition from row 0)
            // - active_rows - 1 (last active Poseidon2 output -> first padding row)
            // - active_rows (first padding row)
            // - height - 1 (`is_last_row`, last padding row)
            let critical_rows = [
                0,
                1,
                scen.active_rows - 1,
                scen.active_rows,
                scen.height - 1,
            ];
            let cases = [
                (0usize, Kb::ONE),                          // Poseidon2 state S-box/MDS column
                (16usize, Kb::ONE),                         // Witness carry / seal opening column
                (72.min(scen.main_width - 1), Kb::new(65_536)), // u16 limb range-check overflow
            ];

            for &row in &critical_rows {
                for &(col, delta) in &cases {
                    let orig = trace.get(row, col);
                    trace.set(row, col, orig + delta);

                    let local_res = localized.verify_single_row_mutation(
                        &preps,
                        &inv_table,
                        &trace,
                        &scen.public_values,
                        row,
                    );
                    let full_res = verify_trace_and_pub_full(
                        &preps,
                        scen.kind,
                        &trace,
                        &scen.public_values,
                    )
                    .map(|_| ());

                    trace.set(row, col, orig);

                    assert!(
                        local_res.is_err(),
                        "{} failed to reject mutation at row={row}, col={col}",
                        scen.name
                    );
                    assert_eq!(
                        local_res, full_res,
                        "equivalence mismatch on {} at row={row}, col={col}, delta={}",
                        scen.name,
                        delta.as_u32()
                    );
                }
            }
        }
    }

    #[test]
    fn fast_adversarial_fuzz_smoke_test() {
        let rep = run_fuzz(FuzzConfig {
            iters: 75,
            seed: DEFAULT_FUZZ_SEED,
        });
        assert!(rep.is_ok(), "fuzz smoke test failed: {rep:?}");
        assert_eq!(rep.rejected_iters, 75);
        assert_eq!(rep.false_accepts, 0);
        assert!(rep.active_single_cell_iters > 0);
        assert!(rep.padding_single_cell_iters > 0);
        assert!(rep.public_input_iters > 0);
        assert!(rep.semantic_multi_cell_iters > 0);
    }
}
