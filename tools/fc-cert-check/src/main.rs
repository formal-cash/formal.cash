use nanoda_lib::env::Declar;
use nanoda_lib::pretty_printer::PpOptions;
use nanoda_lib::util::Config;
use std::path::PathBuf;
use std::time::Instant;

const HEADLINE_THEOREMS: &[&str] = &[
    "FormalCash.HashCall.encode_injective",
    "FormalCash.HashCall.encode_domain_disjoint",
    "FormalCash.Spec.packKoalaRoot_unpack_roundtrip",
    "FormalCash.Spec.unpackKoalaRoot_pack_roundtrip",
    "FormalCash.Proofs.vesting_locked_before_cliff",
    "FormalCash.Proofs.vesting_no_multi_input_drain",
    "FormalCash.Proofs.htlc_no_refund_before_timeout",
    "FormalCash.Proofs.mint_chain_respects_cap",
    "FormalCash.Proofs.mint_chain_no_fork",
    "FormalCash.Proofs.dag_conservation",
    "FormalCash.Proofs.dag_no_double_spend",
    "FormalCash.Proofs.dag_no_equivocating_transitions",
    "FormalCash.AirBridge.koalabear_dvd_mul",
    "FormalCash.AirBridge.u64AddNoOverflow",
    "FormalCash.AirBridge.u64Conservation",
    "FormalCash.AirBridge.u128MulAdd_eq",
    "FormalCash.AirBridge.transfer_air_refines_conservation",
    "FormalCash.AirBridge.transfer_air_distinct_input_seals",
    "FormalCash.AirBridge.transfer_air_pq_carrier_enforced",
    "FormalCash.AirBridge.mint_air_refines_cap_and_nonce",
    "FormalCash.AirBridge.policy_air_vesting_before_cliff_no_drain",
    "FormalCash.AirBridge.policy_air_vesting_linear_bound",
    "FormalCash.AirBridge.policy_air_vesting_linear_matches_spec",
    "FormalCash.AirBridge.policy_air_htlc_soundness",
    "FormalCash.AirBridge.fold_air_refines_dag_invariants",
    "FormalCash.AirBridge.boundary_valid_carrier_output_equiv",
    "FormalCash.AirBridge.boundary_extract_unique_opret_equiv",
    "FormalCash.AirBridge.boundary_pack_koala_root_equiv",
    "FormalCash.AirBridge.boundary_unpack_koala_root_equiv",
    "FormalCash.AirBridge.boundary_bytes_lt_equiv",
    "FormalCash.AirBridge.boundary_is_sorted_unique_equiv",
    "FormalCash.AirBridge.boundary_verify_merkle_proof_equiv",
    "FormalCash.AirBridge.translate_sound",
];

const PCD_SHARED_THEOREMS: &[&str] = &[
    "FormalCash.PCD.IndexFaithful.unique_spend",
    "FormalCash.PCD.IndexFaithful.unique_asset_digest_of_shared_carrier",
    "FormalCash.PCD.Qualification.pair_elim",
    "FormalCash.PCD.Qualification.pair_no_ledger_effect",
    "FormalCash.PCD.Qualification.apply_preserves_supply",
    "FormalCash.PCD.Qualification.apply_preserves_untouched_output",
    "FormalCash.PCD.Qualification.apply_rejects_event_replay",
    "FormalCash.PCD.Qualification.qualification_schedule_replays",
    "FormalCash.PCD.Qualification.qualification_before_merge",
    "FormalCash.PCD.Qualification.unique_asset_event_of_shared_carrier",
    "FormalCash.PCD.Qualification.apply_live_exactly",
    "FormalCash.PCD.Qualification.apply_removes_earlier_input",
    "FormalCash.PCD.Qualification.apply_output_live",
    "FormalCash.PCD.Qualification.accepted_has_provenance",
    "FormalCash.PCD.CanonicalReplay.compatible_branches_replay",
    "FormalCash.PCD.CanonicalReplay.compatible_union_comm",
    "FormalCash.PCD.CanonicalReplay.shared_record_counted_once",
    "FormalCash.PCD.CanonicalReplay.qualification_branch_union",
    "FormalCash.PCD.CanonicalReplay.qualification_branch_coverage",
    "FormalCash.PCD.AuthenticatedReplay.settled_position_agrees",
    "FormalCash.PCD.AuthenticatedReplay.settled_shared_input_agrees",
    "FormalCash.PCD.AuthenticatedReplay.fce1_agreement",
    "FormalCash.PCD.AuthenticatedReplay.compatible_of_agreement",
    "FormalCash.PCD.NativeSettlement.observed_member",
    "FormalCash.PCD.NativeSettlement.same_effect",
    "FormalCash.PCD.NativeSettlement.unique_mint",
    "FormalCash.PCD.NativeSettlement.native_agreement",
    "FormalCash.PCD.NativeSettlement.shared_token",
    "FormalCash.PCD.NativeSettlement.fixed_opening",
    "FormalCash.PCD.NativeSettlement.linked_parent",
    "FormalCash.PCD.NativeSettlement.settled_extends",
    "FormalCash.PCD.ReceiptReplay.ordered_lineage",
    "FormalCash.PCD.ReceiptReplay.exact_coverage",
    "FormalCash.PCD.ReceiptReplay.stable_reference",
    "FormalCash.PCD.ReceiptReplay.sparse_order",
    "FormalCash.PCD.FriNative.canonical_decode",
    "FormalCash.PCD.FriNative.receipt_to_local",
    "FormalCash.PCD.FriNative.lineage_settles",
    "FormalCash.PCD.FriNative.accepted_settles",
    "FormalCash.PCD.FriNative.replay_extension",
    "FormalCash.PCD.FriNative.replay_closed_union",
    "FormalCash.PCD.FriNative.ordered_pair_links",
    "FormalCash.PCD.FriNative.merge_distinct",
    "FormalCash.PCD.FriNative.derived_artifacts",
    "FormalCash.PCD.FriNative.lineage_artifact",
    "FormalCash.PCD.FriNative.indexed_replay",
    "FormalCash.PCD.FriNative.cached_receipt",
    "FormalCash.PCD.ClaimV2.claim_length",
    "FormalCash.PCD.ClaimV2.claim_injective",
    "FormalCash.PCD.ClaimV2.words_length",
    "FormalCash.PCD.ClaimV2.words_injective",
    "FormalCash.PCD.AuthenticatedReplay.authenticated_histories_compatible",
    "FormalCash.PCD.AuthenticatedReplay.authenticated_histories_replay",
];

const PCD_FRI_THEOREMS: &[&str] = &[
    "FormalCash.PCD.Fri.unpack_pack_words",
    "FormalCash.PCD.Fri.accepts_binds_statement",
    "FormalCash.PCD.Fri.fri_accepted_has_provenance",
    "FormalCash.PCD.Fri.checked_artifact_edge_decreases",
    "FormalCash.PCD.Fri.checked_artifact_leaf_rank",
    "FormalCash.PCD.Fri.checked_artifact_binds_statement",
    "FormalCash.PCD.FriLinks.compiled_link_equal",
    "FormalCash.PCD.FriLinks.compiled_link_statement",
    "FormalCash.PCD.FriLinks.statement_active_binds_witness",
    "FormalCash.PCD.FriAmounts.monetary_sum_conserves",
    "FormalCash.PCD.FriDecomposition.registered_child_decreases",
    "FormalCash.PCD.FriDecomposition.local_decomposition_of_refined_trace",
    "FormalCash.PCD.FriClaimWire.full_claim_length",
    "FormalCash.PCD.FriClaimWire.canonical_claim_words_injective",
    "FormalCash.PCD.FriWrappers.pair_words_refine",
    "FormalCash.PCD.FriWrappers.mint_words_refine",
    "FormalCash.PCD.FriWrappers.pay_words_refine",
    "FormalCash.PCD.FriWrappers.split_words_refine",
    "FormalCash.PCD.FriWrappers.merge_words_refine",
    "FormalCash.PCD.FriStatement.checked_statement_air_matches",
    "FormalCash.PCD.FriStatement.checked_statement_air_binds",
    "FormalCash.PCD.FriStatement.checked_alu_add",
    "FormalCash.PCD.FriStatement.checked_alu_bool",
    "FormalCash.PCD.FriAmounts.monetary_byte_range",
    "FormalCash.PCD.FriAmounts.monetary_opening_positive",
    "FormalCash.PCD.FriSettlement.extracted_path_refines",
    "FormalCash.PCD.FriSettlement.shared_paths_bind_all_roles",
    "FormalCash.PCD.FriSettlement.coincident_paths_agree",
    "FormalCash.PCD.FriSettlement.checked_carrier_slot_consumes",
    "FormalCash.PCD.FriPoseidon.checked_poseidon_row_output",
    "FormalCash.PCD.FriPoseidon.sponge_chain_value",
    "FormalCash.PCD.FriPoseidon.sponge_start_value",
    "FormalCash.PCD.FriPoseidon.merkle_chain_value",
    "FormalCash.PCD.FriLookup.exact_bus_recovers_witness",
    "FormalCash.PCD.FriLookup.extension_terminal_coefficients",
    "FormalCash.PCD.FriLookup.fraction_pin_value",
    "FormalCash.PCD.FriRecompose.recompose_rows_recover_witnesses",
    "FormalCash.PCD.FriRecursive.quotient_connection_refines",
    "FormalCash.PCD.FriRecursive.batch_equations_refine",
    "FormalCash.PCD.FriRecursive.checked_child_call",
    "FormalCash.PCD.FriRecursive.recursive_pair_trace",
    "FormalCash.PCD.FriRecursive.recursive_pay_trace",
    "FormalCash.PCD.FriRecursive.recursive_split_trace",
    "FormalCash.PCD.FriRecursive.recursive_merge_trace",
    "FormalCash.PCD.FriRecursive.calls_use_smaller_verifiers",
    "FormalCash.PCD.FriSettlement.same_position_same_leaf",
    "FormalCash.PCD.FriSettlement.bound_openings_agree",
    "FormalCash.PCD.FriLocalStep.amount_rows_conserve",
    "FormalCash.PCD.FriLocalStep.projected_monetary_rows_legal",
    "FormalCash.PCD.FriOpeningLayout.checked_layout",
    "FormalCash.PCD.FriOpeningLayout.checked_request_binding",
    "FormalCash.PCD.FriOpeningLayout.checked_openings_bind_child",
    "FormalCash.PCD.FriPreprocessing.compiled_preprocessing_words",
    "FormalCash.PCD.FriPreprocessing.compiled_preprocessing_extension",
    "FormalCash.PCD.FriPreprocessing.montgomery_cap_word",
    "FormalCash.PCD.FriMmcs.row_index_shift_agrees",
    "FormalCash.PCD.FriMmcs.grouped_rows_unambiguous",
    "FormalCash.PCD.FriMmcs.same_mmcs_cap_binds_query",
    "FormalCash.PCD.FriLookup.bounded_modular_counts_exact",
    "FormalCash.PCD.FriLookup.bounded_bus_recovers_witness",
    "FormalCash.PCD.FriSettlementWitness.canonical_fact_encoding_injective",
    "FormalCash.PCD.FriSettlementWitness.authenticated_fact_matches_index",
    "FormalCash.PCD.FriSettlementWitness.settlement_witness_from_authenticated_fact",
    "FormalCash.PCD.FriSettlementWitness.monetary_settlement_witness",
    "FormalCash.PCD.FriFold.binary_fold_matches_native",
    "FormalCash.PCD.FriFold.arity_four_inserts_current_evaluation",
    "FormalCash.PCD.FriFold.arity_four_fold_matches_native",
    "FormalCash.PCD.FriFold.authenticated_binary_fold",
    "FormalCash.PCD.FriFold.authenticated_arity_four_fold",
    "FormalCash.PCD.FriFold.final_polynomial_evaluation_matches",
    "FormalCash.PCD.FriLookupPolynomial.cleared_identity_binds_multiplicity",
    "FormalCash.PCD.FriLookupPolynomial.cleared_lookup_identity_exact",
    "FormalCash.PCD.FriLookupPolynomial.cleared_witness_checks_recover",
    "FormalCash.PCD.FriSettlementWitness.carrier_slots_consume_inputs",
    "FormalCash.PCD.FriSettlementWitness.monetary_settlement_witness_from_slots",
    "FormalCash.PCD.FriLookupBounds.centered_lookup_count_represents_field_word",
    "FormalCash.PCD.FriLookupBounds.expanded_lookup_length",
    "FormalCash.PCD.FriLookupBounds.trace_lookup_multiplicities_bounded",
    "FormalCash.PCD.FriLookupBounds.trace_lookup_exact_of_cleared_identity",
    "FormalCash.PCD.FriLocalStep.amount_rows_arity",
    "FormalCash.PCD.FriSettlementWitness.carrier_slots_shape",
    "FormalCash.PCD.FriSettlementWitness.ledger_projection_from_checked_rows",
    "FormalCash.PCD.FriSettlementWitness.monetary_settlement_from_checked_rows",
    "FormalCash.PCD.FriQuotient.quotient_chunk_factor",
    "FormalCash.PCD.FriQuotient.quotient_weight_matches_native",
    "FormalCash.PCD.FriQuotient.divisible_coefficients_vanish",
    "FormalCash.PCD.FriQuotient.compiled_trace_rows_from_quotient_identity",
    "FormalCash.PCD.FriAuthorization.asset_leaf_uses_typed_encoding",
    "FormalCash.PCD.FriAuthorization.asset_anchor_uses_typed_encoding",
    "FormalCash.PCD.FriAuthorization.projected_fact_binds_unique_output",
    "FormalCash.PCD.FriAuthorization.indexed_fact_binds_confirmed_opret",
    "FormalCash.PCD.FriAuthorization.checked_asset_map_authorizes",
    "FormalCash.PCD.FriAuthorization.monetary_settlement_from_authorized_map",
    "FormalCash.PCD.FriLogUpRows.checked_fraction_evaluates",
    "FormalCash.PCD.FriLogUpRows.checked_row_evaluates",
    "FormalCash.PCD.FriLogUpRows.checked_table_terminals_give_rational_sum",
    "FormalCash.PCD.FriLogUpRows.clearing_matches_lookup_numerator",
    "FormalCash.PCD.FriLookupBounds.expanded_writers_agree",
    "FormalCash.PCD.FriLookupBounds.exact_trace_bus_recovers_witness",
    "FormalCash.PCD.FriQueryGeometry.checked_rounds_route",
    "FormalCash.PCD.FriQueryGeometry.route_uses_exact_bits",
    "FormalCash.PCD.FriQueryGeometry.query_splits_into_group_and_slot",
    "FormalCash.PCD.FriQueryGeometry.verified_route_bounds_terminal_group",
    "FormalCash.PCD.FriTraceWindow.next_point_is_successor",
    "FormalCash.PCD.FriTraceWindow.domain_points_vanish",
    "FormalCash.PCD.FriTraceWindow.committed_columns_give_row_window",
    "FormalCash.PCD.FriTraceWindow.last_row_selectors",
    "FormalCash.PCD.FriTraceWindow.recovered_columns_satisfy_compiled_air",
    "FormalCash.PCD.FriChildOpeningWitness.exact_bus_recovers_both_child_arguments",
    "FormalCash.PCD.FriChildOpeningWitness.exact_bus_recovers_child_arguments_and_statement",
    "FormalCash.PCD.FriChildOpeningWitness.recovered_argument_authenticates_requests",
    "FormalCash.PCD.FriTraceStatement.projected_expression_evaluates",
    "FormalCash.PCD.FriTraceStatement.projected_trace_satisfies_statement_roots",
    "FormalCash.PCD.FriAdmission.statement_bytes_injective",
    "FormalCash.PCD.FriAdmission.packed_claim_schedule_injective",
    "FormalCash.PCD.FriAdmission.portable_statement_binds_claim",
    "FormalCash.PCD.FriAdmission.admission_checks",
    "FormalCash.PCD.FriAdmission.accepted_portable_words_verify",
    "FormalCash.PCD.FriAdmission.native_child_reencodes_to_accepted_bytes",
    "FormalCash.PCD.FriAdmission.table_identity_satisfies",
    "FormalCash.PCD.FriAdmission.accepted_bytes_satisfy_compiled_trace",
    "FormalCash.PCD.FriAcceptedChildren.satisfying_trace_yields_verified_children",
    "FormalCash.PCD.FriAcceptedChildren.rust_accepted_wrapper_refines",
    "FormalCash.PCD.FriAcceptedSettlement.checked_step_rows_settle_claim",
    "FormalCash.PCD.FriAcceptedSettlement.verified_step_settles_claim",
    "FormalCash.PCD.FriAcceptedSettlement.settled_decomposition_from_verified_wrappers",
    "FormalCash.PCD.FriActionReadout.verified_child_words_refine_actions",
    "FormalCash.PCD.FriActionReadout.decoded_note_trace_is_settled",
    "FormalCash.PCD.FriActionReadout.rust_accepted_action_has_settled_trace",
    "FormalCash.PCD.FriPortableImport.opened_frame_binds_header",
    "FormalCash.PCD.FriPortableImport.statement_words_roundtrip",
    "FormalCash.PCD.FriPortableImport.read_proof_prefix_binds_statement",
    "FormalCash.PCD.FriPortableImport.checked_import_binds_exact_inputs",
    "FormalCash.PCD.FriPortableImport.admitted_proof_contains_expected_statement",
    "FormalCash.PCD.FriPortableImport.portable_import_refines_native_admission",
    "FormalCash.PCD.FriPortableImport.portable_import_recovers_compiled_trace",
    "FormalCash.PCD.FriActionWiring.checked_action_words",
    "FormalCash.PCD.FriActionWiring.pair_wires_refine",
    "FormalCash.PCD.FriActionWiring.pay_wires_refine",
    "FormalCash.PCD.FriActionWiring.split_wires_refine",
    "FormalCash.PCD.FriActionWiring.merge_wires_refine",
    "FormalCash.PCD.FriPayImport.parsed_pay_consumes_body",
    "FormalCash.PCD.FriPayImport.checked_pay_import_binds_decoded_batch",
    "FormalCash.PCD.FriPayTrace.satisfying_pay_leaf_recovers_amounts",
    "FormalCash.PCD.FriPayTrace.statement_reads_from_air",
    "FormalCash.PCD.FriPayTrace.satisfying_pay_trace_projects",
    "FormalCash.PCD.FriPayImport.batch_read_checks_wire_budget",
    "FormalCash.PCD.FriPayImport.decoded_batch_has_wire_budget",
    "FormalCash.PCD.FriLookupBudget.total_le_committed_budget",
    "FormalCash.PCD.FriLookupBudget.committed_budgets_bound_trace",
    "FormalCash.PCD.FriBatchStages.verified_batch_exposes_checks",
    "FormalCash.PCD.FriBatchStages.admitted_pay_exposes_checks",
    "FormalCash.PCD.FriBatchStages.checked_pay_implies_native_acceptance",
    "FormalCash.PCD.FriPrunedPath.projected_path_matches_frontier",
    "FormalCash.PCD.FriPrunedPath.verified_frontier_projects_single_path",
    "FormalCash.PCD.FriAdmission.accepted_bytes_supply_trace_handoff",
    "FormalCash.PCD.FriPayQualification.facts_to_settled_pay",
    "FormalCash.PCD.FriPayQualification.admitted_pay_has_settled_trace",
    "FormalCash.PCD.FriBatchStages.verified_batch_iff_execution",
    "FormalCash.PCD.FriBatchStages.approved_pay_exposes_pinned_execution",
    "FormalCash.PCD.FriBatchStages.valid_execution_binds_pcs",
    "FormalCash.PCD.FriPayImport.batch_read_preserves_suffix",
    "FormalCash.PCD.FriRustBatchReader.position_read_preserves_suffix",
    "FormalCash.PCD.FriRustBatchReader.position_koalabear_read_refines",
    "FormalCash.PCD.FriRustBatchReader.read_batch_proof_refines",
    "FormalCash.PCD.FriRustBatchReader.read_batch_proof_preserves_suffix",
    "FormalCash.PCD.FriPayVerifierBinding.first_pay_verifier_reconstructs",
    "FormalCash.PCD.FriPayVerifierBinding.first_pay_cap_matches_preprocessing_export",
    "FormalCash.PCD.FriPayVerifierBinding.first_pay_verifier_binds_registry",
    "FormalCash.PCD.FriPayVerifierBinding.first_pay_import_exposes_execution",
    "FormalCash.PCD.FriRustPayImport.pay_batch_starts_at_attached_suffix",
    "FormalCash.PCD.FriRustPayImport.decoded_pay_refines_reader",
    "FormalCash.PCD.FriRustPayImport.decoded_pay_supplies_checked_import",
    "FormalCash.PCD.FriPayCompilerLayout.checked_pay_layout_binds_program",
    "FormalCash.PCD.FriPayCompilerLayout.checked_pay_layout_reads_statement",
    "FormalCash.PCD.FriPayChildExecution.checked_pay_child_supplies_settlement",
    "FormalCash.PCD.FriPayChildExecution.admitted_pay_with_child_execution",
];

fn permitted_axioms() -> Vec<String> {
    vec![
        "propext".to_string(),
        "Quot.sound".to_string(),
        "Classical.choice".to_string(),
    ]
}

fn check_certificate(export_path: PathBuf) -> Result<(usize, usize, usize, Vec<String>), String> {
    let required: Vec<_> = [HEADLINE_THEOREMS, PCD_SHARED_THEOREMS, PCD_FRI_THEOREMS].concat();
    let cfg = Config {
        export_file_path: Some(export_path.clone()),
        use_stdin: false,
        permitted_axioms: Some(permitted_axioms()),
        unpermitted_axiom_hard_error: true,
        num_threads: 4,
        stack_size_bytes: 32 * 1024 * 1024,
        nat_extension: true,
        string_extension: true,
        pp_declars: Some(required.iter().map(|s| (*s).to_string()).collect()),
        unknown_pp_declar_hard_error: true,
        pp_options: PpOptions::default(),
        pp_output_path: None,
        pp_to_stdout: false,
        print_success_message: false,
        print_axioms: false,
        unsafe_permit_all_axioms: false,
    };

    let (export_file, skipped) = cfg
        .to_export_file()
        .map_err(|e| format!("Failed to parse {}: {e}", export_path.display()))?;

    if !skipped.is_empty() {
        return Err(format!("Unexpected skipped axioms: {skipped:?}"));
    }

    // Run nanoda_lib's independent Rust Lean 4 kernel typechecker over all exported declarations.
    export_file.check_all_declars();

    // Inspect admitted axioms directly in export_file.declars.
    let mut theorem_count = 0usize;
    let mut admitted_axioms = Vec::new();
    export_file.with_ctx(|ctx| {
        for (name_ptr, declar) in &export_file.declars {
            match declar {
                Declar::Axiom { .. } => {
                    admitted_axioms.push(format!("{:?}", ctx.debug_print(*name_ptr)));
                }
                Declar::Theorem { .. } => {
                    theorem_count += 1;
                }
                _ => {}
            }
        }
    });

    Ok((
        export_file.declars.len(),
        theorem_count,
        required.len(),
        admitted_axioms,
    ))
}

fn main() {
    let arg = std::env::args().nth(1);
    let export_path = match arg {
        Some(p) => PathBuf::from(p),
        None => PathBuf::from("target/formal_cash_cert.export"),
    };
    let t0 = Instant::now();
    match check_certificate(export_path.clone()) {
        Ok((decl_count, thm_count, headline_count, axioms)) => {
            let elapsed = t0.elapsed().as_secs_f64();
            println!(
                "[nanoda_lib] OK: verified {decl_count} declarations ({thm_count} theorems, all {headline_count} headline theorems present) in {elapsed:.3}s"
            );
            println!("[nanoda_lib] Admitted axioms: {axioms:?}");
        }
        Err(err) => {
            eprintln!("[nanoda_lib] ERROR: {err}");
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    #[test]
    fn rejects_unpermitted_sorry_axiom() {
        let dir = std::env::temp_dir();
        let path = dir.join("fc_cert_check_sorry_test.export");
        let ndjson = concat!(
            "{\"meta\":{\"exporter\":{\"name\":\"test\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0000\",\"version\":\"4.36.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
        );
        let mut f = std::fs::File::create(&path).unwrap();
        f.write_all(ndjson.as_bytes()).unwrap();
        let cfg = Config {
            export_file_path: Some(path.clone()),
            use_stdin: false,
            permitted_axioms: Some(permitted_axioms()),
            unpermitted_axiom_hard_error: true,
            num_threads: 1,
            stack_size_bytes: 8 * 1024 * 1024,
            nat_extension: true,
            string_extension: true,
            pp_declars: None,
            unknown_pp_declar_hard_error: false,
            pp_options: PpOptions::default(),
            pp_output_path: None,
            pp_to_stdout: false,
            print_success_message: false,
            print_axioms: false,
            unsafe_permit_all_axioms: false,
        };
        let res = cfg.to_export_file();
        let _ = std::fs::remove_file(&path);
        assert!(res.is_err(), "nanoda_lib must reject sorryAx!");
    }
}
