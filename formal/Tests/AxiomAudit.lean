import FormalCash

-- Phase 1 Axiom Audit: every headline theorem must depend ONLY on standard
-- Lean axioms ⊆ {propext, Quot.sound, Classical.choice} (zero `sorryAx`,
-- zero `Lean.ofReduceBool`, zero custom axioms).

#print axioms FormalCash.HashCall.encode_injective
#print axioms FormalCash.HashCall.encode_domain_disjoint
#print axioms FormalCash.Proofs.vesting_locked_before_cliff
#print axioms FormalCash.Proofs.vesting_no_multi_input_drain
#print axioms FormalCash.Proofs.htlc_no_refund_before_timeout
#print axioms FormalCash.Proofs.mint_chain_respects_cap
#print axioms FormalCash.Proofs.dag_conservation
#print axioms FormalCash.Proofs.dag_no_double_spend

-- Additional companion theorems audited for completeness
#print axioms FormalCash.Spec.packKoalaRoot_unpack_roundtrip
#print axioms FormalCash.Spec.unpackKoalaRoot_pack_roundtrip
#print axioms FormalCash.Proofs.mint_chain_no_fork
#print axioms FormalCash.Proofs.dag_no_equivocating_transitions

-- Phase 6 Axiom Audit: AirBridge + KoalaField + Refinement + BoundaryEquiv
#print axioms FormalCash.AirBridge.koalabear_dvd_mul
#print axioms FormalCash.AirBridge.u64AddNoOverflow
#print axioms FormalCash.AirBridge.u64Conservation
#print axioms FormalCash.AirBridge.u128MulAdd_eq
#print axioms FormalCash.AirBridge.transfer_air_refines_conservation
#print axioms FormalCash.AirBridge.transfer_air_distinct_input_seals
#print axioms FormalCash.AirBridge.transfer_air_pq_carrier_enforced
#print axioms FormalCash.AirBridge.mint_air_refines_cap_and_nonce
#print axioms FormalCash.AirBridge.policy_air_vesting_before_cliff_no_drain
#print axioms FormalCash.AirBridge.policy_air_vesting_linear_bound
#print axioms FormalCash.AirBridge.policy_air_vesting_linear_matches_spec
#print axioms FormalCash.AirBridge.policy_air_htlc_soundness
#print axioms FormalCash.AirBridge.fold_air_refines_dag_invariants
#print axioms FormalCash.AirBridge.boundary_valid_carrier_output_equiv
#print axioms FormalCash.AirBridge.boundary_extract_unique_opret_equiv
#print axioms FormalCash.AirBridge.boundary_pack_koala_root_equiv
#print axioms FormalCash.AirBridge.boundary_unpack_koala_root_equiv
#print axioms FormalCash.AirBridge.boundary_bytes_lt_equiv
#print axioms FormalCash.AirBridge.boundary_is_sorted_unique_equiv
#print axioms FormalCash.AirBridge.boundary_verify_merkle_proof_equiv
#print axioms FormalCash.AirBridge.translate_sound

-- Revision 4 backend-independent settlement interface.

-- PCD shared qualification obligations
#print axioms FormalCash.PCD.IndexFaithful.unique_spend
#print axioms FormalCash.PCD.IndexFaithful.unique_asset_digest_of_shared_carrier
#print axioms FormalCash.PCD.Qualification.pair_elim
#print axioms FormalCash.PCD.Qualification.pair_no_ledger_effect
#print axioms FormalCash.PCD.Qualification.apply_preserves_supply
#print axioms FormalCash.PCD.Qualification.apply_preserves_untouched_output
#print axioms FormalCash.PCD.Qualification.apply_rejects_event_replay
#print axioms FormalCash.PCD.Qualification.qualification_schedule_replays
#print axioms FormalCash.PCD.Qualification.qualification_before_merge
#print axioms FormalCash.PCD.Qualification.unique_asset_event_of_shared_carrier
#print axioms FormalCash.PCD.Qualification.apply_live_exactly
#print axioms FormalCash.PCD.Qualification.apply_removes_earlier_input
#print axioms FormalCash.PCD.Qualification.apply_output_live
#print axioms FormalCash.PCD.Qualification.accepted_has_provenance

#print axioms FormalCash.PCD.CanonicalReplay.compatible_branches_replay
#print axioms FormalCash.PCD.CanonicalReplay.compatible_union_comm
#print axioms FormalCash.PCD.CanonicalReplay.shared_record_counted_once
#print axioms FormalCash.PCD.CanonicalReplay.qualification_branch_union
#print axioms FormalCash.PCD.CanonicalReplay.qualification_branch_coverage
#print axioms FormalCash.PCD.AuthenticatedReplay.settled_position_agrees
#print axioms FormalCash.PCD.AuthenticatedReplay.settled_shared_input_agrees
#print axioms FormalCash.PCD.AuthenticatedReplay.fce1_agreement
#print axioms FormalCash.PCD.AuthenticatedReplay.compatible_of_agreement
#print axioms FormalCash.PCD.AuthenticatedReplay.authenticated_histories_compatible
#print axioms FormalCash.PCD.AuthenticatedReplay.authenticated_histories_replay

-- FRI statement and conditional adapter obligations
#print axioms FormalCash.PCD.Fri.unpack_pack_words
#print axioms FormalCash.PCD.Fri.accepts_binds_statement
#print axioms FormalCash.PCD.Fri.fri_accepted_has_provenance
#print axioms FormalCash.PCD.Fri.checked_artifact_edge_decreases
#print axioms FormalCash.PCD.Fri.checked_artifact_leaf_rank
#print axioms FormalCash.PCD.Fri.checked_artifact_binds_statement
#print axioms FormalCash.PCD.FriLinks.compiled_link_equal
#print axioms FormalCash.PCD.FriLinks.compiled_link_statement
#print axioms FormalCash.PCD.FriLinks.statement_active_binds_witness
#print axioms FormalCash.PCD.FriAmounts.monetary_sum_conserves
#print axioms FormalCash.PCD.FriDecomposition.registered_child_decreases
#print axioms FormalCash.PCD.FriDecomposition.local_decomposition_of_refined_trace
#print axioms FormalCash.PCD.FriClaimWire.full_claim_length
#print axioms FormalCash.PCD.FriClaimWire.canonical_claim_words_injective
#print axioms FormalCash.PCD.FriWrappers.pair_words_refine
#print axioms FormalCash.PCD.FriWrappers.mint_words_refine
#print axioms FormalCash.PCD.FriWrappers.pay_words_refine
#print axioms FormalCash.PCD.FriWrappers.split_words_refine
#print axioms FormalCash.PCD.FriWrappers.merge_words_refine
#print axioms FormalCash.PCD.FriStatement.checked_statement_air_matches
#print axioms FormalCash.PCD.FriStatement.checked_statement_air_binds
#print axioms FormalCash.PCD.FriStatement.checked_alu_add
#print axioms FormalCash.PCD.FriStatement.checked_alu_bool
#print axioms FormalCash.PCD.FriAmounts.monetary_byte_range
#print axioms FormalCash.PCD.FriAmounts.monetary_opening_positive
#print axioms FormalCash.PCD.FriSettlement.extracted_path_refines
#print axioms FormalCash.PCD.FriSettlement.shared_paths_bind_all_roles
#print axioms FormalCash.PCD.FriSettlement.coincident_paths_agree
#print axioms FormalCash.PCD.FriSettlement.checked_carrier_slot_consumes
#print axioms FormalCash.PCD.FriPoseidon.checked_poseidon_row_output
#print axioms FormalCash.PCD.FriPoseidon.sponge_chain_value
#print axioms FormalCash.PCD.FriPoseidon.sponge_start_value
#print axioms FormalCash.PCD.FriPoseidon.merkle_chain_value
#print axioms FormalCash.PCD.FriLookup.exact_bus_recovers_witness
#print axioms FormalCash.PCD.FriLookup.extension_terminal_coefficients
#print axioms FormalCash.PCD.FriLookup.fraction_pin_value
#print axioms FormalCash.PCD.FriRecompose.recompose_rows_recover_witnesses
#print axioms FormalCash.PCD.FriRecursive.quotient_connection_refines
#print axioms FormalCash.PCD.FriRecursive.batch_equations_refine
#print axioms FormalCash.PCD.FriRecursive.checked_child_call
#print axioms FormalCash.PCD.FriRecursive.recursive_pair_trace
#print axioms FormalCash.PCD.FriRecursive.recursive_pay_trace
#print axioms FormalCash.PCD.FriRecursive.recursive_split_trace
#print axioms FormalCash.PCD.FriRecursive.recursive_merge_trace
#print axioms FormalCash.PCD.FriRecursive.calls_use_smaller_verifiers
#print axioms FormalCash.PCD.FriSettlement.same_position_same_leaf
#print axioms FormalCash.PCD.FriSettlement.bound_openings_agree
#print axioms FormalCash.PCD.FriLocalStep.amount_rows_conserve
#print axioms FormalCash.PCD.FriLocalStep.projected_monetary_rows_legal
#print axioms FormalCash.PCD.FriOpeningLayout.checked_layout
#print axioms FormalCash.PCD.FriOpeningLayout.checked_request_binding
#print axioms FormalCash.PCD.FriOpeningLayout.checked_openings_bind_child
#print axioms FormalCash.PCD.FriPreprocessing.compiled_preprocessing_words
#print axioms FormalCash.PCD.FriPreprocessing.compiled_preprocessing_extension
#print axioms FormalCash.PCD.FriPreprocessing.montgomery_cap_word
#print axioms FormalCash.PCD.FriMmcs.row_index_shift_agrees
#print axioms FormalCash.PCD.FriMmcs.grouped_rows_unambiguous
#print axioms FormalCash.PCD.FriMmcs.same_mmcs_cap_binds_query
#print axioms FormalCash.PCD.FriLookup.bounded_modular_counts_exact
#print axioms FormalCash.PCD.FriLookup.bounded_bus_recovers_witness
#print axioms FormalCash.PCD.FriSettlementWitness.canonical_fact_encoding_injective
#print axioms FormalCash.PCD.FriSettlementWitness.authenticated_fact_matches_index
#print axioms FormalCash.PCD.FriSettlementWitness.settlement_witness_from_authenticated_fact
#print axioms FormalCash.PCD.FriSettlementWitness.monetary_settlement_witness
#print axioms FormalCash.PCD.FriFold.binary_fold_matches_native
#print axioms FormalCash.PCD.FriFold.arity_four_inserts_current_evaluation
#print axioms FormalCash.PCD.FriFold.arity_four_fold_matches_native
#print axioms FormalCash.PCD.FriFold.authenticated_binary_fold
#print axioms FormalCash.PCD.FriFold.authenticated_arity_four_fold
#print axioms FormalCash.PCD.FriFold.final_polynomial_evaluation_matches
#print axioms FormalCash.PCD.FriLookupPolynomial.cleared_identity_binds_multiplicity
#print axioms FormalCash.PCD.FriLookupPolynomial.cleared_lookup_identity_exact
#print axioms FormalCash.PCD.FriLookupPolynomial.cleared_witness_checks_recover
#print axioms FormalCash.PCD.FriSettlementWitness.carrier_slots_consume_inputs
#print axioms FormalCash.PCD.FriSettlementWitness.monetary_settlement_witness_from_slots
#print axioms FormalCash.PCD.FriLookupBounds.centered_lookup_count_represents_field_word
#print axioms FormalCash.PCD.FriLookupBounds.expanded_lookup_length
#print axioms FormalCash.PCD.FriLookupBounds.trace_lookup_multiplicities_bounded
#print axioms FormalCash.PCD.FriLookupBounds.trace_lookup_exact_of_cleared_identity
#print axioms FormalCash.PCD.FriLocalStep.amount_rows_arity
#print axioms FormalCash.PCD.FriSettlementWitness.carrier_slots_shape
#print axioms FormalCash.PCD.FriSettlementWitness.ledger_projection_from_checked_rows
#print axioms FormalCash.PCD.FriSettlementWitness.monetary_settlement_from_checked_rows
#print axioms FormalCash.PCD.FriQuotient.quotient_chunk_factor
#print axioms FormalCash.PCD.FriQuotient.quotient_weight_matches_native
#print axioms FormalCash.PCD.FriQuotient.divisible_coefficients_vanish
#print axioms FormalCash.PCD.FriQuotient.compiled_trace_rows_from_quotient_identity
#print axioms FormalCash.PCD.FriAuthorization.asset_leaf_uses_typed_encoding
#print axioms FormalCash.PCD.FriAuthorization.asset_anchor_uses_typed_encoding
#print axioms FormalCash.PCD.FriAuthorization.projected_fact_binds_unique_output
#print axioms FormalCash.PCD.FriAuthorization.indexed_fact_binds_confirmed_opret
#print axioms FormalCash.PCD.FriAuthorization.checked_asset_map_authorizes
#print axioms FormalCash.PCD.FriAuthorization.monetary_settlement_from_authorized_map
#print axioms FormalCash.PCD.FriLogUpRows.checked_fraction_evaluates
#print axioms FormalCash.PCD.FriLogUpRows.checked_row_evaluates
#print axioms FormalCash.PCD.FriLogUpRows.checked_table_terminals_give_rational_sum
#print axioms FormalCash.PCD.FriLogUpRows.clearing_matches_lookup_numerator
#print axioms FormalCash.PCD.FriLookupBounds.expanded_writers_agree
#print axioms FormalCash.PCD.FriLookupBounds.exact_trace_bus_recovers_witness
#print axioms FormalCash.PCD.FriQueryGeometry.checked_rounds_route
#print axioms FormalCash.PCD.FriQueryGeometry.route_uses_exact_bits
#print axioms FormalCash.PCD.FriQueryGeometry.query_splits_into_group_and_slot
#print axioms FormalCash.PCD.FriQueryGeometry.verified_route_bounds_terminal_group
