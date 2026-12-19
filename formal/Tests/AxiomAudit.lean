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
