/-
  FormalCash/Proofs/DAGSoundness.lean

  Formal soundness proofs for the FormalCash consignment DAG:
  - `dag_conservation`: along every `ValidConsignment` back to `AssetGenesis`,
    `sum(activeNotes) + totalBurned = totalMinted` and never exceeds `genesis.cap`.
  - `dag_spent_seals_nodup`: within any `ValidConsignment`, spent blinded seals
    are pairwise distinct (`Nodup`).
  - `dag_no_double_spend`: conditional on `CanonicalZcashChain` and
    `HashOracle.CollisionResistant`, any two spend records across ANY two valid
    consignments spending the same blinded seal must open the exact same PQ Bonsai
    L1 outpoint, anchor to the identical Zcash v7 transaction, share the identical
    sorted Merkle map, and commit to the identical `txDigest`.
  - `dag_no_equivocating_transitions`: two anchored transitions spending the same
    blinded seal under `CanonicalZcashChain` + `HashOracle.CollisionResistant`
    must have identical input commitments, output commitments, `burnAmount`, and
    `blockHeight`.
-/

import FormalCash.Proofs.MintCap

namespace FormalCash.Proofs

open FormalCash
open FormalCash.Spec
open FormalCash.Model

/-! ### Helper Invariants -/

private theorem nodup_append_of_disjoint {α : Type} {xs ys : List α}
    (hxs : xs.Nodup) (hys : ys.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hys
  | cons x xs ih =>
    simp only [List.nodup_cons] at hxs
    rcases hxs with ⟨hx_not_xs, hxs_nodup⟩
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hxs_nodup (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hmem
    rcases List.mem_append.mp hmem with hx_xs | hx_ys
    · exact hx_not_xs hx_xs
    · exact hdisj x (List.mem_cons_self ..) hx_ys

/-- Every spend record accumulated in a `ValidConsignment` is validly opened and L1-anchored. -/
theorem validConsignment_spentRecords_anchored
    {H : HashOracle} {chain : CanonicalZcashChain}
    {verifySig : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis} {st : ConsignmentState}
    (hCons : ValidConsignment H chain verifySig genesis st) :
    ∀ r ∈ st.spentRecords, r.isAnchored H chain genesis.assetId := by
  induction hCons with
  | genesis _ =>
    intro r hr
    cases hr
  | mint _ s hValid _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨hValid.sealOpeningPq, hValid.sealMatchesCurrent, hValid.spendsPqCarrier, hValid.anchored⟩
    · exact ih r hr'
  | transfer _ tx anchor hTx _ _ hSpendsCarriers hAnchored ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr_new | hr_old
    · rcases List.mem_map.mp hr_new with ⟨inp, hinp, rfl⟩
      rcases hTx.sealsOpenValid inp hinp with ⟨hpq, hopen⟩
      exact ⟨hpq, hopen, hSpendsCarriers inp hinp, hAnchored⟩
    · exact ih r hr_old

/-! ### Headline Theorem 5: DAG Value Conservation -/

/--
  **Headline Theorem 5 (`dag_conservation`)**:
  Along any `ValidConsignment` back to `AssetGenesis`, total active note value
  plus total burned value equals total minted supply, and stays bounded by `genesis.cap`.
-/
theorem dag_conservation
    {H : HashOracle} {chain : CanonicalZcashChain}
    {verifySig : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis} {st : ConsignmentState}
    (hCons : ValidConsignment H chain verifySig genesis st) :
    sumAmounts st.activeNotes + st.totalBurned = st.totalMinted ∧
    sumAmounts st.activeNotes + st.totalBurned ≤ genesis.cap := by
  have hEq : sumAmounts st.activeNotes + st.totalBurned = st.totalMinted := by
    induction hCons with
    | genesis _ =>
      rfl
    | @mint st' _ s _ _ ih =>
      dsimp only
      rw [sumAmounts_append]
      omega
    | @transfer st' remaining _ tx _ hTx hRemove _ _ _ ih =>
      dsimp only
      have hRemSum := removeNotes_sumAmounts hRemove
      have hTxCons := hTx.conservation
      rw [sumAmounts_append]
      omega
  have hCap := (consignment_mint_respects_cap hCons).2
  exact ⟨hEq, by omega⟩

/-- Spent blinded seals within any single `ValidConsignment` are pairwise distinct (`Nodup`). -/
theorem dag_spent_seals_nodup
    {H : HashOracle} {chain : CanonicalZcashChain}
    {verifySig : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis} {st : ConsignmentState}
    (hCons : ValidConsignment H chain verifySig genesis st) :
    st.spentSeals.Nodup := by
  induction hCons with
  | genesis _ =>
    exact List.nodup_nil
  | mint _ _ _ hFresh ih =>
    exact List.nodup_cons.mpr ⟨hFresh, ih⟩
  | transfer _ tx _ hTx _ hFresh _ _ ih =>
    apply nodup_append_of_disjoint hTx.sealsNodup ih
    intro s hmem
    rcases List.mem_map.mp hmem with ⟨inp, hinp, rfl⟩
    exact hFresh inp hinp

/-! ### Headline Theorem 6: Conditional No-Double-Spend -/

/--
  **Headline Theorem 6 (`dag_no_double_spend`)**:
  Conditional on `CanonicalZcashChain` and `HashOracle.CollisionResistant`:
  if ANY two valid consignments (`st1`, `st2`) for the same `genesis` contain
  spend records (`r1`, `r2`) spending the same blinded seal (`r1.blindedSeal = r2.blindedSeal`),
  then both must open the exact same PQ Bonsai L1 outpoint, anchor to the identical
  confirmed Zcash v7 transaction, commit to the identical sorted Merkle map, and
  agree on the exact same `txDigest` (no equivocation / no double-spend).
-/
theorem dag_no_double_spend
    {H : HashOracle} {chain : CanonicalZcashChain}
    {verifySig1 verifySig2 : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis} {st1 st2 : ConsignmentState}
    {r1 r2 : SpentRecord}
    (hCR : H.CollisionResistant)
    (hCons1 : ValidConsignment H chain verifySig1 genesis st1)
    (hCons2 : ValidConsignment H chain verifySig2 genesis st2)
    (hr1 : r1 ∈ st1.spentRecords)
    (hr2 : r2 ∈ st2.spentRecords)
    (hSameSeal : r1.blindedSeal = r2.blindedSeal) :
    r1.sealOpening = r2.sealOpening ∧
    r1.anchor.zcashTx = r2.anchor.zcashTx ∧
    r1.anchor.entries = r2.anchor.entries ∧
    r1.txDigest = r2.txDigest := by
  have ha1 := validConsignment_spentRecords_anchored hCons1 r1 hr1
  have ha2 := validConsignment_spentRecords_anchored hCons2 r2 hr2
  rcases ha1 with ⟨hpq1, hopen1, hspend1, hanch1⟩
  rcases ha2 with ⟨hpq2, hopen2, hspend2, hanch2⟩
  have hEvalEq : H.evalCall (sealHashCall r1.sealOpening) =
      H.evalCall (sealHashCall r2.sealOpening) := by
    rw [hopen1, hopen2, hSameSeal]
  have hCallEq := H.evalCall_injective hCR
    (sealHashCall_good hpq1) (sealHashCall_good hpq2) hEvalEq
  have hOpenEq : r1.sealOpening = r2.sealOpening :=
    sealHashCall_injective hCallEq
  have hTxEq : r1.anchor.zcashTx = r2.anchor.zcashTx := by
    apply chain.unique_outpoint_spend r1.anchor.zcashTx r2.anchor.zcashTx
      r1.sealOpening.outpoint CoinKind.pqBonsai CoinKind.pqBonsai
      hanch1.1 hanch2.1 hspend1
    rw [hOpenEq]
    exact hspend2
  rcases WitnessAnchor.unique_txDigest hCR hanch1 hanch2 hTxEq with ⟨hEntriesEq, hDigestEq⟩
  exact ⟨hOpenEq, hTxEq, hEntriesEq, hDigestEq⟩

private theorem bodyHashCall_good {H : HashOracle}
    {verifySig : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis} {tx : Transition}
    (hGen : genesis.isValid)
    (hTx : validTransition (H.toCryptoEnv verifySig) genesis.genesisId genesis.assetId tx) :
    HashCall.GoodHashCall (bodyHashCall H.evalCall genesis.genesisId genesis.assetId tx) := by
  refine ⟨hGen.1, hGen.2.1, ?_, ?_, ?_, ?_⟩
  · simpa [List.length_map] using hTx.inputsLenBound
  · intro h hm
    rcases List.mem_map.mp hm with ⟨inp, _, rfl⟩
    exact H.evalCall_isValid _
  · simpa [List.length_map] using hTx.outputsLenBound
  · intro h hm
    rcases List.mem_map.mp hm with ⟨out, _, rfl⟩
    exact H.evalCall_isValid _

/--
  Companion anti-equivocation theorem at the transition-body level:
  if two valid L1-anchored transitions spend the same blinded seal on a
  `CanonicalZcashChain` under a `CollisionResistant` `HashOracle`, their
  deterministic `bodyHashCall`s must be identical (same input commitments,
  output commitments, `burnAmount`, and `blockHeight`).
-/
theorem dag_no_equivocating_transitions
    {H : HashOracle} {chain : CanonicalZcashChain}
    {verifySig1 verifySig2 : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis}
    {tx1 tx2 : Transition} {a1 a2 : WitnessAnchor}
    {inp1 inp2 : TransitionInput}
    (hCR : H.CollisionResistant)
    (hGen : genesis.isValid)
    (hTx1 : validTransition (H.toCryptoEnv verifySig1) genesis.genesisId genesis.assetId tx1)
    (hTx2 : validTransition (H.toCryptoEnv verifySig2) genesis.genesisId genesis.assetId tx2)
    (hinp1 : inp1 ∈ tx1.inputs)
    (hinp2 : inp2 ∈ tx2.inputs)
    (hSameSeal : inp1.note.ownerSeal = inp2.note.ownerSeal)
    (hSpend1 : a1.zcashTx.spendsPqCarrier inp1.witness.sealOpening.outpoint)
    (hSpend2 : a2.zcashTx.spendsPqCarrier inp2.witness.sealOpening.outpoint)
    (hAnch1 : a1.anchors H chain genesis.assetId
      (bodyDigest H.evalCall genesis.genesisId genesis.assetId tx1))
    (hAnch2 : a2.anchors H chain genesis.assetId
      (bodyDigest H.evalCall genesis.genesisId genesis.assetId tx2)) :
    bodyHashCall H.evalCall genesis.genesisId genesis.assetId tx1 =
      bodyHashCall H.evalCall genesis.genesisId genesis.assetId tx2 := by
  rcases hTx1.sealsOpenValid inp1 hinp1 with ⟨hpq1, hopen1⟩
  rcases hTx2.sealsOpenValid inp2 hinp2 with ⟨hpq2, hopen2⟩
  have hEvalEq : H.evalCall (sealHashCall inp1.witness.sealOpening) =
      H.evalCall (sealHashCall inp2.witness.sealOpening) := by
    change (H.toCryptoEnv verifySig1).evalHash (sealHashCall inp1.witness.sealOpening) =
      (H.toCryptoEnv verifySig2).evalHash (sealHashCall inp2.witness.sealOpening)
    rw [hopen1, hopen2, hSameSeal]
  have hOpenEq : inp1.witness.sealOpening = inp2.witness.sealOpening :=
    sealHashCall_injective
      (H.evalCall_injective hCR (sealHashCall_good hpq1) (sealHashCall_good hpq2) hEvalEq)
  have hTxEq : a1.zcashTx = a2.zcashTx := by
    apply chain.unique_outpoint_spend a1.zcashTx a2.zcashTx
      inp1.witness.sealOpening.outpoint CoinKind.pqBonsai CoinKind.pqBonsai
      hAnch1.1 hAnch2.1 hSpend1
    rw [hOpenEq]
    exact hSpend2
  have hDigestEq := (WitnessAnchor.unique_txDigest hCR hAnch1 hAnch2 hTxEq).2
  exact H.evalCall_injective hCR (bodyHashCall_good hGen hTx1) (bodyHashCall_good hGen hTx2) hDigestEq

end FormalCash.Proofs
