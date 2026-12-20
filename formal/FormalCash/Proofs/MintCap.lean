/-
  FormalCash/Proofs/MintCap.lean

  Formal proofs for the rolling Mint-Authority Seal UTXO:
  - `mint_chain_respects_cap`: cumulative supply never exceeds `genesis.cap`
    and matches the exact sum of all minted notes.
  - `mint_chain_spent_seals_nodup`: no rolling mint seal is ever reused along a chain.
  - `mint_chain_no_fork`: under `CanonicalZcashChain` + `HashOracle.CollisionResistant`,
    two valid mint steps from the same `MintSealState` cannot equivocate on
    cumulative minted supply or the next rolling mint seal.
  - `consignment_mint_respects_cap`: every `ValidConsignment` respects `genesis.cap`.
-/

import FormalCash.Model.ConsignmentDAG

namespace FormalCash.Proofs

open FormalCash
open FormalCash.Spec
open FormalCash.Model

private theorem u64_ofNat_injective {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have h1 := congrArg UInt64.toNat h
  simp only [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat] at h1
  omega

/--
  **Headline Theorem 4 (`mint_chain_respects_cap`)**:
  Along any `ValidMintChain` back to `AssetGenesis`, cumulative `totalMinted`
  equals the exact sum of all minted notes and never exceeds `genesis.cap`.
-/
theorem mint_chain_respects_cap
    {H : HashOracle} {chain : CanonicalZcashChain} {genesis : AssetGenesis}
    {st : MintSealState} {mintedNotes : List Note} {spentMintSeals : List BlindedSeal}
    (hChain : ValidMintChain H chain genesis st mintedNotes spentMintSeals) :
    st.totalMinted ≤ genesis.cap ∧
    sumAmounts mintedNotes = st.totalMinted ∧
    sumAmounts mintedNotes ≤ genesis.cap := by
  induction hChain with
  | init _ =>
    exact ⟨Nat.zero_le _, rfl, Nat.zero_le _⟩
  | @step st' mintedNotes' _ _ s hValid _ ih =>
    rcases ih with ⟨_, hsum, _⟩
    have hcap := hValid.respectsCap
    have hsum' : sumAmounts (mintedNotes' ++ s.mintedOutputs) =
        st'.totalMinted + sumAmounts s.mintedOutputs := by
      rw [sumAmounts_append, hsum]
    dsimp only [MintSealState.advance]
    exact ⟨hcap, hsum', by omega⟩

/-- Every rolling mint step strictly increases or preserves `totalMinted` (and strictly increases when minting positive notes). -/
theorem mint_step_monotonic
    {H : HashOracle} {chain : CanonicalZcashChain} {genesis : AssetGenesis}
    {st : MintSealState} {s : MintStep}
    (hValid : ValidMintStep H chain genesis st s) :
    st.totalMinted < (st.advance s).totalMinted := by
  dsimp only [MintSealState.advance]
  cases hout : s.mintedOutputs with
  | nil => exact absurd hout hValid.outputsNonEmpty
  | cons n ns =>
    have hwf := hValid.outputsWellFormed n (by rw [hout]; exact List.mem_cons_self ..)
    have hpos : n.amount > 0 := hwf.2.1
    simp only [sumAmounts_cons]
    omega

/-- Spent mint seals along any `ValidMintChain` are pairwise distinct (`Nodup`). -/
theorem mint_chain_spent_seals_nodup
    {H : HashOracle} {chain : CanonicalZcashChain} {genesis : AssetGenesis}
    {st : MintSealState} {mintedNotes : List Note} {spentMintSeals : List BlindedSeal}
    (hChain : ValidMintChain H chain genesis st mintedNotes spentMintSeals) :
    spentMintSeals.Nodup := by
  induction hChain with
  | init _ => exact List.nodup_nil
  | step _ _ _ hFresh ih =>
    exact List.nodup_cons.mpr ⟨hFresh, ih⟩

/--
  Anti-equivocation for the rolling Mint-Authority Seal:
  under `CanonicalZcashChain` and `HashOracle.CollisionResistant`, two valid
  `MintStep`s spending the same `MintSealState` must anchor to the identical
  Zcash v7 transaction and agree on the next rolling mint seal and minted amount.
-/
theorem mint_chain_no_fork
    {H : HashOracle} {chain : CanonicalZcashChain} {genesis : AssetGenesis}
    {st : MintSealState} {s1 s2 : MintStep}
    (hCR : H.CollisionResistant)
    (hGen : genesis.isValid)
    (h1 : ValidMintStep H chain genesis st s1)
    (h2 : ValidMintStep H chain genesis st s2) :
    s1.spentSealOpening = s2.spentSealOpening ∧
    s1.anchor.zcashTx = s2.anchor.zcashTx ∧
    s1.nextMintSeal = s2.nextMintSeal ∧
    sumAmounts s1.mintedOutputs = sumAmounts s2.mintedOutputs := by
  have hSealEq : H.evalCall (sealHashCall s1.spentSealOpening) =
      H.evalCall (sealHashCall s2.spentSealOpening) := by
    rw [h1.sealMatchesCurrent, h2.sealMatchesCurrent]
  have hCallEq := H.evalCall_injective hCR
    (sealHashCall_good h1.sealOpeningPq) (sealHashCall_good h2.sealOpeningPq) hSealEq
  have hOpenEq : s1.spentSealOpening = s2.spentSealOpening :=
    sealHashCall_injective hCallEq
  have hTxEq : s1.anchor.zcashTx = s2.anchor.zcashTx := by
    apply chain.unique_outpoint_spend s1.anchor.zcashTx s2.anchor.zcashTx
      s1.spentSealOpening.outpoint CoinKind.pqBonsai CoinKind.pqBonsai
      h1.anchored.1 h2.anchored.1 h1.spendsPqCarrier
    rw [hOpenEq]
    exact h2.spendsPqCarrier
  have hDigestEq : s1.mintDigest H genesis st = s2.mintDigest H genesis st :=
    (WitnessAnchor.unique_txDigest hCR h1.anchored h2.anchored hTxEq).2
  have hMintCallEq := H.evalCall_injective hCR
    (c1 := s1.mintHashCall genesis st) (c2 := s2.mintHashCall genesis st)
    ⟨hGen.1, hGen.2.1, h1.nextSealValid⟩
    ⟨hGen.1, hGen.2.1, h2.nextSealValid⟩
    hDigestEq
  unfold MintStep.mintHashCall at hMintCallEq
  injection hMintCallEq with _ _ _ hTotalU64 _ hNextSeal
  have hBound1 : st.totalMinted + sumAmounts s1.mintedOutputs < 2 ^ 64 :=
    Nat.lt_of_le_of_lt h1.respectsCap hGen.2.2.1
  have hBound2 : st.totalMinted + sumAmounts s2.mintedOutputs < 2 ^ 64 :=
    Nat.lt_of_le_of_lt h2.respectsCap hGen.2.2.1
  have hTotalEq : st.totalMinted + sumAmounts s1.mintedOutputs =
      st.totalMinted + sumAmounts s2.mintedOutputs :=
    u64_ofNat_injective hBound1 hBound2 hTotalU64
  exact ⟨hOpenEq, hTxEq, hNextSeal, by omega⟩

/-- Every `ValidConsignment` maintains `st.totalMinted = st.mintState.totalMinted ≤ genesis.cap`. -/
theorem consignment_mint_respects_cap
    {H : HashOracle} {chain : CanonicalZcashChain}
    {verifySig : Hash32 → Hash32 → Hash32 → Prop}
    {genesis : AssetGenesis} {st : ConsignmentState}
    (hCons : ValidConsignment H chain verifySig genesis st) :
    st.totalMinted = st.mintState.totalMinted ∧ st.totalMinted ≤ genesis.cap := by
  induction hCons with
  | genesis _ =>
    exact ⟨rfl, Nat.zero_le _⟩
  | mint _ s hValid _ ih =>
    rcases ih with ⟨heq, _⟩
    dsimp only [MintSealState.advance]
    have hcap := hValid.respectsCap
    omega
  | transfer _ _ _ _ _ _ _ _ ih =>
    exact ih

end FormalCash.Proofs
