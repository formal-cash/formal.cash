/-
  FormalCash/AirBridge/Refinement.lean

  Phase 6.2: Formal Lean-to-AIR Refinement Theorems (`AirSatisfied → ValidTransition`):
  - `transfer_air_refines_conservation` (exact 64-bit value conservation over `Nat`, zero KoalaBear wraparound)
  - `transfer_air_distinct_input_seals` (`in1Active = true → inSeal0 ≠ inSeal1`)
  - `transfer_air_pq_carrier_enforced` (`COIN_KIND_PQ_TAG = 1` on both inputs)
  - `mint_air_refines_cap_and_nonce` (`newTotal = oldTotal + mintAmount ≤ cap`, `newNonce = oldNonce + 1`, `mintAmount > 0`)
  - `policy_air_vesting_before_cliff_no_drain`, `policy_air_vesting_linear_bound`,
    `policy_air_vesting_linear_matches_spec`, `policy_air_htlc_soundness`
  - `fold_air_refines_dag_invariants` (`totalMinted ≤ cap`, `curDepth > max(c0Depth, c1Depth)`, `bothActive → c0Claim ≠ c1Claim`)
-/

import FormalCash.AirBridge.ExportedSpecs

namespace FormalCash.AirBridge

open FormalCash.Spec

/-! ### Reusable Constraint-to-Arithmetic Bridge Helpers -/

theorem kbBool_elim {x : Nat} (h : KbBoolProp x) : x = 0 ∨ x = 1 := by
  have hmul : (({ val := x, lt := h.1 } : Kb) * ({ val := x, lt := h.1 } - Kb.one)) = Kb.zero := by
    apply Kb.ext
    show (x * ((x + KOALABEAR_P - 1) % KOALABEAR_P)) % KOALABEAR_P = 0
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact h.2
  exact kb_is_bool hmul

theorem u64AddNoOverflow_of_prop {a b sum : Limbs4} {init : Nat} {c : Carries3}
    (h : U64AddNoOverflowProp a b sum init c) :
    u64OfLimbs a + u64OfLimbs b + init = u64OfLimbs sum := by
  rcases h with ⟨ha, hb, hs, hinit, hc0, hc1, hc2, hk0, hk1, hk2, hk3⟩
  exact u64AddNoOverflow ha hb hs hinit
    (kbBool_elim hc0) (kbBool_elim hc1) (kbBool_elim hc2) hk0 hk1 hk2 hk3

theorem u64ActiveNonZero_pos {active : Nat} {x : Limbs4} {invSum : Nat}
    (h : U64ActiveNonZeroProp active x invSum) (hact : active = 1) :
    u64OfLimbs x > 0 := by
  rcases h with ⟨hx, _, _, hmul, _, _, _, _⟩
  rw [hact] at hmul
  exact u64OfLimbs_pos_of_sum_nz hx (kb_sum_nz_of_inv (by rw [hmul]; decide))

theorem digestNeq_of_prop {active : Nat} {a b eq diffInv : Fin 8 → Nat} {neqInv : Nat}
    (h : DigestNeqWhenProp active a b eq diffInv neqInv) (hact : active = 1) :
    a ≠ b := by
  intro hab
  subst hab
  rcases h with ⟨_, hlt, _, heq1, _, hneq⟩
  have hlane : ∀ j : Fin 8, eq j = 1 := by
    intro j
    have hj1 := heq1 j
    have heqj_lt : eq j < KOALABEAR_P := (hlt j).2.2.1
    have hsub : a j + KOALABEAR_P - a j = KOALABEAR_P := by omega
    rw [hsub, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
      Nat.mod_eq_of_lt (by decide : 0 < KOALABEAR_P), Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt heqj_lt] at hj1
    exact hj1
  have hsum : eq 0 + eq 1 + eq 2 + eq 3 + eq 4 + eq 5 + eq 6 + eq 7 = 8 := by
    simp only [hlane]
  rw [hsum, hact] at hneq
  have h8 : 8 + 8 * KOALABEAR_P - 8 = 8 * KOALABEAR_P := by omega
  rw [h8, Nat.mul_mod, show (8 * KOALABEAR_P) % KOALABEAR_P = 0 from by
    rw [Nat.mul_mod_left], Nat.zero_mul] at hneq
  simp [KOALABEAR_P] at hneq

/-! ### 1. `TransferAir` Refinement (`transfer.rs`) -/

/-- Exact 64-bit value conservation over `Nat` (zero KoalaBear wraparound). -/
theorem transfer_air_refines_conservation {st : TransferAirState}
    (h : TransferAirSatisfied st) :
    st.in0Val + st.in1Val = st.out0Val + st.out1Val + st.burnVal := by
  rcases h with ⟨hi0, hi1, ho0, ho1, hbu, hsm, _, _, _, hci0, hci1, hci2, hci3,
    hco0, hco1, hco2, hco3, htop, hi_k0, hi_k1, hi_k2, hi_k3, ho_k0, ho_k1, ho_k2, ho_k3, _⟩
  exact u64Conservation hi0 hi1 ho0 ho1 hbu hsm
    (kbBool_elim hci0) (kbBool_elim hci1) (kbBool_elim hci2) (kbBool_elim hci3)
    hco0 hco1 hco2 hco3 htop hi_k0 hi_k1 hi_k2 hi_k3 ho_k0 ho_k1 ho_k2 ho_k3

/-- When input slot 1 is active, input seals are guaranteed distinct (`Nodup` protection). -/
theorem transfer_air_distinct_input_seals {st : TransferAirState}
    (h : TransferAirSatisfied st) (hact : st.in1Active = true) :
    st.inSeal0 ≠ st.inSeal1 := by
  have hbit : st.in1ActiveBit = 1 := by
    unfold TransferAirState.in1Active at hact
    exact beq_iff_eq.mp hact
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hneq, _⟩
  exact digestNeq_of_prop hneq hbit

/-- Both spent seals are strictly bound to `COIN_KIND_PQ_TAG = 1` (ZIP 273 PQ Bonsai). -/
theorem transfer_air_pq_carrier_enforced {st : TransferAirState}
    (h : TransferAirSatisfied st) :
    st.in0CoinTag = 1 ∧ st.in1CoinTag = 1 := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, ht0lt, ht1lt, ht0, ht1⟩
  have h1lt : 1 < KOALABEAR_P := by decide
  exact ⟨kb_mod_eq_of_lt ht0lt h1lt ht0, kb_mod_eq_of_lt ht1lt h1lt ht1⟩

/-- Active notes in `TransferAir` carry strictly positive 64-bit values. -/
theorem transfer_air_active_positivity {st : TransferAirState}
    (h : TransferAirSatisfied st) :
    st.in0Val > 0 ∧ (st.in1Active = true → st.in1Val > 0) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hnz0, hnz1, _⟩
  refine ⟨u64ActiveNonZero_pos hnz0 rfl, ?_⟩
  intro hact
  have hbit : st.in1ActiveBit = 1 := beq_iff_eq.mp hact
  exact u64ActiveNonZero_pos hnz1 hbit

/-! ### 2. `MintAir` Refinement (`mint.rs`) -/

/-- Exact lifetime cap, strict positivity, and monotonic nonce increment over `Nat`. -/
theorem mint_air_refines_cap_and_nonce {st : MintAirState}
    (h : MintAirSatisfied st) :
    st.newTotal = st.oldTotal + st.mintAmount ∧
    st.newTotal ≤ st.cap ∧
    st.newNonce = st.oldNonce + 1 ∧
    st.mintAmount > 0 := by
  rcases h with ⟨htot, hcap, hnon, hnz, _⟩
  have h1 := u64AddNoOverflow_of_prop htot
  have h2 := u64AddNoOverflow_of_prop hcap
  have h3 := u64AddNoOverflow_of_prop hnon
  rw [u64OfLimbs_zero, Nat.add_zero] at h3
  have h4 := u64ActiveNonZero_pos hnz rfl
  unfold MintAirState.newTotal MintAirState.oldTotal MintAirState.mintAmount
    MintAirState.cap MintAirState.newNonce MintAirState.oldNonce
  refine ⟨?_, ?_, ?_, h4⟩ <;> omega

/-- Mint-authority carrier seal is strictly bound to `COIN_KIND_PQ_TAG = 1`. -/
theorem mint_air_pq_carrier_enforced {st : MintAirState}
    (h : MintAirSatisfied st) :
    st.carrierCoinTag = 1 := by
  rcases h with ⟨_, _, _, _, hlt, heq⟩
  exact kb_mod_eq_of_lt hlt (by decide) heq

/-! ### 3. `PolicyAir` Refinement: Cliff/Linear Vesting & HTLC (`policy.rs`) -/

private theorem policy_vesting_partition {st : PolicyAirState}
    (h : PolicyAirSatisfied st) (hmode : st.mode = 0) :
    st.beforeCliffBit + st.inLinearBit + st.afterEndBit = 1 ∧
    (st.beforeCliffBit = 1 ∨ st.inLinearBit = 1 ∨ st.afterEndBit = 1) := by
  rcases h with ⟨_, hbc, hil, hae, _, _, hpart, _⟩
  have hbc' := kbBool_elim hbc
  have hil' := kbBool_elim hil
  have hae' := kbBool_elim hae
  rw [hmode] at hpart
  have hsum_lt : st.beforeCliffBit + st.inLinearBit + st.afterEndBit < KOALABEAR_P := by
    simp only [KOALABEAR_P]; omega
  have hrhs : (KOALABEAR_P + 1 - 0) % KOALABEAR_P = 1 := by decide
  rw [Nat.mod_eq_of_lt hsum_lt, hrhs] at hpart
  refine ⟨hpart, ?_⟩
  omega

/-- Before the vesting cliff (with well-formed `cliff ≤ end`), zero funds can drain out of `out0`. -/
theorem policy_air_vesting_before_cliff_no_drain {st : PolicyAirState}
    (h : PolicyAirSatisfied st) (hmode : st.mode = 0)
    (hsched : st.cliffHeight ≤ st.endHeight) (hbefore : st.blockHeight < st.cliffHeight) :
    st.out0Val ≥ st.in0Val + st.in1Val := by
  have ⟨hsum1, hdisj⟩ := policy_vesting_partition h hmode
  rcases h with ⟨_, _, _, _, _, _, _, _, hsum_in, _, _, _, _, _,
    hbc_spec, hae_spec, hil_spec, _, _, _, _, _, _, _, _, _, _, hlock, _⟩
  have h_in := u64AddNoOverflow_of_prop hsum_in
  have h_lock := u64AddNoOverflow_of_prop (hlock hmode)
  unfold PolicyAirState.cliffHeight PolicyAirState.endHeight at hsched
  unfold PolicyAirState.blockHeight PolicyAirState.cliffHeight at hbefore
  unfold PolicyAirState.in0Val PolicyAirState.in1Val PolicyAirState.out0Val
  rcases hdisj with hbc | hil | hae
  · obtain ⟨_, hreq⟩ := hbc_spec hbc
    rw [hreq] at h_lock
    omega
  · obtain ⟨helap, _⟩ := hil_spec hil
    have h_le := u64AddNoOverflow_of_prop helap
    omega
  · obtain ⟨hend, _⟩ := hae_spec hae
    have h_le := u64AddNoOverflow_of_prop hend
    omega

/-- In the linear vesting regime, exact 128-bit base-256 multiplication enforces Euclidean division
    and locks `out0Val ≥ totalIn - vested`. -/
theorem policy_air_vesting_linear_bound {st : PolicyAirState}
    (h : PolicyAirSatisfied st) (hmode : st.mode = 0) (hlin : st.inLinearBit = 1) :
    (st.in0Val + st.in1Val) * st.elapsed = st.vested * st.duration + st.rem ∧
    st.rem < st.duration ∧
    st.out0Val ≥ (st.in0Val + st.in1Val) - st.vested := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hsum_in, _, _, _, _, _,
    _, _, hil_spec, htB, heB, hvB, hdB, hrB, hpB, hclB, hcrB, heqL, heqR, hlock, _⟩
  obtain ⟨_, _, _, hremlt, hunv⟩ := hil_spec hlin
  have h_in := u64AddNoOverflow_of_prop hsum_in
  have h_remlt := u64AddNoOverflow_of_prop hremlt
  have h_unv := u64AddNoOverflow_of_prop hunv
  have h_lock := u64AddNoOverflow_of_prop (hlock hmode)
  have ht_eq := u64OfBytes8_eq_u64OfLimbs htB.1 htB.2.1 htB.2.2.1 htB.2.2.2.1 htB.2.2.2.2.1 htB.2.2.2.2.2
  have he_eq := u64OfBytes8_eq_u64OfLimbs heB.1 heB.2.1 heB.2.2.1 heB.2.2.2.1 heB.2.2.2.2.1 heB.2.2.2.2.2
  have hv_eq := u64OfBytes8_eq_u64OfLimbs hvB.1 hvB.2.1 hvB.2.2.1 hvB.2.2.2.1 hvB.2.2.2.2.1 hvB.2.2.2.2.2
  have hd_eq := u64OfBytes8_eq_u64OfLimbs hdB.1 hdB.2.1 hdB.2.2.1 hdB.2.2.2.1 hdB.2.2.2.2.1 hdB.2.2.2.2.2
  have hr_eq := u64OfBytes8_eq_u64OfLimbs hrB.1 hrB.2.1 hrB.2.2.1 hrB.2.2.2.1 hrB.2.2.2.2.1 hrB.2.2.2.2.2
  have heqL' : ∀ k : Fin 16,
      (mulConvAt st.totalBytes st.elapsedBytes k.val +
        (if hk8 : k.val < 8 then ((fun _ : Fin 8 => 0) ⟨k.val, hk8⟩) else 0) +
        (if hk0 : k.val > 0 then st.mulCarryL ⟨k.val - 1, by omega⟩ else 0)) % KOALABEAR_P =
      (st.prodBytes k + (if hk15 : k.val < 15 then 256 * st.mulCarryL ⟨k.val, hk15⟩ else 0)) % KOALABEAR_P := by
    intro k
    have hk := heqL k
    have h0 : (if hk8 : k.val < 8 then (0 : Nat) else 0) = 0 := by split <;> rfl
    simpa [h0] using hk
  have hmulL := u128MulAdd_eq (r := fun _ => 0) htB.1 heB.1 (fun _ => by decide) hpB hclB heqL'
  have hzero8 : u64OfBytes8 (fun _ => 0) = 0 := by
    unfold u64OfBytes8; decide
  rw [hzero8, Nat.add_zero] at hmulL
  have hmulR := u128MulAdd_eq hvB.1 hdB.1 hrB.1 hpB hcrB heqR
  have hprod_eq : u64OfBytes8 st.totalBytes * u64OfBytes8 st.elapsedBytes =
      u64OfBytes8 st.vestedBytes * u64OfBytes8 st.durBytes + u64OfBytes8 st.remBytes :=
    hmulL.trans hmulR.symm
  rw [← ht_eq, ← he_eq, ← hv_eq, ← hd_eq, ← hr_eq] at hprod_eq
  unfold PolicyAirState.in0Val PolicyAirState.in1Val PolicyAirState.out0Val
    PolicyAirState.elapsed PolicyAirState.duration PolicyAirState.vested PolicyAirState.rem
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_zero] at h_in; rw [h_in]; exact hprod_eq
  · omega
  · omega

/-- Exact linear-regime parity with `FormalCash.Spec.vestedAmount` and `unvestedAmount`. -/
theorem policy_air_vesting_linear_matches_spec {st : PolicyAirState}
    (h : PolicyAirSatisfied st) (hmode : st.mode = 0) (hlin : st.inLinearBit = 1) :
    st.vested = vestedAmount st.cliffHeight st.endHeight (st.in0Val + st.in1Val) st.blockHeight ∧
    st.out0Val ≥ unvestedAmount st.cliffHeight st.endHeight (st.in0Val + st.in1Val) st.blockHeight := by
  have ⟨hmul, hrem_lt, hout⟩ := policy_air_vesting_linear_bound h hmode hlin
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hil_spec, _⟩
  obtain ⟨helap, hremb, hdur, _, _⟩ := hil_spec hlin
  have h1 := u64AddNoOverflow_of_prop helap
  have h2 := u64AddNoOverflow_of_prop hremb
  have h3 := u64AddNoOverflow_of_prop hdur
  have hnot_before : ¬ (st.blockHeight < st.cliffHeight) := by
    unfold PolicyAirState.blockHeight PolicyAirState.cliffHeight; omega
  have hnot_after : ¬ (st.endHeight ≤ st.blockHeight) := by
    unfold PolicyAirState.blockHeight PolicyAirState.endHeight; omega
  have helap_eq : st.elapsed = st.blockHeight - st.cliffHeight := by
    unfold PolicyAirState.elapsed PolicyAirState.blockHeight PolicyAirState.cliffHeight; omega
  have hdur_eq : st.duration = st.endHeight - st.cliffHeight := by
    unfold PolicyAirState.duration PolicyAirState.cliffHeight PolicyAirState.endHeight; omega
  have hdur_pos : 0 < st.duration := by omega
  have hdiv : st.vested = (st.in0Val + st.in1Val) * st.elapsed / st.duration := by
    calc st.vested = (st.duration * st.vested + st.rem) / st.duration := by
          rw [Nat.mul_add_div hdur_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      _ = (st.vested * st.duration + st.rem) / st.duration := by
          rw [Nat.mul_comm st.duration st.vested]
      _ = (st.in0Val + st.in1Val) * st.elapsed / st.duration := by rw [hmul]
  have hvest : st.vested = vestedAmount st.cliffHeight st.endHeight (st.in0Val + st.in1Val) st.blockHeight := by
    unfold vestedAmount
    simp only [hnot_before, hnot_after, ↓reduceIte, ← helap_eq, ← hdur_eq]
    exact hdiv
  refine ⟨hvest, ?_⟩
  unfold unvestedAmount
  omega

/-- HTLC soundness: when `mode = 1`, either `isClaim = true` with matching preimage digest,
    or `isClaim = false` with `blockHeight ≥ timeoutHeight` (no early refund!). -/
theorem policy_air_htlc_soundness {st : PolicyAirState}
    (h : PolicyAirSatisfied st) (hmode : st.mode = 1) :
    (st.isClaim = true ∧ st.preimageMatches) ∨
    (st.isClaim = false ∧ st.blockHeight ≥ st.timeoutHeight) := by
  rcases h with ⟨_, _, _, _, hic, hir, _, hpart, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    href, hclaim⟩
  have hic' := kbBool_elim hic
  have hir' := kbBool_elim hir
  rw [hmode] at hpart
  have hsum_lt : st.isClaimBit + st.isRefundBit < KOALABEAR_P := by
    simp only [KOALABEAR_P]; omega
  rw [Nat.mod_eq_of_lt hsum_lt, show 1 % KOALABEAR_P = 1 from by decide] at hpart
  rcases hic' with hc0 | hc1
  · have hr1 : st.isRefundBit = 1 := by omega
    have h_to := u64AddNoOverflow_of_prop (href hr1)
    right
    refine ⟨?_, ?_⟩
    · unfold PolicyAirState.isClaim; simp [hc0]
    · unfold PolicyAirState.blockHeight PolicyAirState.timeoutHeight; omega
  · have hdig := hclaim hc1
    left
    refine ⟨?_, ?_⟩
    · unfold PolicyAirState.isClaim; simp [hc1]
    · intro j
      have hj := hdig j
      exact kb_mod_eq_of_lt hj.1 hj.2.1 hj.2.2

/-! ### 4. `FoldAir` Refinement: Non-Uniform PQ-PCD DAG Invariants (`fold.rs`) -/

/-- Monotonic DAG depth (`curDepth > max(c0Depth, c1Depth)`), cumulative cap (`totalMinted ≤ cap`),
    and no double-folding (`bothActive → c0Claim ≠ c1Claim`). -/
theorem fold_air_refines_dag_invariants {st : FoldAirState}
    (h : FoldAirSatisfied st) :
    st.totalMinted ≤ st.cap ∧
    st.curDepth > max st.c0Depth st.c1Depth ∧
    (st.bothActive → st.c0Claim ≠ st.c1Claim) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hchoose, _, hch0, hch1, hcur, _, _, hcap, hneq⟩
  have h_cap := u64AddNoOverflow_of_prop hcap
  have h_cur := u64AddNoOverflow_of_prop hcur
  rw [u64OfLimbs_zero, Nat.add_zero] at h_cur
  have h_max : st.c0Depth ≤ u64OfLimbs st.maxDepthLimbs ∧ st.c1Depth ≤ u64OfLimbs st.maxDepthLimbs := by
    unfold FoldAirState.c0Depth FoldAirState.c1Depth
    rcases kbBool_elim hchoose with h0 | h1
    · obtain ⟨heq0, hadd0⟩ := hch0 h0
      have h_cmp := u64AddNoOverflow_of_prop hadd0
      rw [heq0] at h_cmp ⊢
      omega
    · obtain ⟨heq1, hadd1⟩ := hch1 h1
      have h_cmp := u64AddNoOverflow_of_prop hadd1
      rw [heq1] at h_cmp ⊢
      omega
  refine ⟨?_, ?_, ?_⟩
  · unfold FoldAirState.totalMinted FoldAirState.cap; omega
  · unfold FoldAirState.curDepth
    have : max st.c0Depth st.c1Depth ≤ u64OfLimbs st.maxDepthLimbs := Nat.max_le.mpr h_max
    omega
  · intro ⟨_, hc1⟩
    have hbit : st.child1ActiveBit = 1 := by
      unfold FoldAirState.child1Active at hc1
      exact beq_iff_eq.mp hc1
    exact digestNeq_of_prop hneq hbit

end FormalCash.AirBridge
