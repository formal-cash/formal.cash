/-
  FormalCash/Proofs/PolicySafety.lean

  Formal proofs of programmable covenant safety properties:
  - `vesting_locked_before_cliff`: before `cliffHeight`, locked vesting outputs must
    cover the full sum of all vesting inputs sharing that `grantId` (zero unlock).
  - `vesting_no_multi_input_drain`: two distinct vesting inputs sharing a `grantId`
    cannot reuse a single locked output to drain unvested funds (both generally
    and before cliff).
  - `htlc_no_refund_before_timeout`: an HTLC note cannot be refunded before
    `timeoutHeight` (and must instead present a valid hashlock preimage + recipient sig).
-/

import FormalCash.Spec.Policy

namespace FormalCash.Proofs

open FormalCash
open FormalCash.Spec

/-! ### Helper Lemmas on Filtered Sums and `Nodup` -/

private theorem sum_ge_elem {α : Type} (f : α → Nat) {xs : List α} {a : α}
    (ha : a ∈ xs) :
    xs.foldr (fun x acc => f x + acc) 0 ≥ f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · have := ih ha'; omega

private theorem sum_ge_two_distinct_key {α β : Type} (key : α → β) (f : α → Nat)
    {xs : List α} {a b : α}
    (hnodup : (xs.map key).Nodup)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : key a ≠ key b) :
    xs.foldr (fun x acc => f x + acc) 0 ≥ f a + f b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨_, hnodup_xs⟩
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · have hb_le := sum_ge_elem f hb'
      omega
    · have ha_le := sum_ge_elem f ha'
      omega
    · have ih' := ih hnodup_xs ha' hb'
      omega

private theorem nodup_map_filter {α β : Type} (key : α → β) (p : α → Bool) {xs : List α}
    (h : (xs.map key).Nodup) : ((xs.filter p).map key).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases h with ⟨hnotmem, hnodup_xs⟩
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hnodup_xs
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnodup_xs⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy_filt, hy_key⟩
      have hy_xs : y ∈ xs := (List.mem_filter.mp hy_filt).1
      exact hnotmem (List.mem_map.mpr ⟨y, hy_xs, hy_key⟩)

private theorem sumUnvestedShares_eq_sumAmounts_before_cliff
    {notes : List Note} {grantId beneficiary : Hash32}
    {cliffHeight endHeight totalGrant blockHeight : Nat}
    (hbefore : blockHeight < cliffHeight)
    (hall : ∀ n ∈ notes,
      n.policy = Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant) :
    sumUnvestedShares notes blockHeight = sumAmounts notes := by
  induction notes with
  | nil => rfl
  | cons n ns ih =>
    simp only [sumUnvestedShares_cons, sumAmounts_cons]
    have hn := hall n (List.mem_cons_self ..)
    have hshare : n.unvestedShare blockHeight = n.amount := by
      simp [Note.unvestedShare, hn, unvestedAmount_before_cliff hbefore]
    have hrest := ih (fun m hm => hall m (List.mem_cons_of_mem n hm))
    omega

private theorem sumAmounts_filter_add_not (notes : List Note) (p : Note → Bool) :
    sumAmounts (notes.filter p) + sumAmounts (notes.filter (fun n => !p n)) =
      sumAmounts notes := by
  induction notes with
  | nil => simp [sumAmounts]
  | cons n ns ih =>
    simp only [List.filter_cons, sumAmounts_cons]
    cases hp : p n <;> simp [sumAmounts_cons] <;> omega

private theorem requiredVestingLocked_ge_shares (grantInputs : List Note) (blockHeight : Nat) :
    requiredVestingLocked grantInputs blockHeight ≥ sumUnvestedShares grantInputs blockHeight := by
  unfold requiredVestingLocked
  exact Nat.le_max_left _ _

private theorem mem_vestingInputsForGrant {notes : List Note} {n : Note} {g : Hash32}
    (hmem : n ∈ notes) (hgrant : n.vestingGrantId? = some g) :
    n ∈ vestingInputsForGrant notes g := by
  unfold vestingInputsForGrant
  rw [List.mem_filter]
  exact ⟨hmem, by simp [hgrant]⟩

private theorem policy_eq_of_mem_vestingInputsForGrant
    {inputNotes : List Note} {n m : Note} {g b : Hash32} {cliff end_ totalGrant : Nat}
    (hcons : vestingInputsConsistent inputNotes)
    (hn_mem : n ∈ inputNotes)
    (hn_pol : n.policy = Policy.vesting g b cliff end_ totalGrant)
    (hm_filt : m ∈ vestingInputsForGrant inputNotes g) :
    m.policy = Policy.vesting g b cliff end_ totalGrant := by
  unfold vestingInputsForGrant at hm_filt
  rw [List.mem_filter] at hm_filt
  rcases hm_filt with ⟨hm_mem, hm_beq⟩
  have hm_gid : m.vestingGrantId? = some g := by
    cases hmg : m.vestingGrantId? with
    | none => simp [hmg] at hm_beq
    | some g' =>
      simp [hmg] at hm_beq
      rw [hm_beq]
  have hn_gid : n.vestingGrantId? = some g := by simp [Note.vestingGrantId?, hn_pol]
  have heq := hcons m hm_mem n hn_mem g hm_gid hn_gid
  rw [heq, hn_pol]

/-! ### Headline Vesting Safety Theorems -/

/--
  **Headline Theorem 1 (`vesting_locked_before_cliff`)**:
  Before `cliffHeight`, every valid transition spending any vesting note for `grantId`
  must lock at least the full combined amount of ALL vesting input notes for `grantId`
  into outputs preserving the exact vesting policy.
-/
theorem vesting_locked_before_cliff
    {env : CryptoEnv} {genesisId assetId : Hash32} {tx : Transition}
    {inp : TransitionInput} {grantId beneficiary : Hash32}
    {cliffHeight endHeight totalGrant : Nat}
    (hValid : validTransition env genesisId assetId tx)
    (hinp : inp ∈ tx.inputs)
    (hpol : inp.note.policy =
      Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant)
    (hbefore : tx.blockHeight < cliffHeight) :
    sumAmounts (outputsWithPolicy tx.outputs inp.note.policy) ≥
      sumAmounts (vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId) := by
  rcases hValid.vestingValid with ⟨hcons, hagg⟩
  have hreq := hagg inp hinp grantId beneficiary cliffHeight endHeight totalGrant hpol
  have hge_shares := requiredVestingLocked_ge_shares
    (vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId) tx.blockHeight
  have hn_mem : inp.note ∈ tx.inputs.map TransitionInput.note :=
    List.mem_map.mpr ⟨inp, hinp, rfl⟩
  have hall : ∀ m ∈ vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId,
      m.policy = Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant :=
    fun m hm => policy_eq_of_mem_vestingInputsForGrant hcons hn_mem hpol hm
  have heq := sumUnvestedShares_eq_sumAmounts_before_cliff hbefore hall
  omega

/--
  Corollary: if every input of a valid transition before `cliffHeight` belongs to
  the same vesting grant, then zero value can escape to non-vesting outputs or burn.
-/
theorem vesting_zero_drain_before_cliff
    {env : CryptoEnv} {genesisId assetId : Hash32} {tx : Transition}
    {inp : TransitionInput} {grantId beneficiary : Hash32}
    {cliffHeight endHeight totalGrant : Nat}
    (hValid : validTransition env genesisId assetId tx)
    (hinp : inp ∈ tx.inputs)
    (hpol : inp.note.policy =
      Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant)
    (hallInputs : ∀ i ∈ tx.inputs, i.note.vestingGrantId? = some grantId)
    (hbefore : tx.blockHeight < cliffHeight) :
    sumAmounts (tx.outputs.filter (fun o => !(o.policy == inp.note.policy))) + tx.burnAmount = 0 := by
  have hlocked := vesting_locked_before_cliff hValid hinp hpol hbefore
  have hfilt_all :
      vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId =
        tx.inputs.map TransitionInput.note := by
    unfold vestingInputsForGrant
    apply List.filter_eq_self.mpr
    intro n hn
    rcases List.mem_map.mp hn with ⟨i, hi, rfl⟩
    simp [hallInputs i hi]
  rw [hfilt_all] at hlocked
  have hcons := hValid.conservation
  have hsplit := sumAmounts_filter_add_not tx.outputs (fun o => o.policy == inp.note.policy)
  unfold outputsWithPolicy at hlocked
  omega

/--
  **Headline Theorem 2 (`vesting_no_multi_input_drain`)**:
  If a valid transition spends two distinct inputs (`inp1`, `inp2` with distinct
  blinded seals — guaranteed for any two distinct positions by `sealsNodup`)
  sharing the same vesting `grantId`, the locked vesting outputs preserving that
  policy must cover at least the **sum** of both inputs' unvested shares (blocking
  multi-input covenant double-counting).
-/
theorem vesting_no_multi_input_drain
    {env : CryptoEnv} {genesisId assetId : Hash32} {tx : Transition}
    {inp1 inp2 : TransitionInput} {grantId beneficiary : Hash32}
    {cliffHeight endHeight totalGrant : Nat}
    (hValid : validTransition env genesisId assetId tx)
    (hinp1 : inp1 ∈ tx.inputs)
    (hinp2 : inp2 ∈ tx.inputs)
    (hdistinct : inp1.note.ownerSeal ≠ inp2.note.ownerSeal)
    (hpol1 : inp1.note.policy =
      Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant)
    (hgrant2 : inp2.note.vestingGrantId? = some grantId) :
    sumAmounts (outputsWithPolicy tx.outputs inp1.note.policy) ≥
      inp1.note.unvestedShare tx.blockHeight + inp2.note.unvestedShare tx.blockHeight := by
  rcases hValid.vestingValid with ⟨_, hagg⟩
  have hreq := hagg inp1 hinp1 grantId beneficiary cliffHeight endHeight totalGrant hpol1
  have hge_shares := requiredVestingLocked_ge_shares
    (vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId) tx.blockHeight
  have hnodup_notes : ((tx.inputs.map TransitionInput.note).map Note.ownerSeal).Nodup := by
    rw [List.map_map]
    exact hValid.sealsNodup
  have hnodup_grant :
      ((vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId).map Note.ownerSeal).Nodup :=
    nodup_map_filter Note.ownerSeal _ hnodup_notes
  have hmem1 : inp1.note ∈ vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId :=
    mem_vestingInputsForGrant (List.mem_map.mpr ⟨inp1, hinp1, rfl⟩) (by simp [Note.vestingGrantId?, hpol1])
  have hmem2 : inp2.note ∈ vestingInputsForGrant (tx.inputs.map TransitionInput.note) grantId :=
    mem_vestingInputsForGrant (List.mem_map.mpr ⟨inp2, hinp2, rfl⟩) hgrant2
  have htwo := sum_ge_two_distinct_key Note.ownerSeal (fun n => n.unvestedShare tx.blockHeight)
    hnodup_grant hmem1 hmem2 hdistinct
  unfold sumUnvestedShares at hge_shares
  omega

/--
  Corollary: before `cliffHeight`, spending two distinct vesting inputs for the
  same `grantId` forces locked vesting outputs of at least `inp1.note.amount + inp2.note.amount`.
-/
theorem vesting_no_multi_input_drain_before_cliff
    {env : CryptoEnv} {genesisId assetId : Hash32} {tx : Transition}
    {inp1 inp2 : TransitionInput} {grantId beneficiary : Hash32}
    {cliffHeight endHeight totalGrant : Nat}
    (hValid : validTransition env genesisId assetId tx)
    (hinp1 : inp1 ∈ tx.inputs)
    (hinp2 : inp2 ∈ tx.inputs)
    (hdistinct : inp1.note.ownerSeal ≠ inp2.note.ownerSeal)
    (hpol1 : inp1.note.policy =
      Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant)
    (hgrant2 : inp2.note.vestingGrantId? = some grantId)
    (hbefore : tx.blockHeight < cliffHeight) :
    sumAmounts (outputsWithPolicy tx.outputs inp1.note.policy) ≥
      inp1.note.amount + inp2.note.amount := by
  have hmain := vesting_no_multi_input_drain hValid hinp1 hinp2 hdistinct hpol1 hgrant2
  have hpol2 : inp2.note.policy =
      Policy.vesting grantId beneficiary cliffHeight endHeight totalGrant := by
    have hcons := hValid.vestingValid.1
    have h1 : inp1.note ∈ tx.inputs.map TransitionInput.note :=
      List.mem_map.mpr ⟨inp1, hinp1, rfl⟩
    have h2 : inp2.note ∈ tx.inputs.map TransitionInput.note :=
      List.mem_map.mpr ⟨inp2, hinp2, rfl⟩
    have hgid1 : inp1.note.vestingGrantId? = some grantId := by simp [Note.vestingGrantId?, hpol1]
    rw [hcons inp2.note h2 inp1.note h1 grantId hgrant2 hgid1, hpol1]
  have hs1 : inp1.note.unvestedShare tx.blockHeight = inp1.note.amount := by
    simp [Note.unvestedShare, hpol1, unvestedAmount_before_cliff hbefore]
  have hs2 : inp2.note.unvestedShare tx.blockHeight = inp2.note.amount := by
    simp [Note.unvestedShare, hpol2, unvestedAmount_before_cliff hbefore]
  omega

/-! ### Headline HTLC Safety Theorem -/

/--
  **Headline Theorem 3 (`htlc_no_refund_before_timeout`)**:
  An HTLC note cannot be spent via the refund path (`PolicyWitness.htlcRefund`)
  at any block height strictly before `timeoutHeight`.
-/
theorem htlc_no_refund_before_timeout
    {env : CryptoEnv} {genesisId assetId : Hash32} {tx : Transition}
    {inp : TransitionInput} {hashlock recipient refund : Hash32}
    {timeoutHeight : Nat} {refundSig : Hash32}
    (hValid : validTransition env genesisId assetId tx)
    (hinp : inp ∈ tx.inputs)
    (hpol : inp.note.policy = Policy.htlc hashlock recipient refund timeoutHeight)
    (hbefore : tx.blockHeight < timeoutHeight) :
    inp.witness.policyWitness ≠ PolicyWitness.htlcRefund refundSig := by
  intro hw
  have hpw := hValid.policyValid inp hinp
  rw [hpol, hw] at hpw
  simp only [validPolicyWitness] at hpw
  omega

/--
  Companion HTLC theorem: before `timeoutHeight`, any valid spend of an HTLC note
  must take the hashlock claim path with a valid preimage and recipient signature.
-/
theorem htlc_must_claim_before_timeout
    {env : CryptoEnv} {genesisId assetId : Hash32} {tx : Transition}
    {inp : TransitionInput} {hashlock recipient refund : Hash32}
    {timeoutHeight : Nat}
    (hValid : validTransition env genesisId assetId tx)
    (hinp : inp ∈ tx.inputs)
    (hpol : inp.note.policy = Policy.htlc hashlock recipient refund timeoutHeight)
    (hbefore : tx.blockHeight < timeoutHeight) :
    ∃ preimage recipientSig,
      inp.witness.policyWitness = PolicyWitness.htlcClaim preimage recipientSig ∧
      preimage.length < 2 ^ 32 ∧
      env.hashPreimage preimage = hashlock ∧
      env.verifySig recipient (bodyDigest env.evalHash genesisId assetId tx) recipientSig := by
  have hpw := hValid.policyValid inp hinp
  rw [hpol] at hpw
  cases hw : inp.witness.policyWitness with
  | none => rw [hw] at hpw; exact False.elim hpw
  | vestingClaim _ => rw [hw] at hpw; exact False.elim hpw
  | htlcClaim preimage recipientSig =>
    rw [hw] at hpw
    rcases hpw with ⟨hlen, hhash, hsig⟩
    exact ⟨preimage, recipientSig, rfl, hlen, hhash, hsig⟩
  | htlcRefund sig =>
    exact absurd hw (htlc_no_refund_before_timeout hValid hinp hpol hbefore)
  | thresholdSigs _ => rw [hw] at hpw; exact False.elim hpw

end FormalCash.Proofs
