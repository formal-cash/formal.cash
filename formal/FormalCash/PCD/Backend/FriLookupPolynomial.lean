import FormalCash.PCD.Backend.FriLookup

namespace FormalCash.PCD.FriLookupPolynomial

open FormalCash.AirBridge (KOALABEAR_P Kb)
open FriLookup

/-- Laws used to interpret the cleared LogUp identity. The challenge field
    can be an extension of the coefficient field. -/
structure FieldLaws (F : Type) [Add F] [Sub F] [Mul F] [OfNat F 0] [OfNat F 1] : Prop where
  zeroAdd : ∀ a : F, 0 + a = a
  addZero : ∀ a : F, a + 0 = a
  mulZero : ∀ a : F, a * 0 = 0
  zeroMul : ∀ a : F, 0 * a = 0
  oneNeZero : (1 : F) ≠ 0
  subSelf : ∀ a : F, a - a = 0
  eqOfSubZero : ∀ a b : F, a - b = 0 → a = b
  factors : ∀ a b : F, a * b = 0 → a = 0 ∨ b = 0

variable {F : Type} [Add F] [Sub F] [Mul F] [OfNat F 0] [OfNat F 1]

/-- Each row is a combined lookup key and its signed multiplicity.
    The polynomial is the denominator-cleared rational sum of the rows. -/
def denominator (point : F) : List (F × F) → F
  | [] => 1
  | row :: rest => (point - row.1) * denominator point rest

def numerator (point : F) : List (F × F) → F
  | [] => 0
  | row :: rest =>
    row.2 * denominator point rest + (point - row.1) * numerator point rest

private theorem denominator_at_key (laws : FieldLaws F) {rows : List (F × F)} {key weight : F}
    (member : (key, weight) ∈ rows) : denominator key rows = 0 := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same | rest
    · rw [← same, denominator, laws.subSelf, laws.zeroMul]
    · rw [denominator, ih rest, laws.mulZero]

private theorem denominator_away (laws : FieldLaws F) {rows : List (F × F)} {point : F}
    (fresh : point ∉ rows.map Prod.fst) : denominator point rows ≠ 0 := by
  induction rows with
  | nil => exact laws.oneNeZero
  | cons head tail ih =>
    intro zero
    obtain bad | bad := laws.factors _ _ zero
    · have same := laws.eqOfSubZero _ _ bad
      exact fresh (List.mem_map.mpr ⟨head, by simp, same.symm⟩)
    · exact ih (fun member => fresh (List.mem_cons_of_mem _ member)) bad

/-- Evaluating the cleared identity at a distinct key isolates its signed
    multiplicity. This consumes a polynomial identity premise. -/
theorem cleared_identity_binds_multiplicity (laws : FieldLaws F)
    {rows : List (F × F)} (distinct : (rows.map Prod.fst).Nodup)
    {key weight : F} (member : (key, weight) ∈ rows)
    (identityAtKey : numerator key rows = 0) : weight = 0 := by
  induction rows with
  | nil => simp at member
  | cons head tail ih =>
    have ⟨fresh, distinctTail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with same | rest
    · rw [← same] at fresh identityAtKey
      rw [numerator, laws.subSelf, laws.zeroMul, laws.addZero] at identityAtKey
      exact (laws.factors _ _ identityAtKey).resolve_right (denominator_away laws fresh)
    · rw [numerator, denominator_at_key laws rest, laws.mulZero, laws.zeroAdd] at identityAtKey
      obtain bad | tailZero := laws.factors _ _ identityAtKey
      · have same := laws.eqOfSubZero _ _ bad
        exact False.elim (fresh (List.mem_map.mpr ⟨(key, weight), rest, same⟩))
      · exact ih distinctTail rest tailZero

variable {α : Type} [BEq α] [LawfulBEq α]

def signedCount (sent received : List α) (label : α) : Kb :=
  Kb.ofNat (sent.count label) - Kb.ofNat (received.count label)

def groupedRows (embed : Kb → F) (key : α → F) (sent received labels : List α) : List (F × F) :=
  labels.map fun label => (key label, embed (signedCount sent received label))

omit [LawfulBEq α] in
private theorem counts_equal_mod_of_signed_zero (sent received : List α) (label : α)
    (zero : signedCount sent received label = Kb.zero) :
    sent.count label % KOALABEAR_P = received.count label % KOALABEAR_P := by
  have equation := congrArg Kb.val zero
  simp only [signedCount, Kb.val_sub, Kb.val_ofNat, Kb.val_zero] at equation
  have hs := Nat.mod_lt (sent.count label) (by decide : 0 < KOALABEAR_P)
  have hr := Nat.mod_lt (received.count label) (by decide : 0 < KOALABEAR_P)
  simp only [KOALABEAR_P] at equation hs hr ⊢
  omega

/-- Under a cleared identity for the combined keys and the bounded integer
    lookup counts, the balance is exact. Key separation and the identity
    are explicit inputs from the lookup protocol's soundness boundary. -/
theorem cleared_lookup_identity_exact (laws : FieldLaws F)
    (embed : Kb → F) (embedZero : embed Kb.zero = 0)
    (faithful : ∀ a b, embed a = embed b → a = b)
    (key : α → F) (sent received labels : List α)
    (covers : ∀ label, label ∈ sent ∨ label ∈ received → label ∈ labels)
    (separateKeys : (labels.map key).Nodup)
    (identity : ∀ point, numerator point (groupedRows embed key sent received labels) = 0)
    {budget : Nat} (characteristic : budget < KOALABEAR_P)
    (sentBound : sent.length ≤ budget) (receivedBound : received.length ≤ budget) :
    sent.Perm received := by
  apply bounded_modular_counts_exact characteristic sentBound receivedBound
  intro label
  by_cases included : label ∈ labels
  · have distinct : ((groupedRows embed key sent received labels).map Prod.fst).Nodup := by
      simpa only [groupedRows, List.map_map, Function.comp_def] using separateKeys
    have present : (key label, embed (signedCount sent received label)) ∈
        groupedRows embed key sent received labels :=
      List.mem_map.mpr ⟨label, included, rfl⟩
    have zero := cleared_identity_binds_multiplicity laws distinct present (identity (key label))
    exact counts_equal_mod_of_signed_zero sent received label (faithful _ _ (zero.trans embedZero.symm))
  · have missingSent : label ∉ sent := fun h => included (covers label (.inl h))
    have missingReceived : label ∉ received := fun h => included (covers label (.inr h))
    simp [List.count_eq_zero_of_not_mem missingSent, List.count_eq_zero_of_not_mem missingReceived]

theorem cleared_witness_checks_recover (laws : FieldLaws F)
    (embed : Kb → F) (embedZero : embed Kb.zero = 0)
    (faithful : ∀ a b, embed a = embed b → a = b)
    (key : FriLinks.WitnessTuple → F) (sent received labels : List FriLinks.WitnessTuple)
    (covers : ∀ label, label ∈ sent ∨ label ∈ received → label ∈ labels)
    (separateKeys : (labels.map key).Nodup)
    (identity : ∀ point, numerator point (groupedRows embed key sent received labels) = 0)
    {budget : Nat} (characteristic : budget < KOALABEAR_P)
    (sentBound : sent.length ≤ budget) (receivedBound : received.length ≤ budget)
    (unique : ProducersAgree sent) :
    ∃ value : Nat → Option (List Nat), ∀ wire coefficients,
      ((wire, coefficients) ∈ sent ∨ (wire, coefficients) ∈ received) →
      value wire = some coefficients :=
  exact_bus_recovers_witness unique
    (cleared_lookup_identity_exact laws embed embedZero faithful key sent received labels
      covers separateKeys identity characteristic sentBound receivedBound)

end FormalCash.PCD.FriLookupPolynomial
