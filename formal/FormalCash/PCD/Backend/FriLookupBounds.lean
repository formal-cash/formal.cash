import FormalCash.PCD.Backend.FriLookupPolynomial

namespace FormalCash.PCD.FriLookupBounds

open FormalCash.AirBridge (KOALABEAR_P)
open FriLookupPolynomial (FieldLaws groupedRows numerator)

/-- A WitnessChecks term read from a compiled row. Its sign and magnitude
    are the centered integer representation of the evaluated count. -/
structure Term (α : Type) where
  label : α
  negative : Bool
  magnitude : Nat

def Term.fromResidue {α : Type} (label : α) (residue : Nat) : Term α :=
  if residue > KOALABEAR_P / 2 then ⟨label, true, KOALABEAR_P - residue⟩
  else ⟨label, false, residue⟩

def Term.residue {α : Type} (term : Term α) : Nat :=
  if term.negative then (KOALABEAR_P - term.magnitude) % KOALABEAR_P
  else term.magnitude % KOALABEAR_P

theorem centered_lookup_count_represents_field_word {α : Type} (label : α) {word : Nat}
    (canonical : word < KOALABEAR_P) :
    (Term.fromResidue label word).residue = word := by
  unfold Term.fromResidue
  split
  · change (KOALABEAR_P - (KOALABEAR_P - word)) % KOALABEAR_P = word
    have doubleSub : KOALABEAR_P - (KOALABEAR_P - word) = word := by omega
    rw [doubleSub, Nat.mod_eq_of_lt canonical]
  · exact Nat.mod_eq_of_lt canonical

def expand {α : Type} (negative : Bool) (terms : List (Term α)) : List α :=
  terms.flatMap fun term => if term.negative = negative then
    List.replicate term.magnitude term.label else []

def total {α : Type} (negative : Bool) (terms : List (Term α)) : Nat :=
  (terms.map fun term => if term.negative = negative then term.magnitude else 0).sum

theorem expanded_lookup_length {α : Type} (negative : Bool) (terms : List (Term α)) :
    (expand negative terms).length = total negative terms := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    simp only [expand, total, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    change ((if term.negative = negative then List.replicate term.magnitude term.label else []).length
      + (expand negative rest).length) =
      (if term.negative = negative then term.magnitude else 0) + total negative rest
    rw [ih]
    split <;> simp

theorem trace_lookup_multiplicities_bounded {α : Type} [BEq α]
    (terms : List (Term α)) (label : α)
    (sentBound : total false terms < KOALABEAR_P)
    (receivedBound : total true terms < KOALABEAR_P) :
    (expand false terms).count label < KOALABEAR_P ∧
      (expand true terms).count label < KOALABEAR_P := by
  exact ⟨Nat.lt_of_le_of_lt List.count_le_length (expanded_lookup_length false terms ▸ sentBound),
    Nat.lt_of_le_of_lt List.count_le_length (expanded_lookup_length true terms ▸ receivedBound)⟩

/-- The actual preprocessing totals bound the multiset expansion for any
    values in the trace columns. The polynomial identity and key separation
    remain obligations for the recovered trace. -/
theorem trace_lookup_exact_of_cleared_identity {α F : Type} [BEq α] [LawfulBEq α]
    [Add F] [Sub F] [Mul F] [OfNat F 0] [OfNat F 1]
    (laws : FieldLaws F) (embed : AirBridge.Kb → F) (embedZero : embed AirBridge.Kb.zero = 0)
    (faithful : ∀ a b, embed a = embed b → a = b)
    (key : α → F) (terms : List (Term α)) (labels : List α)
    (covers : ∀ label, label ∈ expand false terms ∨ label ∈ expand true terms → label ∈ labels)
    (separateKeys : (labels.map key).Nodup)
    (identity : ∀ point, numerator point
      (groupedRows embed key (expand false terms) (expand true terms) labels) = 0)
    (sentBound : total false terms < KOALABEAR_P) (receivedBound : total true terms < KOALABEAR_P) :
    (expand false terms).Perm (expand true terms) := by
  apply FriLookupPolynomial.cleared_lookup_identity_exact laws embed embedZero faithful key
    (expand false terms) (expand true terms) labels covers separateKeys identity
    (budget := max (total false terms) (total true terms))
  · exact Nat.max_lt.mpr ⟨sentBound, receivedBound⟩
  · rw [expanded_lookup_length]
    exact Nat.le_max_left _ _
  · rw [expanded_lookup_length]
    exact Nat.le_max_right _ _

open FriLinks (WitnessTuple)

def producers (terms : List (Term WitnessTuple)) : List (Term WitnessTuple) :=
  terms.filter fun term => !term.negative && term.magnitude > 0

private theorem sending_term {terms : List (Term WitnessTuple)} {tuple : WitnessTuple}
    (sent : tuple ∈ expand false terms) : ∃ term ∈ producers terms, term.label = tuple := by
  obtain ⟨term, present, copies⟩ := List.mem_flatMap.mp sent
  by_cases sign : term.negative = false
  · simp only [sign, ↓reduceIte] at copies
    obtain ⟨positive, same⟩ := List.mem_replicate.mp copies
    have active : 0 < term.magnitude := Nat.pos_of_ne_zero positive
    exact ⟨term, List.mem_filter.mpr ⟨present, by simp [sign, active]⟩, same.symm⟩
  · simp [sign] at copies

private theorem same_address_same_producer {terms : List (Term WitnessTuple)}
    (unique : (terms.map fun term => term.label.1).Nodup) {a b : Term WitnessTuple}
    (ha : a ∈ terms) (hb : b ∈ terms) (id : a.label.1 = b.label.1) : a = b := by
  induction terms generalizing a b with
  | nil => simp at ha
  | cons term rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with atHead | ha
    · rcases List.mem_cons.mp hb with atHead' | hb
      · exact atHead.trans atHead'.symm
      · have same : b.label.1 = term.label.1 := id.symm.trans (congrArg (fun t => t.label.1) atHead)
        exact False.elim (fresh (List.mem_map.mpr ⟨b, hb, same⟩))
    · rcases List.mem_cons.mp hb with atHead | hb
      · have same : a.label.1 = term.label.1 := by rw [← atHead, id]
        exact False.elim (fresh (List.mem_map.mpr ⟨a, ha, same⟩))
      · exact ih tail ha hb id

/-- Replication of an active writer's lookup term preserves its value.
    Uniqueness is checked before expanding its integer multiplicity. -/
theorem expanded_writers_agree {terms : List (Term WitnessTuple)}
    (unique : ((producers terms).map fun term => term.label.1).Nodup) :
    FriLookup.ProducersAgree (expand false terms) := by
  intro wire a b ha hb
  obtain ⟨left, leftMember, leftValue⟩ := sending_term ha
  obtain ⟨right, rightMember, rightValue⟩ := sending_term hb
  have address : left.label.1 = right.label.1 := by rw [leftValue, rightValue]
  have same := same_address_same_producer unique leftMember rightMember address
  have tuples := leftValue.symm.trans ((congrArg Term.label same).trans rightValue)
  exact (Prod.mk.inj tuples).2

theorem exact_trace_bus_recovers_witness {terms : List (Term WitnessTuple)}
    (unique : ((producers terms).map fun term => term.label.1).Nodup)
    (balance : (expand false terms).Perm (expand true terms)) :
    ∃ value : Nat → Option (List Nat), ∀ wire coefficients,
      ((wire, coefficients) ∈ expand false terms ∨ (wire, coefficients) ∈ expand true terms) →
      value wire = some coefficients :=
  FriLookup.exact_bus_recovers_witness (expanded_writers_agree unique) balance

end FormalCash.PCD.FriLookupBounds
