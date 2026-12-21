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

end FormalCash.PCD.FriLookupBounds
