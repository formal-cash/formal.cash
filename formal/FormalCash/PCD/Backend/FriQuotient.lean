import FormalCash.PCD.Backend.FriRecursive
import Lean

namespace FormalCash.PCD.FriQuotient

variable {F : Type} [Lean.Grind.CommRing F]

def product : List F → F
  | [] => 1
  | x :: rest => x * product rest

private theorem product_append (left right : List F) :
    product (left ++ right) = product left * product right := by
  induction left with
  | nil => simp only [List.nil_append, product]; grind
  | cons x rest ih =>
    simp only [List.cons_append, product, ih]
    grind

/-- The recursive verifier multiplies all domain evaluations once. It
    removes the current chunk's factor by an enforced inverse equation. -/
theorem quotient_chunk_factor (before after : List F) (current divisorInverse constantInverse : F)
    (inverse : current * divisorInverse = 1) :
    (product (before ++ current :: after) * divisorInverse) * constantInverse =
      product (before ++ after) * constantInverse := by
  simp only [product_append, product]
  grind

def nativeWeight (factors : List (F × F)) : F :=
  product (factors.map fun (value, inverse) => value * inverse)

private theorem product_split_factors (factors : List (F × F)) :
    nativeWeight factors = product (factors.map Prod.fst) * product (factors.map Prod.snd) := by
  induction factors with
  | nil =>
    unfold nativeWeight
    simp only [List.map_nil, product]
    grind
  | cons head rest ih =>
    unfold nativeWeight at ih ⊢
    simp only [List.map_cons, product, ih]
    grind

/-- Each recursive chunk weight equals native interpolation when the
    inverse of the precomputed denominator agrees with its factor inverses. -/
theorem quotient_weight_matches_native (before after : List (F × F))
    (current inverse denominatorInverse : F)
    (inverseCheck : current * inverse = 1)
    (precomputed : denominatorInverse = product ((before ++ after).map Prod.snd)) :
    (product (before.map Prod.fst ++ current :: after.map Prod.fst) * inverse) * denominatorInverse =
      nativeWeight (before ++ after) := by
  rw [quotient_chunk_factor _ _ _ _ _ inverseCheck, precomputed, product_split_factors]
  simp only [List.map_append]

/-- A polynomial relation in the formal batching indeterminate, represented
    by its coefficients in constraint order. Each coefficient is divisible
    by the same trace-domain vanishing evaluation. -/
inductive DivisibleCoefficients (vanishing : F) : List F → List F → Prop where
  | nil : DivisibleCoefficients vanishing [] []
  | cons {coefficient quotient : F} {coefficients quotients : List F}
      (factor : coefficient = quotient * vanishing)
      (tail : DivisibleCoefficients vanishing coefficients quotients) :
      DivisibleCoefficients vanishing (coefficient :: coefficients) (quotient :: quotients)

theorem divisible_coefficients_vanish {vanishing : F} {coefficients quotients : List F}
    (identity : DivisibleCoefficients vanishing coefficients quotients) (onDomain : vanishing = 0) :
    ∀ coefficient ∈ coefficients, coefficient = 0 := by
  induction identity with
  | nil => simp
  | @cons coefficient quotient _ _ factor _ ih =>
    intro value member
    rcases List.mem_cons.mp member with rfl | rest
    · rw [factor, onDomain]
      grind
    · exact ih value rest

/-- Extract the satisfying row equations from a trace-domain quotient
    identity for the formal batching polynomial. This consumes identities
    between polynomials and the vanishing-domain relation. -/
theorem compiled_trace_rows_from_quotient_identity {Row : Type} (trace : List Row)
    (baseRoots extensionRoots coefficients : Row → List F) (vanishing : Row → F)
    (onDomain : ∀ row ∈ trace, vanishing row = 0)
    (identity : ∀ row ∈ trace, DivisibleCoefficients (vanishing row)
      (baseRoots row ++ extensionRoots row) (coefficients row)) :
    ∀ row ∈ trace,
      (∀ root ∈ baseRoots row, root = 0) ∧ (∀ root ∈ extensionRoots row, root = 0) := by
  intro row member
  have zero := divisible_coefficients_vanish (identity row member) (onDomain row member)
  exact ⟨fun root present => zero root (List.mem_append_left _ present),
    fun root present => zero root (List.mem_append_right _ present)⟩

end FormalCash.PCD.FriQuotient
