import FormalCash.PCD.Backend.FriMmcs
import Lean

namespace FormalCash.PCD.FriFold

variable {F : Type} [Lean.Grind.CommRing F]

/-- The arity-two interpolation formula used by the native verifier. `scaled`
    is beta divided by twice the subgroup start. -/
def nativePair (half scaled low high : F) : F :=
  half * (low + high) + scaled * (low - high)

/-- The recursive verifier receives the current query evaluation separately
    from its sibling and uses the query bit to select its interpolation sign. -/
def circuitPair (half scaled folded sibling : F) (bit : Bool) : F :=
  folded + (half + (if bit then scaled else -scaled)) * (sibling - folded)

theorem binary_fold_matches_native (half scaled low high : F)
    (twoHalf : half + half = 1) (bit : Bool) :
    (if bit then circuitPair half scaled high low true
     else circuitPair half scaled low high false) = nativePair half scaled low high := by
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, circuitPair, nativePair] <;> grind

/-- The low two bits select the current evaluation's index within the
    bit-reversed arity-four opening group. -/
def slot (low high : Bool) : Nat :=
  (if low then 1 else 0) + (if high then 2 else 0)

def insertAt {α : Type} (index : Nat) (value : α) (siblings : List α) : List α :=
  siblings.take index ++ value :: siblings.drop index

def fourSelectors (low high : F) : F × F × F × F :=
  ((1 - low) * (1 - high), low * (1 - high), (1 - low) * high, low * high)

def bitValue (bit : Bool) : F := if bit then 1 else 0

/-- The deployed recursive verifier's four one-hot placement formulas. -/
def circuitRow4 (low high folded a b c : F) : List F :=
  let (h₀, h₁, h₂, h₃) := fourSelectors low high
  [a + h₀ * (folded - a),
   a * h₀ + folded * h₁ + b * (h₂ + h₃),
   c * h₃ + (folded * h₂ + b * (h₀ + h₁)),
   c + h₃ * (folded - c)]

theorem arity_four_inserts_current_evaluation (folded a b c : F) (low high : Bool) :
    circuitRow4 (bitValue low) (bitValue high) folded a b c =
      insertAt (slot low high) folded [a, b, c] := by
  cases low <;> cases high <;>
    simp [circuitRow4, fourSelectors, bitValue, slot, insertAt] <;>
    (repeat constructor) <;> grind

/-- The arity-four recursive kernel applies one binary level to each pair
    and then interpolates the two results over the squared domain. -/
def circuitFold4 (half scaled inverseOmega a b c d : F) : F :=
  let lower := a + (half - scaled) * (b - a)
  let upper := c + (half - scaled * inverseOmega) * (d - c)
  lower + (half - (scaled * scaled + scaled * scaled)) * (upper - lower)

/-- The Lagrange coefficients on the four bit-reversed points
    `s, -s, sω, -sω`, expressed in terms of `t = beta / s`. -/
def nativeFold4 (half t inverseOmega a b c d : F) : F :=
  let u := t * inverseOmega
  let low := (1 + t + t*t + t*t*t) * a + (1 - t + t*t - t*t*t) * b
  let high := (1 + u + u*u + u*u*u) * c + (1 - u + u*u - u*u*u) * d
  half * half * (low + high)

theorem arity_four_fold_matches_native (half scaled inverseOmega a b c d : F)
    (twoHalf : half + half = 1) (omegaSquare : inverseOmega * inverseOmega = -1) :
    circuitFold4 half scaled inverseOmega a b c d =
      nativeFold4 half (scaled + scaled) inverseOmega a b c d := by
  unfold circuitFold4 nativeFold4
  grind

/-- Each fold phase starts by checking the same MMCS cap as the approved
    row group. Its optional roll-in is multiplied by the matching beta power. -/
def rollIn (betaPower next : F) (inner : Option F) : F :=
  match inner with
  | none => next
  | some value => next + betaPower * value

theorem authenticated_binary_fold {Digest : Type} {hash : List F → Digest}
    {compress : Digest → Digest → Digest}
    {half scaled beta current sibling low high : F} {bit : Bool} {inner : Option F}
    {observed reference : List (FriMmcs.Level F Digest)}
    (twoHalf : half + half = 1)
    (paths : FriMmcs.QueryBinding hash compress (hash [if bit then sibling else current,
        if bit then current else sibling]) (hash [low, high]) observed reference)
    (leaf : hash [if bit then sibling else current, if bit then current else sibling] =
        hash [low, high] → [if bit then sibling else current, if bit then current else sibling] = [low, high])
    (cap : FriMmcs.queryRoot hash compress [[if bit then sibling else current, if bit then current else sibling]]
      observed = FriMmcs.queryRoot hash compress [[low, high]] reference) :
    rollIn (beta * beta) (circuitPair half scaled current sibling bit) inner =
      rollIn (beta * beta) (nativePair half scaled low high) inner := by
  obtain ⟨base, _⟩ := FriMmcs.same_mmcs_cap_binds_query paths (by cases bit <;> rfl) leaf cap
  cases bit
  · simp at base
    obtain ⟨rfl, rfl⟩ := base
    exact congrArg (fun x => rollIn (beta * beta) x inner)
      (binary_fold_matches_native half scaled _ _ twoHalf false)
  · simp at base
    obtain ⟨rfl, rfl⟩ := base
    exact congrArg (fun x => rollIn (beta * beta) x inner)
      (binary_fold_matches_native half scaled _ _ twoHalf true)

theorem authenticated_arity_four_fold {Digest : Type} {hash : List F → Digest}
    {compress : Digest → Digest → Digest}
    {half scaled inverseOmega beta current s₀ s₁ s₂ a b c d : F} {low high : Bool} {inner : Option F}
    {observed reference : List (FriMmcs.Level F Digest)}
    (twoHalf : half + half = 1)
    (omegaSquare : inverseOmega * inverseOmega = -1)
    (paths : FriMmcs.QueryBinding hash compress
      (hash (circuitRow4 (bitValue low) (bitValue high) current s₀ s₁ s₂))
      (hash [a, b, c, d]) observed reference)
    (leaf : hash (circuitRow4 (bitValue low) (bitValue high) current s₀ s₁ s₂) = hash [a, b, c, d] →
      circuitRow4 (bitValue low) (bitValue high) current s₀ s₁ s₂ = [a, b, c, d])
    (cap : FriMmcs.queryRoot hash compress [[a, b, c, d]] reference =
      FriMmcs.queryRoot hash compress [circuitRow4 (bitValue low) (bitValue high) current s₀ s₁ s₂] observed) :
    let row := insertAt (slot low high) current [s₀, s₁, s₂]
    let circuit := circuitFold4 half scaled inverseOmega (row[0]?.getD 0) (row[1]?.getD 0)
      (row[2]?.getD 0) (row[3]?.getD 0)
    rollIn (beta * beta * (beta * beta)) circuit inner =
      rollIn (beta * beta * (beta * beta))
        (nativeFold4 half (scaled + scaled) inverseOmega a b c d) inner := by
  obtain ⟨base, _⟩ := FriMmcs.same_mmcs_cap_binds_query paths (by rfl) leaf cap.symm
  have same : insertAt (slot low high) current [s₀, s₁, s₂] = [a, b, c, d] :=
    (arity_four_inserts_current_evaluation current s₀ s₁ s₂ low high).symm.trans (List.cons.inj base).1
  dsimp only
  rw [same]
  exact congrArg (fun x => rollIn (beta * beta * (beta * beta)) x inner)
    (arity_four_fold_matches_native half scaled inverseOmega a b c d twoHalf omegaSquare)


def horner (point : F) : List F → F
  | [] => 0
  | coeff :: rest => coeff + point * horner point rest

def recursiveHorner (point : F) (coefficients : List F) : F :=
  coefficients.reverse.foldl (fun acc coeff => coeff + point * acc) 0

theorem final_polynomial_evaluation_matches (point : F) (coefficients : List F) :
    recursiveHorner point coefficients = horner point coefficients := by
  induction coefficients with
  | nil => rfl
  | cons head rest ih =>
    simp only [recursiveHorner, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, horner]
    rw [← recursiveHorner, ih]

end FormalCash.PCD.FriFold
