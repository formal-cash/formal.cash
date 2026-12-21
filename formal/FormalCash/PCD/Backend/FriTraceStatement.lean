import FormalCash.PCD.Backend.FriTraceWindow
import FormalCash.PCD.Backend.FriStatement

namespace FormalCash.PCD.FriTraceStatement

open FormalCash.AirBridge (Kb KOALABEAR_P)
open FriTraceWindow (Window)

variable {F : Type} [Lean.Grind.CommRing F]

/-- The base-field embedding used for evaluating the base-equation roots
    in the extension field. -/
structure Embed (F : Type) [Lean.Grind.CommRing F] where
  lift : Kb → F
  zero : lift Kb.zero = 0
  add : ∀ a b, lift (a + b) = lift a + lift b
  sub : ∀ a b, lift (a - b) = lift a - lift b
  mul : ∀ a b, lift (a * b) = lift a * lift b
  faithful : ∀ a b, lift a = lift b → a = b

def project (embedding : Embed F) : FriStatement.Expr → FriTraceWindow.Expr F
  | .main slot => .main false slot
  | .prep slot => .prep false slot
  | .input slot => .publicValue slot
  | .const value => .constant (embedding.lift (Kb.ofNat value))
  | .add left right => .add (project embedding left) (project embedding right)
  | .sub left right => .sub (project embedding left) (project embedding right)
  | .mul left right => .mul (project embedding left) (project embedding right)
  | .neg value => .neg (project embedding value)

structure RowProjection (embedding : Embed F) (source : Window F) (row : FriStatement.Row) : Prop where
  main : ∀ slot value, source.mainLocal[slot]? = some value →
    value = embedding.lift (Kb.ofNat (row.main slot))
  prep : ∀ slot value, source.prepLocal[slot]? = some value →
    value = embedding.lift (Kb.ofNat (row.prep slot))
  input : ∀ slot value, source.publicValues[slot]? = some value →
    value = embedding.lift (Kb.ofNat (row.input slot))

def CanonicalLeaves (row : FriStatement.Row) : FriStatement.Expr → Prop
  | .main slot => row.main slot < KOALABEAR_P
  | .prep slot => row.prep slot < KOALABEAR_P
  | .input slot => row.input slot < KOALABEAR_P
  | .const value => value < KOALABEAR_P
  | .add a b | .sub a b | .mul a b => CanonicalLeaves row a ∧ CanonicalLeaves row b
  | .neg value => CanonicalLeaves row value

private theorem evaluated_canonical {row : FriStatement.Row} {expr : FriStatement.Expr}
    (canonical : CanonicalLeaves row expr) : expr.eval row < KOALABEAR_P := by
  cases expr
  case main | prep | input | const => exact canonical
  all_goals exact Nat.mod_lt _ (by decide)

private theorem ofNat_eval {row : FriStatement.Row} {expr : FriStatement.Expr}
    (canonical : CanonicalLeaves row expr) :
    (Kb.ofNat (expr.eval row)).val = expr.eval row :=
  Nat.mod_eq_of_lt (evaluated_canonical canonical)

theorem projected_expression_evaluates (embedding : Embed F) {source : Window F}
    {row : FriStatement.Row} (projection : RowProjection embedding source row)
    {expr : FriStatement.Expr} (canonical : CanonicalLeaves row expr)
    {result : F} (checked : (project embedding expr).eval source = some result) :
    result = embedding.lift (Kb.ofNat (expr.eval row)) := by
  induction expr generalizing result with
  | main slot => exact projection.main slot result checked
  | prep slot => exact projection.prep slot result checked
  | input slot => exact projection.input slot result checked
  | const value => exact (Option.some.inj checked).symm
  | add left right ihl ihr =>
    obtain ⟨hc₁, hc₂⟩ := canonical
    simp only [project, FriTraceWindow.Expr.eval] at checked
    cases hl : (project embedding left).eval source with
    | none => simp [hl] at checked
    | some lhs =>
      cases hr : (project embedding right).eval source with
      | none => simp [hl, hr] at checked
      | some rhs =>
        simp [hl, hr] at checked
        subst result
        rw [ihl hc₁ hl, ihr hc₂ hr, ← embedding.add]
        congr 1
        apply Kb.ext
        simp only [Kb.val_add, ofNat_eval hc₁, ofNat_eval hc₂, FriStatement.Expr.eval,
          Kb.val_ofNat, Nat.mod_mod]
  | sub left right ihl ihr =>
    obtain ⟨hc₁, hc₂⟩ := canonical
    simp only [project, FriTraceWindow.Expr.eval] at checked
    cases hl : (project embedding left).eval source with
    | none => simp [hl] at checked
    | some lhs =>
      cases hr : (project embedding right).eval source with
      | none => simp [hl, hr] at checked
      | some rhs =>
        simp [hl, hr] at checked
        subst result
        rw [ihl hc₁ hl, ihr hc₂ hr, ← embedding.sub]
        congr 1
        apply Kb.ext
        simp only [Kb.val_sub, ofNat_eval hc₁, ofNat_eval hc₂, FriStatement.Expr.eval,
          Kb.val_ofNat, Nat.mod_mod]
  | mul left right ihl ihr =>
    obtain ⟨hc₁, hc₂⟩ := canonical
    simp only [project, FriTraceWindow.Expr.eval] at checked
    cases hl : (project embedding left).eval source with
    | none => simp [hl] at checked
    | some lhs =>
      cases hr : (project embedding right).eval source with
      | none => simp [hl, hr] at checked
      | some rhs =>
        simp [hl, hr] at checked
        subst result
        rw [ihl hc₁ hl, ihr hc₂ hr, ← embedding.mul]
        congr 1
        apply Kb.ext
        simp only [Kb.val_mul, ofNat_eval hc₁, ofNat_eval hc₂, FriStatement.Expr.eval,
          Kb.val_ofNat, Nat.mod_mod]
  | neg inner ih =>
    have innerCanonical : CanonicalLeaves row inner := canonical
    simp only [project, FriTraceWindow.Expr.eval] at checked
    cases h : (project embedding inner).eval source with
    | none => simp [h] at checked
    | some value =>
      simp [h] at checked
      subst result
      have negative : -value = 0 - value := by grind
      rw [negative, ih innerCanonical h, ← embedding.zero, ← embedding.sub]
      have base : Kb.zero - Kb.ofNat (inner.eval row) =
          Kb.ofNat ((FriStatement.Expr.neg inner).eval row) := by
        apply Kb.ext
        simp only [Kb.val_sub, Kb.val_zero, Nat.zero_add, ofNat_eval innerCanonical, FriStatement.Expr.eval,
          Kb.val_ofNat, Nat.mod_mod]
      exact congrArg embedding.lift base

/-- Each zero base-expression root in the committed row window supplies
    the exact modular root used by the Statement and ALU checks. -/
theorem projected_trace_satisfies_statement_roots (embedding : Embed F)
    {source : Window F} {row : FriStatement.Row} (projection : RowProjection embedding source row)
    (roots : List FriStatement.Expr)
    (canonical : ∀ root ∈ roots, CanonicalLeaves row root)
    (checked : ∀ root ∈ roots.map (project embedding), root.eval source = some 0) :
    ∀ root ∈ roots, root.eval row = 0 := by
  intro root present
  have zero := checked _ (List.mem_map_of_mem present)
  have value := embedding.faithful _ _
    (embedding.zero.trans (projected_expression_evaluates embedding projection (canonical root present) zero))
  have equivalent := congrArg Kb.val value
  simpa only [Kb.val_zero, ofNat_eval (canonical root present)] using equivalent.symm

end FormalCash.PCD.FriTraceStatement
