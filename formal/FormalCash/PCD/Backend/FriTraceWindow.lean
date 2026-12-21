import FormalCash.PCD.Backend.FriQuotient

namespace FormalCash.PCD.FriTraceWindow

variable {F : Type} [Lean.Grind.CommRing F]

/-- A multiplicative trace domain with the generator used by the local/next
    opening schedule. The generator and offset belong to the verifier key. -/
structure Domain (F : Type) [Lean.Grind.CommRing F] where
  height : Nat
  generator : F
  shift : F
  wraps : generator ^ height = 1

def Domain.point (domain : Domain F) (i : Nat) : F :=
  domain.shift * domain.generator ^ i

def Domain.next (domain : Domain F) (i : Nat) : Nat :=
  (i + 1) % domain.height

theorem next_point_is_successor (domain : Domain F) (i : Fin domain.height) :
    domain.point (domain.next i.val) = domain.generator * domain.point i.val := by
  unfold Domain.next Domain.point
  by_cases inside : i.val + 1 < domain.height
  · rw [Nat.mod_eq_of_lt inside, Lean.Grind.Semiring.pow_add]
    grind
  · have last : i.val + 1 = domain.height := by have := i.isLt; omega
    rw [last, Nat.mod_self]
    have wraps := domain.wraps
    rw [← last, Lean.Grind.Semiring.pow_add] at wraps
    grind

def Domain.vanishing (domain : Domain F) (shiftInverse point : F) : F :=
  (shiftInverse * point) ^ domain.height - 1

theorem domain_points_vanish (domain : Domain F) (shiftInverse : F)
    (inverse : shiftInverse * domain.shift = 1) (i : Nat) :
    domain.vanishing shiftInverse (domain.point i) = 0 := by
  have normalize : shiftInverse * domain.point i = domain.generator ^ i := by
    unfold Domain.point
    grind
  have wrapsAt (n : Nat) : (domain.generator ^ n) ^ domain.height = 1 := by
    induction n with
    | zero =>
      rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.one_pow]
    | succ n ih =>
      rw [Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_one,
        Lean.Grind.CommSemiring.mul_pow, ih, domain.wraps]
      grind
  unfold Domain.vanishing
  rw [normalize, wrapsAt]
  grind

structure Columns (F : Type) where
  main : List (F → F)
  prep : List (F → F)
  permutation : List (F → F)
  publicValues : List F
  challenges : List F
  terminals : List F

structure Window (F : Type) where
  mainLocal : List F
  mainNext : List F
  prepLocal : List F
  prepNext : List F
  permLocal : List F
  permNext : List F
  publicValues : List F
  challenges : List F
  terminals : List F
  first : F
  last : F
  transition : F

/-- As in the runtime row checker, the window wraps at the last row.
    The transition selector disables the boundary transition. -/
def window (domain : Domain F) (table : Columns F) (row : Fin domain.height) : Window F :=
  let here := domain.point row.val
  let next := domain.point (domain.next row.val)
  ⟨table.main.map (· here), table.main.map (· next),
    table.prep.map (· here), table.prep.map (· next),
    table.permutation.map (· here), table.permutation.map (· next),
    table.publicValues, table.challenges, table.terminals,
    if row.val = 0 then 1 else 0,
    if row.val + 1 = domain.height then 1 else 0,
    if row.val + 1 = domain.height then 0 else 1⟩

theorem committed_columns_give_row_window (domain : Domain F) (table : Columns F)
    (row : Fin domain.height) :
    let point := domain.point row.val
    let next := domain.generator * point
    let trace := window domain table row
    (trace.mainLocal = table.main.map (· point) ∧ trace.mainNext = table.main.map (· next)) ∧
    (trace.prepLocal = table.prep.map (· point) ∧ trace.prepNext = table.prep.map (· next)) ∧
    (trace.permLocal = table.permutation.map (· point) ∧ trace.permNext = table.permutation.map (· next)) := by
  simp only [window, next_point_is_successor, and_self]

theorem last_row_selectors (domain : Domain F) (table : Columns F) (row : Fin domain.height)
    (last : row.val + 1 = domain.height) :
    (window domain table row).transition = 0 ∧ (window domain table row).last = 1 := by
  simp [window, last]

/-- Field-valued AIR expressions with distinct current and next row slots.
    The qualification tables have no periodic columns. Base roots lifted
    into the extension field and extension roots share this evaluation. -/
inductive Expr (F : Type) where
  | main (next : Bool) (column : Nat)
  | prep (next : Bool) (column : Nat)
  | permutation (next : Bool) (column : Nat)
  | publicValue (column : Nat)
  | challenge (column : Nat)
  | terminal (column : Nat)
  | first | last | transition
  | constant (value : F)
  | add (left right : Expr F)
  | sub (left right : Expr F)
  | mul (left right : Expr F)
  | neg (value : Expr F)

def Expr.eval (row : Window F) : Expr F → Option F
  | .main next column => (if next then row.mainNext else row.mainLocal)[column]?
  | .prep next column => (if next then row.prepNext else row.prepLocal)[column]?
  | .permutation next column => (if next then row.permNext else row.permLocal)[column]?
  | .publicValue column => row.publicValues[column]?
  | .challenge column => row.challenges[column]?
  | .terminal column => row.terminals[column]?
  | .first => some row.first
  | .last => some row.last
  | .transition => some row.transition
  | .constant value => some value
  | .add left right => do return (← left.eval row) + (← right.eval row)
  | .sub left right => do return (← left.eval row) - (← right.eval row)
  | .mul left right => do return (← left.eval row) * (← right.eval row)
  | .neg value => do return -(← value.eval row)

private theorem all_roots_in_values (row : Window F) {roots : List (Expr F)} {values : List F}
    (evaluated : roots.mapM (Expr.eval row) = some values)
    {root : Expr F} (member : root ∈ roots) :
    ∃ value ∈ values, root.eval row = some value := by
  induction roots generalizing values with
  | nil => simp at member
  | cons head tail ih =>
    cases headEval : head.eval row with
    | none => simp [List.mapM_cons, headEval] at evaluated
    | some value =>
      cases tailEval : tail.mapM (Expr.eval row) with
      | none => simp [List.mapM_cons, headEval, tailEval] at evaluated
      | some rest =>
        simp [List.mapM_cons, headEval, tailEval] at evaluated
        subst values
        rcases List.mem_cons.mp member with rfl | remaining
        · exact ⟨value, by simp, headEval⟩
        · obtain ⟨value, inRest, output⟩ := ih tailEval remaining
          exact ⟨value, List.mem_cons_of_mem _ inRest, output⟩

/-- A committed polynomial table and its quotient identities yield a
    satisfying compiled row at every trace index. This interface requires
    formal coefficient identities, plus actual evaluations of the decoded
    AIR expressions on the committed polynomial columns. -/
theorem recovered_columns_satisfy_compiled_air (domain : Domain F) (table : Columns F)
    (base extension : List (Expr F))
    (shiftInverse : F) (inverse : shiftInverse * domain.shift = 1)
    (values coefficients : Fin domain.height → List F)
    (evaluated : ∀ row : Fin domain.height,
      (base ++ extension).mapM (Expr.eval (window domain table row)) = some (values row))
    (quotient : ∀ row : Fin domain.height, FriQuotient.DivisibleCoefficients
      (domain.vanishing shiftInverse (domain.point row.val)) (values row) (coefficients row)) :
    ∀ row : Fin domain.height,
      (∀ root ∈ base, root.eval (window domain table row) = some 0) ∧
      (∀ root ∈ extension, root.eval (window domain table row) = some 0) := by
  intro row
  have zeros := FriQuotient.divisible_coefficients_vanish (quotient row) (domain_points_vanish _ _ inverse row.val)
  have each : ∀ root ∈ base ++ extension, root.eval (window domain table row) = some 0 := by
    intro root member
    obtain ⟨value, present, equation⟩ := all_roots_in_values _ (evaluated row) member
    rw [equation, zeros value present]
  exact ⟨fun root present => each root (List.mem_append_left _ present),
    fun root present => each root (List.mem_append_right _ present)⟩

end FormalCash.PCD.FriTraceWindow
