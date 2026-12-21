import FormalCash.PCD.Backend.FriLinks

namespace FormalCash.PCD.FriStatement

open FormalCash.AirBridge (KOALABEAR_P Kb kb_is_bool)
open FriLinks (WitnessTuple statement_active_binds_witness)

inductive Expr where
  | main (slot : Nat)
  | prep (slot : Nat)
  | input (slot : Nat)
  | const (value : Nat)
  | add (left right : Expr)
  | sub (left right : Expr)
  | mul (left right : Expr)
  | neg (value : Expr)
  deriving DecidableEq, Repr

structure Row where
  main : Nat → Nat
  prep : Nat → Nat
  input : Nat → Nat

def Expr.eval (row : Row) : Expr → Nat
  | .main slot => row.main slot
  | .prep slot => row.prep slot
  | .input slot => row.input slot
  | .const value => value
  | .add left right => (left.eval row + right.eval row) % KOALABEAR_P
  | .sub left right => (left.eval row + KOALABEAR_P - right.eval row) % KOALABEAR_P
  | .mul left right => (left.eval row * right.eval row) % KOALABEAR_P
  | .neg value => (KOALABEAR_P - value.eval row) % KOALABEAR_P

def active (slot : Nat) : Expr :=
  .mul (.prep 0) (.sub (.main slot) (.input slot))

def padded (slot : Nat) : Expr :=
  .mul (.sub (.const 1) (.prep 0)) (.main slot)

structure BusCall where
  bus : String
  column : Nat
  weight : Nat
  count : Expr
  tuple : List Expr
  deriving DecidableEq

def witnessCall (slot : Nat) : BusCall :=
  ⟨"5769746e657373436865636b73", slot, 1, .neg (.prep 0),
    [.prep (slot + 1), .main slot, .const 0, .const 0, .const 0]⟩

structure Air where
  equations : List Expr
  calls : List BusCall

/-- The qualified Statement table has active/public equality and zero padding
    at each slot, plus one full-coefficient witness-bus receive per slot. -/
def expected (width : Nat) : Air :=
  ⟨(List.range width).flatMap (fun slot => [active slot, padded slot]),
    (List.range width).map witnessCall⟩

def Air.matches (declared : Air) (width : Nat) : Prop :=
  declared.equations = (expected width).equations ∧ declared.calls = (expected width).calls

def Air.check (declared : Air) (width : Nat) : Bool :=
  decide (declared.equations = (expected width).equations ∧
    declared.calls = (expected width).calls)

theorem checked_statement_air_matches {declared : Air} {width : Nat}
    (checked : declared.check width = true) : declared.matches width := by
  simpa [Air.check, Air.matches] using checked

/-- The effective bus receive of a call with count -1. Other rows and tables
    remain in the shared lookup multiset contract. -/
def Receives (row : Row) (tuples : List WitnessTuple) (call : BusCall) : Prop :=
  ∀ wire coeffs, call.tuple.map (Expr.eval row) = wire :: coeffs →
    call.count.eval row = KOALABEAR_P - 1 → (wire, coeffs) ∈ tuples

theorem checked_statement_air_binds {declared : Air} {width slot : Nat}
    (checked : declared.check width = true) (within : slot < width)
    {row : Row} (rowActive : row.prep 0 = 1)
    (constraints : ∀ eq ∈ declared.equations, eq.eval row = 0)
    (mainCanonical : row.main slot < KOALABEAR_P)
    (inputCanonical : row.input slot < KOALABEAR_P)
    {sendIds : List Nat} {receives : List WitnessTuple} {value : Nat → List Nat}
    (balance : (sendIds.map fun wire => (wire, value wire)).Perm receives)
    (bus : ∀ call ∈ declared.calls, Receives row receives call) :
    value (row.prep (slot + 1)) = [row.input slot, 0, 0, 0] := by
  obtain ⟨eqs, calls⟩ := checked_statement_air_matches checked
  have inWidth := List.mem_range.mpr within
  have root : active slot ∈ declared.equations := by
    rw [eqs]
    exact List.mem_flatMap.mpr ⟨slot, inWidth, by simp⟩
  have call : witnessCall slot ∈ declared.calls := by
    rw [calls]
    exact List.mem_map.mpr ⟨slot, inWidth, rfl⟩
  have eq := constraints _ root
  have received := bus _ call (row.prep (slot + 1)) [row.main slot, 0, 0, 0]
    rfl (by simp only [witnessCall, Expr.eval, rowActive]; decide)
  exact statement_active_binds_witness balance mainCanonical inputCanonical
    (by simpa only [active, Expr.eval, rowActive] using eq) received

/-- The baseline full-claim ALU has one lane and four coefficients.
    These are the exact selector-gated Add and BoolCheck roots. -/
def aluAdd (coeff : Nat) : Expr :=
  .mul (.prep 1) (.sub (.add (.main coeff) (.main (4 + coeff))) (.main (12 + coeff)))

def aluBool : Expr :=
  .mul (.mul (.prep 2) (.main 0)) (.sub (.main 0) (.const 1))

def aluBoolHigh (coeff : Nat) : Expr := .mul (.prep 2) (.main coeff)

def AluRoots := List Expr × List Expr

def checkAluRoots (roots : AluRoots) : Bool :=
  decide (roots.1 = (List.range 4).map aluAdd ∧
    roots.2 = [aluBool, aluBoolHigh 1, aluBoolHigh 2, aluBoolHigh 3])

theorem checked_alu_add {roots : AluRoots} (checked : checkAluRoots roots = true)
    {row : Row} (selected : row.prep 1 = 1) {coeff : Nat} (within : coeff < 4)
    (constraints : ∀ root ∈ roots.1, root.eval row = 0)
    (canonical : row.main (12 + coeff) < KOALABEAR_P) :
    (row.main coeff + row.main (4 + coeff)) % KOALABEAR_P = row.main (12 + coeff) := by
  have rootsExact := ((decide_eq_true_eq.mp checked).1 :
    roots.1 = (List.range 4).map aluAdd)
  have member : aluAdd coeff ∈ roots.1 := by
    rw [rootsExact]
    exact List.mem_map.mpr ⟨coeff, List.mem_range.mpr within, rfl⟩
  have equality := constraints _ member
  simp only [aluAdd, Expr.eval, selected, Nat.one_mul, Nat.mod_mod] at equality
  have range := Nat.mod_lt (row.main coeff + row.main (4 + coeff))
    (by decide : 0 < KOALABEAR_P)
  simp only [KOALABEAR_P] at equality canonical range ⊢
  omega

theorem checked_alu_bool {roots : AluRoots} (checked : checkAluRoots roots = true)
    {row : Row} (selected : row.prep 2 = 1) (canonical : row.main 0 < KOALABEAR_P)
    (constraints : ∀ root ∈ roots.2, root.eval row = 0) : row.main 0 < 2 := by
  have exactRoots := ((decide_eq_true_eq.mp checked).2 :
    roots.2 = [aluBool, aluBoolHigh 1, aluBoolHigh 2, aluBoolHigh 3])
  have member : aluBool ∈ roots.2 := by simp [exactRoots]
  have bitEquation := constraints _ member
  simp only [aluBool, Expr.eval, selected, Nat.one_mul, Nat.mod_eq_of_lt canonical] at bitEquation
  let element : Kb := ⟨row.main 0, canonical⟩
  have kbEquation : element * (element - Kb.one) = Kb.zero := Kb.ext bitEquation
  have bit : row.main 0 = 0 ∨ row.main 0 = 1 := kb_is_bool kbEquation
  omega

end FormalCash.PCD.FriStatement
