import FormalCash.PCD.Backend.FriStatement

namespace FormalCash.PCD.FriPoseidon

open FormalCash.AirBridge (KOALABEAR_P)
open FriStatement

/-- Dependencies of a row-local permutation equation. Preprocessing, public
    values, and next-row columns are outside the permutation computation. -/
def localBefore (column : Nat) : Expr → Bool
  | .main index => index < column
  | .const value => value < KOALABEAR_P
  | .add a b | .sub a b | .mul a b => localBefore column a && localBefore column b
  | .neg expr => localBefore column expr
  | .prep _ | .input _ => false

theorem localBefore_mono {expr : Expr} {small big : Nat} (bound : small ≤ big)
    (checked : localBefore small expr = true) : localBefore big expr = true := by
  induction expr with
  | main i => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true checked) bound)
  | const => exact checked
  | prep | input => contradiction
  | neg _ ih => exact ih checked
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
    obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp checked
    exact Bool.and_eq_true_iff.mpr ⟨ih₁ left, ih₂ right⟩

/-- The exported AIR uses shared subexpressions. Checking each node once
    avoids expanding a long chain of partial rounds into an expression tree. -/
structure BoundedExpr where
  expr : Expr
  limit : Nat
  checked : localBefore limit expr = true

def BoundedExpr.main (index : Nat) : BoundedExpr :=
  ⟨.main index, index + 1, decide_eq_true (Nat.lt_succ_self index)⟩

def BoundedExpr.constant (value : Nat) (valid : value < KOALABEAR_P) : BoundedExpr :=
  ⟨.const value, 0, decide_eq_true valid⟩

def BoundedExpr.neg (a : BoundedExpr) : BoundedExpr :=
  ⟨.neg a.expr, a.limit, a.checked⟩

inductive BinOp where | add | sub | mul

def BinOp.apply : BinOp → Expr → Expr → Expr
  | .add => Expr.add
  | .sub => Expr.sub
  | .mul => Expr.mul

def BoundedExpr.binary (op : BinOp) (a b : BoundedExpr) : BoundedExpr :=
  ⟨op.apply a.expr b.expr, max a.limit b.limit, by
    have left := localBefore_mono (Nat.le_max_left a.limit b.limit) a.checked
    have right := localBefore_mono (Nat.le_max_right a.limit b.limit) b.checked
    cases op <;> exact Bool.and_eq_true_iff.mpr ⟨left, right⟩⟩

theorem local_eval_congr {expr : Expr} {column : Nat} {left right : Row}
    (localExpr : localBefore column expr = true)
    (agree : ∀ i < column, left.main i = right.main i) :
    expr.eval left = expr.eval right := by
  induction expr with
  | main i => exact agree i (of_decide_eq_true localExpr)
  | const => rfl
  | prep | input => contradiction
  | neg _ ih =>
    simp only [Expr.eval]
    rw [ih localExpr]
  | add _ _ leftIH rightIH | sub _ _ leftIH rightIH | mul _ _ leftIH rightIH =>
    obtain ⟨leftLocal, rightLocal⟩ := Bool.and_eq_true_iff.mp localExpr
    simp only [Expr.eval]
    rw [leftIH leftLocal, rightIH rightLocal]

theorem local_eval_canonical {expr : Expr} {column : Nat} {row : Row}
    (localExpr : localBefore column expr = true)
    (canonical : ∀ i < column, row.main i < KOALABEAR_P) :
    expr.eval row < KOALABEAR_P := by
  cases expr with
  | main i => exact canonical i (of_decide_eq_true localExpr)
  | const value => exact of_decide_eq_true localExpr
  | prep | input => contradiction
  | add | sub | mul | neg => exact Nat.mod_lt _ (by decide)

def withColumn (row : Row) (column value : Nat) : Row :=
  { row with main := fun index => if column = index then value else row.main index }

def run (column : Nat) (row : Row) : List Expr → Row
  | [] => row
  | expr :: tail => run (column + 1) (withColumn row column (expr.eval row)) tail

/-- The suffix of the deployed width-16 Poseidon2 AIR assigns 148 consecutive
    trace columns. Each assertion has form `expression - column = 0` and uses
    only earlier columns on its right-hand side when viewed as an assignment. -/
def check (column : Nat) : List Expr → List Expr → Bool
  | [], [] => true
  | expr :: steps, .sub rhs (.main dst) :: roots =>
    dst == column && expr == rhs && localBefore column expr &&
      check (column + 1) steps roots
  | _, _ => false

private theorem difference_zero_eq {a b : Nat}
    (ha : a < KOALABEAR_P) (hb : b < KOALABEAR_P)
    (zero : (a + KOALABEAR_P - b) % KOALABEAR_P = 0) : a = b := by
  simp only [KOALABEAR_P] at *
  omega

theorem checked_schedule_reconstructs {steps roots : List Expr} {column : Nat} {input trace : Row}
    (checked : check column steps roots = true)
    (canonical : ∀ i, trace.main i < KOALABEAR_P)
    (inputPrefix : ∀ i < column, input.main i = trace.main i)
    (satisfied : ∀ root ∈ roots, root.eval trace = 0) :
    ∀ i < column + steps.length, (run column input steps).main i = trace.main i := by
  induction steps generalizing roots column input with
  | nil =>
    intro i within
    exact inputPrefix i (by simpa using within)
  | cons expr tail ih =>
    cases roots with
    | nil => simp [check] at checked
    | cons root roots =>
      cases root with
      | sub rhs destination =>
        cases destination with
        | main dst =>
          simp only [check, Bool.and_eq_true, beq_iff_eq] at checked
          obtain ⟨⟨⟨rfl, rfl⟩, localExpr⟩, rest⟩ := checked
          have zero := satisfied (.sub expr (.main dst)) (by simp)
          have equation := difference_zero_eq (local_eval_canonical localExpr (fun i _ => canonical i))
            (canonical dst) zero
          have extended : ∀ i < dst + 1,
              (withColumn input dst (expr.eval input)).main i = trace.main i := by
            intro i within
            by_cases same : dst = i
            · subst i
              simp only [withColumn, ↓reduceIte]
              exact (local_eval_congr localExpr inputPrefix).trans equation
            · simpa only [withColumn, same, ↓reduceIte] using inputPrefix i (by omega)
          intro i within
          exact ih rest extended (fun r inRest => satisfied r (List.mem_cons_of_mem _ inRest))
            i (by simp only [List.length_cons] at within; omega)
        | _ => simp [check] at checked
      | _ => simp [check] at checked

/-- Once the 16 input columns are fixed, the last-round 16 output columns of
    the deployed permutation row are the outputs of the audited computation. -/
theorem checked_poseidon_row_output {steps roots : List Expr} {input trace : Row}
    (checked : check 16 steps roots = true) (permutationSteps : steps.length = 148)
    (canonical : ∀ i, trace.main i < KOALABEAR_P)
    (inputBound : ∀ i < 16, input.main i = trace.main i)
    (satisfied : ∀ root ∈ roots, root.eval trace = 0)
    (index : Nat) (within : index < 16) :
    (run 16 input steps).main (148 + index) = trace.main (148 + index) :=
  checked_schedule_reconstructs checked canonical inputBound satisfied _ (by omega)

/-- The tagged capacity element of a continuation row equals the preceding
    output plus the committed length tag. A zero tag covers ordinary lanes. -/
theorem sponge_chain_value {next prior tag transition enabled : Nat}
    (transitionOn : transition = 1) (chainingOn : enabled = 1)
    (nextCanonical : next < KOALABEAR_P) (priorCanonical : prior < KOALABEAR_P)
    (tagCanonical : tag < KOALABEAR_P)
    (constraint : (transition * ((enabled *
      ((((next + KOALABEAR_P - prior) % KOALABEAR_P) + KOALABEAR_P - tag) % KOALABEAR_P)) %
      KOALABEAR_P)) % KOALABEAR_P = 0) : next = (prior + tag) % KOALABEAR_P := by
  simp only [transitionOn, chainingOn, Nat.one_mul, Nat.mod_mod] at constraint
  simp only [KOALABEAR_P] at *
  omega

/-- The shared challenger role pins the first capacity element of a fresh
    sponge to its tag. The other capacity elements use tag zero. -/
theorem sponge_start_value {next tag start : Nat}
    (fresh : start = 1) (nextCanonical : next < KOALABEAR_P)
    (tagCanonical : tag < KOALABEAR_P)
    (constraint : (start * ((next + KOALABEAR_P - tag) % KOALABEAR_P)) % KOALABEAR_P = 0) :
    next = tag := by
  apply difference_zero_eq nextCanonical tagCanonical
  simpa only [fresh, Nat.one_mul, Nat.mod_mod] using constraint

/-- A direction-selected Merkle row inherits the previous digest in the
    selected input half. The uninterpreted half comes from its own bus input. -/
theorem merkle_chain_value {next prior transition merkle directionGate : Nat}
    (transitionOn : transition = 1) (merkleOn : merkle = 1) (selected : directionGate = 1)
    (nextCanonical : next < KOALABEAR_P) (priorCanonical : prior < KOALABEAR_P)
    (constraint : (transition * ((((merkle * directionGate) % KOALABEAR_P) *
      ((next + KOALABEAR_P - prior) % KOALABEAR_P)) % KOALABEAR_P)) % KOALABEAR_P = 0) :
    next = prior := by
  apply difference_zero_eq nextCanonical priorCanonical
  simpa only [transitionOn, merkleOn, selected, Nat.one_mul, Nat.mod_mod,
    show 1 % KOALABEAR_P = 1 from by decide] using constraint

end FormalCash.PCD.FriPoseidon
