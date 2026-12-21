import FormalCash.PCD.Backend.FriLookupBounds
import Lean

namespace FormalCash.PCD.FriLogUpRows

variable {F : Type} [Lean.Grind.CommRing F]

structure Term (F : Type) where
  count : F
  denominator : F
  inverse : F

def Term.invertible (term : Term F) : Prop :=
  term.denominator * term.inverse = 1

def Term.value (term : Term F) : F :=
  term.count * term.inverse

/-- The qualification AIR uses single-term and additive two-term columns.
    Inverse premises describe the transcript denominators at the evaluation. -/
inductive Fraction (F : Type) where
  | single (term : Term F)
  | pair (left right : Term F)

def Fraction.checked : Fraction F → F → Prop
  | .single term, value =>
    term.invertible ∧ term.denominator * value = term.count
  | .pair left right, value =>
    left.invertible ∧ right.invertible ∧
      left.denominator * right.denominator * value =
        left.count * right.denominator + right.count * left.denominator

def Fraction.value : Fraction F → F
  | .single term => term.value
  | .pair left right => left.value + right.value

theorem checked_fraction_evaluates {fraction : Fraction F} {value : F}
    (checked : fraction.checked value) : value = fraction.value := by
  cases fraction with
  | single term =>
    obtain ⟨inverse, pin⟩ := checked
    simp only [Term.invertible] at inverse
    simp only [Fraction.value, Term.value]
    grind
  | pair left right =>
    obtain ⟨inverseLeft, inverseRight, pin⟩ := checked
    simp only [Term.invertible] at inverseLeft inverseRight
    simp only [Fraction.value, Term.value]
    grind

structure Column (F : Type) where
  fraction : Fraction F
  opened : F

def rowValue (columns : List (Column F)) : F :=
  (columns.map Column.opened).sum

def RowChecked (columns : List (Column F)) : Prop :=
  ∀ col ∈ columns, col.fraction.checked col.opened

theorem checked_row_evaluates {columns : List (Column F)} (checked : RowChecked columns) :
    rowValue columns = (columns.map fun col => col.fraction.value).sum := by
  unfold rowValue
  congr 1
  exact List.map_congr_left fun col present => checked_fraction_evaluates (checked col present)

/-- AIR constraints start the accumulator at zero, update by the row
    fraction sum, and use the final update as the table terminal. -/
inductive Accumulates : F → List (List (Column F)) → F → Prop where
  | done (value : F) : Accumulates value [] value
  | more {prior next terminal : F} {row : List (Column F)} {rest : List (List (Column F))}
      (step : next = prior + rowValue row)
      (tail : Accumulates next rest terminal) :
      Accumulates prior (row :: rest) terminal

theorem checked_accumulator_evaluates {prior terminal : F} {rows : List (List (Column F))}
    (trace : Accumulates prior rows terminal) (checked : ∀ row ∈ rows, RowChecked row) :
    terminal = prior + (rows.map fun row => (row.map fun col => col.fraction.value).sum).sum := by
  induction trace with
  | done value =>
    simp only [List.map_nil, List.sum_nil]
    grind
  | @more prior next terminal row rest step _ ih =>
    rw [ih (fun row member => checked row (List.mem_cons_of_mem _ member)), step,
      checked_row_evaluates (checked row (List.mem_cons_self ..))]
    simp only [List.map_cons, List.sum_cons]
    grind

structure Table (F : Type) where
  rows : List (List (Column F))
  terminal : F

/-- Reconstruct the aggregate LogUp rational sum at the checked evaluation.
    Lifting this evaluation to a polynomial identity is a distinct protocol premise. -/
theorem checked_table_terminals_give_rational_sum (tables : List (Table F))
    (checked : ∀ table ∈ tables,
      Accumulates 0 table.rows table.terminal ∧ ∀ row ∈ table.rows, RowChecked row)
    (zeroTerminals : (tables.map Table.terminal).sum = 0) :
    (tables.map fun table =>
      (table.rows.map fun row => (row.map fun col => col.fraction.value).sum).sum).sum = 0 := by
  have same : tables.map Table.terminal =
      tables.map (fun table => (table.rows.map fun row => (row.map fun col => col.fraction.value).sum).sum) := by
    apply List.map_congr_left
    intro table member
    obtain ⟨trace, rows⟩ := checked table member
    have eq := checked_accumulator_evaluates trace rows
    grind
  rw [← same]
  exact zeroTerminals

def rationalSum (inverseAt : F → F) (rows : List (F × F)) : F :=
  (rows.map fun (key, weight) => weight * inverseAt key).sum

/-- Clearing the denominators of the reconstructed rational evaluation
    produces the same recursive numerator used for exact tuple counts. -/
theorem clearing_matches_lookup_numerator (point : F) (inverseAt : F → F)
    (rows : List (F × F))
    (inverse : ∀ row ∈ rows, (point - row.1) * inverseAt row.1 = 1) :
    FriLookupPolynomial.numerator point rows =
      FriLookupPolynomial.denominator point rows * rationalSum inverseAt rows := by
  induction rows with
  | nil =>
    simp only [FriLookupPolynomial.numerator, FriLookupPolynomial.denominator, rationalSum,
      List.map_nil, List.sum_nil]
    grind
  | cons row rest ih =>
    have head := inverse row (List.mem_cons_self ..)
    rw [FriLookupPolynomial.numerator, FriLookupPolynomial.denominator,
      ih (fun row present => inverse row (List.mem_cons_of_mem _ present))]
    change row.2 * FriLookupPolynomial.denominator point rest +
        (point - row.1) * (FriLookupPolynomial.denominator point rest * rationalSum inverseAt rest) =
      ((point - row.1) * FriLookupPolynomial.denominator point rest) *
        (row.2 * inverseAt row.1 + rationalSum inverseAt rest)
    grind

end FormalCash.PCD.FriLogUpRows
