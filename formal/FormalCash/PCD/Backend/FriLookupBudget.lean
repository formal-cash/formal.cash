import FormalCash.PCD.Backend.FriAdmission

namespace FormalCash.PCD.FriLookupBudget

open FriLookupBounds
open AirBridge (KOALABEAR_P)

/-- The budget is for both sides of a committed table. In particular,
    it includes the multiplicity of a preprocessed provider row. -/
structure Table (α : Type) where
  rows : List (List (Term α))
  budget : Nat

def rowMagnitude (terms : List (Term α)) : Nat := (terms.map Term.magnitude).sum

def Table.Fits (table : Table α) : Prop :=
  (table.rows.map rowMagnitude).sum ≤ table.budget

def budget (tables : List (Table α)) : Nat := (tables.map Table.budget).sum

def outputTerms (tables : List (Table α)) : List (Term α) :=
  tables.flatMap fun table => table.rows.flatten

private theorem total_append (negative : Bool) (left right : List (Term α)) :
    total negative (left ++ right) = total negative left + total negative right := by
  simp [total, List.sum_append]

private theorem total_le_row_magnitude (negative : Bool) (terms : List (Term α)) :
    total negative terms ≤ rowMagnitude terms := by
  induction terms with
  | nil => exact Nat.le_refl _
  | cons term tail ih =>
    simpa only [total, rowMagnitude, List.map_cons, List.sum_cons] using
      (Nat.add_le_add (show (if term.negative = negative then term.magnitude else 0) ≤ term.magnitude by
        split <;> omega) ih)

private theorem total_le_all_row_magnitudes (negative : Bool) (rows : List (List (Term α))) :
    total negative rows.flatten ≤ (rows.map rowMagnitude).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row remaining ih =>
    simpa only [List.flatten_cons, List.map_cons, List.sum_cons, total_append] using
      Nat.add_le_add (total_le_row_magnitude negative row) ih

theorem total_le_committed_budget (negative : Bool) (tables : List (Table α))
    (fits : ∀ table ∈ tables, table.Fits) :
    total negative (outputTerms tables) ≤ budget tables := by
  induction tables with
  | nil => exact Nat.le_refl _
  | cons table remaining ih =>
    have first := Nat.le_trans (total_le_all_row_magnitudes negative table.rows) (fits table (by simp))
    have rest := ih (fun value member => fits value (List.mem_cons_of_mem _ member))
    simpa only [outputTerms, budget, List.flatMap_cons, total_append,
      List.map_cons, List.sum_cons] using Nat.add_le_add first rest

/-- The committed count budgets supply both integer side bounds. Tuple
    values remain arbitrary and only the magnitudes are bounded here. -/
theorem committed_budgets_bound_trace {F : Type} [Lean.Grind.CommRing F]
    {trace : FriAdmission.Trace F} {tables : List (Table FriLinks.WitnessTuple)}
    (terms : trace.terms = outputTerms tables)
    (fits : ∀ table ∈ tables, table.Fits)
    (checked : budget tables < KOALABEAR_P) :
    total false trace.terms < KOALABEAR_P ∧ total true trace.terms < KOALABEAR_P := by
  rw [terms]
  exact ⟨Nat.lt_of_le_of_lt (total_le_committed_budget false tables fits) checked,
    Nat.lt_of_le_of_lt (total_le_committed_budget true tables fits) checked⟩

/-- The same committed table readout supplies the integer bounds and
    the independent uniqueness condition for active writers. -/
def attachCommittedBudget {Proof F : Type} [Lean.Grind.CommRing F]
    {native : FriAdmission.NativeInput Proof}
    (protocol : FriAdmission.ProtocolCore (F := F) native)
    (tableReadout : ∀ pin words proof trace, protocol.commitsTrace pin words proof trace →
      ∃ tables : List (Table FriLinks.WitnessTuple),
        trace.terms = outputTerms tables ∧ (∀ table ∈ tables, table.Fits) ∧
        budget tables < KOALABEAR_P ∧
        ((producers trace.terms).map fun term => term.label.1).Nodup) :
    FriAdmission.Protocol (F := F) native where
  toProtocolCore := protocol
  preprocessing pin words proof trace committed := by
    obtain ⟨tables, terms, fits, checked, writers⟩ := tableReadout pin words proof trace committed
    obtain ⟨sent, received⟩ := committed_budgets_bound_trace terms fits checked
    exact ⟨sent, received, writers⟩

end FormalCash.PCD.FriLookupBudget
