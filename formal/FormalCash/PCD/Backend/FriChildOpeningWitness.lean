import FormalCash.PCD.Backend.FriOpeningLayout
import FormalCash.PCD.Backend.FriLookupBounds
import FormalCash.PCD.Backend.FriStatement

namespace FormalCash.PCD.FriChildOpeningWitness

open FriOpeningLayout FriLookupBounds
open FriLinks (WitnessTuple)

abbrev Assignment := Nat → Option (List Nat)

/-- The read tuples in point order, with cells in matrix column order.
    Field coefficients remain grouped at the actual wire address. -/
structure MatrixRows where
  request : Request
  points : List (List WitnessTuple)

def MatrixRows.values (matrix : MatrixRows) : List (List (List Nat)) :=
  matrix.points.map (List.map Prod.snd)

def readMatrix (assignment : Assignment) (matrix : MatrixRows) : Option (List (List (List Nat))) :=
  matrix.points.mapM (fun row => row.mapM (fun (wire, _) => assignment wire))

private theorem indexed_reads_match_values {assignment : Assignment} {tuples : List WitnessTuple}
    (reads : ∀ tuple ∈ tuples, assignment tuple.1 = some tuple.2) :
    tuples.mapM (fun tuple => assignment tuple.1) = some (tuples.map Prod.snd) := by
  induction tuples with
  | nil => rfl
  | cons tuple tail ih =>
    have head := reads tuple (List.mem_cons_self ..)
    have rest := ih (fun t member => reads t (List.mem_cons_of_mem _ member))
    simp [List.mapM_cons, head, rest]

private theorem matrix_reads_match_values {assignment : Assignment} {matrix : MatrixRows}
    (reads : ∀ row ∈ matrix.points, ∀ tuple ∈ row, assignment tuple.1 = some tuple.2) :
    readMatrix assignment matrix = some matrix.values := by
  cases matrix with
  | mk request points =>
    change points.mapM (fun row => row.mapM (fun tuple => assignment tuple.1)) =
      some (points.map (List.map Prod.snd))
    induction points with
    | nil => rfl
    | cons row rest ih =>
      have head := indexed_reads_match_values (reads row (List.mem_cons_self ..))
      have tail := ih (fun r member => reads r (List.mem_cons_of_mem _ member))
      simp [List.mapM_cons, head, tail]

/-- The same compiled wire assignment recovers both ordered child
    arguments. The fixture trace supplies bus reads for every opening
    cell. Exact balance and unique producers supply their values. -/
theorem exact_bus_recovers_both_child_arguments {terms : List (Term WitnessTuple)}
    (unique : ((producers terms).map fun term => term.label.1).Nodup)
    (balance : (expand false terms).Perm (expand true terms))
    (left right : List MatrixRows)
    (reads : ∀ matrix ∈ left ++ right, ∀ row ∈ matrix.points, ∀ tuple ∈ row,
      tuple ∈ expand true terms) :
    ∃ assignment : Assignment,
      ∀ matrix ∈ left ++ right, readMatrix assignment matrix = some matrix.values := by
  obtain ⟨assignment, connected⟩ := exact_trace_bus_recovers_witness unique balance
  refine ⟨assignment, fun matrix present => matrix_reads_match_values ?_⟩
  intro row rowMember tuple tupleMember
  exact connected tuple.1 tuple.2 (.inr (reads matrix present row rowMember tuple tupleMember))

/-- The archived statement words and both child arguments are decoded from
    one assignment. The Statement AIR fixes the coefficient-zero value and
    its exact lookup tuple fixes the wire shared with the other tables. -/
theorem exact_bus_recovers_child_arguments_and_statement {terms : List (Term WitnessTuple)}
    (unique : ((producers terms).map fun term => term.label.1).Nodup)
    (balance : (expand false terms).Perm (expand true terms))
    (left right : List MatrixRows)
    (reads : ∀ matrix ∈ left ++ right, ∀ row ∈ matrix.points, ∀ tuple ∈ row,
      tuple ∈ expand true terms)
    {declared : FriStatement.Air} {width : Nat} (checked : declared.check width = true)
    (row : FriStatement.Row) (active : row.prep 0 = 1)
    (roots : ∀ eq ∈ declared.equations, eq.eval row = 0)
    (canonical : ∀ slot < width, row.main slot < AirBridge.KOALABEAR_P ∧
      row.input slot < AirBridge.KOALABEAR_P)
    (bus : ∀ call ∈ declared.calls, FriStatement.Receives row (expand true terms) call) :
    ∃ assignment : Assignment,
      (∀ matrix ∈ left ++ right, readMatrix assignment matrix = some matrix.values) ∧
        (∀ slot < width, assignment (row.prep (slot + 1)) = some [row.input slot, 0, 0, 0]) := by
  obtain ⟨assignment, connected⟩ := exact_trace_bus_recovers_witness unique balance
  refine ⟨assignment, ?_, ?_⟩
  · intro matrix present
    apply matrix_reads_match_values
    intro row rowMember tuple tupleMember
    exact connected tuple.1 tuple.2 (.inr (reads matrix present row rowMember tuple tupleMember))
  · intro slot within
    let value := fun wire => (assignment wire).getD []
    let sent := expand false terms
    have exactSends : (sent.map Prod.fst).map (fun wire => (wire, value wire)) = sent := by
      rw [List.map_map]
      calc
        _ = sent.map id := by
          apply List.map_congr_left
          intro tuple present
          change (tuple.1, (assignment tuple.1).getD []) = tuple
          rw [connected tuple.1 tuple.2 (.inl present), Option.getD_some]
        _ = sent := List.map_id _
    have exactBalance : ((sent.map Prod.fst).map fun wire => (wire, value wire)).Perm
        (expand true terms) := exactSends.symm ▸ balance
    have bound := FriStatement.checked_statement_air_binds checked within active roots
      (canonical slot within).1 (canonical slot within).2 exactBalance bus
    have shape := FriStatement.checked_statement_air_matches checked
    have call : FriStatement.witnessCall slot ∈ declared.calls := by
      rw [shape.2]
      exact List.mem_map.mpr ⟨slot, List.mem_range.mpr within, rfl⟩
    have reported := bus _ call (row.prep (slot + 1)) [row.main slot, 0, 0, 0]
      rfl (by simp only [FriStatement.witnessCall, FriStatement.Expr.eval, active]; decide)
    have openWord := connected _ _ (.inr reported)
    change (assignment (row.prep (slot + 1))).getD [] = [row.input slot, 0, 0, 0] at bound
    rw [openWord, Option.getD_some] at bound
    exact openWord.trans (congrArg some bound)

open Fri (ArtifactPin)

/-- An independently checked opening against the exact verifier-selected
    request can be replayed using the values recovered from the wire assignment. -/
theorem recovered_argument_authenticates_requests {F : Type}
    {parent child : ArtifactPin} {layout : Layout} {report : Report}
    (checked : report.check parent child layout = true)
    (matrices : List MatrixRows) (routing : matrices.map MatrixRows.request = report.matrices)
    (assignment : Assignment)
    (recovered : ∀ matrix ∈ matrices, readMatrix assignment matrix = some matrix.values)
    (commitments : Commitments) (nextPoint : Nat → F → F) (zeta : F)
    (verify : Hash32 → Request → List F → List (List (List Nat)) → Prop)
    (opens : ∀ matrix ∈ matrices, verify (rootFor child commitments matrix.request.role)
      matrix.request (pointsFor nextPoint zeta matrix.request) matrix.values) :
    ∀ request ∈ requests layout,
      ∃ matrix ∈ matrices, matrix.request = request ∧
        ∃ values, readMatrix assignment matrix = some values ∧
          verify (rootFor child commitments request.role) request (pointsFor nextPoint zeta request) values := by
  obtain ⟨_, _, routed, _⟩ := checked_request_binding checked
  intro request expected
  rw [← routed, ← routing] at expected
  obtain ⟨matrix, present, rfl⟩ := List.mem_map.mp expected
  exact ⟨matrix, present, rfl, matrix.values, recovered matrix present, opens matrix present⟩

end FormalCash.PCD.FriChildOpeningWitness
