import FormalCash.PCD.Backend.FriMmcs

namespace FormalCash.PCD.FriQueryGeometry

open FriMmcs

structure Round where
  arityLog : Nat
  nextHeight : Nat
  rowWidth : Nat
  queries : Nat

def checkRound (maxArity queries height : Nat) (round : Round) : Bool :=
  decide (0 < round.arityLog ∧ round.arityLog ≤ maxArity ∧
    height = round.nextHeight + round.arityLog ∧ round.rowWidth = 2 ^ round.arityLog ∧
    round.queries = queries)

def checkRounds (maxArity queries finalHeight height : Nat) : List Round → Bool
  | [] => height == finalHeight
  | round :: rest => checkRound maxArity queries height round &&
    checkRounds maxArity queries finalHeight round.nextHeight rest

inductive Route (maxArity queries finalHeight : Nat) : Nat → List Round → Prop where
  | stop : Route maxArity queries finalHeight finalHeight []
  | fold {height : Nat} {round : Round} {rest : List Round}
      (arity : 0 < round.arityLog ∧ round.arityLog ≤ maxArity)
      (decrease : height = round.nextHeight + round.arityLog)
      (width : round.rowWidth = 2 ^ round.arityLog)
      (count : round.queries = queries)
      (tail : Route maxArity queries finalHeight round.nextHeight rest) :
      Route maxArity queries finalHeight height (round :: rest)

theorem checked_rounds_route {maxArity queries finalHeight height : Nat} {rounds : List Round}
    (checked : checkRounds maxArity queries finalHeight height rounds = true) :
    Route maxArity queries finalHeight height rounds := by
  induction rounds generalizing height with
  | nil =>
    simp only [checkRounds, beq_iff_eq] at checked
    exact checked.symm ▸ .stop
  | cons round rest ih =>
    simp only [checkRounds, checkRound, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨arity, maximum, decrease, width, count⟩, tail⟩ := checked
    exact .fold ⟨arity, maximum⟩ decrease width count (ih tail)

def terminalGroup (query : Nat) : List Round → Nat
  | [] => query
  | round :: rest => terminalGroup (rowIndex query round.arityLog) rest

theorem route_uses_exact_bits {maxArity queries finalHeight height : Nat} {rounds : List Round}
    (route : Route maxArity queries finalHeight height rounds) (query : Nat) :
    height = finalHeight + (rounds.map Round.arityLog).sum ∧
      terminalGroup query rounds = rowIndex query (height - finalHeight) := by
  induction route generalizing query with
  | stop => simp [terminalGroup, rowIndex]
  | @fold height round rest _ decrease _ _ _ ih =>
    obtain ⟨tailHeight, tailGroup⟩ := ih (rowIndex query round.arityLog)
    constructor
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [terminalGroup, tailGroup, row_index_shift_agrees]
      have bits : round.arityLog + (round.nextHeight - finalHeight) = height - finalHeight := by omega
      rw [bits]

theorem query_splits_into_group_and_slot (query arity : Nat) :
    query = 2 ^ arity * rowIndex query arity + query % 2 ^ arity ∧
      query % 2 ^ arity < 2 ^ arity :=
  ⟨(Nat.div_add_mod query (2 ^ arity)).symm, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem verified_route_bounds_terminal_group
    {maxArity queries finalHeight height : Nat} {rounds : List Round}
    (checked : checkRounds maxArity queries finalHeight height rounds = true)
    {query : Nat} (inside : query < 2 ^ height) :
    terminalGroup query rounds < 2 ^ finalHeight := by
  obtain ⟨heightEq, group⟩ := route_uses_exact_bits (checked_rounds_route checked) query
  rw [group, rowIndex, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  have sumHeight : finalHeight + (height - finalHeight) = height := by omega
  simpa only [sumHeight] using inside

/-- Greedy arity selection fills each gap between consecutive roll-in
    heights separately. Shorter committed matrices therefore join before
    the next fold, as in the deployed PCS. -/
def expectedArities (heightLogs : List Nat) (finalHeight maximum : Nat) : List Nat :=
  let heights := ((heightLogs.filter (· > finalHeight)).eraseDups.mergeSort (· ≥ ·)) ++ [finalHeight]
  (heights.zip heights.tail).flatMap fun (upper, lower) =>
    let gap := upper - lower
    let remainder := gap % maximum
    List.replicate (gap / maximum) maximum ++ (if remainder == 0 then [] else [remainder])

end FormalCash.PCD.FriQueryGeometry
