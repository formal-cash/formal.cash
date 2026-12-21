import FormalCash.PCD.Backend.FriLinks

open FormalCash.PCD.FriLinks

private structure LinkSet where
  width : Nat
  rows : List AddRow := []
  zeroes : List Nat := []
  links : List Link := []

private structure Audit where
  current : Option LinkSet := none
  seen : List (String × String) := []
  pairs : Nat := 0
  projections : Nat := 0
  links : Nat := 0

private def nat (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error s!"invalid number {text}"

private def Audit.finish (audit : Audit) : Except String Audit := do
  let some current := audit.current | return audit
  unless current.links.length == current.width && current.zeroes.length == 1 &&
      current.links.all (checkLink current.rows current.zeroes) do
    throw "compiled link rows do not enforce every parent statement word"
  return { audit with
    current := none
    projections := audit.projections + 1
    links := audit.links + current.links.length }

private def Audit.record (audit : Audit) (v2 dag : Bool) (line : String) : Except String Audit := do
  match line.splitOn " " with
  | ["pair", artifact, program] =>
    let audit ← audit.finish
    return { audit with seen := (artifact, program) :: audit.seen, pairs := audit.pairs + 1 }
  | ["linkset", artifact, program, parents, slots, slot] =>
    let audit ← audit.finish
    let parents ← nat parents
    let slots ← nat slots
    let slot ← nat slot
    unless ((parents == 1 && (slots == 1 || slots == 2)) || (parents == 2 && slots == 1))
        && slot < slots && (!v2 || dag || (parents == 1 && slots == 1)) do
      throw "invalid continuation shape"
    return { audit with
      seen := (artifact, program) :: audit.seen
      current := some { width := (if v2 then 105 else 89) * parents } }
  | ["zero", wire] =>
    let some current := audit.current | throw "zero constant outside a link set"
    let wire ← nat wire
    return { audit with current := some { current with zeroes := wire :: current.zeroes } }
  | ["add", left, right, out] =>
    let some current := audit.current | throw "Add row outside a link set"
    let row : AddRow := ⟨← nat left, ← nat right, ← nat out⟩
    return { audit with current := some { current with rows := row :: current.rows } }
  | ["link", left, right, difference, negative, sum, zero] =>
    let some current := audit.current | throw "link outside a link set"
    let link : Link := ⟨← nat left, ← nat right, ← nat difference, ← nat negative, ← nat sum, ← nat zero⟩
    return { audit with current := some { current with links := link :: current.links } }
  | _ => throw s!"invalid link record {line}"

private def compiledCompositions (catalog : List String) : List (String × String) :=
  catalog.filterMap fun line => match line.splitOn " " with
    | ["bind", artifact, _, program, _, _, _, left, right] =>
      if left != "-" && right != "-" then some (artifact, program) else none
    | _ => none

private def check (v2 dag : Bool) (catalog links : List String) : Except String Audit := do
  let audit ← (← links.foldlM (fun a => Audit.record a v2 dag) {}).finish
  let expected := compiledCompositions catalog
  unless audit.seen.length == expected.length && audit.seen.eraseDups.length == expected.length &&
      audit.seen.all expected.contains do
    throw "compiled link report differs from the pinned composition graph"
  unless (audit.pairs, audit.projections, audit.links) ==
      (if dag then (2, 81, 8715) else if v2 then (0, 2, 210) else (1, 79, 7120)) do
    throw "unexpected qualification composition counts"
  return audit

def main (args : List String) : IO Unit := do
  let dag := args.head? == some "--dag"
  let v2 := dag || args.head? == some "--v2"
  let args := if v2 then args.drop 1 else args
  let [catalog, links] := args | throw (IO.userError "expected the pinned artifact catalog and compiled link report")
  let readLines := fun (path : String) => do
    let text ← IO.FS.readFile path
    return (text.splitOn "\n").filter (!·.isEmpty)
  match check v2 dag (← readLines catalog) (← readLines links) with
  | .ok audit =>
    IO.println s!"[pcd-fri] Lean checked {audit.links} word links across {audit.projections} projections and {audit.pairs} Pair entries."
  | .error message => throw (IO.userError message)
