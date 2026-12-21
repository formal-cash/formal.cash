import FormalCash.PCD.Backend.FriStatement

open FormalCash.PCD.FriStatement

private def nat (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error s!"invalid number {text}"

private def expr? (nodes : Array (Option Expr)) (index : String) : Except String (Option Expr) := do
  let slot ← nat index
  match nodes[slot]? with
  | some node => return node
  | none => throw s!"invalid expression index {index}"

private def expr (nodes : Array (Option Expr)) (index : String) : Except String Expr := do
  let some node ← expr? nodes index | throw s!"expected a Statement base expression at {index}"
  return node

private def buildExpr (nodes : Array (Option Expr)) (fields : List String) :
    Except String (Option Expr) := do
  let binary := fun (mk : Expr → Expr → Expr) left right => do
    let a ← expr? nodes left
    let b ← expr? nodes right
    return a.bind fun x => b.map (mk x)
  match fields with
  | ["prep", "0", index] => return some (.prep (← nat index))
  | ["main", "0", index] => return some (.main (← nat index))
  | ["public", index] => return some (.input (← nat index))
  | ["bc", value] => return some (.const (← nat value))
  | ["badd", left, right] => binary Expr.add left right
  | ["bsub", left, right] => binary Expr.sub left right
  | ["bmul", left, right] => binary Expr.mul left right
  | ["bneg", value] => return (← expr? nodes value).map Expr.neg
  | _ => return none

private structure Parsed where
  nodes : Array (Option Expr) := #[]
  base : Option (List Expr) := none
  pending : Option (String × Nat × Nat) := none
  calls : List BusCall := []

private def addLine (parsed : Parsed) (line : String) : Except String Parsed := do
  match line.splitOn " " with
  | "node" :: fields =>
    return { parsed with nodes := parsed.nodes.push (← buildExpr parsed.nodes fields) }
  | "base" :: roots =>
    if parsed.base.isSome then throw "duplicate base roots"
    return { parsed with base := some (← roots.mapM (expr parsed.nodes)) }
  | "extension" :: _ => return parsed
  | ["lookup", bus, column, weight, "1", "0"] =>
    if parsed.pending.isSome then throw "lookup tuple missing"
    return { parsed with pending := some (bus, ← nat column, ← nat weight) }
  | "tuple" :: count :: "-" :: payload =>
    let some (bus, column, weight) := parsed.pending | throw "unexpected lookup tuple"
    let call := ⟨bus, column, weight, ← expr parsed.nodes count, ← payload.mapM (expr parsed.nodes)⟩
    return { parsed with pending := none, calls := call :: parsed.calls }
  | _ => throw s!"invalid Statement AIR record {line}"

private def check (width : Nat) (text : String) : Except String Unit := do
  let header :: content := (text.splitOn "\n").filter (!·.isEmpty) |
    throw "empty Statement AIR"
  unless header == s!"fri-air-v1 {width + 1} {width} {width} 0" do
    throw "Statement AIR column layout differs"
  let parsed ← content.foldlM addLine {}
  let some base := parsed.base | throw "missing Statement base constraints"
  unless parsed.pending.isNone && Air.check ⟨base, parsed.calls.reverse⟩ width do
    throw "Statement AIR equations or bus calls differ"

private def checkAlu (text : String) : Except String Unit := do
  let header :: content := (text.splitOn "\n").filter (!·.isEmpty) |
    throw "empty ALU AIR"
  unless header == "fri-air-v1 20 28 0 0" do
    throw "qualification ALU column layout differs"
  let mut nodes := #[]
  for line in content do
    match line.splitOn " " with
    | "node" :: fields => nodes := nodes.push (← buildExpr nodes fields)
    | "base" :: roots =>
      let add ← (roots.take 4).mapM (expr nodes)
      let bool ← ((roots.drop 8).take 4).mapM (expr nodes)
      unless checkAluRoots (add, bool) do
        throw "baseline ALU Add or BoolCheck equation differs"
      return
    | _ => throw "expected nodes before ALU base roots"
  throw "missing ALU base roots"

def main (args : List String) : IO Unit := do
  let [directory, index] := args |
    throw (IO.userError "expected AIR export directory and checked-table index")
  let catalog ← IO.FS.readFile index
  let lines := (catalog.splitOn "\n").filter (!·.isEmpty)
  let mut statements := []
  let mut checkedAlus := 0
  for line in lines do
    match line.splitOn " " with
    | ["statement", digest, width] =>
      let some width := width.toNat? | throw (IO.userError "invalid Statement width")
      let air ← IO.FS.readFile (System.FilePath.mk directory / s!"{digest}.air")
      match check width air with
      | .ok () =>
        statements := width :: statements
        IO.println s!"[pcd-fri] Statement AIR width {width} matches the checked row and WitnessChecks semantics."
      | .error message => throw (IO.userError message)
    | ["alu", digest] =>
      let air ← IO.FS.readFile (System.FilePath.mk directory / s!"{digest}.air")
      match checkAlu air with
      | .ok () =>
        checkedAlus := checkedAlus + 1
        IO.println "[pcd-fri] Baseline ALU matches all four Add and four BoolCheck equations."
      | .error message => throw (IO.userError message)
    | _ => throw (IO.userError "invalid checked-table index")
  unless statements.mergeSort == [89, 178, 267] && checkedAlus == 1 do
    throw (IO.userError "qualification expected three Statement AIRs and one baseline ALU AIR")
