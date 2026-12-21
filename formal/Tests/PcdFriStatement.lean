import FormalCash.PCD.Backend.FriPoseidon
import FormalCash.PCD.Backend.FriPoseidonRounds
import FormalCash.PCD.Backend.FriRecompose

open FormalCash.PCD.FriStatement
open FormalCash.PCD.FriPoseidon (BinOp BoundedExpr)
open FormalCash.AirBridge (KOALABEAR_P)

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

private def checkRecompose (text : String) : Except String Unit := do
  let header :: content := (text.splitOn "\n").filter (!·.isEmpty) |
    throw "empty Recompose AIR"
  unless header == "fri-air-v1 10 4 0 0" do
    throw "qualification Recompose column layout differs"
  let parsed ← content.foldlM addLine {}
  let some base := parsed.base | throw "missing Recompose base section"
  unless parsed.pending.isNone && FormalCash.PCD.FriRecompose.check ⟨base, parsed.calls.reverse⟩ do
    throw "Recompose AIR equations or bus calls differ"

private abbrev PoseidonNode := List String × Option BoundedExpr

private def nodeAt (nodes : Array PoseidonNode) (name : String) : Except String PoseidonNode := do
  let index ← nat name
  let some node := nodes[index]? | throw s!"invalid Poseidon row expression index {name}"
  return node

private def bounded (nodes : Array PoseidonNode) (fields : List String) :
    Except String (Option BoundedExpr) := do
  let binary := fun (op : BinOp) left right => do
    let a := (← nodeAt nodes left).2
    let b := (← nodeAt nodes right).2
    return a.bind fun x => b.map (BoundedExpr.binary op x)
  match fields with
  | ["main", "0", index] => return some (BoundedExpr.main (← nat index))
  | ["bc", repr] =>
    let value ← nat repr
    if valid : value < KOALABEAR_P then return some (BoundedExpr.constant value valid)
    else throw "noncanonical Poseidon field constant"
  | ["badd", left, right] => binary .add left right
  | ["bsub", left, right] => binary .sub left right
  | ["bmul", left, right] => binary .mul left right
  | ["bneg", child] => return (← nodeAt nodes child).2.map BoundedExpr.neg
  | _ => return none

private def checkPoseidon (text : String) : Except String Unit := do
  let header :: content := (text.splitOn "\n").filter (!·.isEmpty) |
    throw "empty Poseidon2 AIR"
  unless header == "fri-air-v1 24 165 0 0" do
    throw "qualification Poseidon2 column layout differs"
  let mut nodes : Array PoseidonNode := #[]
  for line in content do
    match line.splitOn " " with
    | "node" :: fields => nodes := nodes.push (fields, ← bounded nodes fields)
    | "base" :: roots =>
      unless roots.length == 190 do throw "unexpected Poseidon2 base assertion count"
      let actual ← (roots.drop 42).mapM nat
      let lookup := fun fields => nodes.findIdx? (fun node => node.1 == fields)
      let arithmetic := fun tag left right => do
        let l ← left
        let r ← right
        lookup [tag, toString (l : Nat), toString (r : Nat)]
      let ops : FormalCash.PCD.FriPoseidonRounds.Ops (Option Nat) :=
        ⟨fun i => lookup ["main", "0", toString i],
         fun c => lookup ["bc", toString c], arithmetic "badd", arithmetic "bsub", arithmetic "bmul"⟩
      let chaining : FormalCash.PCD.FriPoseidonRounds.ChainingOps (Option Nat) :=
        ⟨ops, fun i => lookup ["main", "1", toString i],
         fun i => lookup ["prep", "1", toString i], lookup ["transition"]⟩
      let actualChaining ← (roots.take 42).mapM nat
      unless FormalCash.PCD.FriPoseidonRounds.expectedChaining chaining == actualChaining.map some do
        throw "Poseidon2 chaining equations differ from the shared sponge and Merkle specification"
      let expected := FormalCash.PCD.FriPoseidonRounds.expected ops
      unless expected.toList == actual.map some do
        throw "Poseidon2 round equations differ from the width-16 round specification"
      for (root, column) in (roots.drop 42).zip (List.range' 16 148) do
        let ["bsub", rhs, dst] := (← nodeAt nodes root).1 |
          throw "expected a Poseidon2 permutation assignment"
        let some expr := (← nodeAt nodes rhs).2 |
          throw "Poseidon2 row depends on an external value"
        let actual := (← nodeAt nodes dst).1
        unless actual == ["main", "0", toString column] && expr.limit ≤ column do
          throw s!"invalid Poseidon2 assignment to column {column}"
      return
    | _ => throw "expected nodes before Poseidon2 base roots"
  throw "missing Poseidon2 base roots"

private structure LookupColumn where
  column : Nat
  count : Nat
  tuples : List (Nat × List Nat) := []

private def checkLogUp (text : String) : Except String Unit := do
  let content := (text.splitOn "\n").filter (!·.isEmpty)
  let mut nodes := #[]
  let mut roots := []
  let mut reversed : List LookupColumn := []
  for line in content do
    match line.splitOn " " with
    | "node" :: fields => nodes := nodes.push fields
    | "extension" :: indices => roots ← indices.mapM nat
    | ["lookup", _, column, _, count, "0"] =>
      reversed := ⟨← nat column, ← nat count, []⟩ :: reversed
    | "tuple" :: count :: "-" :: payload =>
      let col :: rest := reversed | throw "unexpected LogUp lookup tuple"
      reversed := { col with tuples := (← nat count, ← payload.mapM nat) :: col.tuples } :: rest
    | "lookup" :: _ | "tuple" :: _ => throw "unexpected exclusive lookup in this qualification"
    | _ => pure ()
  let columns := reversed.reverse
  unless !columns.isEmpty && columns.map (·.column) == List.range columns.length &&
      roots.length == columns.length + 3 do
    throw "invalid LogUp fraction column order"
  let lookup := fun fields => nodes.findIdx? (· == fields)
  let lift := fun id => lookup ["lift", toString (id : Nat)]
  let bc := fun value => lookup ["bc", toString (value : Nat)]
  let zero := bc 0 >>= lift
  let one := bc 1 >>= lift
  let expr := fun tag left right => do
    let l ← left
    let r ← right
    lookup [tag, toString (l : Nat), toString (r : Nat)]
  let add := fun l r => if l == zero then r else if r == zero then l else expr "eadd" l r
  let mul := fun l r =>
    if l == zero || r == zero then zero
    else if l == one then r else if r == one then l else expr "emul" l r
  let sub := expr "esub"
  let permutation := fun offset index => lookup ["perm", toString (offset : Nat), toString (index : Nat)]
  let gate := fun selector => lookup [selector] >>= lift
  for (column, root) in columns.zip roots do
    let alpha := lookup ["challenge", toString (2 * column.column)]
    let beta := lookup ["challenge", toString (2 * column.column + 1)]
    let denote := fun tuple => sub alpha (tuple.foldl (fun sum id => add (lift id) (mul sum beta)) zero)
    let frac := permutation 0 (column.column + 1)
    let expected ← match column.count, column.tuples.reverse with
      | 1, [(m, tuple)] => pure (sub (mul (denote tuple) frac) (lift m))
      | 2, [(m₁, tuple₁), (m₂, tuple₂)] =>
        let d₁ := denote tuple₁
        let d₂ := denote tuple₂
        pure (sub (mul (mul d₁ d₂) frac) (add (mul (lift m₁) d₂) (mul (lift m₂) d₁)))
      | _, _ => throw "qualification LogUp fraction has unexpected arity"
    unless expected == some root do
      throw s!"LogUp fraction equation differs at column {column.column}"
  let acc := permutation 0 0
  let next := permutation 1 0
  let terminal := lookup ["terminal", "0"]
  let total := columns.foldl (fun sum col => add sum (permutation 0 (col.column + 1))) zero
  let expected := [
    mul acc (gate "first"),
    mul (sub (sub next acc) total) (gate "transition"),
    mul (sub (sub terminal acc) total) (gate "last")]
  unless (!expected.contains none) && expected == (roots.drop columns.length).map some do
    throw "LogUp accumulator or terminal constraint differs"

def main (args : List String) : IO Unit := do
  let dag := args.head? == some "--dag"
  let v2 := dag || args.head? == some "--v2"
  let args := if v2 then args.drop 1 else args
  let [directory, index] := args |
    throw (IO.userError "expected AIR export directory and checked-table index")
  let catalog ← IO.FS.readFile index
  let lines := (catalog.splitOn "\n").filter (!·.isEmpty)
  let mut statements := []
  let mut checkedAlus := 0
  let mut checkedPoseidon := 0
  let mut checkedRecompose := 0
  let mut checkedLogUp := 0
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
    | ["poseidon", digest] =>
      let air ← IO.FS.readFile (System.FilePath.mk directory / s!"{digest}.air")
      match checkPoseidon air with
      | .ok () =>
        checkedPoseidon := checkedPoseidon + 1
        IO.println "[pcd-fri] Poseidon2 AIR matches 148 round equations and 42 sponge and Merkle chaining equations."
      | .error message => throw (IO.userError message)
    | ["recompose", digest] =>
      let air ← IO.FS.readFile (System.FilePath.mk directory / s!"{digest}.air")
      match checkRecompose air with
      | .ok () =>
        checkedRecompose := checkedRecompose + 1
        IO.println "[pcd-fri] Recompose AIR matches the five packed and coefficient WitnessChecks tuples."
      | .error message => throw (IO.userError message)
    | ["logup", digest] =>
      let air ← IO.FS.readFile (System.FilePath.mk directory / s!"{digest}.air")
      match checkLogUp air with
      | .ok () => checkedLogUp := checkedLogUp + 1
      | .error message => throw (IO.userError message)
    | _ => throw (IO.userError "invalid checked-table index")
  unless statements.mergeSort == (if dag then [105, 210, 315] else if v2 then [105, 210] else [89, 178, 267]) && checkedAlus == 1 &&
      checkedPoseidon == 1 && checkedRecompose == 1 && checkedLogUp == (if v2 && !dag then 8 else 9) do
    throw (IO.userError "qualification AIR index differs from the audited table families")
  IO.println "[pcd-fri] All symbolic AIR programs match the LogUp fraction, accumulator and terminal equations."
