import FormalCash.PCD.Backend.FriPayCompilerLayout
import Tests.PcdFriCatalog

open FormalCash.PCD FriLinks FriActionWiring FriPayCompilerLayout Tests.PcdFriCatalog

private def lines (text : String) : List (List String) :=
  ((text.splitOn "\n").filter (!·.isEmpty)).map (·.splitOn " ")

private def parseWires (tag : String) (line : List String) : Except String (List Nat) := do
  let name :: count :: values := line | throw "missing wire block"
  let values ← values.mapM nat
  unless name == tag && (← nat count) == values.length do
    throw s!"wrong wire count for {tag}"
  return values

private def parseLink (line : List String) (left right zeroId : Nat) : Except String Link := do
  let ["link", "3", difference, negative, sum] := line | throw "malformed lowered equality"
  return ⟨left, right, ← nat difference, ← nat negative, ← nat sum, zeroId⟩

private def readProgramAdds (program : List (List String)) : Except String (List AddRow) := do
  let mut rows : List AddRow := []
  for line in program do
    if let "alu" :: "Add" :: left :: right :: out :: _ := line then
      let row : AddRow := ⟨← nat left, ← nat right, ← nat out⟩
      rows := row :: ⟨row.right, row.left, row.out⟩ :: rows
  return rows

private def checkPayWiring (wiring program : List (List String)) : Except String Bool := do
  let left :: right :: output :: ["zero", zeroWire] :: links := wiring | throw "wrong Pay wiring header"
  let left ← parseWires "left" left
  let right ← parseWires "right" right
  let output ← parseWires "output" output
  let zeroId ← nat zeroWire
  unless program.contains ["const", zeroWire, "0", "0", "0", "0"] do throw "zero wire missing"
  let "npo" :: "statement" :: _ :: "1" :: width :: fields :=
    (program.find? fun line => line.take 2 == ["npo", "statement"]).getD [] |
    throw "missing compiled Statement sink"
  unless fields.getLast? == some "0" do throw "wrong Statement output group"
  let sink ← parseWires "output" ("output" :: width :: fields.dropLast)
  let some targets := program.find? (fun line => line.head? == some "public") |
    throw "missing compiled public input order"
  let publicTargets ← parseWires "public" targets
  unless links.length == left.length do throw "wrong equality count"
  let parsed ← (links.zip (left.zip right)).mapM fun (line, (l, r)) => parseLink line l r zeroId
  let wires : Wires := ⟨left, right, output, parsed⟩
  let compiled : ProgramWiring := ⟨publicTargets, sink, ← readProgramAdds program, [zeroId]⟩
  return checkPayLayout compiled wires

/-- Audit the first Pay artifact selected by the pinned catalog and the
    checked replay schedule. Read its actual witness order and ALU rows. -/
def main (args : List String) : IO Unit := do
  let [catalog, directory] := args | throw (IO.userError "expected catalog and export directory")
  let entries := lines (← IO.FS.readFile catalog)
  let some ["output", "1", artifact] := entries.find? (fun line => line.take 2 == ["output", "1"]) |
    throw (IO.userError "first Pay output missing")
  let some ["bind", _, _, program, _, "89", _, _, _] :=
    entries.find? (fun line => line.take 2 == ["bind", artifact]) |
    throw (IO.userError "first Pay program binding missing")
  let directory := System.FilePath.mk directory
  let wiring ← IO.FS.readFile (directory / s!"{artifact}.wiring")
  let programText ← IO.FS.readFile (directory / s!"{program}.program")
  match checkPayWiring (lines wiring) (lines programText) with
  | .ok true => IO.println "[pcd-fri] Lean checked the pinned first Pay layout and its 89 lowered ALU links."
  | .ok false => throw (IO.userError "compiled Pay wire check rejected")
  | .error message => throw (IO.userError message)
