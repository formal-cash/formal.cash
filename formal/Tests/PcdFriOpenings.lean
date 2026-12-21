import FormalCash.PCD.Backend.FriOpeningLayout
import Tests.PcdFriCatalog

open FormalCash FormalCash.PCD.Fri FormalCash.PCD.FriOpeningLayout Tests.PcdFriCatalog

private def readLines (path : System.FilePath) : IO (List String) := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)

private def bit (text : String) : Except String Bool :=
  match text with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid flag {text}"

private def table (record : List String) : Except String (Nat × Table) := do
  match record with
  | ["table", index, degree, trace, traceNext, prep, prepNext, quotient, lookups, weight] =>
    return (← nat index, ⟨← nat degree, ← nat trace, ← bit traceNext, ← nat prep,
      ← bit prepNext, ← nat quotient, ← nat lookups, ← nat weight⟩)
  | _ => throw "malformed child table record"

private def readLayout (lines : List String) : Except String Layout := do
  let header :: lines := lines | throw "missing layout header"
  let ["child-layout-v1", verifier, preprocessing] := header.splitOn " " |
    throw "invalid layout header"
  let mut tables := #[]
  let mut prep := #[]
  for line in lines do
    let fields := line.splitOn " "
    match fields with
    | ["preprocessing", index] => prep := prep.push (← nat index)
    | _ =>
      let (index, spec) ← table fields
      unless index == tables.size do throw "opening table order differs"
      tables := tables.push spec
  return ⟨← hash verifier, ← hash preprocessing, tables.toList, prep.toList⟩

private def readRole (text : String) : Except String Role :=
  match text with
  | "0" => .ok .trace
  | "1" => .ok .quotient
  | "2" => .ok .preprocessing
  | "3" => .ok .permutation
  | _ => .error "invalid commitment role"

private def readRequest (line : String) : Except String Request := do
  let "matrix" :: role :: instanceId :: ordinal :: degree :: widths := line.splitOn " " |
    throw "invalid matrix opening request"
  return ⟨← readRole role, ← nat instanceId, ← nat ordinal, ← nat degree, ← widths.mapM nat⟩

private def readReport (lines : List String) : Except String Report := do
  let header :: matrices := lines | throw "missing child opening header"
  let ["child-openings-v1", parent, slot, child, preprocessing] := header.splitOn " " |
    throw "invalid child opening header"
  return ⟨← hash parent, ← nat slot, ← hash child, ← hash preprocessing, ← matrices.mapM readRequest⟩

private def fromResult {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok result => pure result
  | .error message => throw (IO.userError message)

def main (args : List String) : IO Unit := do
  let [catalog, directory] := args | throw (IO.userError "expected pinned catalog and opening export directory")
  let mut pins : List (Hash32 × String × ArtifactPin) := []
  for line in ← readLines catalog do
    let entry ← fromResult (parse line)
    if let .binding pin := entry then
      let _ :: label :: _ := line.splitOn " " | throw (IO.userError "missing artifact label")
      pins := (pin.binding.verifier, label, pin) :: pins
  let mut checked := 0
  let mut matrices := 0
  let mut maxBudget := 0
  let path := System.FilePath.mk directory
  for (_, name, parent) in pins do
    for (childId, slot) in parent.children.zipIdx do
      let some (_, label, child) := pins.find? (fun (id, _, _) => id == childId) |
        throw (IO.userError s!"unregistered child in {name}")
      let layout ← fromResult (readLayout (← readLines (path / s!"{label}.opening-layout")))
      let report ← fromResult (readReport (← readLines (path / s!"{name}-{slot}.openings")))
      unless report.slot == slot && report.check parent child layout do
        throw (IO.userError s!"child opening request changed at {name}/{slot}")
      checked := checked + 1
      matrices := matrices + report.matrices.length
      maxBudget := max maxBudget (lookupBudget layout)
  unless checked == 160 do
    throw (IO.userError s!"qualification expected 160 checked child calls, found {checked}")
  IO.println s!"[pcd-fri] Checked {checked} ordered opening requests with {matrices} matrices and a maximum lookup budget of {maxBudget}."
