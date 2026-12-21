import FormalCash.PCD.Backend.FriOpeningLayout
import FormalCash.PCD.Backend.FriQueryGeometry
import FormalCash.PCD.Backend.FriPortableImport
import Tests.PcdFriCatalog

open FormalCash FormalCash.PCD FormalCash.PCD.Fri FormalCash.PCD.FriOpeningLayout Tests.PcdFriCatalog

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

private def airDegrees (path : System.FilePath) (artifact : String) : IO (List Nat) := do
  let header :: rows ← readLines (path / s!"{artifact}.air-binding") |
    throw (IO.userError "missing query AIR binding")
  let ["fri-air-bindings-v1", verifier, _] := header.splitOn " " |
    throw (IO.userError "malformed query AIR binding")
  unless verifier == artifact do
    throw (IO.userError "query AIR verifier identity differs")
  fromResult <| rows.zipIdx.mapM fun (row, index) => do
    let ["air", table, degree, _] := row.splitOn " " | throw "malformed query AIR degree"
    unless (← nat table) == index do throw "query AIR tables out of order"
    nat degree

private def queryGeometry (heightLogs : List Nat) (rows : List String) :
    Except String (Nat × Nat) := do
  let shape :: rounds := rows | throw "missing FRI query shape"
  let ["shape", queries, height, blowup, finalPoly, maximum] := shape.splitOn " " |
    throw "malformed FRI query shape"
  let n ← nat queries
  let start ← nat height
  let blowup ← nat blowup
  let finalPoly ← nat finalPoly
  let maximum ← nat maximum
  unless (n, blowup, finalPoly, maximum) == (4, 2, 0, 2) do
    throw "unexpected FRI qualification query parameters"
  let heights := heightLogs.map (· + blowup)
  unless !heights.isEmpty && start == heights.foldl max 0 do
    throw "FRI query height differs from compiled trace metadata"
  let finalHeight := blowup + finalPoly
  let decoded ← rounds.zipIdx.mapM fun (line, index) => do
    let ["round", position, arity, after, width, count] := line.splitOn " " |
      throw "malformed FRI query round"
    unless (← nat position) == index do throw "FRI query rounds out of order"
    return (⟨← nat arity, ← nat after, ← nat width, ← nat count⟩ : FriQueryGeometry.Round)
  unless FriQueryGeometry.checkRounds maximum n finalHeight start decoded &&
      decoded.map (·.arityLog) == FriQueryGeometry.expectedArities heights finalHeight maximum do
    throw "FRI query schedule differs from authenticated round geometry"
  return (n, n * decoded.length)

private def checkAdmission (queries : System.FilePath) (artifact proof : String)
    (pin : ArtifactPin) : IO Unit := do
  let [header, framedPrefix, statement] ← readLines (queries / s!"outer-{artifact}.admission") |
    throw (IO.userError "missing accepted portable Statement prefix")
  fromResult do
    let ["admitted-statement-v1", usedArtifact, cap, usedProof, size, count] := header.splitOn " " |
      throw "malformed portable admission header"
    unless usedArtifact == artifact && usedProof == proof &&
        (← hash cap) == pin.binding.preprocessing do
      throw "portable admission identity differs from the accepted query record"
    let ["prefix", raw] := framedPrefix.splitOn " " | throw "malformed portable proof prefix"
    let ["statement", accepted] := statement.splitOn " " | throw "malformed imported Statement"
    let bytes ← parseHexBytes raw
    let expectedBytes ← parseHexBytes accepted
    let some words := FriPortableImport.statementWords expectedBytes |
      throw "accepted Statement contains noncanonical base words"
    let length ← nat size
    let width ← nat count
    unless width == 89 && words.length == width &&
        words.all (fun word => word.toNat < 65536) && bytes.length ≤ length &&
        length ≤ FriPortableImport.proofLimit do
      throw "unexpected full-claim frame size or word count"
    unless bytes == FriPortableImport.expectedProofPrefix length words do
      throw "attached portable proof Statement differs from the accepted Statement"
    let some read := FriPortableImport.readProofPrefix width (bytes.drop 17) |
      throw "attached Statement prefix does not decode"
    unless read.words == words && read.remainder.isEmpty do
      throw "attached Statement prefix consumed a different byte range"

def main (args : List String) : IO Unit := do
  let dag := args.head? == some "--dag"
  let v2 := dag || args.head? == some "--v2"
  let args := if v2 then args.drop 1 else args
  let catalog :: directory :: extra := args |
    throw (IO.userError "expected pinned catalog, opening directory, and optional query directory")
  let (queryPath, verifyAdmission) ← match extra with
    | [] => pure (none, false)
    | [path] => pure (some (System.FilePath.mk path), false)
    | [path, "--admission"] => pure (some (System.FilePath.mk path), true)
    | _ => throw (IO.userError "expected a query export directory and optional --admission")
  let mut outputs := []
  let mut pins : List (Hash32 × String × ArtifactPin) := []
  for line in ← readLines catalog do
    let entry ← fromResult (parse line)
    if let .binding pin := entry then
      let _ :: label :: _ := line.splitOn " " | throw (IO.userError "missing artifact label")
      pins := (pin.binding.verifier, label, pin) :: pins
    else
      let ["output", _, label] := line.splitOn " " | throw (IO.userError "missing output label")
      outputs := label :: outputs
  let mut checked := 0
  let mut matrices := 0
  let mut maxBudget := 0
  let mut childQueries := 0
  let mut childRoundRows := 0
  let path := System.FilePath.mk directory
  for (_, name, parent) in pins do
    for (childId, slot) in parent.children.zipIdx do
      let some (_, label, child) := pins.find? (fun (id, _, _) => id == childId) |
        throw (IO.userError s!"unregistered child in {name}")
      let layout ← fromResult (readLayout (← readLines (path / s!"{label}.opening-layout")))
      let report ← fromResult (readReport (← readLines (path / s!"{name}-{slot}.openings")))
      unless report.slot == slot && report.check parent child layout do
        throw (IO.userError s!"child opening request changed at {name}/{slot}")
      if let some queries := queryPath then
        let head :: shape ← readLines (queries / s!"child-{name}-{slot}.queries") |
          throw (IO.userError "missing child query report")
        unless head == s!"child-queries-v1 {name} {slot} {label}" do
          throw (IO.userError s!"child query identity differs at {name}/{slot}")
        let (count, rounds) ← fromResult (queryGeometry (layout.tables.map (·.degree)) shape)
        childQueries := childQueries + count
        childRoundRows := childRoundRows + rounds
      checked := checked + 1
      matrices := matrices + report.matrices.length
      maxBudget := max maxBudget (lookupBudget layout)
  unless checked == (if dag then 166 else if v2 then 4 else 160) do
    throw (IO.userError s!"qualification has wrong number of checked child calls, found {checked}")
  IO.println s!"[pcd-fri] Checked {checked} ordered opening requests with {matrices} matrices and a maximum lookup budget of {maxBudget}."
  if let some queries := queryPath then
    let mut outerQueries := 0
    let mut outerRoundRows := 0
    unless outputs.length == (if dag then 82 else if v2 then 3 else 80) && outputs.eraseDups.length == (if dag then 82 else if v2 then 3 else 80) do
      throw (IO.userError "query audit has the wrong number of distinct outputs")
    for output in outputs do
      let head :: shape ← readLines (queries / s!"outer-{output}.queries") |
        throw (IO.userError "missing accepted outer query report")
      let ["outer-queries-v1", artifact, proof] := head.splitOn " " |
        throw (IO.userError "malformed outer query report")
      unless artifact == output do throw (IO.userError "outer query artifact identity differs")
      let _ ← fromResult (hash proof)
      if verifyAdmission then
        let some (_, _, pin) := pins.find? (fun (_, label, _) => label == output) |
          throw (IO.userError "missing portable admission artifact pin")
        checkAdmission queries output proof pin
      let (count, rounds) ← fromResult (queryGeometry (← airDegrees path output) shape)
      outerQueries := outerQueries + count
      outerRoundRows := outerRoundRows + rounds
    IO.println s!"[pcd-fri] Checked {outerQueries} outer queries and {outerRoundRows} outer fold rows."
    IO.println s!"[pcd-fri] Checked {childQueries} child queries and {childRoundRows} child fold rows."
    if verifyAdmission then
      IO.println s!"[pcd-fri] Checked {outputs.length} exact attached portable Statements and preprocessing identities."
