import FormalCash.PCD.Backend.FriPayVerifierBinding
import Tests.PcdFriCatalog

open FormalCash FormalCash.PCD FriPayVerifierBinding Tests.PcdFriCatalog

private def readResult {α : Type} (result : Except String α) : IO α := do
  match result with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

def main (args : List String) : IO Unit := do
  let [archiveVerifier, catalogFile, exportDirectory] := args |
    throw (IO.userError "expected first Pay verifier, catalog, and export directory")
  let catalog := ((← IO.FS.readFile catalogFile).splitOn "\n").filter (!·.isEmpty)
  let [_, _, artifact] ← readResult (match catalog.find? (fun line => line.startsWith "output 1 ") with
    | some line => .ok (line.splitOn " ")
    | none => .error "first Pay output missing") |
    throw (IO.userError "first Pay output index invalid")
  let exportDirectory := System.FilePath.mk exportDirectory
  let archiveBytes := (← IO.FS.readBinFile archiveVerifier).toList
  let exportedBytes := (← IO.FS.readBinFile (exportDirectory / s!"{artifact}.verifier")).toList
  let some key := decodeFirstPay archiveBytes |
    throw (IO.userError "archived first Pay bytes did not reconstruct the provisioned key")
  let allPins ← readResult (catalog.mapM parse)
  let actualRegistry := allPins.filterMap fun
    | .binding pin => some pin
    | _ => none
  unless archiveBytes == exportedBytes && key.pin.binding.verifier == (← readResult (hash artifact)) &&
      firstPayRegistry.all actualRegistry.contains do
    throw (IO.userError "provisioned verifier or ordered dependency differs from the approved export")
  let text ← IO.FS.readFile (exportDirectory / s!"{artifact}.opening-layout")
  let program := (text.splitOn "\n").filter (!·.isEmpty)
  let header :: geometry := program | throw (IO.userError "missing opening layout")
  let ["child-layout-v1", layoutArtifact, cap] := header.splitOn " " |
    throw (IO.userError "wrong opening layout header")
  unless layoutArtifact == artifact && key.pin.binding.preprocessing == (← readResult (hash cap)) do
    throw (IO.userError "opening layout differs from the verifier pin")
  let rows ← readResult ((geometry.filter (·.startsWith "table ")).mapM fun line => do
    let ["table", idx, degree, _, _, prepWidth, _, _, _, _] := line.splitOn " " |
      throw "wrong table geometry"
    return (← nat idx, ← nat degree, ← nat prepWidth))
  let routing ← readResult ((geometry.filter (·.startsWith "preprocessing ")).mapM fun line => do
    let ["preprocessing", table] := line.splitOn " " | throw "wrong matrix routing"
    nat table)
  unless key.descriptor.traceDegrees == rows.map (fun (_, degree, _) => degree) &&
      key.descriptor.preprocessingRows == rows.map (fun (idx, degree, width) =>
        some (⟨idx, width, degree⟩ : PreprocessedRow)) &&
      key.descriptor.matrixToTable == routing do
    throw (IO.userError "decoded verifier geometry differs from the approved opening layout")
  let capBytes := (← IO.FS.readBinFile (exportDirectory / s!"{cap}.preprocessing")).toList
  unless capBytes == firstPayPreprocessingBytes &&
      FriPreprocessing.decodeCap capBytes ==
        some (key.descriptor.preprocessingCap.flatten.map UInt32.toNat) do
    throw (IO.userError "verifier cap differs from the approved preprocessing export")
  IO.println s!"Lean reconstructed the provisioned {archiveBytes.length}-byte first Pay verifier. Its ordered child pins, {rows.length} table degrees, preprocessing widths, matrix routing, and cap matched the approved exports."
