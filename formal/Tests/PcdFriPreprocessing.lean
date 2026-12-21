import FormalCash.PCD.Backend.FriPreprocessing
import Tests.PcdFriCatalog

open FormalCash FormalCash.PCD.Fri FormalCash.PCD.FriLinks
open FormalCash.PCD.FriPreprocessing Tests.PcdFriCatalog

private def lines (path : System.FilePath) : IO (List String) := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)

private def readResult {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok result => pure result
  | .error message => throw (IO.userError message)

private structure Batch where
  parent : Hash32
  slot : Nat
  child : Hash32
  prepName : String
  pins : List Pin := []
  rows : List AddRow := []
  constants : List (Nat × List Nat) := []

private def addLine (batch : Batch) (fields : List String) : Except String Batch := do
  match fields with
  | ["pin", target, literal, diff, neg, joined, zero, word] =>
    let link : Link := ⟨← nat target, ← nat literal, ← nat diff, ← nat neg, ← nat joined, ← nat zero⟩
    return { batch with pins := ⟨link, ← nat word⟩ :: batch.pins }
  | ["add", a, b, total] =>
    return { batch with rows := ⟨← nat a, ← nat b, ← nat total⟩ :: batch.rows }
  | ["const", wire, a, b, c, d] =>
    return { batch with constants := (← nat wire, [← nat a, ← nat b, ← nat c, ← nat d]) :: batch.constants }
  | _ => throw "malformed preprocessing gate record"

private def checkBatch (directory : System.FilePath) (catalog : List ArtifactPin) (batch : Batch) :
    IO Unit := do
  let some parent := catalog.find? (fun pin => pin.binding.verifier == batch.parent) |
    throw (IO.userError "unknown parent of preprocessing binding")
  let some child := catalog.find? (fun pin => pin.binding.verifier == batch.child) |
    throw (IO.userError "unknown child of preprocessing binding")
  unless parent.children[batch.slot]? == some batch.child &&
      child.binding.preprocessing == (← readResult (hash batch.prepName)) do
    throw (IO.userError "preprocessing link is outside its approved child slot")
  let cap ← IO.FS.readBinFile (directory / s!"{batch.prepName}.preprocessing")
  let some approved := decodeCap cap.data.toList | throw (IO.userError "invalid approved preprocessing cap")
  for coeff in List.range 4 do
    let atCoeff := fun (c : Nat × List Nat) => (c.1, c.2[coeff]!)
    let pins := batch.pins.reverse.map fun pin =>
      if coeff = 0 then pin else { pin with word := 0 }
    let expected := if coeff = 0 then approved else List.replicate approved.length 0
    -- Only full-zero words were simplified away by the extension-field compiler.
    -- For a nonzero word, each coefficient still uses the original three Add rows.
    if coeff = 0 then
      unless check batch.rows (batch.constants.map atCoeff) pins expected do
        throw (IO.userError "compiled preprocessing base coefficient is not pinned")
    else
      unless batch.pins.all (fun pin =>
          (batch.constants.map atCoeff).contains (pin.wiring.right, 0) &&
          (batch.constants.map atCoeff).contains (pin.wiring.zero, 0)) do
        throw (IO.userError "preprocessing constant has nonzero extension coefficients")

def main (args : List String) : IO Unit := do
  let dag := args.head? == some "--dag"
  let v2 := dag || args.head? == some "--v2"
  let args := if v2 then args.drop 1 else args
  let [catalogPath, directory, report] := args |
    throw (IO.userError "expected the pinned catalog, AIR export directory, and preprocessing links")
  let parsed ← readResult ((← lines (System.FilePath.mk catalogPath)).mapM parse)
  let catalog := parsed.filterMap fun
    | .binding pin => some pin
    | _ => none
  let mut current : Option Batch := none
  let mut slots : List (Hash32 × Nat) := []
  let mut words := 0
  for line in ← lines (System.FilePath.mk report) do
    match line.splitOn " " with
    | ["commit", parent, slot, child, prepName] =>
      unless current.isNone do throw (IO.userError "overlapping preprocessing link sections")
      current := some ⟨← readResult (hash parent), ← readResult (nat slot),
        ← readResult (hash child), prepName, [], [], []⟩
    | ["end"] =>
      let some batch := current | throw (IO.userError "preprocessing end outside a section")
      checkBatch (System.FilePath.mk directory) catalog batch
      let slot := (batch.parent, batch.slot)
      if slots.contains slot then throw (IO.userError "duplicate preprocessing link")
      slots := slot :: slots
      words := words + batch.pins.length
      current := none
    | fields =>
      let some batch := current | throw (IO.userError "preprocessing gate outside a section")
      current := some (← readResult (addLine batch fields))
  unless current.isNone && (slots.length, words) == (if dag then (166, 1328) else if v2 then (4, 32) else (160, 1280)) do
    throw (IO.userError "incomplete preprocessing linkage")
  IO.println s!"[pcd-fri] Checked {words} compiled preprocessing words across {slots.length} child calls."
