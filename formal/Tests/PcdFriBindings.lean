import Tests.PcdFriCatalog

open FormalCash FormalCash.PCD.Fri Tests.PcdFriCatalog

private def checkCatalog (v2 dag : Bool) (expected observed : List Line) : Except String Unit := do
  let pins := observed.filterMap fun
    | .binding pin => some pin
    | _ => none
  let expectedPins := expected.filterMap fun
    | .binding pin => some pin
    | _ => none
  let outputs := observed.filterMap fun
    | .output ordinal identity => some (ordinal, identity)
    | _ => none
  unless expected == observed && !pins.isEmpty &&
      (pins.map (·.binding.verifier)).eraseDups.length == pins.length do
    throw "FRI catalog differs from the pinned records or repeats a verifier"
  unless (expectedPins.zip pins).all (fun (expected, observed) =>
      ArtifactPin.check pins expected observed) do
    throw "FRI artifact dependencies do not decrease"
  unless outputs.map Prod.fst == List.range (if dag then 82 else if v2 then 3 else 80) && outputs.all (fun (_, identity) =>
      pins.any (fun pin => pin.binding.verifier == identity && pin.width == (if v2 then 105 else 89))) do
    throw "FRI output identities and statement widths differ from qualification"

def main (args : List String) : IO Unit := do
  let dag := args.head? == some "--dag"
  let v2 := dag || args.head? == some "--v2"
  let args := if v2 then args.drop 1 else args
  let [expectedPath, observedPath] := args |
    throw (IO.userError "expected a pinned and a regenerated FRI catalog")
  let readCatalog := fun (path : String) => do
    let text ← IO.FS.readFile path
    return ((text.splitOn "\n").filter (!·.isEmpty)).mapM parse
  let expected ← readCatalog expectedPath
  let observed ← readCatalog observedPath
  match (do checkCatalog v2 dag (← expected) (← observed)) with
  | .ok () => IO.println "[pcd-fri] Lean checked exact artifact bindings, decreasing edges, and all output identities."
  | .error message => throw (IO.userError message)
