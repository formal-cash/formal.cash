import FormalCash.PCD.Backend.Fri

open FormalCash FormalCash.PCD.Fri

private def hexNibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def decodeHex : List Char → Option (List UInt8)
  | [] => some []
  | lo :: hi :: tail => do
    let upper ← hexNibble lo
    let lower ← hexNibble hi
    return UInt8.ofNat (16 * upper + lower) :: (← decodeHex tail)
  | [_] => none

private def hash (text : String) : Except String Hash32 :=
  match decodeHex text.toList >>= Hash32.ofBytes? with
  | some identity => .ok identity
  | none => .error s!"invalid hash {text}"

private def nat (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error s!"invalid number {text}"

private inductive Line where
  | binding (pin : ArtifactPin)
  | output (ordinal : Nat) (identity : Hash32)
  deriving DecidableEq

private def parse (line : String) : Except String Line := do
  match line.splitOn " " with
  | ["bind", artifact, prep, topology, profile, width, rank, left, right] =>
    let children ← if left == "-" && right == "-" then pure [] else
      pure [← hash left, ← hash right]
    return .binding ⟨⟨← hash profile, ← hash artifact, ← hash prep⟩,
      ← hash topology, ← nat width, ← nat rank, children⟩
  | ["output", ordinal, artifact] => return .output (← nat ordinal) (← hash artifact)
  | _ => throw s!"unknown catalog record {line}"

private def checkCatalog (expected observed : List Line) : Except String Unit := do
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
  unless outputs.map Prod.fst == List.range 80 && outputs.all (fun (_, identity) =>
      pins.any (fun pin => pin.binding.verifier == identity && pin.width == 89)) do
    throw "FRI output identities and statement widths differ from qualification"

def main (args : List String) : IO Unit := do
  let [expectedPath, observedPath] := args |
    throw (IO.userError "expected a pinned and a regenerated FRI catalog")
  let readCatalog := fun (path : String) => do
    let text ← IO.FS.readFile path
    return ((text.splitOn "\n").filter (!·.isEmpty)).mapM parse
  let expected ← readCatalog expectedPath
  let observed ← readCatalog observedPath
  match (do checkCatalog (← expected) (← observed)) with
  | .ok () => IO.println "[pcd-fri] Lean checked exact artifact bindings, decreasing edges, and all 80 output identities."
  | .error message => throw (IO.userError message)
