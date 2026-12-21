import FormalCash.PCD.Backend.Fri

namespace Tests.PcdFriCatalog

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

def parseHexBytes (text : String) : Except String (List UInt8) :=
  match decodeHex text.toList with
  | some bytes => .ok bytes
  | none => .error "invalid hexadecimal byte string"

def hash (text : String) : Except String Hash32 :=
  match decodeHex text.toList >>= Hash32.ofBytes? with
  | some identity => .ok identity
  | none => .error s!"invalid hash {text}"

def nat (text : String) : Except String Nat :=
  match text.toNat? with
  | some value => .ok value
  | none => .error s!"invalid number {text}"

inductive Line where
  | binding (pin : ArtifactPin)
  | output (ordinal : Nat) (identity : Hash32)
  deriving DecidableEq

def parse (line : String) : Except String Line := do
  match line.splitOn " " with
  | ["bind", artifact, prep, topology, profile, width, rank, left, right] =>
    let children ← if left == "-" && right == "-" then pure [] else
      pure [← hash left, ← hash right]
    return .binding ⟨⟨← hash profile, ← hash artifact, ← hash prep⟩,
      ← hash topology, ← nat width, ← nat rank, children⟩
  | ["output", ordinal, artifact] => return .output (← nat ordinal) (← hash artifact)
  | _ => throw s!"unknown catalog record {line}"

end Tests.PcdFriCatalog
