import FormalCash.PCD.Backend.FriPayImport

namespace FormalCash.PCD.FriRustBatchReader

open FriPayImport

/-- Source model for the pinned Rust Reader cursor on a 64-bit target.
    The archive buffer is shared. A successful read advances the index. -/
structure Position where
  bytes : List UInt8
  index : Nat
  usage : Usage

def Position.suffix (input : Position) : Cursor :=
  ⟨input.bytes.drop input.index, input.usage⟩

def readBytes (input : Position) (count : Nat) : Option (List UInt8 × Position) :=
  let next := input.index + count
  if next < 2 ^ 64 ∧ next ≤ input.bytes.length then
    some ((input.bytes.drop input.index).take count, { input with index := next })
  else none

def readU32 (input : Position) : Option (UInt32 × Position) := do
  let (bytes, next) ← readBytes input 4
  let word ← FriPortableImport.word bytes
  return (word, next)

def readKoalaBear (input : Position) : Option (UInt32 × Position) := do
  let charged := { input with usage.scalarElements := input.usage.scalarElements + 1 }
  if charged.usage.scalarElements > 2 ^ 24 then return ← none
  let (word, next) ← readU32 charged
  if word.toNat < AirBridge.KOALABEAR_P then some (word, next) else none

theorem position_read_preserves_suffix {input next : Position} {bytes : List UInt8} {count : Nat}
    (read : readBytes input count = some (bytes, next)) :
    bytes.length = count ∧ input.suffix.remaining = bytes ++ next.suffix.remaining ∧
      next.usage = input.usage := by
  unfold readBytes at read
  dsimp only at read
  split at read
  · rename_i valid
    cases read
    have enough : count ≤ (input.bytes.drop input.index).length := by
      simpa only [List.length_drop] using (show count ≤ input.bytes.length - input.index by omega)
    refine ⟨by rw [List.length_take, Nat.min_eq_left enough], ?_, rfl⟩
    simp only [Position.suffix, ← List.drop_drop, List.take_append_drop]
  · contradiction

theorem position_koalabear_read_refines {input next : Position} {word : UInt32}
    (read : readKoalaBear input = some (word, next)) :
    readScalar.read input.suffix = some (word, next.suffix) := by
  unfold readKoalaBear at read
  let charged : Position := { input with usage.scalarElements := input.usage.scalarElements + 1 }
  change (if charged.usage.scalarElements > 2 ^ 24 then none else _) = _ at read
  split at read
  · contradiction
  · rename_i bounded
    cases u32Read : readU32 charged with
    | none => simp [charged, u32Read] at read
    | some result =>
      obtain ⟨value, pos⟩ := result
      change (readU32 charged >>= fun (value, pos) =>
        if value.toNat < AirBridge.KOALABEAR_P then some (value, pos) else none) = _ at read
      simp only [u32Read] at read
      change (if value.toNat < AirBridge.KOALABEAR_P then some (value, pos) else none) = _ at read
      split at read
      · rename_i canonical
        cases read
        unfold readU32 at u32Read
        cases raw : readBytes charged 4 with
        | none => simp [raw] at u32Read
        | some framed =>
          obtain ⟨bytes, rest⟩ := framed
          cases decoded : FriPortableImport.word bytes with
          | none => simp [raw, decoded] at u32Read
          | some data =>
            simp [raw, decoded] at u32Read
            obtain ⟨rfl, rfl⟩ := u32Read
            obtain ⟨width, decomposition, resources⟩ := position_read_preserves_suffix raw
            exact read_scalar_from_word decomposition width decoded canonical resources
      · contradiction

end FormalCash.PCD.FriRustBatchReader
