import PayCursorNative
import FormalCash.PCD.Backend.FriRustBatchReader

open Aeneas Aeneas.Std
open FormalCash.PCD.FriRustBatchReader

namespace PinnedPayCursor

def view (reader : Reader) : Position :=
  ⟨reader.bytes.val.map (fun byte => UInt8.ofNat byte.val), reader.position.val,
    ⟨reader.scalar_elements.val, reader.container_entries.val⟩⟩

private theorem usize_fits_u64 : Usize.max < 2 ^ 64 := by
  rcases Usize.bounds_eq with eq | eq
  · rw [eq, U32.max_eq]; decide
  · rw [eq, U64.max_eq]; decide

theorem finish_gives_empty_suffix (reader : Reader)
    (h : reader.finish = .ok (.Ok ())) : (view reader).suffix.remaining = [] := by
  dsimp only [Reader.finish] at h
  split at h
  · rename_i atEnd
    have position : reader.position.val = reader.bytes.val.length := by
      rw [atEnd, Slice.len_val]
    simp [view, Position.suffix, position]
  · simp at h

theorem read_bytes_refines (reader next : Reader) (count : Usize) (bytes : Slice U8)
    (h : reader.read_bytes count = .ok (.Ok bytes, next)) :
    readBytes (view reader) count.val = some (bytes.val.map (fun byte => UInt8.ofNat byte.val), view next) := by
  have addSpec := Usize.checked_add_bv_spec reader.position count
  cases hs : Usize.checked_add reader.position count with
  | none =>
    simp [Reader.read_bytes, hs, lift, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | some stop =>
    rw [hs] at addSpec
    have sum : stop.val = reader.position.val + count.val := addSpec.2.1
    by_cases range : reader.position.val ≤ stop.val ∧ stop.val ≤ reader.bytes.val.length
    · simp [Reader.read_bytes, hs, lift, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get,
        range] at h
      obtain ⟨rfl, rfl⟩ := h
      have inside : reader.position.val + count.val ≤ reader.bytes.val.length := sum ▸ range.2
      have bounded : reader.position.val + count.val < 2 ^ 64 := lt_of_le_of_lt addSpec.1 usize_fits_u64
      simp [readBytes, view, inside, List.slice, sum, List.map_take, List.map_drop]
      exact bounded
    · simp [Reader.read_bytes, hs, lift, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.get,
        core.slice.index.SliceIndexRangeUsizeSlice.get,
        range, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

#print axioms finish_gives_empty_suffix
#print axioms read_bytes_refines

end PinnedPayCursor

namespace PinnedPayCursor

open FormalCash.PCD

private def byteView (bytes : List U8) : List UInt8 :=
  bytes.map fun byte => UInt8.ofNat byte.val

private def leWord (bytes : List U8) : Nat :=
  bytes.foldr (fun b acc => b.val + 256 * acc) 0

private theorem fromLEBytes_value (bytes : List U8) :
    (BitVec.fromLEBytes (bytes.map U8.bv)).toNat = leWord bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    have byteFits : 8 ≤ 8 * (byte.bv :: rest.map U8.bv).length := by simp
    have restFits : 8 * (rest.map U8.bv).length ≤ 8 * (byte.bv :: rest.map U8.bv).length := by simp
    have shiftedFits :
        (BitVec.fromLEBytes (rest.map U8.bv)).toNat * 2 ^ 8 <
          2 ^ (8 * (byte.bv :: rest.map U8.bv).length) := by
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (BitVec.fromLEBytes (rest.map U8.bv)).isLt (by decide)
    change (BitVec.fromLEBytes (byte.bv :: rest.map U8.bv)).toNat = _
    simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le byteFits, BitVec.toNat_setWidth_of_le restFits,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt shiftedFits]
    rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt byte.bv.isLt, ih]
    simp [leWord, Nat.add_comm]

private theorem word_from_native_array (a : Aeneas.Std.Array U8 4#usize) :
    FriPortableImport.word (byteView a.val) = some (UInt32.ofNat (core.num.U32.from_le_bytes a).val) := by
  have size : a.val.length = 4 := a.property
  have w : (core.num.U32.from_le_bytes a).val = leWord a.val := by
    change ((BitVec.fromLEBytes (a.val.map U8.bv)).cast (by simp)).toNat = _
    rw [BitVec.toNat_cast, fromLEBytes_value]
  rw [w]
  obtain ⟨a₀, a₁, a₂, a₃, raw⟩ : ∃ x y z k, a.val = [x, y, z, k] := by
    match h : a.val with
    | [x, y, z, k] => exact ⟨x, y, z, k, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [h] at size
  rw [raw]
  simp only [byteView, List.map_cons, List.map_nil, FriPortableImport.word, FormalCash.Spec.decodeU32Le,
    UInt8.toNat_ofNat', leWord, List.foldr_cons, List.foldr_nil, Option.some.injEq]
  have fits (x : U8) : x.val < 256 := x.bv.isLt
  simp only [Nat.mod_eq_of_lt (fits _)]
  congr 1
  omega

theorem read_u32_refines (reader next : Reader) (word : U32)
    (h : reader.read_u32 = .ok (.Ok word, next)) :
    readU32 (view reader) = some (UInt32.ofNat word.val, view next) := by
  unfold Reader.read_u32 at h
  cases read : reader.read_bytes 4#usize using Result.cases with
  | vis _ _ => simp [read] at h
  | div => simp [read] at h
  | ret pair =>
    obtain ⟨decoded, rest⟩ := pair
    cases decoded with
    | Err e =>
      simp [read, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok bytes =>
      have refined := read_bytes_refines reader rest 4#usize bytes read
      obtain ⟨size, _, _⟩ := position_read_preserves_suffix refined
      have len : bytes.val.length = 4 := by simpa using size
      have fits : bytes.length = (4#usize).val := len
      let array : Aeneas.Std.Array U8 4#usize := Aeneas.Std.Array.from bytes.val len
      have checked :
          core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 bytes =
            .ok (.Ok array) := by
        simp [core.array.TryFromArrayCopySlice.try_from, fits, array]
      have returned :
          Result.ok ((core.result.Result.Ok (core.num.U32.from_le_bytes array) : core.result.Result U32 ArtifactError), rest) =
            Result.ok (core.result.Result.Ok word, next) := by
        simpa [read, core.result.Result.Insts.CoreOpsTry.branch, checked,
          core.result.Result.unwrap, lift] using h
      have samePair := Result.ok_injective returned
      have sameWord := congrArg Prod.fst samePair
      have sameState : rest = next := congrArg Prod.snd samePair
      cases sameWord
      subst next
      have sourceArray : array.val = bytes.val := Aeneas.Std.Array.from_val _ _
      have exactBytes : readBytes (view reader) 4 = some (byteView array.val, view rest) := by
        simpa [sourceArray, byteView] using refined
      simp [readU32, exactBytes, word_from_native_array]

end PinnedPayCursor

namespace PinnedPayCursor

private def wordView (word : U32) : UInt32 := UInt32.ofNat word.val

theorem read_koalabear_refines (reader next : Reader) (word : U32)
    (h : reader.read_koalabear = .ok (.Ok word, next)) :
    readKoalaBear (view reader) = some (wordView word, view next) := by
  have addSpec := Usize.checked_add_bv_spec reader.scalar_elements 1#usize
  cases charge : Usize.checked_add reader.scalar_elements 1#usize with
  | none =>
    simp [Reader.read_koalabear, charge, lift, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | some charged =>
    have increase : charged.val = reader.scalar_elements.val + 1 := by
      rw [charge] at addSpec
      exact addSpec.2.1
    by_cases within : charged.val ≤ 16777216
    · have keep : ¬(16777216 < charged.val) := by omega
      simp only [Reader.read_koalabear, charge, lift, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, SCALAR_LIMIT] at h
      simp [keep] at h
      cases decode : ({ reader with scalar_elements := charged } : Reader).read_u32 using Result.cases with
      | vis _ _ => simp [decode] at h
      | div => simp [decode] at h
      | ret pair =>
        obtain ⟨decoded, rest⟩ := pair
        cases decoded with
        | Err e =>
          simp [decode, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok value =>
          simp only [decode] at h
          simp at h
          split at h
          · rename_i canonical
            have samePair := Result.ok_injective h
            have sameWord := congrArg Prod.fst samePair
            have sameState : rest = next := congrArg Prod.snd samePair
            cases sameWord
            subst next
            have below : (wordView word).toNat < FormalCash.AirBridge.KOALABEAR_P := by
              have bound : word.val < 2130706433 := by simpa [KOALABEAR_PRIME] using canonical
              unfold wordView FormalCash.AirBridge.KOALABEAR_P
              rw [UInt32.toNat_ofNat']
              have fits : word.val < 2 ^ 32 := word.bv.isLt
              rw [Nat.mod_eq_of_lt fits]
              exact bound
            have u32 := read_u32_refines _ _ word decode
            simp [readKoalaBear, view, increase, wordView] at u32 ⊢
            have withinBefore : reader.scalar_elements.val < 16777216 := by omega
            simpa [withinBefore, u32, wordView] using below
          · simp at h
    · have limit : 16777216 < charged.val := by omega
      simp [Reader.read_koalabear, charge, lift, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch, SCALAR_LIMIT, limit] at h

private theorem read_koalabear_refines_parser {reader next : Reader} {word : U32}
    (read : reader.read_koalabear = .ok (.Ok word, next)) :
    FormalCash.PCD.FriPayImport.readScalar.read (view reader).suffix =
      some (wordView word, (view next).suffix) :=
  position_koalabear_read_refines (read_koalabear_refines reader next word read)

private theorem native_bind_success {α β : Type} {read : Result α} {use : α → Result β}
    {value : β} (accepted : (do let a ← read; use a) = .ok value) :
    ∃ item, read = .ok item ∧ use item = .ok value := by
  cases read using Result.cases with
  | vis _ _ => simp at accepted
  | div => simp at accepted
  | ret item => exact ⟨item, rfl, by simpa using accepted⟩

private theorem parser_read_bind {α β : Type} (p : FormalCash.PCD.FriPayImport.Parser α)
    (k : α → FormalCash.PCD.FriPayImport.Parser β) (cursor : FormalCash.PCD.FriPayImport.Cursor) :
    (p >>= k).read cursor = (p.read cursor).bind (fun (value, rest) => (k value).read rest) := rfl

private theorem parser_read_pure {α : Type} (value : α) (cursor : FormalCash.PCD.FriPayImport.Cursor) :
    (pure value : FormalCash.PCD.FriPayImport.Parser α).read cursor = some (value, cursor) := rfl

theorem read_d4_refines (reader next : Reader) (value : Aeneas.Std.Array U32 4#usize)
    (h : reader.read_d4 = .ok (.Ok value, next)) :
    FormalCash.PCD.FriPayImport.extension.read (view reader).suffix =
      some (value.val.map wordView, (view next).suffix) := by
  unfold Reader.read_d4 at h
  obtain ⟨⟨decoded₀, r₁⟩, h₀, rest₁⟩ := native_bind_success h
  cases decoded₀ with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest₁
  | Ok c₀ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest₁
    obtain ⟨⟨decoded₁, r₂⟩, h₁, rest₂⟩ := native_bind_success rest₁
    cases decoded₁ with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest₂
    | Ok c₁ =>
      simp at rest₂
      obtain ⟨⟨decoded₂, r₃⟩, h₂, rest₃⟩ := native_bind_success rest₂
      cases decoded₂ with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest₃
      | Ok c₂ =>
        simp at rest₃
        obtain ⟨⟨decoded₃, r₄⟩, h₃, done⟩ := native_bind_success rest₃
        cases decoded₃ with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at done
        | Ok c₃ =>
          simp at done
          obtain ⟨rfl, rfl⟩ := done
          simp [FormalCash.PCD.FriPayImport.extension, FormalCash.PCD.FriPayImport.many, parser_read_bind, parser_read_pure,
            read_koalabear_refines_parser h₀, read_koalabear_refines_parser h₁,
            read_koalabear_refines_parser h₂, read_koalabear_refines_parser h₃, Aeneas.Std.Array.make]

#print axioms read_u32_refines
#print axioms read_koalabear_refines
#print axioms read_d4_refines
end PinnedPayCursor
