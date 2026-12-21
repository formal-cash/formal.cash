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
    FormalCash.PCD.FriPortableImport.word (byteView a.val) = some (UInt32.ofNat (core.num.U32.from_le_bytes a).val) := by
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
  simp only [byteView, List.map_cons, List.map_nil, FormalCash.PCD.FriPortableImport.word, FormalCash.Spec.decodeU32Le,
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

namespace PinnedPayCursor

/-- The successful wire-count prelude, before allocation and the item loop. -/
def vectorPrelude (limit minimum : Nat) : FormalCash.PCD.FriPayImport.Parser Nat := do
  let n ← FormalCash.PCD.FriPayImport.count
  FormalCash.PCD.FriPayImport.require (n ≤ limit)
  FormalCash.PCD.FriPayImport.requireRemaining (n * minimum)
  FormalCash.PCD.FriPayImport.charge 0 (n + 1)
  return n

private theorem native_count_refines {reader next : Reader} {raw : U32}
    (h : reader.read_u32 = .ok (.Ok raw, next)) :
    FormalCash.PCD.FriPayImport.count.read (view reader).suffix = some (raw.val, (view next).suffix) := by
  have rawRead := read_u32_refines reader next raw h
  unfold readU32 at rawRead
  cases sliced : readBytes (view reader) 4 with
  | none => simp [sliced] at rawRead
  | some pair =>
    obtain ⟨bytes, stop⟩ := pair
    cases decoded : FormalCash.PCD.FriPortableImport.word bytes with
    | none => simp [sliced, decoded] at rawRead
    | some word =>
      simp [sliced, decoded] at rawRead
      obtain ⟨rfl, rfl⟩ := rawRead
      obtain ⟨width, decomposition, resources⟩ := position_read_preserves_suffix sliced
      have head : (view reader).suffix.remaining.take 4 = bytes := by
        rw [decomposition, ← width, List.take_append_length]
      have tail : (view reader).suffix.remaining.drop 4 = (view next).suffix.remaining := by
        rw [decomposition, ← width, List.drop_append_length]
      change (if ((view reader).suffix.remaining.take 4).length = 4
        then ((FormalCash.PCD.FriPortableImport.word ((view reader).suffix.remaining.take 4)).map UInt32.toNat).map
          (fun value => (value, (⟨(view reader).suffix.remaining.drop 4, (view reader).suffix.usage⟩ :
              FormalCash.PCD.FriPayImport.Cursor)))
        else none) = some (raw.val, (view next).suffix)
      rw [head, width, tail, decoded]
      simp [Position.suffix, resources, UInt32.toNat_ofNat']

private theorem successful_product {x y product : Usize}
    (h : checked_product x y = .ok (.Ok product)) : product.val = x.val * y.val := by
  have spec := Usize.checked_mul_bv_spec x y
  cases result : Usize.checked_mul x y with
  | none => simp [checked_product, result, lift, core.option.Option.ok_or] at h
  | some value =>
    simp [checked_product, result, lift, core.option.Option.ok_or] at h
    subst product
    rw [result] at spec
    exact spec.2.1

private theorem successful_remaining {reader : Reader} {remaining : Usize}
    (h : reader.remaining = .ok remaining) :
    remaining.val = (view reader).suffix.remaining.length := by
  have spec := UScalar.sub_equiv (Slice.len reader.bytes) reader.position
  have actual : (Slice.len reader.bytes - reader.position) = Result.ok remaining := h
  have exactSpec : reader.position.val ≤ reader.bytes.val.length ∧
      reader.bytes.val.length = remaining.val + reader.position.val ∧
      remaining.bv = (Slice.len reader.bytes).bv - reader.position.bv := by
    simpa [actual, Slice.len_val] using spec
  simp [view, Position.suffix]
  omega

theorem native_vector_prelude_refines {reader next : Reader}
    {component : Str} {limit minimum count : Usize}
    (h : reader.read_vector_header component limit minimum = .ok (.Ok count, next)) :
    (vectorPrelude limit.val minimum.val).read (view reader).suffix =
      some (count.val, (view next).suffix) := by
  unfold Reader.read_vector_header at h
  obtain ⟨⟨decoded, middle⟩, read, proceeded⟩ := native_bind_success h
  cases decoded with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at proceeded
  | Ok raw =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, lift] at proceeded
    split at proceeded
    · simp at proceeded
    · rename_i countLimited
      obtain ⟨prod, prodRead, proceeded⟩ := native_bind_success proceeded
      cases prod with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at proceeded
      | Ok bytes =>
        simp at proceeded
        obtain ⟨remaining, remain, proceeded⟩ := native_bind_success proceeded
        split at proceeded
        · simp at proceeded
        · rename_i hasBytes
          let n := UScalar.cast .Usize raw
          cases entries : Usize.checked_add n 1#usize with
          | none =>
            simp [n, entries, core.option.Option.ok_or,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at proceeded
          | some delta =>
            simp [← show n = UScalar.cast .Usize raw from rfl, entries,
              core.option.Option.ok_or] at proceeded
            cases charged : Usize.checked_add middle.container_entries delta with
            | none =>
              simp [charged,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at proceeded
            | some total =>
              simp [charged] at proceeded
              split at proceeded
              · simp at proceeded
              · simp at proceeded
                obtain ⟨rfl, rfl⟩ := proceeded
                have countEq : n.val = raw.val := U32.cast_Usize_val_eq raw
                have upper : n.val ≤ limit.val := by
                  have limited : n.val ≤ min limit.val CONTAINER_LIMIT.val := by simpa [n] using countLimited
                  exact le_trans limited (Nat.min_le_left _ _)
                have minBytes : n.val * minimum.val ≤ (view middle).suffix.remaining.length := by
                  rw [← successful_product prodRead, ← successful_remaining remain]
                  omega
                have entryAdd := Usize.checked_add_bv_spec n 1#usize
                rw [entries] at entryAdd
                have totalAdd := Usize.checked_add_bv_spec middle.container_entries delta
                rw [charged] at totalAdd
                have entryEq : delta.val = n.val + 1 := entryAdd.2.1
                have totalEq : total.val = middle.container_entries.val + (n.val + 1) := by
                  rw [← entryEq]
                  exact totalAdd.2.1
                simp only [vectorPrelude, parser_read_bind, parser_read_pure,
                  native_count_refines read, Option.bind_some]
                rw [← countEq]
                simp [FormalCash.PCD.FriPayImport.require, FormalCash.PCD.FriPayImport.requireRemaining,
                  FormalCash.PCD.FriPayImport.charge, parser_read_pure, List.length_take, upper, minBytes]
                simp [Position.suffix, view, totalEq]

theorem native_power_guard_refines {length : Usize}
    (h : accepts_power_of_two_length length = .ok true) :
    FormalCash.PCD.FriPayImport.powerOfTwo length.val = true := by
  unfold accepts_power_of_two_length at h
  split at h
  · simp [core.num.Usize.is_power_of_two, UScalar.is_power_of_two] at h
    obtain ⟨exponent, eq⟩ := h
    simp [FormalCash.PCD.FriPayImport.powerOfTwo, eq]
  · simp at h

#print axioms native_vector_prelude_refines
#print axioms native_power_guard_refines

end PinnedPayCursor

namespace PinnedPayCursor

/-- Ordered successful element calls. A native loop correspondence must
    supply this trace between the post-header reader and the final reader. -/
inductive ItemReads {α : Type} (item : Reader → α → Reader → Prop) :
    Reader → List α → Reader → Prop where
  | nil (reader : Reader) : ItemReads item reader [] reader
  | cons {before middle after : Reader} {entry : α} {entries : List α}
      (head : item before entry middle) (tail : ItemReads item middle entries after) :
      ItemReads item before (entry :: entries) after

private theorem item_reads_refine {α β : Type} {item : Reader → α → Reader → Prop}
    (parser : FormalCash.PCD.FriPayImport.Parser β) (project : α → β)
    (refines : ∀ {before value after}, item before value after →
      parser.read (view before).suffix = some (project value, (view after).suffix))
    {before after : Reader} {entries : List α} (reads : ItemReads item before entries after) :
    (FormalCash.PCD.FriPayImport.many parser entries.length).read (view before).suffix =
      some (entries.map project, (view after).suffix) := by
  induction reads with
  | nil reader => rfl
  | cons head _ ih =>
    simp [FormalCash.PCD.FriPayImport.many, parser_read_bind, parser_read_pure, refines head, ih]

/-- Combines the checked, extracted wire prelude with a trace of successful
    element reads. The result includes the final cursor, even with unread bytes. -/
theorem vector_from_native_prelude_and_items {α β : Type}
    {item : Reader → α → Reader → Prop} (parser : FormalCash.PCD.FriPayImport.Parser β)
    (project : α → β)
    (refines : ∀ {before value after}, item before value after →
      parser.read (view before).suffix = some (project value, (view after).suffix))
    {initial afterHeader final : Reader} {component : Str} {limit minimum count : Usize}
    {entries : List α}
    (header : initial.read_vector_header component limit minimum = .ok (.Ok count, afterHeader))
    (loop : ItemReads item afterHeader entries final)
    (countMatches : entries.length = count.val) :
    (FormalCash.PCD.FriPayImport.vector limit.val minimum.val parser).read (view initial).suffix =
      some (entries.map project, (view final).suffix) := by
  have parsed := native_vector_prelude_refines header
  have body := item_reads_refine parser project refines loop
  rw [countMatches] at body
  have expanded (input : FormalCash.PCD.FriPayImport.Cursor) :
      (FormalCash.PCD.FriPayImport.vector limit.val minimum.val parser).read input =
        ((vectorPrelude limit.val minimum.val).read input).bind
          (fun (n, rest) => (FormalCash.PCD.FriPayImport.many parser n).read rest) := by
    simp [FormalCash.PCD.FriPayImport.vector, vectorPrelude, parser_read_bind,
      parser_read_pure, Option.bind_assoc]
  rw [expanded, parsed]
  exact body

#print axioms vector_from_native_prelude_and_items
end PinnedPayCursor

namespace PinnedPayCursor

private def readPowerOfTwoVector {α : Type} (limit minimum : Nat)
    (item : FormalCash.PCD.FriPayImport.Parser α) : FormalCash.PCD.FriPayImport.Parser (List α) := do
  let values ← FormalCash.PCD.FriPayImport.vector limit minimum item
  FormalCash.PCD.FriPayImport.require (FormalCash.PCD.FriPayImport.powerOfTwo values.length)
  return values

private theorem power_vector_from_guard {α : Type} {limit minimum : Nat}
    {item : FormalCash.PCD.FriPayImport.Parser α}
    {start next : FormalCash.PCD.FriPayImport.Cursor} {values : List α} {length : Usize}
    (read : (FormalCash.PCD.FriPayImport.vector limit minimum item).read start = some (values, next))
    (size : length.val = values.length) (guard : accepts_power_of_two_length length = .ok true) :
    (readPowerOfTwoVector limit minimum item).read start = some (values, next) := by
  have power := native_power_guard_refines guard
  rw [size] at power
  simp [readPowerOfTwoVector, parser_read_bind, parser_read_pure, read,
    FormalCash.PCD.FriPayImport.require, power]

/-- Lifts a successful root-vector read and the native size guard into the
    complete Lean Merkle cap read. The vector premise retains the root order. -/
theorem merkle_cap_from_root_read {start next : FormalCash.PCD.FriPayImport.Cursor}
    {roots : List (List UInt32)} {length : Usize}
    (read : (FormalCash.PCD.FriPayImport.vector (2 ^ 16) 32
      (FormalCash.PCD.FriPayImport.many FormalCash.PCD.FriPayImport.readScalar 8)).read start =
        some (roots, next))
    (size : length.val = roots.length) (guard : accepts_power_of_two_length length = .ok true) :
    FormalCash.PCD.FriPayImport.cap.read start = some (roots, next) :=
  power_vector_from_guard read size guard

/-- The final polynomial uses the same native length predicate on D4 rows. -/
theorem fri_final_polynomial_from_coefficient_read
    {start next : FormalCash.PCD.FriPayImport.Cursor} {coefficients : List (List UInt32)} {length : Usize}
    (read : FormalCash.PCD.FriPayImport.extensionVector.read start = some (coefficients, next))
    (size : length.val = coefficients.length) (guard : accepts_power_of_two_length length = .ok true) :
    ((do
      let values ← FormalCash.PCD.FriPayImport.extensionVector
      FormalCash.PCD.FriPayImport.require (FormalCash.PCD.FriPayImport.powerOfTwo values.length)
      return values) : FormalCash.PCD.FriPayImport.Parser (List (List UInt32))).read start =
        some (coefficients, next) :=
  power_vector_from_guard read size guard

#print axioms merkle_cap_from_root_read
#print axioms fri_final_polynomial_from_coefficient_read
end PinnedPayCursor
