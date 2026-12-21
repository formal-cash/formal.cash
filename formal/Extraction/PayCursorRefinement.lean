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
