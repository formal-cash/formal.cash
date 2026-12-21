import FormalCash.PCD.Backend.FriStatement
import FormalCash.PCD.Backend.FriLookup

namespace FormalCash.PCD.FriRecompose

open FormalCash.AirBridge (KOALABEAR_P)
open FriStatement FriLinks FriLookup

private def witnessChecks := "5769746e657373436865636b73"

def packed : BusCall :=
  ⟨witnessChecks, 0, 1, .prep 1, [.prep 0, .main 0, .main 1, .main 2, .main 3]⟩

def coefficient (i : Nat) : BusCall :=
  ⟨witnessChecks, i + 1, 1, .prep (3 + 2 * i),
    [.prep (2 + 2 * i), .main i, .const 0, .const 0, .const 0]⟩

def calls : List BusCall := packed :: (List.range 4).map coefficient

/-- This Recompose AIR has no base-field assertions of its own. It connects
    the extension wire and coefficient wires through five WitnessChecks tuples. -/
def check (air : Air) : Bool :=
  decide (air.equations = [] ∧ air.calls = calls)

/-- A nonzero preprocessed multiplicity selects a real lookup message. For
    Recompose the sign may differ between the pack and unpack operations. -/
def ActiveTuple (row : Row) (out in_ : List WitnessTuple) (call : BusCall) : Prop :=
  ∀ index values, call.tuple.map (Expr.eval row) = index :: values →
    call.count.eval row ≠ 0 → (index, values) ∈ out ∨ (index, values) ∈ in_

theorem recompose_rows_recover_witnesses {air : Air} (checked : check air = true)
    {row : Row} {emitted reads : List WitnessTuple}
    (unique : ProducersAgree emitted) (balanced : emitted.Perm reads)
    (interfaces : ∀ call ∈ air.calls, ActiveTuple row emitted reads call)
    (packedActive : row.prep 1 ≠ 0)
    (coefficientsActive : ∀ i < 4, row.prep (3 + 2 * i) ≠ 0) :
    ∃ value : Nat → Option (List Nat),
      value (row.prep 0) = some [row.main 0, row.main 1, row.main 2, row.main 3] ∧
      ∀ i < 4, value (row.prep (2 + 2 * i)) = some [row.main i, 0, 0, 0] := by
  have exactCalls := ((decide_eq_true_eq.mp checked).2 : air.calls = calls)
  have packedCall : packed ∈ air.calls := by simp [exactCalls, calls]
  obtain ⟨value, valid⟩ := exact_bus_recovers_witness unique balanced
  refine ⟨value, valid _ _ (interfaces packed packedCall _ _ rfl packedActive), ?_⟩
  intro index within
  have coefficientCall : coefficient index ∈ air.calls := by
    rw [exactCalls]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨index, List.mem_range.mpr within, rfl⟩)
  exact valid _ _ (interfaces _ coefficientCall _ _ rfl (coefficientsActive index within))

end FormalCash.PCD.FriRecompose
