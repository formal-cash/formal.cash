import FormalCash.PCD.CanonicalReplay
import FormalCash.PCD.Backend.FriAmounts

namespace FormalCash.PCD.FriLocalStep

open CanonicalReplay Qualification FriAmounts
open FormalCash.AirBridge (KOALABEAR_P)

def totalAmount (notes : List (List Nat)) : Nat := (notes.map amount).sum

/-- The arithmetic branch of the compiled step. These predicates describe
    the witness equations before interpreting their monetary meaning. -/
inductive AmountRows : Action → List (List Nat) → List (List Nat) → Prop where
  | mint {output : List Nat} (cap : amount output = 100) : AmountRows .mint [] [output]
  | pay {input output : List Nat} (link : input = output) : AmountRows .pay [input] [output]
  | split {input left right : List Nat} (sum : SumRows 0 left right input) :
      AmountRows .split [input] [left, right]
  | merge {left right output : List Nat} (sum : SumRows 0 left right output) :
      AmountRows .merge [left, right] [output]

theorem amount_rows_arity {action : Action} {inputs outputs : List (List Nat)}
    (rows : AmountRows action inputs outputs) :
    action.arity = (inputs.length, outputs.length) := by
  cases rows <;> rfl

theorem amount_rows_conserve {action : Action} {inputs outputs : List (List Nat)}
    (rows : AmountRows action inputs outputs) :
    totalAmount outputs = totalAmount inputs + (if action = .mint then 100 else 0) := by
  cases rows with
  | mint cap => simpa [totalAmount] using cap
  | pay link => simp [totalAmount, link]
  | split carry =>
    simpa [totalAmount] using monetary_sum_conserves carry
  | merge carry =>
    simpa [totalAmount] using (monetary_sum_conserves carry).symm

private theorem outputs_total (event : Event) : total event.outputs = event.amounts.sum := by
  unfold total Event.outputs
  suffices values : (event.amounts.zipIdx.map fun (amount, slot) => ((event.ordinal, slot), amount)).map
      Prod.snd = event.amounts by rw [values]
  simp only [List.map_map, Function.comp_def, List.zipIdx_map_fst]

/-- An audited step's word/amount and settlement projections are the
    remaining bridge from a satisfying monetary AIR trace to this predicate. -/
structure LedgerProjection (history : List Event) (event : Event)
    (inputs outputs : List (List Nat)) : Prop where
  inputAmounts : ((allOutputs history).filter event.spends).map Prod.snd = inputs.map amount
  outputAmounts : event.amounts = outputs.map amount
  arity : event.action.arity = (event.inputs.length, event.amounts.length)
  inputCount : ((allOutputs history).filter event.spends).length = event.inputs.length
  carriersDistinct : event.inputs.Nodup
  mintPosition : event.action = .mint ↔ event.ordinal = 0
  producers : ∀ ref ∈ event.inputs, ∃ entry ∈ allOutputs history, entry.1 = ref
  chronology : ∀ ref ∈ event.inputs, ref.1 < event.ordinal
  positiveOpening : ∀ note ∈ outputs, ∃ inverse, (note.sum * inverse) % KOALABEAR_P = 1

theorem projected_monetary_rows_legal {history : List Event} {event : Event} {inputs outputs : List (List Nat)}
    (rows : AmountRows event.action inputs outputs) (projected : LedgerProjection history event inputs outputs) :
    Local history event := by
  refine ⟨projected.arity, projected.carriersDistinct, ?_, projected.mintPosition,
    projected.producers, projected.chronology, projected.inputCount, ?_⟩
  · rw [projected.outputAmounts]
    apply List.all_eq_true.mpr
    intro value member
    obtain ⟨note, included, rfl⟩ := List.mem_map.mp member
    obtain ⟨inverse, nonzero⟩ := projected.positiveOpening note included
    exact decide_eq_true (monetary_opening_positive nonzero)
  · rw [outputs_total, projected.outputAmounts, total, projected.inputAmounts]
    have issued : event.issuance = (if event.action = .mint then 100 else 0) := by
      cases atAction : event.action <;> simp [Event.issuance, atAction]
    rw [issued]
    exact amount_rows_conserve rows

end FormalCash.PCD.FriLocalStep
