import FormalCash.PCD.Backend.FriLinks

namespace FormalCash.PCD.FriLookup

open FormalCash.AirBridge (KOALABEAR_P)
open FriLinks (WitnessTuple)

private def recover (emitted : List WitnessTuple) (wire : Nat) : Option (List Nat) :=
  match emitted with
  | [] => none
  | (id, coefficients) :: rest =>
    if id = wire then some coefficients else recover rest wire

/-- Multiple copies count multiplicity. The compiler's single-producer
    property requires every emitted tuple at the same address to agree. -/
def ProducersAgree (emitted : List WitnessTuple) : Prop :=
  ∀ wire a b, (wire, a) ∈ emitted → (wire, b) ∈ emitted → a = b

private theorem recover_emitted {emitted : List WitnessTuple} {wire : Nat} {value : List Nat}
    (agreement : ProducersAgree emitted) (present : (wire, value) ∈ emitted) :
    recover emitted wire = some value := by
  induction emitted with
  | nil => simp at present
  | cons head rest ih =>
    obtain ⟨address, coeffs⟩ := head
    by_cases atHead : address = wire
    · subst address
      have eq := agreement wire coeffs value (by simp) present
      simp [recover, eq]
    · have inRest : (wire, value) ∈ rest := by
        rcases List.mem_cons.mp present with eq | member
        · exact False.elim (atHead (congrArg Prod.fst eq).symm)
        · exact member
      have restAgreement : ProducersAgree rest := fun k a b ha hb =>
        agreement k a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)
      simp only [recover, atHead, ↓reduceIte, ih restAgreement inRest]

/-- The exact multiset semantics and the compiler's producer invariant
    recover one partial witness assignment for all emitted and read tuples. -/
theorem exact_bus_recovers_witness {emitted reads : List WitnessTuple}
    (agreement : ProducersAgree emitted) (balance : emitted.Perm reads) :
    ∃ value : Nat → Option (List Nat), ∀ wire coefficients,
      ((wire, coefficients) ∈ emitted ∨ (wire, coefficients) ∈ reads) →
      value wire = some coefficients := by
  refine ⟨recover emitted, ?_⟩
  intro wire coefficients member
  exact recover_emitted agreement (member.elim id balance.mem_iff.mpr)

/-- A field-valued tuple count agrees with its integer multiplicity whenever
    the number of messages on each side is below the field characteristic.
    The premise is per-tuple field balance, not merely a sampled terminal. -/
theorem bounded_modular_counts_exact {α : Type} [BEq α] [LawfulBEq α]
    {emitted received : List α} {budget : Nat}
    (characteristic : budget < KOALABEAR_P)
    (emittedBound : emitted.length ≤ budget) (receivedBound : received.length ≤ budget)
    (balanced : ∀ key, emitted.count key % KOALABEAR_P = received.count key % KOALABEAR_P) :
    emitted.Perm received := by
  apply List.perm_iff_count.mpr
  intro key
  have emitLT : emitted.count key < KOALABEAR_P :=
    Nat.lt_of_le_of_lt (Nat.le_trans List.count_le_length emittedBound) characteristic
  have recvLT : received.count key < KOALABEAR_P :=
    Nat.lt_of_le_of_lt (Nat.le_trans List.count_le_length receivedBound) characteristic
  exact FormalCash.AirBridge.kb_mod_eq_of_lt emitLT recvLT (balanced key)

theorem bounded_bus_recovers_witness {emitted reads : List WitnessTuple} {budget : Nat}
    (characteristic : budget < KOALABEAR_P)
    (emittedBound : emitted.length ≤ budget) (readsBound : reads.length ≤ budget)
    (unique : ProducersAgree emitted)
    (balanced : ∀ key, emitted.count key % KOALABEAR_P = reads.count key % KOALABEAR_P) :
    ∃ value : Nat → Option (List Nat), ∀ wire coefficients,
      ((wire, coefficients) ∈ emitted ∨ (wire, coefficients) ∈ reads) →
      value wire = some coefficients :=
  exact_bus_recovers_witness unique (bounded_modular_counts_exact characteristic emittedBound readsBound balanced)

/-- LogUp's accumulator column adds the per-row fraction contributions.
    This model begins after the fraction equations have been interpreted. -/
inductive Accumulates : Nat → List Nat → Nat → Prop where
  | done {value} : Accumulates value [] value
  | row {value fraction next terminal : Nat} {fractions : List Nat}
      (update : next = (value + fraction) % KOALABEAR_P)
      (following : Accumulates next fractions terminal) :
      Accumulates value (fraction :: fractions) terminal

theorem accumulator_terminal {initial terminal : Nat} {rows : List Nat}
    (canonical : initial < KOALABEAR_P)
    (trace : Accumulates initial rows terminal) :
    terminal = (initial + rows.sum) % KOALABEAR_P := by
  induction trace with
  | done => simpa only [List.sum_nil, Nat.add_zero] using (Nat.mod_eq_of_lt canonical).symm
  | @row current fraction next terminal rows update _ ih =>
    subst next
    rw [ih (Nat.mod_lt _ (by decide))]
    simp only [List.sum_cons, ← Nat.add_assoc]
    exact Nat.mod_add_mod (current + fraction) KOALABEAR_P rows.sum

theorem zero_initialized_terminal {terminal : Nat} {rows : List Nat}
    (trace : Accumulates 0 rows terminal) : terminal = rows.sum % KOALABEAR_P := by
  simpa only [Nat.zero_add] using accumulator_terminal (by decide) trace

/-- Addition in the deployed D4 challenge field is coefficientwise. The
    terminal constraint fixes every coefficient of the accumulated row sum. -/
theorem extension_terminal_coefficients {initial terminal : Fin 4 → Nat}
    {rows : List (Fin 4 → Nat)}
    (canonical : ∀ coefficient, initial coefficient < KOALABEAR_P)
    (trace : ∀ coefficient, Accumulates (initial coefficient)
      (rows.map (fun row => row coefficient)) (terminal coefficient)) :
    terminal = fun coefficient =>
      (initial coefficient + (rows.map (fun row => row coefficient)).sum) % KOALABEAR_P := by
  funext coefficient
  exact accumulator_terminal (canonical coefficient) (trace coefficient)

/-- With a unit denominator, the deployed fraction-pin equation determines
    the unique fraction. This is an algebraic consequence of the row equation. -/
theorem fraction_pin_value {F : Type} {mul : F → F → F} {one denominator inverse fraction numerator : F}
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (leftOne : ∀ a, mul one a = a)
    (unit : mul inverse denominator = one)
    (pin : mul denominator fraction = numerator) :
    fraction = mul inverse numerator := by
  rw [← pin, ← assoc, unit, leftOne]

end FormalCash.PCD.FriLookup
