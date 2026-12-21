import FormalCash.PCD.Backend.FriLinks

namespace FormalCash.PCD.FriPreprocessing

open FormalCash.AirBridge (KOALABEAR_P)
open FriLinks

structure Pin where
  wiring : Link
  word : Nat

abbrev Constant := Nat × Nat

/-- A zero-valued constant may be eliminated by the compiler's subtraction
    simplification. In that case the difference wire is already the target. -/
def checkPin (rows : List AddRow) (constants : List Constant) (pin : Pin) : Bool :=
  let link := pin.wiring
  decide (pin.word < KOALABEAR_P ∧ (link.right, pin.word) ∈ constants ∧
    (link.zero, 0) ∈ constants) &&
  (if pin.word = 0 then
    decide (link.left = link.difference ∧ link.sum = link.difference ∧
      (⟨link.left, link.negative, link.zero⟩ : AddRow) ∈ rows ∧
      (⟨link.left, link.negative, link.sum⟩ : AddRow) ∈ rows)
  else
    checkLink rows [link.zero] link)

/-- The constrained equality applies independently to all four coefficients
    of the extension-field wire. The shape test uses the original base word
    to select the lowering performed by the compiler. -/
theorem checked_preprocessing_target_equal {rows : List AddRow} {constants : List Constant}
    {pin : Pin} {value : Nat → Nat}
    (checked : checkPin rows constants pin = true)
    (addHolds : ∀ row ∈ rows, AddRow.Holds value row)
    (zeroValue : value pin.wiring.zero = 0)
    (eliminatedLiteral : pin.word = 0 → value pin.wiring.right = 0)
    (canonical : ∀ wire, value wire < KOALABEAR_P) :
    value pin.wiring.left = value pin.wiring.right := by
  simp only [checkPin, Bool.and_eq_true, decide_eq_true_eq] at checked
  by_cases wordZero : pin.word = 0
  · have gate := checked.2
    simp only [wordZero, ↓reduceIte, decide_eq_true_eq] at gate
    obtain ⟨target, sum, negativeRow, joinedRow⟩ := gate
    have negative := addHolds _ negativeRow
    have joined := addHolds _ joinedRow
    simp only [AddRow.Holds] at negative joined
    exact (congrArg value (target.trans sum.symm)).trans
      (joined.symm.trans (negative.trans (zeroValue.trans (eliminatedLiteral wordZero).symm)))
  · have gate := checked.2
    simp only [wordZero, ↓reduceIte] at gate
    exact compiled_link_equal gate addHolds (by
      intro wire member
      simpa only [List.mem_singleton.mp member] using zeroValue) canonical

theorem checked_preprocessing_pin {rows : List AddRow} {constants : List Constant}
    {pin : Pin} {value : Nat → Nat}
    (checked : checkPin rows constants pin = true)
    (addHolds : ∀ row ∈ rows, AddRow.Holds value row)
    (constHolds : ∀ c ∈ constants, value c.1 = c.2)
    (canonical : ∀ wire, value wire < KOALABEAR_P) :
    value pin.wiring.left = pin.word := by
  have witnesses := checked
  simp only [checkPin, Bool.and_eq_true, decide_eq_true_eq] at witnesses
  obtain ⟨⟨_, fixed, zero⟩, _⟩ := witnesses
  have constant := constHolds _ fixed
  exact (checked_preprocessing_target_equal checked addHolds (constHolds _ zero)
    (fun h => constant.trans h) canonical).trans constant

def check (rows : List AddRow) (constants : List Constant) (pins : List Pin)
    (approved : List Nat) : Bool :=
  decide (pins.map Pin.word = approved) && pins.all (checkPin rows constants)

theorem compiled_preprocessing_words {rows : List AddRow} {constants : List Constant}
    {pins : List Pin} {approved : List Nat} {value : Nat → Nat}
    (checked : check rows constants pins approved = true)
    (addHolds : ∀ row ∈ rows, AddRow.Holds value row)
    (constHolds : ∀ c ∈ constants, value c.1 = c.2)
    (canonical : ∀ wire, value wire < KOALABEAR_P) :
    pins.map (fun pin => value pin.wiring.left) = approved := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at checked
  rw [← checked.1]
  exact List.map_congr_left fun pin member =>
    checked_preprocessing_pin (List.all_eq_true.mp checked.2 pin member) addHolds constHolds canonical

theorem compiled_preprocessing_extension {rows : List AddRow} {constants : List Constant}
    {pins : List Pin} {approved : List Nat}
    {value : Fin 4 → Nat → Nat}
    (checked : check rows constants pins approved = true)
    (addHolds : ∀ coefficient row, row ∈ rows → AddRow.Holds (value coefficient) row)
    (constHolds : ∀ c ∈ constants, value 0 c.1 = c.2)
    (zeroTail : ∀ coefficient ≠ 0, ∀ pin ∈ pins,
      value coefficient pin.wiring.zero = 0 ∧ value coefficient pin.wiring.right = 0)
    (canonical : ∀ coefficient wire, value coefficient wire < KOALABEAR_P) :
    (pins.map (fun pin => value 0 pin.wiring.left) = approved) ∧
    ∀ coefficient ≠ 0, ∀ pin ∈ pins, value coefficient pin.wiring.left = 0 := by
  refine ⟨compiled_preprocessing_words checked (addHolds 0) constHolds (canonical 0), ?_⟩
  intro coefficient nonzero pin member
  obtain ⟨hz, hr⟩ := zeroTail coefficient nonzero pin member
  have allPins := (Bool.and_eq_true_iff.mp checked).2
  exact (checked_preprocessing_target_equal
    (List.all_eq_true.mp allPins pin member) (addHolds coefficient) hz (fun _ => hr)
    (canonical coefficient)).trans hr

/-- KoalaBear serializes each binary cap word in 32-bit Montgomery form. -/
def fromMontgomery (word : Nat) : Nat := (word * 1057030144) % KOALABEAR_P

theorem montgomery_cap_word (canonical : word < KOALABEAR_P) :
    fromMontgomery ((word * 2 ^ 32) % KOALABEAR_P) = word := by
  unfold fromMontgomery
  rw [Nat.mod_mul_mod, Nat.mul_assoc]
  rw [Nat.mul_mod]
  have reduction : (2 ^ 32 * 1057030144) % KOALABEAR_P = 1 := by decide
  rw [reduction, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt canonical]

private def decodeWords : List UInt8 → Option (List Nat)
  | [] => some []
  | b₀ :: b₁ :: b₂ :: b₃ :: tail => do
    let word := b₀.toNat + 256 * b₁.toNat + 65536 * b₂.toNat + 16777216 * b₃.toNat
    if word < KOALABEAR_P then
      return fromMontgomery word :: (← decodeWords tail)
    else none
  | _ => none

/-- This qualification's verifier artifact has a one-entry binary cap
    containing eight KoalaBear words. -/
def decodeCap (bytes : List UInt8) : Option (List Nat) := do
  let 1 :: tail := bytes | none
  let words ← decodeWords tail
  if words.length = 8 then some words else none

end FormalCash.PCD.FriPreprocessing
