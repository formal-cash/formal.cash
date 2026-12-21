import FormalCash.AirBridge.KoalaField

namespace FormalCash.PCD.FriAmounts

open FormalCash.AirBridge (KOALABEAR_P kb_mod_eq_of_lt)

/-- Interpret the monetary circuit's little-endian byte inputs. -/
def amount : List Nat → Nat
  | [] => 0
  | byte :: rest => byte + 256 * amount rest

/-- Byte equations of `sum_amounts`, from low byte to high byte.
    The terminal equation forces the outgoing carry to zero. -/
inductive SumRows : Nat → List Nat → List Nat → List Nat → Prop where
  | done : SumRows 0 [] [] []
  | row {carry next a b c : Nat} {left right result : List Nat}
      (leftByte : a < 256) (rightByte : b < 256) (resultByte : c < 256)
      (carryBit : carry < 2) (nextBit : next < 2)
      (equation : (a + b + carry) % KOALABEAR_P = (c + 256 * next) % KOALABEAR_P)
      (following : SumRows next left right result) :
      SumRows carry (a :: left) (b :: right) (c :: result)

theorem byte_sum_rows_exact {carry : Nat} {left right result : List Nat}
    (rows : SumRows carry left right result) :
    amount left + amount right + carry = amount result := by
  induction rows with
  | done => rfl
  | @row carry next a b c left right result ha hb hc hi ho eq _ ih =>
    have exactEq := kb_mod_eq_of_lt
      (by simp only [KOALABEAR_P]; omega : a + b + carry < KOALABEAR_P)
      (by simp only [KOALABEAR_P]; omega : c + 256 * next < KOALABEAR_P) eq
    simp only [amount]
    omega

theorem monetary_sum_conserves {left right result : List Nat}
    (rows : SumRows 0 left right result) : amount left + amount right = amount result := by
  simpa only [Nat.add_zero] using byte_sum_rows_exact rows

def bitValue : List Nat → Nat
  | [] => 0
  | bit :: rest => bit + 2 * bitValue rest

private theorem bitValue_lt {bits : List Nat} (boolean : ∀ bit ∈ bits, bit < 2) :
    bitValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    have low := boolean bit (by simp)
    have tail := ih (fun value member => boolean value (List.mem_cons_of_mem _ member))
    simp only [bitValue, List.length_cons, Nat.pow_succ]
    omega

/-- The builder reconstructs an input byte from eight boolean bits. The
    equality in the base field entails the integer range check. -/
theorem monetary_byte_range {bits : List Nat} {value : Nat}
    (width : bits.length = 8) (boolean : ∀ bit ∈ bits, bit < 2)
    (reconstruct : bitValue bits % KOALABEAR_P = value) : value < 256 := by
  have bound := bitValue_lt boolean
  rw [width] at bound
  rw [Nat.mod_eq_of_lt (by simp only [KOALABEAR_P]; omega)] at reconstruct
  omega

theorem monetary_opening_positive {bytes : List Nat} {inverse : Nat}
    (nonzero : (bytes.sum * inverse) % KOALABEAR_P = 1) : 0 < amount bytes := by
  have allZero : ∀ xs : List Nat, amount xs = 0 → xs.sum = 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons value rest ih =>
      intro empty
      have v : value = 0 := by simp only [amount] at empty; omega
      have tail : amount rest = 0 := by simp only [amount] at empty; omega
      simp only [List.sum_cons, v, ih tail, Nat.add_zero]
  by_cases z : amount bytes = 0
  · rw [allZero bytes z, Nat.zero_mul, Nat.zero_mod] at nonzero
    contradiction
  · omega

end FormalCash.PCD.FriAmounts
