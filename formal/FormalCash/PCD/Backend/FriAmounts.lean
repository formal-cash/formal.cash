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

end FormalCash.PCD.FriAmounts
