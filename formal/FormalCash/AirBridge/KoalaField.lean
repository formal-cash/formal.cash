/-
  FormalCash/AirBridge/KoalaField.lean

  KoalaBear field element `Kb` (`val < KOALABEAR_P`), field arithmetic,
  boolean/trit constraint elimination via `koalabear_dvd_mul`, 4×16-bit limb
  recomposition `u64OfLimbs`, 8×8-bit & 16×8-bit byte recompositions, and
  non-wraparound `Nat` arithmetic lemmas (`u64AddNoOverflow`, `u64SubNonNeg`,
  `u64Conservation`, `u128MulAdd_eq`).
-/

import FormalCash.Spec.ZcashV7
import FormalCash.AirBridge.KoalaPrime

namespace FormalCash.AirBridge

theorem koalabear_p_eq_spec : KOALABEAR_P = FormalCash.Spec.KOALABEAR_P := rfl

/-! ### KoalaBear Field Element `Kb` -/

/-- Element of the KoalaBear prime field `F_P` (`P = 2130706433`). -/
structure Kb where
  val : Nat
  lt : val < KOALABEAR_P
  deriving DecidableEq, Repr

namespace Kb

def zero : Kb := ⟨0, by decide⟩
def one : Kb := ⟨1, by decide⟩
def two : Kb := ⟨2, by decide⟩

def ofNat (n : Nat) : Kb :=
  ⟨n % KOALABEAR_P, Nat.mod_lt n (by decide)⟩

def add (a b : Kb) : Kb := ofNat (a.val + b.val)
def sub (a b : Kb) : Kb := ofNat (a.val + KOALABEAR_P - b.val)
def mul (a b : Kb) : Kb := ofNat (a.val * b.val)
def neg (a : Kb) : Kb := if h0 : a.val = 0 then zero else ⟨KOALABEAR_P - a.val, by have := a.lt; omega⟩

instance : Inhabited Kb := ⟨zero⟩
instance : Add Kb := ⟨add⟩
instance : Sub Kb := ⟨sub⟩
instance : Mul Kb := ⟨mul⟩
instance : Neg Kb := ⟨neg⟩

theorem ext {a b : Kb} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

theorem val_zero : zero.val = 0 := rfl
theorem val_one : one.val = 1 := rfl
theorem val_two : two.val = 2 := rfl
theorem val_ofNat (n : Nat) : (ofNat n).val = n % KOALABEAR_P := rfl
theorem val_add (a b : Kb) : (a + b).val = (a.val + b.val) % KOALABEAR_P := rfl
theorem val_sub (a b : Kb) : (a - b).val = (a.val + KOALABEAR_P - b.val) % KOALABEAR_P := rfl
theorem val_mul (a b : Kb) : (a * b).val = (a.val * b.val) % KOALABEAR_P := rfl

end Kb

/-- Exact equality over `Nat` from congruence mod `KOALABEAR_P` when both sides `< KOALABEAR_P`. -/
theorem kb_mod_eq_of_lt {a b : Nat} (ha : a < KOALABEAR_P) (hb : b < KOALABEAR_P)
    (h : a % KOALABEAR_P = b % KOALABEAR_P) : a = b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- If `(a * b) % KOALABEAR_P = 0` for `a, b : Kb`, then `a = Kb.zero ∨ b = Kb.zero`. -/
theorem kb_mul_eq_zero {a b : Kb} (h : a * b = Kb.zero) : a = Kb.zero ∨ b = Kb.zero := by
  have hv : (a.val * b.val) % KOALABEAR_P = 0 := congrArg Kb.val h
  rcases koalabear_dvd_mul a.lt b.lt hv with ha | hb
  · exact Or.inl (Kb.ext ha)
  · exact Or.inr (Kb.ext hb)

/-- Boolean constraint `x * (x - 1) = 0` in `Kb` forces `x.val = 0 ∨ x.val = 1`. -/
theorem kb_is_bool {x : Kb} (h : x * (x - Kb.one) = Kb.zero) : x.val = 0 ∨ x.val = 1 := by
  rcases kb_mul_eq_zero h with hx | hx1
  · exact Or.inl (congrArg Kb.val hx)
  · have h1 := congrArg Kb.val hx1
    simp only [Kb.val_sub, Kb.val_one, Kb.val_zero] at h1
    have hlt := x.lt
    by_cases hz : x.val = 0
    · exact Or.inl hz
    · have hsub : x.val + KOALABEAR_P - 1 = KOALABEAR_P + (x.val - 1) := by omega
      rw [hsub, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : x.val - 1 < KOALABEAR_P)] at h1
      exact Or.inr (by omega)

/-- Trit constraint `x * (x - 1) * (x - 2) = 0` in `Kb` forces `x.val = 0 ∨ x.val = 1 ∨ x.val = 2`. -/
theorem kb_is_trit {x : Kb} (h : x * (x - Kb.one) * (x - Kb.two) = Kb.zero) :
    x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by
  rcases kb_mul_eq_zero h with h12 | h3
  · rcases kb_is_bool h12 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  · have h2 := congrArg Kb.val h3
    simp only [Kb.val_sub, Kb.val_two, Kb.val_zero] at h2
    have hlt := x.lt
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val ≥ 2) with hx0 | hx1 | hge
    · exact Or.inl hx0
    · exact Or.inr (Or.inl hx1)
    · have hsub : x.val + KOALABEAR_P - 2 = KOALABEAR_P + (x.val - 2) := by omega
      rw [hsub, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : x.val - 2 < KOALABEAR_P)] at h2
      exact Or.inr (Or.inr (by omega))

/-- Inverse witness `sum * invSum = 1 (mod P)` implies `sum % P ≠ 0`. -/
theorem kb_sum_nz_of_inv {sum invSum : Nat}
    (h : (sum * invSum) % KOALABEAR_P = 1) : sum % KOALABEAR_P ≠ 0 := by
  intro h0
  rw [Nat.mul_mod, h0, Nat.zero_mul] at h
  simp [KOALABEAR_P] at h

/-! ### 4 × 16-bit Limb Representation (`u64OfLimbs`) & Exact Arithmetic -/

/-- Four 16-bit little-endian limbs representing a 64-bit unsigned integer. -/
structure Limbs4 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  deriving DecidableEq, Repr

/-- `"range_u16"` bus invariant: every limb is strictly `< 65536`. -/
def Limbs4.isU16 (x : Limbs4) : Prop :=
  x.l0 < 65536 ∧ x.l1 < 65536 ∧ x.l2 < 65536 ∧ x.l3 < 65536

/-- Zero 4-limb value. -/
def Limbs4.zero : Limbs4 := ⟨0, 0, 0, 0⟩

theorem Limbs4.zero_isU16 : Limbs4.zero.isU16 := by
  simp [Limbs4.isU16, Limbs4.zero]

/-- Recompose 4 × 16-bit little-endian limbs into an exact `Nat`. -/
def u64OfLimbs (x : Limbs4) : Nat :=
  x.l0 + 65536 * x.l1 + 4294967296 * x.l2 + 281474976710656 * x.l3

theorem u64OfLimbs_zero : u64OfLimbs Limbs4.zero = 0 := rfl

theorem u64OfLimbs_lt {x : Limbs4} (hx : x.isU16) : u64OfLimbs x < 2 ^ 64 := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  unfold u64OfLimbs
  omega

theorem u64OfLimbs_pos_of_sum_nz {x : Limbs4} (hx : x.isU16)
    (hnz : (x.l0 + x.l1 + x.l2 + x.l3) % KOALABEAR_P ≠ 0) : u64OfLimbs x > 0 := by
  rcases hx with ⟨h0, h1, h2, h3⟩
  have hsum_lt : x.l0 + x.l1 + x.l2 + x.l3 < KOALABEAR_P := by
    simp only [KOALABEAR_P]; omega
  rw [Nat.mod_eq_of_lt hsum_lt] at hnz
  unfold u64OfLimbs
  omega

/--
  Exact `Nat` addition from 4 × 16-bit limb equations with boolean carries `c0, c1, c2 ∈ {0, 1}`
  and `initCarry ∈ {0, 1}` (zero KoalaBear modular wraparound).
-/
theorem u64AddNoOverflow
    {a b sum : Limbs4} {initCarry c0 c1 c2 : Nat}
    (ha : a.isU16) (hb : b.isU16) (hs : sum.isU16)
    (hinit : initCarry = 0 ∨ initCarry = 1)
    (hc0 : c0 = 0 ∨ c0 = 1) (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (hk0 : (a.l0 + b.l0 + initCarry) % KOALABEAR_P = (sum.l0 + 65536 * c0) % KOALABEAR_P)
    (hk1 : (a.l1 + b.l1 + c0) % KOALABEAR_P = (sum.l1 + 65536 * c1) % KOALABEAR_P)
    (hk2 : (a.l2 + b.l2 + c1) % KOALABEAR_P = (sum.l2 + 65536 * c2) % KOALABEAR_P)
    (hk3 : (a.l3 + b.l3 + c2) % KOALABEAR_P = sum.l3 % KOALABEAR_P) :
    u64OfLimbs a + u64OfLimbs b + initCarry = u64OfLimbs sum := by
  rcases ha with ⟨a0, a1, a2, a3⟩
  rcases hb with ⟨b0, b1, b2, b3⟩
  rcases hs with ⟨s0, s1, s2, s3⟩
  have e0 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hk0
  have e1 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hk1
  have e2 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hk2
  have e3 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hk3
  unfold u64OfLimbs
  omega

/-- Non-negative subtraction corollary: `a + diff + init = b` over exact `Nat` implies `a + init ≤ b`. -/
theorem u64SubNonNeg
    {a diff b : Limbs4} {initCarry c0 c1 c2 : Nat}
    (ha : a.isU16) (hd : diff.isU16) (hb : b.isU16)
    (hinit : initCarry = 0 ∨ initCarry = 1)
    (hc0 : c0 = 0 ∨ c0 = 1) (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (hk0 : (a.l0 + diff.l0 + initCarry) % KOALABEAR_P = (b.l0 + 65536 * c0) % KOALABEAR_P)
    (hk1 : (a.l1 + diff.l1 + c0) % KOALABEAR_P = (b.l1 + 65536 * c1) % KOALABEAR_P)
    (hk2 : (a.l2 + diff.l2 + c1) % KOALABEAR_P = (b.l2 + 65536 * c2) % KOALABEAR_P)
    (hk3 : (a.l3 + diff.l3 + c2) % KOALABEAR_P = b.l3 % KOALABEAR_P) :
    u64OfLimbs a + initCarry ≤ u64OfLimbs b ∧
    u64OfLimbs diff = u64OfLimbs b - u64OfLimbs a - initCarry := by
  have hadd := u64AddNoOverflow ha hd hb hinit hc0 hc1 hc2 hk0 hk1 hk2 hk3
  omega

/--
  Exact 2-in / 2-out + burn conservation over `Nat` (valid up to `2^65 - 2`, zero KoalaBear wraparound).
-/
theorem u64Conservation
    {in0 in1 out0 out1 burn sum : Limbs4}
    {ci0 ci1 ci2 ci3 co0 co1 co2 co3 : Nat}
    (hi0 : in0.isU16) (hi1 : in1.isU16)
    (ho0 : out0.isU16) (ho1 : out1.isU16)
    (hbu : burn.isU16) (hsm : sum.isU16)
    (hci0 : ci0 = 0 ∨ ci0 = 1) (hci1 : ci1 = 0 ∨ ci1 = 1)
    (hci2 : ci2 = 0 ∨ ci2 = 1) (hci3 : ci3 = 0 ∨ ci3 = 1)
    (hco0 : co0 = 0 ∨ co0 = 1 ∨ co0 = 2) (hco1 : co1 = 0 ∨ co1 = 1 ∨ co1 = 2)
    (hco2 : co2 = 0 ∨ co2 = 1 ∨ co2 = 2) (hco3 : co3 = 0 ∨ co3 = 1 ∨ co3 = 2)
    (htop : ci3 = co3)
    (hin_k0 : (in0.l0 + in1.l0) % KOALABEAR_P = (sum.l0 + 65536 * ci0) % KOALABEAR_P)
    (hin_k1 : (in0.l1 + in1.l1 + ci0) % KOALABEAR_P = (sum.l1 + 65536 * ci1) % KOALABEAR_P)
    (hin_k2 : (in0.l2 + in1.l2 + ci1) % KOALABEAR_P = (sum.l2 + 65536 * ci2) % KOALABEAR_P)
    (hin_k3 : (in0.l3 + in1.l3 + ci2) % KOALABEAR_P = (sum.l3 + 65536 * ci3) % KOALABEAR_P)
    (hout_k0 : (out0.l0 + out1.l0 + burn.l0) % KOALABEAR_P = (sum.l0 + 65536 * co0) % KOALABEAR_P)
    (hout_k1 : (out0.l1 + out1.l1 + burn.l1 + co0) % KOALABEAR_P = (sum.l1 + 65536 * co1) % KOALABEAR_P)
    (hout_k2 : (out0.l2 + out1.l2 + burn.l2 + co1) % KOALABEAR_P = (sum.l2 + 65536 * co2) % KOALABEAR_P)
    (hout_k3 : (out0.l3 + out1.l3 + burn.l3 + co2) % KOALABEAR_P = (sum.l3 + 65536 * co3) % KOALABEAR_P) :
    u64OfLimbs in0 + u64OfLimbs in1 =
      u64OfLimbs out0 + u64OfLimbs out1 + u64OfLimbs burn := by
  rcases hi0 with ⟨i00, i01, i02, i03⟩
  rcases hi1 with ⟨i10, i11, i12, i13⟩
  rcases ho0 with ⟨o00, o01, o02, o03⟩
  rcases ho1 with ⟨o10, o11, o12, o13⟩
  rcases hbu with ⟨b0, b1, b2, b3⟩
  rcases hsm with ⟨s0, s1, s2, s3⟩
  have ei0 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hin_k0
  have ei1 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hin_k1
  have ei2 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hin_k2
  have ei3 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hin_k3
  have eo0 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hout_k0
  have eo1 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hout_k1
  have eo2 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hout_k2
  have eo3 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) hout_k3
  unfold u64OfLimbs
  omega

/-! ### Base-256 Byte Limbs for 128-bit Linear Vesting Multiplication -/

/-- `send_u8_range` soundness: `x < 2^16` and `(256 * x) % P < 2^16` implies `x < 256`. -/
theorem u8Range_of_u16_scaled {x : Nat} (hx16 : x < 65536)
    (hscaled : (256 * x) % KOALABEAR_P < 65536) : x < 256 := by
  have hltP : 256 * x < KOALABEAR_P := by simp [KOALABEAR_P]; omega
  rw [Nat.mod_eq_of_lt hltP] at hscaled
  omega

private def fn8 (a : Fin 8 → Nat) (i : Nat) : Nat :=
  if h : i < 8 then a ⟨i, h⟩ else 0

private def fn16 (a : Fin 16 → Nat) (i : Nat) : Nat :=
  if h : i < 16 then a ⟨i, h⟩ else 0

/-- Recompose 8 little-endian byte limbs (`Fin 8 → Nat`) into a 64-bit `Nat`. -/
def u64OfBytes8 (b : Fin 8 → Nat) : Nat :=
  ((List.range 8).map (fun i => 256 ^ i * fn8 b i)).sum

/-- Recompose 16 little-endian byte limbs (`Fin 16 → Nat`) into a 128-bit `Nat`. -/
def u128OfBytes16 (p : Fin 16 → Nat) : Nat :=
  ((List.range 16).map (fun i => 256 ^ i * fn16 p i)).sum

theorem u64OfBytes8_eq_u64OfLimbs {b : Fin 8 → Nat} {l : Limbs4}
    (hb : ∀ i : Fin 8, b i < 256) (hl : l.isU16)
    (h0 : l.l0 % KOALABEAR_P = (b 0 + 256 * b 1) % KOALABEAR_P)
    (h1 : l.l1 % KOALABEAR_P = (b 2 + 256 * b 3) % KOALABEAR_P)
    (h2 : l.l2 % KOALABEAR_P = (b 4 + 256 * b 5) % KOALABEAR_P)
    (h3 : l.l3 % KOALABEAR_P = (b 6 + 256 * b 7) % KOALABEAR_P) :
    u64OfLimbs l = u64OfBytes8 b := by
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
  rcases hl with ⟨l0, l1, l2, l3⟩
  have e0 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) h0
  have e1 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) h1
  have e2 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) h2
  have e3 := kb_mod_eq_of_lt (by simp [KOALABEAR_P]; omega) (by simp [KOALABEAR_P]; omega) h3
  unfold u64OfLimbs u64OfBytes8 fn8
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceLT, ↓reduceDIte]
  change l.l0 + 65536 * l.l1 + 4294967296 * l.l2 + 281474976710656 * l.l3 =
    256 ^ 0 * b 0 + (256 ^ 1 * b 1 + (256 ^ 2 * b 2 + (256 ^ 3 * b 3 +
      (256 ^ 4 * b 4 + (256 ^ 5 * b 5 + (256 ^ 6 * b 6 + (256 ^ 7 * b 7 + 0)))))))
  omega

private theorem fn8_lt {a : Fin 8 → Nat} (ha : ∀ i, a i < 256) (i : Nat) : fn8 a i < 256 := by
  unfold fn8
  split
  · exact ha _
  · decide

/-- Convolution sum at byte position `k < 16` for 8×8-byte schoolbook multiplication. -/
def mulConvAt (a b : Fin 8 → Nat) (k : Nat) : Nat :=
  ((List.range 8).map (fun i =>
    if i ≤ k ∧ k - i < 8 then fn8 a i * fn8 b (k - i) else 0)).sum

private theorem mulConvAt_bound {a b : Fin 8 → Nat}
    (ha : ∀ i, a i < 256) (hb : ∀ i, b i < 256) (k : Nat) :
    mulConvAt a b k ≤ 8 * 255 * 255 := by
  unfold mulConvAt
  have hgen : ∀ (xs : List Nat),
      (xs.map (fun i => if i ≤ k ∧ k - i < 8 then fn8 a i * fn8 b (k - i) else 0)).sum ≤
        xs.length * (255 * 255) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      split
      · have hax := fn8_lt ha x
        have hbx := fn8_lt hb (k - x)
        have hmul : fn8 a x * fn8 b (k - x) ≤ 255 * 255 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      · omega
  have h8 := hgen (List.range 8)
  simp only [List.length_range] at h8
  omega

private theorem mul_list_sum (c : Nat) (xs : List Nat) :
    c * xs.sum = (xs.map (fun x => c * x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, Nat.mul_add, ih]

private theorem list_sum_mul (xs : List Nat) (c : Nat) :
    xs.sum * c = (xs.map (fun x => x * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, Nat.add_mul, ih]

private theorem sum_range_swap (n m : Nat) (f : Nat → Nat → Nat) :
    ((List.range n).map (fun i => ((List.range m).map (fun j => f i j)).sum)).sum =
    ((List.range m).map (fun j => ((List.range n).map (fun i => f i j)).sum)).sum := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    clear f
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, ← ihm]
      simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    clear ih
    induction m with
    | zero => simp
    | succ m ihm =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero] at ihm ⊢
      omega

private theorem range_split_add (a b : Nat) :
    List.range (a + b) = List.range a ++ (List.range b).map (· + a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc]
    simp [Nat.add_comm b a]

private theorem list_sum_replicate_zero (n : Nat) : (List.replicate n 0).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem sum_shift_16 (i : Nat) (hi : i < 8) (f : Nat → Nat) :
    ((List.range 16).map (fun k => if i ≤ k ∧ k - i < 8 then f k else 0)).sum =
    ((List.range 8).map (fun j => f (i + j))).sum := by
  have h16 : List.range 16 = List.range (i + 8) ++ (List.range (16 - (i + 8))).map (· + (i + 8)) := by
    have h := range_split_add (i + 8) (16 - (i + 8))
    have hsum : i + 8 + (16 - (i + 8)) = 16 := by omega
    rwa [hsum] at h
  rw [h16, List.map_append, List.sum_append]
  have hhigh : ((List.range (16 - (i + 8))).map (· + (i + 8))).map
      (fun k => if i ≤ k ∧ k - i < 8 then f k else 0) = List.replicate (16 - (i + 8)) 0 := by
    rw [List.map_map]
    clear h16
    induction (16 - (i + 8)) with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ihm, List.replicate_succ]
      have hnot : ¬ (i ≤ m + (i + 8) ∧ m + (i + 8) - i < 8) := by omega
      simp [Function.comp, hnot]
      clear ihm hnot
      induction m with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, ihk]
  rw [hhigh, list_sum_replicate_zero, Nat.add_zero]
  rw [range_split_add i 8, List.map_append, List.sum_append]
  have hlow : (List.range i).map (fun k => if i ≤ k ∧ k - i < 8 then f k else 0) = List.replicate i 0 := by
    clear h16 hhigh
    suffices ∀ m, m ≤ i → (List.range m).map (fun k => if i ≤ k ∧ k - i < 8 then f k else 0) =
        List.replicate m 0 from this i (Nat.le_refl i)
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ihm (by omega),
        List.replicate_succ]
      have hnot : ¬ (i ≤ m ∧ m - i < 8) := by omega
      simp [hnot]
      clear ihm hm hnot
      induction m with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, ihk]
  rw [hlow, list_sum_replicate_zero, Nat.zero_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj8 : j < 8 := List.mem_range.mp hj
  have hcond : i ≤ j + i ∧ j + i - i < 8 := by omega
  simp only [Function.comp]
  rw [ite_eq_left hcond, Nat.add_comm j i]

private theorem mulConvAt_weighted_sum (a b : Fin 8 → Nat) :
    ((List.range 16).map (fun k => 256 ^ k * mulConvAt a b k)).sum =
      u64OfBytes8 a * u64OfBytes8 b := by
  have hconv : ((List.range 16).map (fun k => 256 ^ k * mulConvAt a b k)).sum =
      ((List.range 16).map (fun k => ((List.range 8).map (fun i =>
        if i ≤ k ∧ k - i < 8 then 256 ^ k * (fn8 a i * fn8 b (k - i)) else 0)).sum)).sum := by
    congr 1
    apply List.map_congr_left
    intro k _
    unfold mulConvAt
    rw [mul_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp]
    split <;> simp
  rw [hconv, sum_range_swap]
  have ha_eq : u64OfBytes8 a = ((List.range 8).map (fun i => 256 ^ i * fn8 a i)).sum := rfl
  have hb_eq : u64OfBytes8 b = ((List.range 8).map (fun j => 256 ^ j * fn8 b j)).sum := rfl
  rw [ha_eq, hb_eq, list_sum_mul, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have hi8 : i < 8 := List.mem_range.mp hi
  dsimp only [Function.comp]
  rw [mul_list_sum, List.map_map]
  have hshift := sum_shift_16 i hi8 (fun k => 256 ^ k * (fn8 a i * fn8 b (k - i)))
  rw [hshift]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have hsub : i + j - i = j := by omega
  dsimp only [Function.comp]
  rw [hsub, Nat.pow_add]
  have hpow : 256 ^ i * 256 ^ j * (fn8 a i * fn8 b j) =
      256 ^ i * fn8 a i * (256 ^ j * fn8 b j) := by
    rw [Nat.mul_assoc (256 ^ i), Nat.mul_left_comm (256 ^ j) (fn8 a i) (fn8 b j),
      ← Nat.mul_assoc (256 ^ i) (fn8 a i)]
  exact hpow

private def carryIn (carries : Fin 15 → Nat) (k : Nat) : Nat :=
  if h : 0 < k ∧ k ≤ 15 then carries ⟨k - 1, by omega⟩ else 0

private theorem fn16_lt {a : Fin 16 → Nat} (ha : ∀ i, a i < 256) (i : Nat) : fn16 a i < 256 := by
  unfold fn16; split; exact ha _; decide

private theorem carryIn_lt {c : Fin 15 → Nat} (hc : ∀ i, c i < 65536) (k : Nat) : carryIn c k < 65536 := by
  unfold carryIn; split; exact hc _; decide

theorem u128MulAdd_eq
    {a b r : Fin 8 → Nat} {prod : Fin 16 → Nat} {carries : Fin 15 → Nat}
    (ha : ∀ i, a i < 256) (hb : ∀ i, b i < 256) (hr : ∀ i, r i < 256)
    (hp : ∀ i, prod i < 256) (hc : ∀ i, carries i < 65536)
    (heq : ∀ k : Fin 16,
      (mulConvAt a b k.val +
        (if hk8 : k.val < 8 then r ⟨k.val, hk8⟩ else 0) +
        (if hk0 : k.val > 0 then carries ⟨k.val - 1, by omega⟩ else 0)) % KOALABEAR_P =
      (prod k + (if hk15 : k.val < 15 then 256 * carries ⟨k.val, hk15⟩ else 0)) % KOALABEAR_P) :
    u64OfBytes8 a * u64OfBytes8 b + u64OfBytes8 r = u128OfBytes16 prod := by
  have hstep : ∀ k, k < 16 →
      mulConvAt a b k + fn8 r k + carryIn carries k =
      fn16 prod k + 256 * carryIn carries (k + 1) := by
    intro k hk
    have h0 := heq ⟨k, hk⟩
    have hconv := mulConvAt_bound ha hb k
    have hrk := fn8_lt hr k; have hck := carryIn_lt hc k
    have hpk := fn16_lt hp k; have hck1 := carryIn_lt hc (k + 1)
    have hr_eq : (if hk8 : k < 8 then r ⟨k, hk8⟩ else 0) = fn8 r k := rfl
    have hcin_eq : (if hk0 : k > 0 then carries ⟨k - 1, by omega⟩ else 0) = carryIn carries k := by
      unfold carryIn
      split <;> split <;> first | rfl | omega
    have hcout_eq : (if hk15 : k < 15 then 256 * carries ⟨k, hk15⟩ else 0) = 256 * carryIn carries (k + 1) := by
      unfold carryIn
      split <;> split
      · exact congrArg (fun idx => 256 * carries idx) (Fin.ext (by simp))
      · omega
      · omega
      · simp
    have hpk_eq : prod ⟨k, hk⟩ = fn16 prod k := by simp [fn16, hk]
    rw [hr_eq, hcin_eq, hcout_eq, hpk_eq] at h0
    exact kb_mod_eq_of_lt (by simp only [KOALABEAR_P]; omega) (by simp only [KOALABEAR_P]; omega) h0
  have hweighted : ∀ k, k ≤ 16 →
      ((List.range k).map (fun j => 256 ^ j * (mulConvAt a b j + fn8 r j))).sum =
      ((List.range k).map (fun j => 256 ^ j * fn16 prod j)).sum +
      256 ^ k * carryIn carries k := by
    intro k hk
    induction k with
    | zero => simp [carryIn]
    | succ k ih =>
      have hk16 : k < 16 := by omega
      have ih' := ih (by omega)
      have hst := congrArg (fun t => 256 ^ k * t) (hstep k hk16)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hst
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.mul_add (256 ^ k) (mulConvAt a b k) (fn8 r k), Nat.pow_succ 256 k, Nat.mul_assoc (256 ^ k) 256]
      omega
  have h16 := hweighted 16 (Nat.le_refl 16)
  have hc16 : carryIn carries 16 = 0 := by simp [carryIn]
  rw [hc16, Nat.mul_zero, Nat.add_zero] at h16
  have hsplit : ((List.range 16).map (fun j => 256 ^ j * (mulConvAt a b j + fn8 r j))).sum =
      ((List.range 16).map (fun j => 256 ^ j * mulConvAt a b j)).sum +
      ((List.range 16).map (fun j => 256 ^ j * fn8 r j)).sum := by
    clear h16 hstep hweighted
    induction (List.range 16) with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Nat.mul_add]; omega
  rw [hsplit, mulConvAt_weighted_sum] at h16
  have hr_sum : ((List.range 16).map (fun j => 256 ^ j * fn8 r j)).sum = u64OfBytes8 r := by
    rw [range_split_add 8 8, List.map_append, List.sum_append]
    have hhi : ((List.range 8).map (· + 8)).map (fun j => 256 ^ j * fn8 r j) = List.replicate 8 0 := by
      have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
      rw [h8]; simp [fn8, List.replicate]
    rw [hhi, list_sum_replicate_zero, Nat.add_zero]; rfl
  rw [hr_sum] at h16
  exact h16

end FormalCash.AirBridge
