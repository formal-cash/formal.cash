/-
  FormalCash/AirBridge/BoundaryEquiv.lean

  Phase 6.3: Aeneas-style functional translation of `crates/fc-boundary/src/lib.rs`
  (`valid_carrier_output`, `extract_unique_opret`, `pack_koala_root`, `unpack_koala_root`,
  `bytes_lt`, `is_sorted_unique`, `verify_merkle_proof`) preserving exact index loops,
  bounds checks, and `Option`/`Bool` control flow, with formal equivalence proofs against
  `FormalCash.Spec.ZcashV7` (zero `sorry`, standard axioms only).
-/

import FormalCash.Spec.ZcashV7

namespace FormalCash.AirBridge

open FormalCash
open FormalCash.Spec

/-! ### 1. `valid_carrier_output` (`fc-boundary/src/lib.rs` L451-459) -/

/-- Exact Aeneas-style translation of `fc_boundary::valid_carrier_output`. -/
def boundaryValidCarrierOutput (out : ZcashOutput) : Bool :=
  match out.kind with
  | .transparent .pqBonsai _ => true
  | _ => false

theorem boundary_valid_carrier_output_equiv (out : ZcashOutput) :
    boundaryValidCarrierOutput out = isValidCarrierOutput out ∧
    (boundaryValidCarrierOutput out = true ↔ validCarrierOutput out) :=
  ⟨rfl, (validCarrierOutput_iff out).symm⟩

/-! ### 2. `extract_unique_opret` (`fc-boundary/src/lib.rs` L469-493) -/

/-- Byte-copy loop `j = 0..32` (`arr[j] = data[j]`). -/
private def copy32Loop (data : List UInt8) (j : Nat) (acc : List UInt8) : List UInt8 :=
  if _ : j < 32 then
    copy32Loop data (j + 1) (acc ++ [data.getD j 0])
  else
    acc
termination_by 32 - j

private theorem copy32Loop_take (data : List UInt8) (hlen : data.length = 32)
    (j : Nat) (hj : j ≤ 32) :
    copy32Loop data j (data.take j) = data := by
  rw [copy32Loop.eq_1]
  split
  · rename_i hjlt
    have hget : data.getD j 0 = data[j]'(by omega) := by
      simp [List.getD, List.getElem?_eq_getElem (by omega : j < data.length)]
    rw [hget, ← List.take_succ_eq_append_getElem (by omega : j < data.length)]
    exact copy32Loop_take data hlen (j + 1) (by omega)
  · have hj32 : j = 32 := by omega
    subst hj32
    exact List.take_of_length_le (by omega)
termination_by 32 - j

/-- Exact `while i < outputs.len()` loop translating `fc_boundary::extract_unique_opret`. -/
def extractOpretLoop (outputs : List ZcashOutput) (i : Nat) (found : Option Hash32) :
    Option Hash32 :=
  if h : i < outputs.length then
    match (outputs[i]'h).kind with
    | .opReturn data =>
      match found with
      | some _ => none
      | none =>
        if data.length != 32 then none
        else extractOpretLoop outputs (i + 1) (some ⟨copy32Loop data 0 []⟩)
    | .transparent _ _ =>
      extractOpretLoop outputs (i + 1) found
  else
    found
termination_by outputs.length - i

/-- Exact Aeneas-style translation of `fc_boundary::extract_unique_opret`. -/
def boundaryExtractUniqueOpret (outputs : List ZcashOutput) : Option Hash32 :=
  extractOpretLoop outputs 0 none

private theorem extractOpretLoop_cons_succ (x : ZcashOutput) (xs : List ZcashOutput)
    (i : Nat) (found : Option Hash32) :
    extractOpretLoop (x :: xs) (i + 1) found = extractOpretLoop xs i found := by
  by_cases hi : i < xs.length
  · have hi1 : i + 1 < (x :: xs).length := by simp; exact hi
    conv => lhs; rw [extractOpretLoop.eq_1]; simp only [hi1, ↓reduceDIte, List.getElem_cons_succ]
    conv => rhs; rw [extractOpretLoop.eq_1]; simp only [hi, ↓reduceDIte]
    cases (xs[i]'hi).kind with
    | opReturn data =>
      cases found with
      | some _ => rfl
      | none =>
        dsimp only
        split
        · rfl
        · exact extractOpretLoop_cons_succ x xs (i + 1) _
    | transparent _ _ =>
      exact extractOpretLoop_cons_succ x xs (i + 1) found
  · have hnot : ¬ (i + 1 < (x :: xs).length) := by simp only [List.length_cons]; omega
    conv =>
      lhs
      rw [extractOpretLoop.eq_1, dite_eq_right hnot]
    conv =>
      rhs
      rw [extractOpretLoop.eq_1, dite_eq_right hi]
termination_by xs.length - i

private theorem extractOpretLoop_zero_found_some (xs : List ZcashOutput) (h0 : Hash32) :
    extractOpretLoop xs 0 (some h0) =
      if (opReturnPayloads xs).isEmpty then some h0 else none := by
  induction xs with
  | nil => simp [extractOpretLoop, opReturnPayloads]
  | cons x xs ih =>
    rw [extractOpretLoop.eq_1]
    simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    cases hx : x.kind with
    | opReturn data =>
      simp [opReturnPayloads, hx]
    | transparent ck v =>
      dsimp only
      rw [extractOpretLoop_cons_succ, ih]
      simp [opReturnPayloads, hx]

/-- `boundaryExtractUniqueOpret` matches `extractUniqueOpret` on every transaction output list. -/
theorem boundary_extract_unique_opret_equiv (outputs : List ZcashOutput) :
    boundaryExtractUniqueOpret outputs = extractUniqueOpret outputs := by
  unfold boundaryExtractUniqueOpret
  induction outputs with
  | nil => simp [extractOpretLoop, extractUniqueOpret, opReturnPayloads]
  | cons x xs ih =>
    rw [extractOpretLoop.eq_1]
    simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    cases hx : x.kind with
    | transparent ck v =>
      dsimp only
      rw [extractOpretLoop_cons_succ, ih]
      simp [extractUniqueOpret, opReturnPayloads, hx]
    | opReturn data =>
      dsimp only
      by_cases hlen : data.length = 32
      · have hne : (data.length != 32) = false := by simp [hlen]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, extractOpretLoop_cons_succ,
          extractOpretLoop_zero_found_some]
        rw [show ([] : List UInt8) = data.take 0 from rfl,
          copy32Loop_take data hlen 0 (Nat.zero_le 32)]
        unfold extractUniqueOpret
        have hopCons : opReturnPayloads (x :: xs) = data :: opReturnPayloads xs := by
          simp [opReturnPayloads, hx]
        rw [hopCons]
        cases hop : opReturnPayloads xs with
        | nil => simp [Hash32.ofBytes?, hlen]
        | cons _ _ => simp
      · have hne : (data.length != 32) = true := by simp [hlen]
        rw [hne]
        simp only [↓reduceIte]
        unfold extractUniqueOpret
        have hopCons : opReturnPayloads (x :: xs) = data :: opReturnPayloads xs := by
          simp [opReturnPayloads, hx]
        rw [hopCons]
        cases hop : opReturnPayloads xs with
        | nil => simp [Hash32.ofBytes?, hlen]
        | cons _ _ => simp

/-! ### 3. `pack_koala_root` & `unpack_koala_root` (`fc-boundary/src/lib.rs` L536-589) -/

/-- Exact `while i < 8` loop checking `limbs[i] < KOALABEAR_P`. -/
def isCanonicalLoop (limbs : List UInt32) (i : Nat) : Bool :=
  if _ : i < 8 then
    if (limbs.getD i 0).toNat ≥ KOALABEAR_P then false else isCanonicalLoop limbs (i + 1)
  else
    true
termination_by 8 - i

/-- Exact `while i < 8` byte-packing loop for `pack_koala_root`. -/
def packKoalaLoop (limbs : List UInt32) (i : Nat) (acc : List UInt8) : List UInt8 :=
  if _ : i < 8 then
    packKoalaLoop limbs (i + 1) (acc ++ u32LeBytes (limbs.getD i 0))
  else
    acc
termination_by 8 - i

/-- Exact Aeneas-style translation of `fc_boundary::pack_koala_root`. -/
def boundaryPackKoalaRoot (r : KoalaRoot) : Option Hash32 :=
  if r.limbs.length == 8 && isCanonicalLoop r.limbs 0 then
    some ⟨packKoalaLoop r.limbs 0 []⟩
  else
    none

/-- Exact `while i < 8` decoding loop for `unpack_koala_root`. -/
def unpackKoalaLoop (bytes : List UInt8) (i : Nat) (acc : List UInt32) : Option KoalaRoot :=
  if _ : i < 8 then
    let base := i * 4
    let limb := decodeU32Le
      (bytes.getD base 0) (bytes.getD (base + 1) 0)
      (bytes.getD (base + 2) 0) (bytes.getD (base + 3) 0)
    if limb.toNat ≥ KOALABEAR_P then none
    else unpackKoalaLoop bytes (i + 1) (acc ++ [limb])
  else
    some ⟨acc⟩
termination_by 8 - i

/-- Exact Aeneas-style translation of `fc_boundary::unpack_koala_root`. -/
def boundaryUnpackKoalaRoot (h : Hash32) : Option KoalaRoot :=
  if h.bytes.length == 32 then unpackKoalaLoop h.bytes 0 [] else none

private theorem if_ge_false_eq_and (a b : Nat) (c : Bool) :
    (if a ≥ b then false else c) = (decide (a < b) && c) := by
  by_cases h : a < b
  · have hnge : ¬ (a ≥ b) := by omega
    simp [h, hnge]
  · have hge : a ≥ b := by omega
    simp [h, hge]

private theorem isCanonicalLoop_step (limbs : List UInt32) (i : Nat) (hi : i < 8) :
    isCanonicalLoop limbs i =
      (decide ((limbs.getD i 0).toNat < KOALABEAR_P) && isCanonicalLoop limbs (i + 1)) := by
  rw [isCanonicalLoop.eq_1, dite_eq_left hi]
  exact if_ge_false_eq_and ..

private theorem isCanonicalLoop_8 (limbs : List UInt32) : isCanonicalLoop limbs 8 = true := by
  rw [isCanonicalLoop.eq_1, dite_eq_right (by omega)]

private theorem packKoalaLoop_step (limbs : List UInt32) (i : Nat) (hi : i < 8) (acc : List UInt8) :
    packKoalaLoop limbs i acc =
      packKoalaLoop limbs (i + 1) (acc ++ u32LeBytes (limbs.getD i 0)) := by
  rw [packKoalaLoop.eq_1, dite_eq_left hi]

private theorem packKoalaLoop_8 (limbs : List UInt32) (acc : List UInt8) :
    packKoalaLoop limbs 8 acc = acc := by
  rw [packKoalaLoop.eq_1, dite_eq_right (by omega)]

theorem boundary_pack_koala_root_equiv (r : KoalaRoot) :
    boundaryPackKoalaRoot r = packKoalaRoot r := by
  rcases r with ⟨limbs⟩
  unfold boundaryPackKoalaRoot packKoalaRoot
  rcases limbs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    try simp [List.length]
  cases rest with
  | cons _ _ => simp
  | nil =>
    rw [isCanonicalLoop_step _ 0 (by decide), isCanonicalLoop_step _ 1 (by decide),
      isCanonicalLoop_step _ 2 (by decide), isCanonicalLoop_step _ 3 (by decide),
      isCanonicalLoop_step _ 4 (by decide), isCanonicalLoop_step _ 5 (by decide),
      isCanonicalLoop_step _ 6 (by decide), isCanonicalLoop_step _ 7 (by decide),
      isCanonicalLoop_8]
    rw [packKoalaLoop_step _ 0 (by decide), packKoalaLoop_step _ 1 (by decide),
      packKoalaLoop_step _ 2 (by decide), packKoalaLoop_step _ 3 (by decide),
      packKoalaLoop_step _ 4 (by decide), packKoalaLoop_step _ 5 (by decide),
      packKoalaLoop_step _ 6 (by decide), packKoalaLoop_step _ 7 (by decide),
      packKoalaLoop_8]
    simp

private theorem unpackKoalaLoop_step (bs : List UInt8) (i : Nat) (hi : i < 8) (acc : List UInt32) :
    unpackKoalaLoop bs i acc =
      let base := i * 4
      let limb := decodeU32Le (bs.getD base 0) (bs.getD (base + 1) 0)
        (bs.getD (base + 2) 0) (bs.getD (base + 3) 0)
      if limb.toNat < KOALABEAR_P then unpackKoalaLoop bs (i + 1) (acc ++ [limb]) else none := by
  rw [unpackKoalaLoop.eq_1, dite_eq_left hi]
  dsimp only
  by_cases hlt : (decodeU32Le (bs.getD (i * 4) 0) (bs.getD (i * 4 + 1) 0)
      (bs.getD (i * 4 + 2) 0) (bs.getD (i * 4 + 3) 0)).toNat < KOALABEAR_P
  · have hnge : ¬ ((decodeU32Le (bs.getD (i * 4) 0) (bs.getD (i * 4 + 1) 0)
        (bs.getD (i * 4 + 2) 0) (bs.getD (i * 4 + 3) 0)).toNat ≥ KOALABEAR_P) := by omega
    simp only [hnge, hlt, ↓reduceIte]
  · have hge : (decodeU32Le (bs.getD (i * 4) 0) (bs.getD (i * 4 + 1) 0)
        (bs.getD (i * 4 + 2) 0) (bs.getD (i * 4 + 3) 0)).toNat ≥ KOALABEAR_P := by omega
    simp only [hge, hlt, ↓reduceIte]

private theorem unpackKoalaLoop_8 (bs : List UInt8) (acc : List UInt32) :
    unpackKoalaLoop bs 8 acc = some ⟨acc⟩ := by
  rw [unpackKoalaLoop.eq_1, dite_eq_right (by omega)]

private theorem unpack_match_32 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) :
    boundaryUnpackKoalaRoot ⟨[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]⟩ =
    unpackKoalaRoot ⟨[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]⟩ := by
  unfold boundaryUnpackKoalaRoot unpackKoalaRoot
  simp only [List.length_cons, List.length_nil, BEq.rfl, ↓reduceIte,
    List.all_cons, List.all_nil, Bool.and_true]
  rw [unpackKoalaLoop_step _ 0 (by decide)]
  by_cases h0 : (decodeU32Le b0 b1 b2 b3).toNat < KOALABEAR_P
  · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Nat.reduceMul, Nat.reduceAdd, h0, ↓reduceIte, List.nil_append, decide_true, Bool.true_and]
    rw [unpackKoalaLoop_step _ 1 (by decide)]
    by_cases h1 : (decodeU32Le b4 b5 b6 b7).toNat < KOALABEAR_P
    · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        Nat.reduceMul, Nat.reduceAdd, h1, ↓reduceIte, List.cons_append,
        List.nil_append, decide_true, Bool.true_and]
      rw [unpackKoalaLoop_step _ 2 (by decide)]
      by_cases h2 : (decodeU32Le b8 b9 b10 b11).toNat < KOALABEAR_P
      · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          Nat.reduceMul, Nat.reduceAdd, h2, ↓reduceIte, List.cons_append,
          List.nil_append, decide_true, Bool.true_and]
        rw [unpackKoalaLoop_step _ 3 (by decide)]
        by_cases h3 : (decodeU32Le b12 b13 b14 b15).toNat < KOALABEAR_P
        · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Nat.reduceMul, Nat.reduceAdd, h3, ↓reduceIte, List.cons_append,
            List.nil_append, decide_true, Bool.true_and]
          rw [unpackKoalaLoop_step _ 4 (by decide)]
          by_cases h4 : (decodeU32Le b16 b17 b18 b19).toNat < KOALABEAR_P
          · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              Nat.reduceMul, Nat.reduceAdd, h4, ↓reduceIte, List.cons_append,
              List.nil_append, decide_true, Bool.true_and]
            rw [unpackKoalaLoop_step _ 5 (by decide)]
            by_cases h5 : (decodeU32Le b20 b21 b22 b23).toNat < KOALABEAR_P
            · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                Nat.reduceMul, Nat.reduceAdd, h5, ↓reduceIte, List.cons_append,
                List.nil_append, decide_true, Bool.true_and]
              rw [unpackKoalaLoop_step _ 6 (by decide)]
              by_cases h6 : (decodeU32Le b24 b25 b26 b27).toNat < KOALABEAR_P
              · simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                  Nat.reduceMul, Nat.reduceAdd, h6, ↓reduceIte, List.cons_append,
                  List.nil_append, decide_true, Bool.true_and]
                rw [unpackKoalaLoop_step _ 7 (by decide)]
                by_cases h7 : (decodeU32Le b28 b29 b30 b31).toNat < KOALABEAR_P
                · simp [List.getD, h7, unpackKoalaLoop_8]
                · simp [List.getD, h7]
              · simp [List.getD, h6]
            · simp [List.getD, h5]
          · simp [List.getD, h4]
        · simp [List.getD, h3]
      · simp [List.getD, h2]
    · simp [List.getD, h1]
  · simp [List.getD, h0]

private theorem unpackKoalaRoot_none_of_len_ne_32 {bs : List UInt8} (h : bs.length ≠ 32) :
    unpackKoalaRoot ⟨bs⟩ = none := by
  unfold unpackKoalaRoot
  dsimp only
  split
  · exfalso; apply h; rfl
  · rfl

theorem boundary_unpack_koala_root_equiv (h : Hash32) :
    boundaryUnpackKoalaRoot h = unpackKoalaRoot h := by
  rcases h with ⟨bs⟩
  by_cases hlen : bs.length = 32
  · rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
      _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
      _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
      _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try simp at hlen
    cases rest with
    | cons _ _ => simp at hlen
    | nil => exact unpack_match_32 ..
  · have hbeq : (bs.length == 32) = false := by simp [hlen]
    rw [show boundaryUnpackKoalaRoot ⟨bs⟩ = none from by simp [boundaryUnpackKoalaRoot, hbeq]]
    exact (unpackKoalaRoot_none_of_len_ne_32 hlen).symm

/-! ### 4. `bytes_lt` & `is_sorted_unique` (`fc-boundary/src/lib.rs` L603-627) -/

/-- Exact `while i < a.len() && i < b.len()` loop for `fc_boundary::bytes_lt`. -/
def bytesLtLoop (a b : List UInt8) (i : Nat) : Bool :=
  if h : i < a.length ∧ i < b.length then
    if a[i]'h.1 != b[i]'h.2 then decide ((a[i]'h.1).toNat < (b[i]'h.2).toNat)
    else bytesLtLoop a b (i + 1)
  else
    decide (a.length < b.length)
termination_by a.length - i

/-- Exact Aeneas-style translation of `fc_boundary::bytes_lt`. -/
def boundaryBytesLt (a b : List UInt8) : Bool :=
  bytesLtLoop a b 0

private theorem bytesLtLoop_cons_succ (a0 : UInt8) (as : List UInt8)
    (b0 : UInt8) (bs : List UInt8) (i : Nat) :
    bytesLtLoop (a0 :: as) (b0 :: bs) (i + 1) = bytesLtLoop as bs i := by
  by_cases h : i < as.length ∧ i < bs.length
  · have h1 : i + 1 < (a0 :: as).length ∧ i + 1 < (b0 :: bs).length := by simp; exact h
    conv => lhs; rw [bytesLtLoop.eq_1, dite_eq_left h1]; simp only [List.getElem_cons_succ]
    conv => rhs; rw [bytesLtLoop.eq_1, dite_eq_left h]
    congr 1
    exact bytesLtLoop_cons_succ a0 as b0 bs (i + 1)
  · have hnot : ¬ (i + 1 < (a0 :: as).length ∧ i + 1 < (b0 :: bs).length) := by
      simp only [List.length_cons]; omega
    conv =>
      lhs
      rw [bytesLtLoop.eq_1, dite_eq_right hnot]
    conv =>
      rhs
      rw [bytesLtLoop.eq_1, dite_eq_right h]
    simp [List.length_cons]
termination_by as.length - i

theorem boundary_bytes_lt_equiv (a b : List UInt8) :
    boundaryBytesLt a b = bytesLt a b := by
  unfold boundaryBytesLt
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [bytesLtLoop, bytesLt]
    | cons _ _ => simp [bytesLtLoop, bytesLt]
  | cons a0 as ih =>
    cases b with
    | nil => simp [bytesLtLoop, bytesLt]
    | cons b0 bs =>
      rw [bytesLtLoop.eq_1]
      simp only [List.length_cons, Nat.zero_lt_succ, and_self, ↓reduceDIte,
        List.getElem_cons_zero, bytesLt]
      by_cases heq : a0 = b0
      · subst heq
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, BEq.rfl]
        rw [bytesLtLoop_cons_succ, ih bs]
      · have hne : (a0 != b0) = true := bne_iff_ne.mpr heq
        have hbeq : (a0 == b0) = false := beq_false_of_ne heq
        simp [hne, hbeq]

/-- Exact `while i + 1 < entries.len()` loop for `fc_boundary::is_sorted_unique`. -/
def sortedUniqueLoop (entries : List MerkleEntry) (i : Nat) : Bool :=
  if h : i + 1 < entries.length then
    if !(boundaryBytesLt (entries[i]'(by omega)).assetId.bytes (entries[i + 1]'h).assetId.bytes) then
      false
    else
      sortedUniqueLoop entries (i + 1)
  else
    true
termination_by entries.length - i

/-- Exact Aeneas-style translation of `fc_boundary::is_sorted_unique`. -/
def boundaryIsSortedUnique (entries : List MerkleEntry) : Bool :=
  if entries.length ≤ 1 then true else sortedUniqueLoop entries 0

private theorem sortedUniqueLoop_cons_succ (e0 : MerkleEntry) (es : List MerkleEntry) (i : Nat) :
    sortedUniqueLoop (e0 :: es) (i + 1) = sortedUniqueLoop es i := by
  by_cases h : i + 1 < es.length
  · have h1 : i + 1 + 1 < (e0 :: es).length := by simp; exact h
    conv => lhs; rw [sortedUniqueLoop.eq_1, dite_eq_left h1]; simp only [List.getElem_cons_succ]
    conv => rhs; rw [sortedUniqueLoop.eq_1, dite_eq_left h]
    congr 1
    exact sortedUniqueLoop_cons_succ e0 es (i + 1)
  · have hnot : ¬ (i + 1 + 1 < (e0 :: es).length) := by simp only [List.length_cons]; omega
    conv =>
      lhs
      rw [sortedUniqueLoop.eq_1, dite_eq_right hnot]
    conv =>
      rhs
      rw [sortedUniqueLoop.eq_1, dite_eq_right h]
termination_by es.length - i

theorem boundary_is_sorted_unique_equiv (entries : List MerkleEntry) :
    boundaryIsSortedUnique entries = isSortedUnique entries := by
  unfold boundaryIsSortedUnique
  induction entries with
  | nil => simp [isSortedUnique]
  | cons e1 rest ih =>
    cases rest with
    | nil => simp [isSortedUnique]
    | cons e2 rs =>
      have hgt : ¬ ((e1 :: e2 :: rs).length ≤ 1) := by simp
      simp only [hgt, ↓reduceIte]
      rw [sortedUniqueLoop.eq_1]
      have hlt : 0 + 1 < (e1 :: e2 :: rs).length := by simp
      simp only [hlt, ↓reduceDIte, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ,
        boundary_bytes_lt_equiv, isSortedUnique]
      cases hltb : bytesLt e1.assetId.bytes e2.assetId.bytes
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        rw [show 1 = 0 + 1 from rfl, sortedUniqueLoop_cons_succ]
        cases rs with
        | nil => simp [sortedUniqueLoop, isSortedUnique]
        | cons e3 rs' =>
          have ih' := ih
          have hgt2 : ¬ ((e2 :: e3 :: rs').length ≤ 1) := by simp
          simp only [hgt2, ↓reduceIte] at ih'
          exact ih'

/-! ### 5. `verify_merkle_proof` (`fc-boundary/src/lib.rs` L712-729) -/

/-- Exact `while i < proof.len()` loop for `fc_boundary::verify_merkle_proof`. -/
def verifyMerkleLoop (eval : HashCall → Hash32) (proof : MerkleProof) (i : Nat) (cur : Hash32) :
    Hash32 :=
  if h : i < proof.length then
    let step := proof[i]'h
    let next := match step.1 with
      | .left => eval (.merkleNode step.2 cur)
      | .right => eval (.merkleNode cur step.2)
    verifyMerkleLoop eval proof (i + 1) next
  else
    cur
termination_by proof.length - i

/-- Exact Aeneas-style translation of `fc_boundary::verify_merkle_proof`. -/
def boundaryVerifyMerkleProof (eval : HashCall → Hash32) (root : Hash32)
    (entry : MerkleEntry) (proof : MerkleProof) : Bool :=
  let leaf := eval (.merkleLeaf entry.assetId entry.txDigest)
  verifyMerkleLoop eval proof 0 leaf == root

private theorem verifyMerkleLoop_cons_succ (eval : HashCall → Hash32)
    (s : MerkleSide × Hash32) (ps : MerkleProof) (i : Nat) (cur : Hash32) :
    verifyMerkleLoop eval (s :: ps) (i + 1) cur = verifyMerkleLoop eval ps i cur := by
  by_cases h : i < ps.length
  · have h1 : i + 1 < (s :: ps).length := by simp; exact h
    conv => lhs; rw [verifyMerkleLoop.eq_1]; simp only [h1, ↓reduceDIte, List.getElem_cons_succ]
    conv => rhs; rw [verifyMerkleLoop.eq_1]; simp only [h, ↓reduceDIte]
    exact verifyMerkleLoop_cons_succ eval s ps (i + 1) _
  · have hnot : ¬ (i + 1 < (s :: ps).length) := by simp only [List.length_cons]; omega
    conv =>
      lhs
      rw [verifyMerkleLoop.eq_1, dite_eq_right hnot]
    conv =>
      rhs
      rw [verifyMerkleLoop.eq_1, dite_eq_right h]
termination_by ps.length - i

theorem boundary_verify_merkle_proof_equiv (eval : HashCall → Hash32) (root : Hash32)
    (entry : MerkleEntry) (proof : MerkleProof) :
    boundaryVerifyMerkleProof eval root entry proof =
      verifyMerkleProof eval root entry proof := by
  unfold boundaryVerifyMerkleProof verifyMerkleProof
  suffices hgen : ∀ (ps : MerkleProof) (cur : Hash32),
      verifyMerkleLoop eval ps 0 cur =
        ps.foldl (fun acc step =>
          match step.1 with
          | .left => eval (.merkleNode step.2 acc)
          | .right => eval (.merkleNode acc step.2)) cur by
    dsimp only
    rw [hgen proof _]
    rfl
  intro ps
  induction ps with
  | nil => intro cur; simp [verifyMerkleLoop]
  | cons s ss ih =>
    intro cur
    rw [verifyMerkleLoop.eq_1]
    simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
      Nat.zero_add, List.foldl_cons]
    rw [verifyMerkleLoop_cons_succ, ih]

end FormalCash.AirBridge
