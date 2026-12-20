/-
  FormalCash/AirBridge/KoalaPrime.lean

  Self-contained O(log P) proof of primality for the KoalaBear prime
  `KOALABEAR_P = 2^31 - 2^24 + 1 = 2130706433` via Fermat's Little Theorem +
  Pocklington's criterion (base 3 witness `3^((P-1)/2) ≡ -1 (mod P)`).
-/

namespace FormalCash.AirBridge

/-- KoalaBear prime `P = 2^31 - 2^24 + 1 = 2130706433`. -/
def KOALABEAR_P : Nat := 2130706433

/-! ### Fast O(log P) Proof of KoalaBear Primality (Fermat + Pocklington) -/

private def powMod (base exp m fuel : Nat) : Nat :=
  match fuel with
  | 0 => 1 % m
  | fuel' + 1 =>
    if exp == 0 then 1 % m
    else
      let half := powMod base (exp / 2) m fuel'
      let sq := (half * half) % m
      if exp % 2 == 0 then sq else (sq * base) % m

private theorem powMod_eq (base exp m fuel : Nat) (hm : 1 < m) (hf : exp < 2 ^ fuel) :
    powMod base exp m fuel = (base ^ exp) % m := by
  induction fuel generalizing exp with
  | zero =>
    have hexp : exp = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hexp
    simp [powMod, Nat.mod_eq_of_lt hm]
  | succ fuel' ih =>
    unfold powMod
    by_cases hexp0 : exp = 0
    · subst hexp0
      simp [Nat.mod_eq_of_lt hm]
    · have hbeq0 : (exp == 0) = false := beq_false_of_ne hexp0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : exp / 2 < 2 ^ fuel' := by
        rw [Nat.pow_succ] at hf
        omega
      rw [ih (exp / 2) hhalf_lt]
      have hsq : (((base ^ (exp / 2)) % m) * ((base ^ (exp / 2)) % m)) % m =
          (base ^ (2 * (exp / 2))) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, show exp / 2 + exp / 2 = 2 * (exp / 2) by omega]
      by_cases heven : exp % 2 = 0
      · have h2 : 2 * (exp / 2) = exp := by omega
        simp only [heven, beq_self_eq_true, ↓reduceIte]
        rw [hsq, h2]
      · have hbeq2 : (exp % 2 == 0) = false := beq_false_of_ne heven
        have h2 : (2 * (exp / 2)).succ = exp := by omega
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
        rw [hsq, Nat.mod_mul_mod, ← Nat.pow_succ, h2]

private theorem powMod_pocklington_witness :
    powMod 3 1065353216 KOALABEAR_P 31 = 2130706432 := by
  decide

private def prodMod (q : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun x acc => (x * acc) % q) 1

private theorem prodMod_cons (q x : Nat) (xs : List Nat) :
    prodMod q (x :: xs) = (x * prodMod q xs) % q := rfl

private theorem prodMod_lt {q : Nat} (hq : 1 < q) (xs : List Nat) :
    prodMod q xs < q := by
  cases xs with
  | nil => simp [prodMod]; omega
  | cons x xs =>
    rw [prodMod_cons]
    exact Nat.mod_lt _ (by omega)

private theorem prodMod_map_mul (q a : Nat) (xs : List Nat) (hq : 1 < q) :
    prodMod q (xs.map (fun x => (a * x) % q)) = (a ^ xs.length * prodMod q xs) % q := by
  induction xs with
  | nil => simp [prodMod, Nat.mod_eq_of_lt hq]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, prodMod_cons]
    have hpow : a ^ (xs.length + 1) = a * a ^ xs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    calc ((a * x % q) * prodMod q (xs.map (fun x => (a * x) % q))) % q
        = ((a * x % q) * (a ^ xs.length * prodMod q xs % q)) % q := by rw [ih]
      _ = ((a * x) * (a ^ xs.length * prodMod q xs)) % q := by
            rw [← Nat.mul_mod]
      _ = (a * a ^ xs.length * (x * prodMod q xs)) % q := by
            congr 1; ac_rfl
      _ = (a * a ^ xs.length * (x * prodMod q xs % q)) % q := by
            rw [Nat.mul_mod (a * a ^ xs.length) (x * prodMod q xs % q) q, Nat.mod_mod, ← Nat.mul_mod]

private theorem prodMod_erase {q a : Nat} {xs : List Nat} (ha : a ∈ xs) :
    prodMod q xs = (a * prodMod q (xs.erase a)) % q := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hax : x = a
    · subst hax
      simp [List.erase_cons_head, prodMod_cons]
    · have hne : (x == a) = false := beq_false_of_ne hax
      have hmem : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem'
        · exact absurd rfl hax
        · exact hmem'
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, prodMod_cons]
      rw [ih hmem, Nat.mul_mod_mod, Nat.mul_left_comm, ← Nat.mul_mod_mod]

private theorem mem_of_nodup_subset_len_eq {xs ys : List Nat}
    (hnx : xs.Nodup) (hlen : xs.length = ys.length)
    (hsub : ∀ z ∈ xs, z ∈ ys) : ∀ z ∈ ys, z ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro _ hz; cases hz
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnx
    have hx_ys : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hlen' : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hx_ys]
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun h => by subst h; exact hnx.1 hz
      exact (List.mem_erase_of_ne hzx).mpr (hsub z (List.mem_cons_of_mem x hz))
    intro z hz
    by_cases hzx : z = x
    · subst hzx; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (ih hnx.2 hlen' hsub' z ((List.mem_erase_of_ne hzx).mpr hz))

private theorem prodMod_perm {q : Nat} {xs ys : List Nat}
    (hnx : xs.Nodup) (hny : ys.Nodup) (hlen : xs.length = ys.length)
    (hsub : ∀ z ∈ xs, z ∈ ys) : prodMod q xs = prodMod q ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnx
    have hx_ys : x ∈ ys := hsub x (List.mem_cons_self ..)
    rw [prodMod_cons, prodMod_erase hx_ys]
    have hlen' : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hx_ys]
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hzx : z ≠ x := fun h => by subst h; exact hnx.1 hz
      exact (List.mem_erase_of_ne hzx).mpr (hsub z (List.mem_cons_of_mem x hz))
    rw [ih hnx.2 (hny.erase x) hlen' hsub']

private theorem prodMod_coprime {q : Nat} (hq : 1 < q) {xs : List Nat}
    (hcop : ∀ z ∈ xs, Nat.Coprime z q) : Nat.Coprime (prodMod q xs) q := by
  induction xs with
  | nil => simp [prodMod]
  | cons x xs ih =>
    rw [prodMod_cons]
    have hx := hcop x (List.mem_cons_self ..)
    have hxs := ih (fun z hz => hcop z (List.mem_cons_of_mem x hz))
    have hmul : Nat.Coprime (x * prodMod q xs) q := Nat.Coprime.mul_left hx hxs
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hmul ⊢
    have hq0 : 0 < q := by omega
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hq0)]
    exact hmul

private theorem mod_sub_eq_zero_of_mod_eq {u v q : Nat} (hle : v ≤ u) (heq : u % q = v % q) :
    (u - v) % q = 0 := by
  have hu := Nat.div_add_mod u q
  have hv := Nat.div_add_mod v q
  have hq : u - v = q * (u / q - v / q) := by
    rw [Nat.mul_sub]
    omega
  rw [hq, Nat.mul_mod_right]

private theorem coprime_of_least_factor {q a : Nat}
    (hmin : ∀ d, 2 ≤ d → d < q → q % d ≠ 0)
    (ha0 : 0 < a) (haq : a < q) : Nat.Coprime a q := by
  rw [Nat.Coprime]
  by_cases hg : Nat.gcd a q = 1
  · exact hg
  · exfalso
    have hpos : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_left q ha0
    have hge2 : 2 ≤ Nat.gcd a q := by
      have hle : Nat.gcd a q ≤ a := Nat.gcd_le_left q ha0
      omega
    have hltq : Nat.gcd a q < q := Nat.lt_of_le_of_lt (Nat.gcd_le_left q ha0) haq
    have hdvd : Nat.gcd a q ∣ q := Nat.gcd_dvd_right a q
    exact hmin (Nat.gcd a q) hge2 hltq (Nat.mod_eq_zero_of_dvd hdvd)

private theorem nodup_map_on_list {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnodup : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)) hnodup.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hyf⟩
    have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hyf
    subst hxy
    exact hnodup.1 hy

private theorem fermat_little_least_factor {q a : Nat} (hq : 1 < q)
    (hmin : ∀ d, 2 ≤ d → d < q → q % d ≠ 0)
    (ha0 : 0 < a) (haq : a < q) :
    (a ^ (q - 1)) % q = 1 := by
  let xs : List Nat := (List.range (q - 1)).map (· + 1)
  let ys : List Nat := xs.map (fun x => (a * x) % q)
  have hxs_len : xs.length = q - 1 := by simp [xs]
  have hys_len : ys.length = q - 1 := by simp [ys, xs]
  have hxs_nodup : xs.Nodup :=
    nodup_map_on_list (fun _ _ _ _ h => by omega) List.nodup_range
  have hcop_a : Nat.Coprime a q := coprime_of_least_factor hmin ha0 haq
  have hys_nodup : ys.Nodup := by
    apply nodup_map_on_list _ hxs_nodup
    intro x hx y hy heq
    simp only [xs, List.mem_map, List.mem_range] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    by_cases hxy : x' + 1 ≤ y' + 1
    · have hmod : (a * ((y' + 1) - (x' + 1))) % q = 0 := by
        rw [Nat.mul_sub]
        exact mod_sub_eq_zero_of_mod_eq (Nat.mul_le_mul_left a hxy) heq.symm
      have hdvd : q ∣ a * (y' + 1 - (x' + 1)) := Nat.dvd_of_mod_eq_zero hmod
      have hdvd2 : q ∣ y' + 1 - (x' + 1) := Nat.Coprime.dvd_of_dvd_mul_left hcop_a.symm hdvd
      have hlt : y' + 1 - (x' + 1) < q := by omega
      have hz : y' + 1 - (x' + 1) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
    · have hle_yx : y' + 1 ≤ x' + 1 := by omega
      have hmod : (a * ((x' + 1) - (y' + 1))) % q = 0 := by
        rw [Nat.mul_sub]
        exact mod_sub_eq_zero_of_mod_eq (Nat.mul_le_mul_left a hle_yx) heq
      have hdvd : q ∣ a * (x' + 1 - (y' + 1)) := Nat.dvd_of_mod_eq_zero hmod
      have hdvd2 : q ∣ x' + 1 - (y' + 1) := Nat.Coprime.dvd_of_dvd_mul_left hcop_a.symm hdvd
      have hlt : x' + 1 - (y' + 1) < q := by omega
      have hz : x' + 1 - (y' + 1) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt
      omega
  have hys_sub : ∀ z ∈ ys, z ∈ xs := by
    intro z hz
    simp only [ys, xs, List.mem_map, List.mem_range] at hz ⊢
    rcases hz with ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    have hcop_x : Nat.Coprime (k + 1) q := coprime_of_least_factor hmin (by omega) (by omega)
    have hcop_prod : Nat.Coprime (a * (k + 1)) q := Nat.Coprime.mul_left hcop_a hcop_x
    have hnz : (a * (k + 1)) % q ≠ 0 := by
      intro h0
      have hd : q ∣ a * (k + 1) := Nat.dvd_of_mod_eq_zero h0
      have h1 : q = 1 := Nat.eq_one_of_dvd_one (hcop_prod.symm ▸ Nat.dvd_gcd (Nat.dvd_refl q) hd)
      omega
    have hlt : (a * (k + 1)) % q < q := Nat.mod_lt _ (by omega)
    exact ⟨(a * (k + 1)) % q - 1, by omega, by omega⟩
  have hxs_sub : ∀ z ∈ xs, z ∈ ys :=
    mem_of_nodup_subset_len_eq hys_nodup (by rw [hys_len, hxs_len]) hys_sub
  have hperm : prodMod q xs = prodMod q ys :=
    prodMod_perm hxs_nodup hys_nodup (by rw [hxs_len, hys_len]) hxs_sub
  have hmul : prodMod q xs = (a ^ (q - 1) * prodMod q xs) % q := by
    have h := prodMod_map_mul q a xs hq
    rw [hxs_len] at h
    calc prodMod q xs = prodMod q ys := hperm
      _ = (a ^ (q - 1) * prodMod q xs) % q := h
  have hcop_p : Nat.Coprime (prodMod q xs) q := by
    apply prodMod_coprime hq
    intro z hz
    simp only [xs, List.mem_map, List.mem_range] at hz
    rcases hz with ⟨k, hk, rfl⟩
    exact coprime_of_least_factor hmin (by omega) (by omega)
  have hpow_pos : 0 < a ^ (q - 1) := Nat.pow_pos ha0
  have hdvd : q ∣ (a ^ (q - 1) - 1) * prodMod q xs := by
    have hsub : (a ^ (q - 1) - 1) * prodMod q xs = a ^ (q - 1) * prodMod q xs - prodMod q xs := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hle : prodMod q xs ≤ a ^ (q - 1) * prodMod q xs :=
      Nat.le_mul_of_pos_left (prodMod q xs) hpow_pos
    have hmod_lt := prodMod_lt hq xs
    have hmod_eq : (a ^ (q - 1) * prodMod q xs - prodMod q xs) % q = 0 := by
      have h1 : prodMod q xs % q = (a ^ (q - 1) * prodMod q xs) % q := by
        rw [Nat.mod_eq_of_lt hmod_lt]; exact hmul
      exact mod_sub_eq_zero_of_mod_eq hle h1.symm
    rw [hsub]
    exact Nat.dvd_of_mod_eq_zero hmod_eq
  have hdvd1 : q ∣ a ^ (q - 1) - 1 := Nat.Coprime.dvd_of_dvd_mul_right hcop_p.symm hdvd
  have hmod1 : (a ^ (q - 1) - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd1
  have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt hq
  have hsub1 : a ^ (q - 1) = (a ^ (q - 1) - 1) + 1 := (Nat.sub_add_cancel hpow_pos).symm
  rw [hsub1, Nat.add_mod, hmod1, Nat.zero_add, Nat.mod_mod, h1mod]

private theorem pow_mod_eq_one_gcd {a q : Nat} (hq : 1 < q) :
    ∀ m n : Nat, (a ^ m) % q = 1 → (a ^ n) % q = 1 → (a ^ Nat.gcd m n) % q = 1 := by
  intro m n
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ hn; simpa using hn
  | H1 m n hm ih =>
    intro hm1 hn1
    have hr' : Nat.gcd (n % m) m = Nat.gcd m n := by
      calc Nat.gcd (n % m) m = Nat.gcd m (n % m) := Nat.gcd_comm _ _
        _ = Nat.gcd m n := by rw [Nat.gcd_comm, ← Nat.gcd_rec m n]
    rw [← hr']
    apply ih _ hm1
    have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have hpow : a ^ n = (a ^ m) ^ (n / m) * a ^ (n % m) := by
      calc a ^ n = a ^ (m * (n / m) + n % m) := by rw [← hdiv]
        _ = a ^ (m * (n / m)) * a ^ (n % m) := Nat.pow_add _ _ _
        _ = (a ^ m) ^ (n / m) * a ^ (n % m) := by rw [Nat.pow_mul]
    have hpow_k : (a ^ m) ^ (n / m) % q = 1 := by
      clear hdiv hpow ih hr'
      induction (n / m) with
      | zero => simp [Nat.mod_eq_of_lt hq]
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.mul_mod, hm1, ihk, Nat.one_mul, Nat.mod_eq_of_lt hq]
    have hmul := Nat.mul_mod ((a ^ m) ^ (n / m)) (a ^ (n % m)) q
    rw [hpow_k, Nat.one_mul, Nat.mod_mod] at hmul
    rw [← hpow] at hmul
    rw [hn1] at hmul
    exact hmul.symm

private theorem dvd_two_pow_cases (k m : Nat) (h : k ∣ 2 ^ (m + 1)) :
    k = 2 ^ (m + 1) ∨ k ∣ 2 ^ m := by
  induction m generalizing k with
  | zero =>
    have hle : k ≤ 2 := Nat.le_of_dvd (by decide) h
    have hk0 : k ≠ 0 := fun h0 => by subst h0; simp at h
    have h21 : 2 ^ (0 + 1) = 2 := rfl
    have h20 : 2 ^ 0 = 1 := rfl
    rw [h21, h20]
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · right; exact Nat.dvd_refl 1
    · left; rfl
  | succ m ih =>
    by_cases hev : k % 2 = 0
    · have hk2 : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
      rcases hk2 with ⟨k', rfl⟩
      have hdvd : 2 * k' ∣ 2 * 2 ^ (m + 1) := by
        simpa [Nat.pow_succ, Nat.mul_comm] using h
      have hk' : k' ∣ 2 ^ (m + 1) := Nat.dvd_of_mul_dvd_mul_left (by decide) hdvd
      rcases ih k' hk' with hk24 | hk'm
      · left; rw [hk24, Nat.mul_comm 2 (2 ^ (m + 1)), ← Nat.pow_succ]
      · right; rw [Nat.pow_succ, Nat.mul_comm 2 k']; exact Nat.mul_dvd_mul_right hk'm 2
    · have hcop : Nat.Coprime k 2 := by
        rw [Nat.Coprime]
        have hd1 : Nat.gcd k 2 ∣ 2 := Nat.gcd_dvd_right k 2
        have hd2 : Nat.gcd k 2 ∣ k := Nat.gcd_dvd_left k 2
        have hle : Nat.gcd k 2 ≤ 2 := Nat.le_of_dvd (by decide) hd1
        have hpos : 0 < Nat.gcd k 2 := Nat.gcd_pos_of_pos_right k (by decide)
        by_cases h2 : Nat.gcd k 2 = 2
        · exfalso; rw [h2] at hd2; exact hev (Nat.mod_eq_zero_of_dvd hd2)
        · omega
      have hcop_pow : Nat.Coprime k (2 ^ (m + 2)) := hcop.pow_right (m + 2)
      have hkeq1 : k = 1 := by
        have h1 : k ∣ 1 := hcop_pow ▸ Nat.dvd_gcd (Nat.dvd_refl k) h
        exact Nat.eq_one_of_dvd_one h1
      subst hkeq1
      right
      exact Nat.one_dvd _

private theorem pocklington_step (e e2 q : Nat) (hq3 : 3 < q) (hqsq : q * q ≤ KOALABEAR_P)
    (he2 : e + e = e2) (he_lt : e < 2 ^ 31)
    (hwit : powMod 3 e KOALABEAR_P 31 = 2130706432)
    (hqdiv : KOALABEAR_P % q = 0)
    (hfermat : (3 ^ (q - 1)) % q = 1)
    (hgcd_cases : 2 ^ 24 ∣ Nat.gcd e2 (q - 1) ∨ Nat.gcd e2 (q - 1) ∣ e) : False := by
  have hwit_pow : (3 ^ e) % KOALABEAR_P = 2130706432 := by
    rw [← powMod_eq 3 e KOALABEAR_P 31 (by decide) he_lt]
    exact hwit
  have hq_dvd_P : q ∣ KOALABEAR_P := Nat.dvd_of_mod_eq_zero hqdiv
  have hpow_plus_1_P : KOALABEAR_P ∣ 3 ^ e + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hwit_pow]
    decide
  have hpow_plus_1_q : q ∣ 3 ^ e + 1 := Nat.dvd_trans hq_dvd_P hpow_plus_1_P
  have hpow_half_q : (3 ^ e) % q = q - 1 := by
    have hm := Nat.mod_eq_zero_of_dvd hpow_plus_1_q
    have h1 : (3 ^ e + 1) % q = ((3 ^ e) % q + 1 % q) % q := Nat.add_mod _ _ _
    rw [hm, Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
    have hlt := Nat.mod_lt (3 ^ e) (by omega : 0 < q)
    by_cases h0 : (3 ^ e) % q + 1 < q
    · rw [Nat.mod_eq_of_lt h0] at h1; omega
    · have hge : q ≤ (3 ^ e) % q + 1 := by omega
      have hlt2 : (3 ^ e) % q + 1 - q < q := by omega
      have hmod2 : ((3 ^ e) % q + 1) % q = (3 ^ e) % q + 1 - q := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at h1
      omega
  have hpow_full_q : (3 ^ e2) % q = 1 := by
    rw [← he2, Nat.pow_add, Nat.mul_mod, hpow_half_q]
    have hmul : (q - 1) * (q - 1) = q * (q - 2) + 1 := by
      have hsub1 : (q - 1) * (q - 1) + (q - 1) = (q - 1) * q := by
        calc (q - 1) * (q - 1) + (q - 1) = (q - 1) * ((q - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (q - 1) * q := by rw [Nat.sub_add_cancel (by omega)]
      have hsub2 : q * (q - 2) + 2 * q = q * q := by
        calc q * (q - 2) + 2 * q = q * ((q - 2) + 2) := by rw [Nat.mul_add, Nat.mul_comm 2 q]
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      have hsub3 : (q - 1) * q + q = q * q := by
        calc (q - 1) * q + q = ((q - 1) + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [hmul, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hgcd_pow : (3 ^ Nat.gcd e2 (q - 1)) % q = 1 :=
    pow_mod_eq_one_gcd (by omega) e2 (q - 1) hpow_full_q hfermat
  rcases hgcd_cases with h24 | hhalf
  · have h24_qm1 : 2 ^ 24 ∣ q - 1 := Nat.dvd_trans h24 (Nat.gcd_dvd_right e2 (q - 1))
    have hq_ge : 2 ^ 24 ≤ q - 1 := Nat.le_of_dvd (by omega) h24_qm1
    have hq_big : 16777217 ≤ q := by
      have : 2 ^ 24 = 16777216 := by decide
      omega
    have hsq_big : 16777217 * 16777217 ≤ q * q := Nat.mul_le_mul hq_big hq_big
    have hcontrad : KOALABEAR_P < 16777217 * 16777217 := by decide
    omega
  · rcases hhalf with ⟨k, hk⟩
    have hpow1 : (3 ^ e) % q = 1 := by
      rw [hk, Nat.pow_mul]
      clear hk hqdiv hqsq hfermat hpow_plus_1_P hpow_plus_1_q hpow_half_q hpow_full_q hwit_pow hwit
      induction k with
      | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.mul_mod, ihk, hgcd_pow, Nat.one_mul, Nat.mod_eq_of_lt (by omega : 1 < q)]
    omega

private theorem koalabear_no_small_factor :
    ∀ d : Nat, 2 ≤ d → d * d ≤ KOALABEAR_P → KOALABEAR_P % d ≠ 0 := by
  intro d hd2 hdsq hdiv
  have hleast : ∃ q, 2 ≤ q ∧ q * q ≤ KOALABEAR_P ∧ KOALABEAR_P % q = 0 ∧
      ∀ r, 2 ≤ r → r < q → q % r ≠ 0 := by
    induction d using Nat.strongRecOn with
    | ind n ih =>
      by_cases hmin : ∀ r, 2 ≤ r → r < n → n % r ≠ 0
      · exact ⟨n, hd2, hdsq, hdiv, hmin⟩
      · have hnot : ∃ r, 2 ≤ r ∧ r < n ∧ n % r = 0 := by
          apply Classical.byContradiction
          intro hnone
          apply hmin
          intro r hr2 hrn hrdiv
          exact hnone ⟨r, hr2, hrn, hrdiv⟩
        rcases hnot with ⟨r, hr2, hrn, hrdiv⟩
        have hP_div : KOALABEAR_P % r = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hrdiv) (Nat.dvd_of_mod_eq_zero hdiv))
        have hrsq : r * r ≤ KOALABEAR_P :=
          Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hrn) (Nat.le_of_lt hrn)) hdsq
        exact ih r hrn hr2 hrsq hP_div
  rcases hleast with ⟨q, hq2, hqsq, hqdiv, hqmin⟩
  have hP2 : KOALABEAR_P % 2 ≠ 0 := by decide
  have hP3 : KOALABEAR_P % 3 ≠ 0 := by decide
  have hq_ne2 : q ≠ 2 := fun h => by subst h; exact hP2 hqdiv
  have hq_ne3 : q ≠ 3 := fun h => by subst h; exact hP3 hqdiv
  have hq3 : 3 < q := by omega
  have hfermat : (3 ^ (q - 1)) % q = 1 :=
    fermat_little_least_factor (by omega) hqmin (by decide) hq3
  let g := Nat.gcd 2130706432 (q - 1)
  have hg_dvd_Pm1 : g ∣ 2130706432 := Nat.gcd_dvd_left 2130706432 (q - 1)
  have hg_cases : 2 ^ 24 ∣ g ∨ g ∣ 1065353216 := by
    have hPm1_eq : 2130706432 = 127 * 2 ^ 24 := by decide
    have hhalf_eq : 1065353216 = 127 * 2 ^ 23 := by decide
    rw [hPm1_eq] at hg_dvd_Pm1
    by_cases h127 : 127 ∣ g
    · rcases h127 with ⟨k, hk_eq⟩
      rw [hk_eq] at hg_dvd_Pm1 ⊢
      have hk : k ∣ 2 ^ 24 := Nat.dvd_of_mul_dvd_mul_left (by decide) hg_dvd_Pm1
      rcases dvd_two_pow_cases k 23 hk with hk24 | hk23
      · left; rw [hk24]; exact Nat.dvd_mul_left (2 ^ 24) 127
      · right; rw [hhalf_eq]; exact Nat.mul_dvd_mul_left 127 hk23
    · have h127_prime : ∀ r, 2 ≤ r → r < 127 → 127 % r ≠ 0 := by
        intro r hr2 hr127 hdiv127
        have hex : (List.range 127).any (fun d => decide (2 ≤ d ∧ d < 127 ∧ 127 % d == 0)) = false := by decide
        have hmem : r ∈ List.range 127 := List.mem_range.mpr hr127
        have htrue : decide (2 ≤ r ∧ r < 127 ∧ 127 % r == 0) = true := by simp [hr2, hr127, hdiv127]
        have h1 : (List.range 127).any (fun d => decide (2 ≤ d ∧ d < 127 ∧ 127 % d == 0)) = true :=
          List.any_eq_true.mpr ⟨r, hmem, htrue⟩
        rw [hex] at h1
        cases h1
      have hcop127 : Nat.Coprime g 127 := by
        rw [Nat.Coprime]
        by_cases hgg : Nat.gcd g 127 = 1
        · exact hgg
        · exfalso
          have hd : Nat.gcd g 127 ∣ 127 := Nat.gcd_dvd_right g 127
          have hle : Nat.gcd g 127 ≤ 127 := Nat.le_of_dvd (by decide) hd
          have hpos : 0 < Nat.gcd g 127 := Nat.gcd_pos_of_pos_right g (by decide)
          have hge2 : 2 ≤ Nat.gcd g 127 := by omega
          by_cases heq127 : Nat.gcd g 127 = 127
          · exact h127 (heq127 ▸ Nat.gcd_dvd_left g 127)
          · exact h127_prime (Nat.gcd g 127) hge2 (by omega) (Nat.mod_eq_zero_of_dvd hd)
      have hg24 : g ∣ 2 ^ 24 := Nat.Coprime.dvd_of_dvd_mul_left hcop127 hg_dvd_Pm1
      rcases dvd_two_pow_cases g 23 hg24 with hg_eq | hg23
      · left; rw [hg_eq]; exact Nat.dvd_refl _
      · right; rw [hhalf_eq]; exact Nat.dvd_trans hg23 (Nat.dvd_mul_left (2 ^ 23) 127)
  exact pocklington_step 1065353216 2130706432 q hq3 hqsq (by decide) (by decide)
    powMod_pocklington_witness hqdiv hfermat hg_cases

theorem koalabear_dvd_mul {a b : Nat}
    (ha : a < KOALABEAR_P) (hb : b < KOALABEAR_P)
    (hdiv : (a * b) % KOALABEAR_P = 0) : a = 0 ∨ b = 0 := by
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · by_cases hb0 : b = 0
    · exact Or.inr hb0
    · exfalso
      have hcop : Nat.Coprime a KOALABEAR_P := by
        rw [Nat.Coprime]
        by_cases hg : Nat.gcd a KOALABEAR_P = 1
        · exact hg
        · exfalso
          have hpos : 0 < Nat.gcd a KOALABEAR_P := Nat.gcd_pos_of_pos_left KOALABEAR_P (by omega)
          have hle : Nat.gcd a KOALABEAR_P ≤ a := Nat.gcd_le_left KOALABEAR_P (by omega)
          have hge2 : 2 ≤ Nat.gcd a KOALABEAR_P := by omega
          have hdvd : Nat.gcd a KOALABEAR_P ∣ KOALABEAR_P := Nat.gcd_dvd_right a KOALABEAR_P
          have hltP : Nat.gcd a KOALABEAR_P < KOALABEAR_P := by omega
          let g := Nat.gcd a KOALABEAR_P
          by_cases hgsq : g * g ≤ KOALABEAR_P
          · exact koalabear_no_small_factor g hge2 hgsq (Nat.mod_eq_zero_of_dvd hdvd)
          · have hq : KOALABEAR_P / g * g = KOALABEAR_P := Nat.div_mul_cancel hdvd
            let k := KOALABEAR_P / g
            have hk_pos : 0 < k :=
              Nat.div_pos (Nat.le_of_lt hltP) (by omega)
            have hk_ne1 : k ≠ 1 := by
              intro hk1
              have hk1' : KOALABEAR_P / g = 1 := hk1
              rw [hk1', Nat.one_mul] at hq
              omega
            have hk_ge2 : 2 ≤ k := by omega
            have hksq : k * k ≤ KOALABEAR_P := by
              have hkg : k ≤ g := by
                apply Classical.byContradiction
                intro hlt
                have hgt : g + 1 ≤ k := by omega
                have h1 : g * g < k * g := Nat.mul_lt_mul_of_pos_right hgt (by omega)
                rw [hq] at h1
                omega
              calc k * k ≤ k * g := Nat.mul_le_mul_left k hkg
                _ = KOALABEAR_P := hq
            have hkdiv : KOALABEAR_P % k = 0 := by
              apply Nat.mod_eq_zero_of_dvd
              exact ⟨g, hq.symm⟩
            exact koalabear_no_small_factor k hk_ge2 hksq hkdiv
      have hdvdP : KOALABEAR_P ∣ a * b := Nat.dvd_of_mod_eq_zero hdiv
      have hdvdB : KOALABEAR_P ∣ b := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdvdP
      have hz := Nat.eq_zero_of_dvd_of_lt hdvdB hb
      exact hb0 hz

end FormalCash.AirBridge
