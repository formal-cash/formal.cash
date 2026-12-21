import FormalCash.PCD.Qualification

namespace FormalCash.PCD.Fri

open FormalCash.PCD.Qualification

/-- The full-claim statement uses consecutive little-endian u16 words. -/
def packPair (lo hi : UInt8) : Nat := lo.toNat + 256 * hi.toNat

def unpackPair (word : Nat) : List UInt8 :=
  [UInt8.ofNat (word % 256), UInt8.ofNat (word / 256)]

private theorem unpack_pack_pair (lo hi : UInt8) :
    unpackPair (packPair lo hi) = [lo, hi] := by
  have low := lo.toNat_lt
  change lo.toNat < 256 at low
  have lower : packPair lo hi % 256 = lo.toNat := by unfold packPair; omega
  have upper : packPair lo hi / 256 = hi.toNat := by unfold packPair; omega
  simp [unpackPair, lower, upper]

def packWords : List UInt8 → Option (List Nat)
  | [] => some []
  | [_] => none
  | lo :: hi :: rest => (packWords rest).map (packPair lo hi :: ·)

def unpackWords (words : List Nat) : List UInt8 := words.flatMap unpackPair

theorem unpack_pack_words {bytes : List UInt8} {words : List Nat}
    (packed : packWords bytes = some words) : unpackWords words = bytes := by
  induction bytes using packWords.induct generalizing words with
  | case1 =>
    simp [packWords] at packed
    subst words
    rfl
  | case2 _ => simp [packWords] at packed
  | case3 lo hi rest ih =>
    cases tail : packWords rest with
    | none => simp [packWords, tail] at packed
    | some suffix =>
      simp [packWords, tail] at packed
      subst words
      have recovered := ih tail
      simp [unpackWords] at recovered
      simp [unpackWords, unpack_pack_pair, recovered]

private theorem unpack_length (words : List Nat) :
    (unpackWords words).length = 2 * words.length := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp [unpackWords, unpackPair] at *
    omega

abbrev ProfileId := FormalCash.Hash32

/-- The acceptance projection pins the locally approved artifact identities,
    in addition to the full statement supplied to the verifier. -/
structure Binding where
  profile : ProfileId
  verifier : ProfileId
  preprocessing : ProfileId
  deriving DecidableEq

def accepts {Proof : Type} (verify : List Nat → Proof → Bool)
    (approved supplied : Binding) (bytes : List UInt8) (proof : Proof) : Bool :=
  decide (approved = supplied ∧ bytes.length = 178) &&
    ((packWords bytes).map (fun words => verify words proof)).getD false

theorem accepts_binds_statement {Proof : Type} {verify : List Nat → Proof → Bool}
    {approved supplied : Binding} {bytes : List UInt8} {proof : Proof}
    (ok : accepts verify approved supplied bytes proof = true) :
    approved = supplied ∧ bytes.length = 178 ∧
      ∃ words, packWords bytes = some words ∧ unpackWords words = bytes ∧
        words.length = 89 ∧ verify words proof = true := by
  unfold accepts at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨pinned, verified⟩ := ok
  cases packed : packWords bytes with
  | none => simp [packed] at verified
  | some words =>
    have decoded := unpack_pack_words packed
    have length := unpack_length words
    rw [decoded, pinned.2] at length
    exact ⟨pinned.1, pinned.2, words, rfl, decoded, by omega, by simpa [packed] using verified⟩

/-- The rank and the one-step relation must be justified by the concrete
    runtime before applying this conditional adapter theorem. -/
theorem fri_accepted_has_provenance {Proof : Type} {verify : List Nat → Proof → Bool}
    {approved supplied : Binding} {legal : Action → List NoteClaim → NoteClaim → Prop}
    {rank : Nat} {claim : NoteClaim} {proof : Proof}
    (admissible : Nat → Proof → Prop)
    (localCheck : LocalDecomposition
      (fun r c => ∃ p, admissible r p ∧ accepts verify approved approved c.encode p = true) legal)
    (rankChecked : admissible rank proof)
    (ok : accepts verify approved supplied claim.encode proof = true) :
    Provenance legal claim := by
  obtain ⟨bound, _, _⟩ := accepts_binds_statement ok
  subst supplied
  exact accepted_has_provenance localCheck rank claim ⟨proof, rankChecked, ok⟩

end FormalCash.PCD.Fri
