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
  deriving DecidableEq, Repr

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

/-- The fixture audit carries the compiled topology identity alongside the
    acceptance binding and the ordered verifier dependencies. -/
structure ArtifactPin where
  binding : Binding
  topology : ProfileId
  width : Nat
  rank : Nat
  children : List ProfileId
  deriving DecidableEq, Repr

def ArtifactPin.dependencies (registry : List ArtifactPin) (pin : ArtifactPin) : Bool :=
  pin.children.all fun child =>
    registry.any fun entry =>
      decide (entry.binding.verifier = child ∧
        entry.binding.profile = pin.binding.profile ∧ entry.rank < pin.rank)

def ArtifactPin.check (registry : List ArtifactPin) (expected observed : ArtifactPin) : Bool :=
  decide (expected = observed ∧ ((observed.children = [] ∧ observed.rank = 0) ∨
    observed.children.length = 2)) && observed.dependencies registry

theorem checked_artifact_leaf_rank {registry : List ArtifactPin} {pin : ArtifactPin}
    (checked : ArtifactPin.check registry pin pin = true) (leaf : pin.children = []) :
    pin.rank = 0 := by
  simp [ArtifactPin.check, leaf] at checked
  exact checked.1

theorem checked_artifact_edge_decreases {registry : List ArtifactPin}
    {expected observed : ArtifactPin} {child : ProfileId}
    (ok : ArtifactPin.check registry expected observed = true)
    (edge : child ∈ observed.children) :
    ∃ entry ∈ registry, entry.binding.verifier = child ∧
      entry.binding.profile = observed.binding.profile ∧ entry.rank < observed.rank := by
  simp only [ArtifactPin.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have deps : observed.dependencies registry = true := ok.2
  have found := List.all_eq_true.mp deps child edge
  obtain ⟨entry, member, matchEntry⟩ := List.any_eq_true.mp found
  exact ⟨entry, member, of_decide_eq_true matchEntry⟩

/-- Full claims verified under the registered binding retain their exact
    packed statement. This only projects the acceptance and artifact checks. -/
theorem checked_artifact_binds_statement {Proof : Type} {verify : List Nat → Proof → Bool}
    {registry : List ArtifactPin} {expected observed : ArtifactPin}
    {bytes : List UInt8} {proof : Proof}
    (registered : ArtifactPin.check registry expected observed = true)
    (ok : accepts verify expected.binding observed.binding bytes proof = true) :
    expected = observed ∧ bytes.length = 178 ∧
      ∃ words, packWords bytes = some words ∧ unpackWords words = bytes ∧
        words.length = 89 ∧ verify words proof = true := by
  simp only [ArtifactPin.check, Bool.and_eq_true, decide_eq_true_eq] at registered
  exact ⟨registered.1.1, (accepts_binds_statement ok).2⟩

end FormalCash.PCD.Fri
