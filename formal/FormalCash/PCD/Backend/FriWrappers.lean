import FormalCash.PCD.Backend.FriClaimWire
import FormalCash.PCD.Backend.FriDecomposition

namespace FormalCash.PCD.FriWrappers

open Qualification Fri FriClaimWire FriDecomposition

structure ClaimWords where
  claim : NoteClaim
  words : List Nat
  canonical : Canonical claim
  packed : packWords claim.encode = some words
  width : words.length = 89

theorem same_words_same_claim {a b : ClaimWords} (same : a.words = b.words) : a.claim = b.claim :=
  canonical_claim_words_injective a.canonical b.canonical a.packed (same.symm ▸ b.packed)

abbrev WordVerifier := ArtifactPin → List Nat → Prop

def note (verify : WordVerifier) (pin : ArtifactPin) (claim : NoteClaim) : Prop :=
  ∃ wire : ClaimWords, wire.claim = claim ∧ verify pin wire.words

def step (verify : WordVerifier) (role : ArtifactPin → Action → Prop)
    (pin : ArtifactPin) (action : Action) (parents : List NoteClaim) (claim : NoteClaim) : Prop :=
  ∃ inputs outputs : List ClaimWords, ∃ slot : Nat,
    role pin action ∧ action.arity = (inputs.length, outputs.length) ∧
    inputs.map ClaimWords.claim = parents ∧
    (outputs[slot]?).map ClaimWords.claim = some claim ∧
    verify pin (inputs.flatMap ClaimWords.words ++ outputs.flatMap ClaimWords.words)

theorem pair_words_refine {registry : List ArtifactPin} {verify : WordVerifier}
    {pin l r : ArtifactPin} {left right projectedLeft projectedRight : ClaimWords} {pair : PairClaim}
    (checked : ArtifactPin.check registry pin pin = true)
    (leftEdge : Child registry pin l) (rightEdge : Child registry pin r)
    (leftOK : verify l left.words) (rightOK : verify r right.words)
    (outputBinding : left.words ++ right.words = projectedLeft.words ++ projectedRight.words)
    (ordered : PairClaim.mkOrdered left.claim right.claim = some pair) :
    PairTrace registry (note verify) pin projectedLeft.claim projectedRight.claim := by
  obtain ⟨sameLeft, sameRight⟩ := List.append_inj outputBinding (left.width.trans projectedLeft.width.symm)
  have lEq := same_words_same_claim sameLeft
  have rEq := same_words_same_claim sameRight
  exact .pair checked leftEdge rightEdge ⟨left, lEq, leftOK⟩ ⟨right, rEq, rightOK⟩
    (lEq ▸ rEq ▸ ordered)

private theorem checked_step {verify : WordVerifier} {role : ArtifactPin → Action → Prop}
    {leaf : ArtifactPin} {action : Action} {inputs outputs : List ClaimWords} {slot : Nat}
    {selected : ClaimWords}
    (purpose : role leaf action) (arity : action.arity = (inputs.length, outputs.length))
    (projected : outputs[slot]? = some selected)
    (valid : verify leaf (inputs.flatMap ClaimWords.words ++ outputs.flatMap ClaimWords.words)) :
    step verify role leaf action (inputs.map ClaimWords.claim) selected.claim :=
  ⟨inputs, outputs, slot, purpose, arity, rfl, by simp only [projected, Option.map_some], valid⟩

theorem mint_words_refine {registry : List ArtifactPin} {verify : WordVerifier}
    {role : ArtifactPin → Action → Prop} {pin : ArtifactPin} {output : ClaimWords}
    (leaf : pin.children = []) (purpose : role pin .mint)
    (verified : verify pin output.words) :
    NoteTrace registry (note verify) (step verify role) pin output.claim := by
  exact .mint leaf (checked_step (inputs := []) (outputs := [output]) (slot := 0)
    purpose rfl rfl (by simpa using verified))

theorem pay_words_refine {registry : List ArtifactPin} {verify : WordVerifier}
    {role : ArtifactPin → Action → Prop} {pin parent leaf : ArtifactPin}
    {prior input output exported : ClaimWords}
    (parentEdge : Child registry pin parent) (stepEdge : Child registry pin leaf)
    (parentOK : verify parent prior.words) (stepOK : verify leaf (input.words ++ output.words))
    (purpose : role leaf .pay) (inputLink : prior.words = input.words)
    (outputLink : output.words = exported.words) :
    NoteTrace registry (note verify) (step verify role) pin exported.claim := by
  have output_eq := same_words_same_claim outputLink
  have transition := checked_step (inputs := [input]) (outputs := [output]) (slot := 0)
    purpose rfl rfl (by simpa using stepOK)
  exact .pay parentEdge stepEdge ⟨prior, same_words_same_claim inputLink, parentOK⟩
    (output_eq ▸ transition)

theorem split_words_refine {registry : List ArtifactPin} {verify : WordVerifier}
    {role : ArtifactPin → Action → Prop} {pin parent leaf : ArtifactPin}
    {prior input left right projected exported : ClaimWords} {slot : Nat}
    (parentEdge : Child registry pin parent) (stepEdge : Child registry pin leaf)
    (parentOK : verify parent prior.words)
    (stepOK : verify leaf (input.words ++ (left.words ++ right.words)))
    (purpose : role leaf .split) (inputLink : prior.words = input.words)
    (slotCheck : ([left, right] : List ClaimWords)[slot]? = some projected)
    (outputLink : projected.words = exported.words) :
    NoteTrace registry (note verify) (step verify role) pin exported.claim := by
  have output_eq := same_words_same_claim outputLink
  have transition := checked_step (inputs := [input]) purpose rfl slotCheck (by simpa using stepOK)
  exact .split parentEdge stepEdge ⟨prior, same_words_same_claim inputLink, parentOK⟩
    (output_eq ▸ transition)

theorem merge_words_refine {registry : List ArtifactPin} {verify : WordVerifier}
    {role : ArtifactPin → Action → Prop} {pin pair leaf : ArtifactPin}
    {pairLeft pairRight inputLeft inputRight output exported : ClaimWords}
    (pairEdge : Child registry pin pair) (stepEdge : Child registry pin leaf)
    (pairOK : PairTrace registry (note verify) pair pairLeft.claim pairRight.claim)
    (stepOK : verify leaf ((inputLeft.words ++ inputRight.words) ++ output.words))
    (purpose : role leaf .merge)
    (inputLink : pairLeft.words ++ pairRight.words = inputLeft.words ++ inputRight.words)
    (outputLink : output.words = exported.words) :
    NoteTrace registry (note verify) (step verify role) pin exported.claim := by
  obtain ⟨sameLeftWords, sameRightWords⟩ :=
    List.append_inj inputLink (pairLeft.width.trans inputLeft.width.symm)
  have lEq := same_words_same_claim sameLeftWords
  have rEq := same_words_same_claim sameRightWords
  have output_eq := same_words_same_claim outputLink
  have transition := checked_step (inputs := [inputLeft, inputRight]) (outputs := [output])
    (slot := 0) purpose rfl rfl (by simpa using stepOK)
  exact .merge pairEdge stepEdge (lEq ▸ rEq ▸ pairOK) (output_eq ▸ transition)

end FormalCash.PCD.FriWrappers
