import FormalCash.PCD.Backend.Fri
import FormalCash.PCD.Backend.FriLinks
import FormalCash.PCD.Backend.FriAmounts

namespace FormalCash.PCD.FriDecomposition

open Qualification Fri

abbrev Accepted := ArtifactPin → NoteClaim → Prop
abbrev Step := ArtifactPin → Action → List NoteClaim → NoteClaim → Prop

def UniqueVerifiers (registry : List ArtifactPin) : Prop :=
  ∀ left ∈ registry, ∀ right ∈ registry,
    left.binding.verifier = right.binding.verifier → left = right

/-- The exact child used in a compiled verifier, linked to its registered pin. -/
structure Child (registry : List ArtifactPin) (parent child : ArtifactPin) : Prop where
  registered : child ∈ registry
  wired : child.binding.verifier ∈ parent.children

theorem registered_child_decreases {registry : List ArtifactPin} {parent child : ArtifactPin}
    (unique : UniqueVerifiers registry) (checked : ArtifactPin.check registry parent parent = true)
    (edge : Child registry parent child) : child.rank < parent.rank := by
  obtain ⟨pin, registered, same, _, decreases⟩ :=
    checked_artifact_edge_decreases checked edge.wired
  have identity := unique pin registered child edge.registered same
  simpa only [identity] using decreases

/-- A Pair does no monetary work. Its compiled wrapper joins two certified
    Notes in the order of the Pair statement. -/
inductive PairTrace (registry : List ArtifactPin) (accepted : Accepted)
    (pin : ArtifactPin) : NoteClaim → NoteClaim → Prop where
  | pair {l r : ArtifactPin} {left right : NoteClaim} {pair : PairClaim}
      (checked : ArtifactPin.check registry pin pin = true)
      (leftEdge : Child registry pin l) (rightEdge : Child registry pin r)
      (leftProof : accepted l left) (rightProof : accepted r right)
      (ordered : PairClaim.mkOrdered left right = some pair) :
      PairTrace registry accepted pin left right

/-- The output of refining the wrapper layer is phrased in individual
    verifier checks and statement links. The separate step relation still
    needs to justify monetary and settlement legality. -/
inductive NoteTrace (registry : List ArtifactPin) (accepted : Accepted) (step : Step)
    (pin : ArtifactPin) : NoteClaim → Prop where
  | mint {claim : NoteClaim} (leaf : pin.children = []) (seed : step pin .mint [] claim) :
      NoteTrace registry accepted step pin claim
  | pay {parent leaf : ArtifactPin} {input claim : NoteClaim}
      (parentEdge : Child registry pin parent) (leafEdge : Child registry pin leaf)
      (proof : accepted parent input) (transition : step leaf .pay [input] claim) :
      NoteTrace registry accepted step pin claim
  | split {parent leaf : ArtifactPin} {input claim : NoteClaim}
      (parentEdge : Child registry pin parent) (leafEdge : Child registry pin leaf)
      (proof : accepted parent input) (transition : step leaf .split [input] claim) :
      NoteTrace registry accepted step pin claim
  | merge {pair leaf : ArtifactPin} {left right claim : NoteClaim}
      (pairEdge : Child registry pin pair) (leafEdge : Child registry pin leaf)
      (pairProof : PairTrace registry accepted pair left right)
      (transition : step leaf .merge [left, right] claim) :
      NoteTrace registry accepted step pin claim

def RegisteredAcceptance (registry : List ArtifactPin) (accepted : Accepted)
    (rank : Nat) (claim : NoteClaim) : Prop :=
  ∃ pin ∈ registry, pin.rank = rank ∧ accepted pin claim

/-- Compose the separately refined wrappers and step AIRs into the adapter
    law. The rank drop for Merge goes through both Pair edges. -/
theorem local_decomposition_of_refined_trace {registry : List ArtifactPin}
    {accepted : Accepted} {step : Step} {legal : Action → List NoteClaim → NoteClaim → Prop}
    (unique : UniqueVerifiers registry)
    (checked : ∀ pin ∈ registry, ArtifactPin.check registry pin pin = true)
    (openNote : ∀ pin ∈ registry, ∀ claim, accepted pin claim → NoteTrace registry accepted step pin claim)
    (stepSound : ∀ pin ∈ registry, ∀ action parents claim, step pin action parents claim →
      legal action parents claim) :
    LocalDecomposition (RegisteredAcceptance registry accepted) legal := by
  intro rank claim ok
  obtain ⟨pin, registered, rfl, verified⟩ := ok
  have edgeRank {child : ArtifactPin} (edge : Child registry pin child) : child.rank < pin.rank :=
    registered_child_decreases unique (checked pin registered) edge
  cases openNote pin registered claim verified with
  | mint leaf seed =>
    exact .inl ⟨checked_artifact_leaf_rank (checked pin registered) leaf,
      stepSound pin registered _ _ _ seed⟩
  | pay pe se pp transition =>
    exact .inr (.inl ⟨_, _, edgeRank pe, ⟨_, pe.registered, rfl, pp⟩,
      stepSound _ se.registered _ _ _ transition⟩)
  | split pe se pp transition =>
    exact .inr (.inr (.inl ⟨_, _, edgeRank pe, ⟨_, pe.registered, rfl, pp⟩,
      stepSound _ se.registered _ _ _ transition⟩))
  | merge pairEdge leafEdge pairProof transition =>
    cases pairProof with
    | pair pairChecked leftEdge rightEdge leftProof rightProof ordered =>
      have pairRank {child : ArtifactPin} (edge : Child registry _ child) : child.rank < _ :=
        registered_child_decreases unique pairChecked edge
      exact .inr (.inr (.inr ⟨_, _, _, _, _,
        Nat.lt_trans (pairRank leftEdge) (edgeRank pairEdge),
        Nat.lt_trans (pairRank rightEdge) (edgeRank pairEdge),
        ⟨_, leftEdge.registered, rfl, leftProof⟩, ⟨_, rightEdge.registered, rfl, rightProof⟩,
        ordered, stepSound _ leafEdge.registered _ _ _ transition⟩))

end FormalCash.PCD.FriDecomposition
