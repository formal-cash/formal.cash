import FormalCash.PCD.Backend.FriAcceptedSettlement

namespace FormalCash.PCD.FriActionReadout

open Qualification Fri FriWrappers FriRecursive FriDecomposition FriAdmission
open FriAcceptedChildren FriAcceptedSettlement AuthenticatedReplay

/-- The public layout decoded at the wrapper's output and at its two
    ordered child calls. Split selects one child output slot. Merge consumes
    the ordered Pair whose statement matches the two monetary inputs. -/
inductive Projection {Proof F : Type} (registry : List ArtifactPin)
    (verify : WordVerifier) (role : ArtifactPin → Action → Prop)
    (left right : ChildCall F Proof) (exported : ClaimWords) : Prop where
  | pay {prior input output : ClaimWords}
      (parentWords : left.words = prior.words)
      (stepWords : right.words = input.words ++ output.words)
      (purpose : role right.pin .pay)
      (inputLink : prior.words = input.words)
      (outputLink : output.words = exported.words) : Projection registry verify role left right exported
  | split {prior input first second projected : ClaimWords} {slot : Nat}
      (parentWords : left.words = prior.words)
      (stepWords : right.words = input.words ++ (first.words ++ second.words))
      (purpose : role right.pin .split)
      (inputLink : prior.words = input.words)
      (selects : ([first, second] : List ClaimWords)[slot]? = some projected)
      (outputLink : projected.words = exported.words) : Projection registry verify role left right exported
  | merge {first second inputFirst inputSecond output : ClaimWords}
      (pairWords : left.words = first.words ++ second.words)
      (decodedPair : verify left.pin (first.words ++ second.words) →
        PairTrace registry (note verify) left.pin first.claim second.claim)
      (stepWords : right.words = (inputFirst.words ++ inputSecond.words) ++ output.words)
      (purpose : role right.pin .merge)
      (inputLink : first.words ++ second.words = inputFirst.words ++ inputSecond.words)
      (outputLink : output.words = exported.words) : Projection registry verify role left right exported

theorem verified_child_words_refine_actions {Proof F : Type} {registry : List ArtifactPin}
    {verify : WordVerifier} {role : ArtifactPin → Action → Prop}
    {parent : ArtifactPin} {left right : ChildCall F Proof} {exported : ClaimWords}
    (ordered : OrderedCalls registry parent left right)
    (leftOK : verify left.pin left.words) (rightOK : verify right.pin right.words)
    (projected : Projection registry verify role left right exported) :
    NoteTrace registry (note verify) (step verify role) parent exported.claim := by
  have leftEdge : Child registry parent left.pin :=
    ⟨ordered.leftRegistered, by simp [ordered.slots]⟩
  have rightEdge : Child registry parent right.pin :=
    ⟨ordered.rightRegistered, by simp [ordered.slots]⟩
  cases projected with
  | pay parentWords stepWords purpose inputLink outputLink =>
    exact pay_words_refine leftEdge rightEdge (parentWords ▸ leftOK) (stepWords ▸ rightOK)
      purpose inputLink outputLink
  | split parentWords stepWords purpose inputLink selects outputLink =>
    exact split_words_refine leftEdge rightEdge (parentWords ▸ leftOK) (stepWords ▸ rightOK)
      purpose inputLink selects outputLink
  | merge pairWords decodedPair stepWords purpose inputLink outputLink =>
    exact merge_words_refine leftEdge rightEdge (decodedPair (pairWords ▸ leftOK)) (stepWords ▸ rightOK)
      purpose inputLink outputLink

theorem decoded_note_trace_is_settled {view : SettlementView} {history : List Event}
    {resolve : NoteClaim → OutputRef} {registry : List ArtifactPin}
    {verify : WordVerifier} {role : ArtifactPin → Action → Prop}
    (compiler : StepCompiler view history resolve verify role)
    {pin : ArtifactPin} {output : NoteClaim}
    (trace : NoteTrace registry (note verify) (step verify role) pin output) :
    NoteTrace registry (note verify) (fun _ => SettledClaim view history resolve) pin output := by
  cases trace with
  | mint leaf legal => exact .mint leaf (verified_step_settles_claim compiler legal)
  | pay parent child checked legal =>
    exact .pay parent child checked (verified_step_settles_claim compiler legal)
  | split parent child checked legal =>
    exact .split parent child checked (verified_step_settles_claim compiler legal)
  | merge pair child checked legal =>
    exact .merge pair child checked (verified_step_settles_claim compiler legal)

variable {Proof F : Type} [Lean.Grind.CommRing F]

/-- Byte acceptance implies local settlement for Pay and Split and for
    Merge through its authenticated Pair. The native import correspondence,
    proof-system soundness and two compiler projections remain independent
    hypotheses of the adapter. -/
theorem rust_accepted_action_has_settled_trace {native : NativeInput Proof}
    (protocol : Protocol (F := F) native)
    (rustAccepts : ArtifactPin → List UInt32 → List UInt8 → Prop)
    (importRefines : ∀ pin words bytes, rustAccepts pin words bytes → native.accepts pin words bytes = true)
    {registry : List ArtifactPin} {ops : Scalars F} {opening : OpeningProtocol Proof F}
    {verify : WordVerifier} {role : ArtifactPin → Action → Prop}
    (readout : ∀ pin (exported : ClaimWords) proof trace,
      protocol.commitsTrace pin (exported.words.map UInt32.ofNat) proof trace →
      SatisfyingTrace trace →
      ∃ wrapper : WrapperReadout registry pin ops opening trace,
        Projection registry verify role wrapper.left.call wrapper.right.call exported)
    (nativeChild : ∀ (child : ChildReadout Proof F) (assignment : FriChildOpeningWitness.Assignment),
      child.Authenticated opening assignment → child.call.checks.native ops →
      verify child.call.pin child.call.words)
    {view : SettlementView} {history : List Event} {resolve : NoteClaim → OutputRef}
    (compiler : StepCompiler view history resolve verify role)
    {pin : ArtifactPin} {exported : ClaimWords} {bytes : List UInt8}
    (accepted : rustAccepts pin (exported.words.map UInt32.ofNat) bytes) :
    ∃ proof trace, native.decode pin bytes = some proof ∧
      protocol.commitsTrace pin (exported.words.map UInt32.ofNat) proof trace ∧
      SatisfyingTrace trace ∧ ∃ wrapper : WrapperReadout registry pin ops opening trace,
        ∃ assignment, wrapper.left.Authenticated opening assignment ∧
          wrapper.right.Authenticated opening assignment ∧
          NoteTrace registry (note verify) (fun _ => SettledClaim view history resolve) pin exported.claim := by
  obtain ⟨proof, trace, decoded, committed, _, _, satisfied⟩ :=
    accepted_bytes_satisfy_compiled_trace protocol (importRefines _ _ _ accepted)
  obtain ⟨wrapper, projection⟩ := readout pin exported proof trace committed satisfied
  obtain ⟨assignment, left, right, leftOK, rightOK⟩ :=
    satisfying_trace_yields_verified_children satisfied wrapper nativeChild
  exact ⟨proof, trace, decoded, committed, satisfied, wrapper, assignment, left, right,
    decoded_note_trace_is_settled compiler
      (verified_child_words_refine_actions wrapper.ordered leftOK rightOK projection)⟩

end FormalCash.PCD.FriActionReadout
