import FormalCash.PCD.Backend.FriPayQualification

namespace FormalCash.PCD.FriPayChildExecution

open Fri (ArtifactPin)
open FriAdmission FriAcceptedChildren FriPayTrace FriWrappers FriDecomposition
open FriAcceptedSettlement AuthenticatedReplay FriPayQualification

/-- The original proof, verifier pin, and public words are fixed by the
    indexed call. The commitment relation uses exactly those three. -/
structure VerifiedChildExecution {Proof F : Type} [Lean.Grind.CommRing F]
    (commits : ArtifactPin → List Nat → Proof → Trace F → Prop)
    (verify : WordVerifier) (call : FriRecursive.ChildCall F Proof) where
  trace : Trace F
  committed : commits call.pin call.words call.proof trace
  satisfies : SatisfyingTrace trace
  verified : verify call.pin call.words

/-- The monetary callback receives the execution of the right-hand call
    itself, with the same public words fixed by the wrapper readout. -/
theorem checked_pay_child_supplies_settlement {Proof F : Type} [Lean.Grind.CommRing F]
    {registry : List ArtifactPin} {pin : ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol Proof F} {trace : Trace F}
    {wrapper : WrapperReadout registry pin ops opening trace}
    {verify : WordVerifier} {role : ArtifactPin → Qualification.Action → Prop}
    {exported : ClaimWords} {assignment : FriChildOpeningWitness.Assignment}
    {view : SettlementView} {history : List Qualification.Event}
    {resolve : NoteClaim → Qualification.OutputRef}
    {commits : ArtifactPin → List Nat → Proof → Trace F → Prop}
    (connected : ∀ wire coefficients,
      ((wire, coefficients) ∈ FriLookupBounds.expand false trace.terms ∨
        (wire, coefficients) ∈ FriLookupBounds.expand true trace.terms) →
      assignment wire = some coefficients)
    (readout : PayReadout wrapper role exported)
    (nativeChild : ∀ child : ChildReadout Proof F, child.Authenticated opening assignment →
      child.call.checks.native ops → Nonempty (VerifiedChildExecution commits verify child.call))
    (readsLeaf : ∀ {call : FriRecursive.ChildCall F Proof},
      VerifiedChildExecution commits verify call → ∀ input output : ClaimWords,
      StepRows view history resolve .pay [input.claim] 0 output.claim → Prop)
    (leafFacts : ∀ (call : FriRecursive.ChildCall F Proof)
      (execution : VerifiedChildExecution commits verify call) (input output : ClaimWords),
      role call.pin .pay → call.words = input.words ++ output.words →
      ∃ facts, readsLeaf execution input output facts) :
    wrapper.left.Authenticated opening assignment ∧ wrapper.right.Authenticated opening assignment ∧
    Nonempty (VerifiedChildExecution commits verify wrapper.left.call) ∧
    ∃ rightExecution : VerifiedChildExecution commits verify wrapper.right.call,
      (∃ facts, readsLeaf rightExecution readout.input readout.output facts) ∧
      NoteTrace registry (note verify) (fun _ => SettledClaim view history resolve) pin exported.claim := by
  obtain ⟨left, right, priorClaim, outputClaim⟩ := pay_calls_from_assignment connected readout
  obtain ⟨leftExecution⟩ := nativeChild wrapper.left left
    (FriRecursive.batch_equations_refine wrapper.leftBatch)
  obtain ⟨rightExecution⟩ := nativeChild wrapper.right right
    (FriRecursive.batch_equations_refine wrapper.rightBatch)
  obtain ⟨facts, recovered⟩ := leafFacts wrapper.right.call rightExecution readout.input readout.output
    readout.purpose readout.stepWords
  have leftEdge : Child registry pin wrapper.left.call.pin :=
    ⟨wrapper.ordered.leftRegistered, by simp [wrapper.ordered.slots]⟩
  have rightEdge : Child registry pin wrapper.right.call.pin :=
    ⟨wrapper.ordered.rightRegistered, by simp [wrapper.ordered.slots]⟩
  have acceptedParent : note verify wrapper.left.call.pin readout.input.claim :=
    ⟨readout.prior, priorClaim, readout.parentWords ▸ leftExecution.verified⟩
  have settled : SettledClaim view history resolve .pay [readout.input.claim] exported.claim :=
    outputClaim ▸ facts_to_settled_pay facts
  exact ⟨left, right, ⟨leftExecution⟩, rightExecution, ⟨facts, recovered⟩, .pay leftEdge rightEdge acceptedParent settled⟩

abbrev PayBatch := List UInt32 × FriPayImport.BatchBody

/-- Deterministic admission, the outer committed trace, and the exact
    monetary child remain available at the conditional Pay boundary. -/
theorem admitted_pay_with_child_execution
    {Key Sizes Transcript Claims Domains F : Type} [Lean.Grind.CommRing F]
    {verifier : FriBatchStages.Verifier Sizes Transcript Claims Domains}
    (protocol : Protocol (F := F) verifier.native)
    {pinOf : Key → ArtifactPin} {decodeVerifier : List UInt8 → Option Key}
    {registry : List ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol PayBatch F} {verify : WordVerifier}
    {role : ArtifactPin → Qualification.Action → Prop}
    {view : SettlementView} {history : List Qualification.Event} {resolve : NoteClaim → Qualification.OutputRef}
    {commits : ArtifactPin → List Nat → PayBatch → Trace F → Prop}
    (wrapperReadout : ∀ pin (output : ClaimWords) proof trace,
      TraceHandoff protocol pin (output.words.map UInt32.ofNat) proof trace →
      ∃ wrapper : WrapperReadout registry pin ops opening trace, Nonempty (PayReadout wrapper role output))
    (nativeChild : ∀ (child : ChildReadout PayBatch F) (assignment : FriChildOpeningWitness.Assignment),
      child.Authenticated opening assignment → child.call.checks.native ops →
      Nonempty (VerifiedChildExecution commits verify child.call))
    (readsLeaf : ∀ {call : FriRecursive.ChildCall F PayBatch},
      VerifiedChildExecution commits verify call → ∀ input output : ClaimWords,
      StepRows view history resolve .pay [input.claim] 0 output.claim → Prop)
    (leafFacts : ∀ (call : FriRecursive.ChildCall F PayBatch)
      (execution : VerifiedChildExecution commits verify call) (input output : ClaimWords),
      role call.pin .pay → call.words = input.words ++ output.words →
      ∃ facts, readsLeaf execution input output facts)
    {approved provided bytes : List UInt8} {key : Key} {batch : FriPayImport.BatchBody}
    {output : ClaimWords}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved provided (output.words.map UInt32.ofNat) bytes = some (key, batch)) :
    ∃ execution : FriBatchStages.BatchExecution Sizes Transcript Claims Domains (pinOf key)
        (output.words.map UInt32.ofNat) batch, execution.Valid verifier ∧
    ∃ trace, ∃ handoff : TraceHandoff protocol (pinOf key) (output.words.map UInt32.ofNat)
        (output.words.map UInt32.ofNat, batch) trace,
    ∃ wrapper : WrapperReadout registry (pinOf key) ops opening trace,
    ∃ readout : PayReadout wrapper role output,
      wrapper.left.Authenticated opening handoff.assignment ∧
      wrapper.right.Authenticated opening handoff.assignment ∧
      Nonempty (VerifiedChildExecution commits verify wrapper.left.call) ∧
      ∃ rightExecution : VerifiedChildExecution commits verify wrapper.right.call,
        (∃ facts, readsLeaf rightExecution readout.input readout.output facts) ∧
        NoteTrace registry (note verify) (fun _ => SettledClaim view history resolve)
          (pinOf key) output.claim := by
  obtain ⟨_, _, bodyRead, execution, valid⟩ := FriBatchStages.admitted_pay_exposes_checks accepted
  have native := FriBatchStages.checked_pay_implies_native_acceptance accepted
  obtain ⟨proof, trace, decoded, ⟨handoff⟩⟩ := accepted_bytes_supply_trace_handoff protocol native
  change FriPayImport.decodePay bytes = some proof at decoded
  have same := Option.some.inj (decoded.symm.trans bodyRead)
  subst proof
  obtain ⟨wrapper, ⟨readout⟩⟩ := wrapperReadout _ output _ trace handoff
  exact ⟨execution, valid, trace, handoff, wrapper, readout,
    checked_pay_child_supplies_settlement handoff.connected readout
      (fun child => nativeChild child handoff.assignment) readsLeaf leafFacts⟩

end FormalCash.PCD.FriPayChildExecution
