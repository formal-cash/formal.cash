import FormalCash.PCD.Backend.FriBatchStages
import FormalCash.PCD.Backend.FriPayTrace

namespace FormalCash.PCD.FriPayQualification

open Fri (ArtifactPin)
open FriAdmission FriAcceptedChildren FriPayTrace FriWrappers FriDecomposition
open FriAcceptedSettlement AuthenticatedReplay

theorem facts_to_settled_pay {view : SettlementView} {history : List Qualification.Event}
    {resolve : NoteClaim → Qualification.OutputRef} {input output : NoteClaim}
    (facts : StepRows view history resolve .pay [input] 0 output) :
    SettledClaim view history resolve .pay [input] output := by
  have arity := FriLocalStep.amount_rows_arity facts.amounts
  rw [facts.correctAction] at arity
  have outputCount : facts.outputNotes.length = 1 := (congrArg Prod.snd arity).symm
  have inBounds : 0 < facts.event.amounts.length := by
    rw [facts.ledger.outputAmounts, List.length_map, outputCount]
    decide
  exact checked_step_rows_settle_claim facts inBounds

/-- Compose the Pay slice with one explicit proof-system interface.
    Compiler readout and the canonical settlement projection supply the
    leaf facts. The final legality proof is independent of that readout. -/
theorem admitted_pay_has_settled_trace
    {Key Sizes Transcript Claims Domains F : Type} [Lean.Grind.CommRing F]
    {verifier : FriBatchStages.Verifier Sizes Transcript Claims Domains}
    (protocol : Protocol (F := F) verifier.native)
    {pinOf : Key → ArtifactPin} {decodeVerifier : List UInt8 → Option Key}
    {registry : List ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol (List UInt32 × FriPayImport.BatchBody) F}
    {verify : WordVerifier} {role : ArtifactPin → Qualification.Action → Prop}
    {view : SettlementView} {history : List Qualification.Event}
    {resolve : NoteClaim → Qualification.OutputRef}
    (wrapperReadout : ∀ pin (output : ClaimWords) proof trace,
      protocol.commitsTrace pin (output.words.map UInt32.ofNat) proof trace →
      SatisfyingTrace trace →
      ∃ wrapper : WrapperReadout registry pin ops opening trace, Nonempty (PayReadout wrapper role output))
    (nativeChild : ∀ (child : ChildReadout (List UInt32 × FriPayImport.BatchBody) F)
      (assignment : FriChildOpeningWitness.Assignment),
      child.Authenticated opening assignment → child.call.checks.native ops →
      verify child.call.pin child.call.words)
    (settlementFacts : ∀ leaf input output, step verify role leaf .pay [input] output →
      Nonempty (StepRows view history resolve .pay [input] 0 output))
    {approved provided bytes : List UInt8} {key : Key} {batch : FriPayImport.BatchBody}
    {output : ClaimWords}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved provided (output.words.map UInt32.ofNat) bytes = some (key, batch)) :
    ∃ trace,
      protocol.commitsTrace (pinOf key) (output.words.map UInt32.ofNat)
        (output.words.map UInt32.ofNat, batch) trace ∧
      SatisfyingTrace trace ∧
      ∃ wrapper : WrapperReadout registry (pinOf key) ops opening trace,
        ∃ assignment, wrapper.left.Authenticated opening assignment ∧
          wrapper.right.Authenticated opening assignment ∧
          NoteTrace registry (note verify) (fun _ => SettledClaim view history resolve)
            (pinOf key) output.claim := by
  have native := FriBatchStages.checked_pay_implies_native_acceptance accepted
  obtain ⟨proof, trace, decoded, ⟨handoff⟩⟩ :=
    accepted_bytes_supply_trace_handoff protocol native
  obtain ⟨_, _, payDecoded, _⟩ := FriPayImport.checked_pay_import_binds_decoded_batch accepted
  change FriPayImport.decodePay bytes = some proof at decoded
  have same := Option.some.inj (decoded.symm.trans payDecoded)
  subst proof
  obtain ⟨wrapper, ⟨readout⟩⟩ := wrapperReadout _ output _ trace handoff.committed handoff.satisfied
  obtain ⟨left, right, prior, transition⟩ :=
    pay_reads_from_assignment handoff.connected readout nativeChild
  obtain ⟨facts⟩ := settlementFacts _ _ _ transition
  have leftEdge : Child registry (pinOf key) wrapper.left.call.pin :=
    ⟨wrapper.ordered.leftRegistered, by simp [wrapper.ordered.slots]⟩
  have rightEdge : Child registry (pinOf key) wrapper.right.call.pin :=
    ⟨wrapper.ordered.rightRegistered, by simp [wrapper.ordered.slots]⟩
  exact ⟨trace, handoff.committed, handoff.satisfied, wrapper, handoff.assignment, left, right,
    .pay leftEdge rightEdge prior (facts_to_settled_pay facts)⟩

end FormalCash.PCD.FriPayQualification
