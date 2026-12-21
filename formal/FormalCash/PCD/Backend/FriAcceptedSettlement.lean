import FormalCash.PCD.Backend.FriAcceptedChildren
import FormalCash.PCD.Backend.FriAuthorization

namespace FormalCash.PCD.FriAcceptedSettlement

open Qualification Fri FriWrappers FriDecomposition FriLocalStep FriSettlementWitness
open FriAuthorization AuthenticatedReplay

/-- Output fields issued by the monetary table, tied to its selected
    slot and to the event fact authenticated in the canonical history. -/
structure OutputBinding (output : NoteClaim) (asset transition : Hash32)
    (fact : EventFactV1) (root : Digest) (eventIndex slot : Nat) (commitments : List Hash32) : Prop where
  index : output.outputIndex.toNat = slot
  sameAsset : output.context.asset = asset
  sameEvent : output.eventId = eventId output.context fact.txid transition
  samePrefix : output.prefixRoot = root
  sameHeight : output.height = fact.height
  samePosition : output.txPosition = fact.txPosition
  sameRank : output.eventRank.toNat = eventIndex
  sameCommitment : commitments[slot]? = some output.commitment

/-- Compiler readout for a monetary leaf. This records individual decoded
    row checks and canonical index links, including the selected claim's
    event identity and its commitment. It carries no ledger legality result. -/
structure StepRows (view : SettlementView) (history : List Event)
    (resolve : NoteClaim → OutputRef) (action : Action) (parents : List NoteClaim)
    (slot : Nat) (output : NoteClaim) where
  event : Event
  correctAction : event.action = action
  parentRefs : event.inputs = parents.map resolve
  inputNotes : List (List Nat)
  outputNotes : List (List Nat)
  amounts : AmountRows event.action inputNotes outputNotes
  ledger : LedgerLinks history event inputNotes outputNotes
  observed : FactPaths
  canonical : FactPaths
  count : Nat
  blockIndex : Nat
  eventIndex : Nat
  root : Digest
  binding : ComparedOpenings observed canonical count
  observedPaths : Authenticates observed count blockIndex eventIndex root
  canonicalPaths : Authenticates canonical count blockIndex eventIndex root
  tx : Spec.ZcashV7Tx
  transition : Hash32
  network : UInt8
  block : BlockEffects
  position : Nat
  effects : TxEffects
  txAt : view.txAt event.ordinal = some tx
  indexed : view.factFor tx = some canonical.fact
  confirmed : view.chain.confirmed tx
  projectedFact : PCD.project network block position effects = some canonical.fact
  payloads : effects.oprets = Spec.opReturnPayloads tx.outputs
  validAsset : view.asset.isValid
  validTransition : transition.isValid
  hashes : HashMatches view.hash view.asset transition
  assetMap : AssetMapRow observed.fact view.asset transition
  projection : view.project observed.fact transition = some event
  genesisAuthority : Spec.ZcashOutpoint
  slots : CarrierSlots view.carrierFor genesisAuthority observed.fact event.action event.inputs
  outputRef : resolve output = (event.ordinal, slot)
  outputCommitments : List Hash32
  outputBinding : OutputBinding output view.asset transition observed.fact root eventIndex slot outputCommitments

def SettledClaim (view : SettlementView) (history : List Event) (resolve : NoteClaim → OutputRef)
    (action : Action) (parents : List NoteClaim) (output : NoteClaim) : Prop :=
  ∃ (event : Event) (tx : Spec.ZcashV7Tx) (transition : Hash32) (slot : Nat)
    (fact : FactPaths) (count blockIndex eventIndex : Nat)
    (commitments : List Hash32),
    CanonicalReplay.Local history event ∧ Settled view event ∧
    event.action = action ∧ event.inputs = parents.map resolve ∧
    resolve output = (event.ordinal, slot) ∧ slot < event.amounts.length ∧
    view.txAt event.ordinal = some tx ∧ view.factFor tx = some fact.fact ∧
    view.project fact.fact transition = some event ∧
    Authenticates fact count blockIndex eventIndex output.prefixRoot ∧
    OutputBinding output view.asset transition fact.fact output.prefixRoot eventIndex slot commitments

/-- Pay, Split and Merge use the same authorization proof after the
    action's arithmetic and carrier checks have been extracted. -/
theorem checked_step_rows_settle_claim {view : SettlementView} {history : List Event}
    {resolve : NoteClaim → OutputRef} {action parents slot output}
    (rows : StepRows view history resolve action parents slot output)
    (inBounds : slot < rows.event.amounts.length) :
    SettledClaim view history resolve action parents output := by
  obtain ⟨legal, settled, _⟩ := monetary_settlement_from_authorized_map rows.amounts rows.ledger
    rows.binding rows.observedPaths rows.canonicalPaths rows.txAt rows.indexed rows.confirmed
    rows.projectedFact rows.payloads rows.validAsset rows.validTransition rows.hashes rows.assetMap
    rows.projection rows.slots
  have same := authenticated_fact_matches_index rows.binding rows.observedPaths rows.canonicalPaths
  have binding : OutputBinding output view.asset rows.transition rows.canonical.fact
      rows.root rows.eventIndex slot rows.outputCommitments := same ▸ rows.outputBinding
  exact ⟨rows.event, rows.tx, rows.transition, slot, rows.canonical, rows.count, rows.blockIndex,
    rows.eventIndex, rows.outputCommitments, legal, settled, rows.correctAction, rows.parentRefs,
    rows.outputRef, inBounds, rows.txAt, rows.indexed, same ▸ rows.projection,
    binding.samePrefix.symm ▸ rows.canonicalPaths, binding.samePrefix.symm ▸ binding⟩

/-- The compiler is responsible for extracting this readout from the
    verified leaf words. The action arity and selected output bound are
    derived from the same checked statement and monetary rows. -/
def StepCompiler (view : SettlementView) (history : List Event) (resolve : NoteClaim → OutputRef)
    (verify : WordVerifier) (role : ArtifactPin → Action → Prop) : Prop :=
  ∀ pin action (inputs outputs : List ClaimWords) slot output,
    role pin action →
    action.arity = (inputs.length, outputs.length) →
    (outputs[slot]?).map ClaimWords.claim = some output →
    verify pin (inputs.flatMap ClaimWords.words ++ outputs.flatMap ClaimWords.words) →
    Nonempty (StepRows view history resolve action (inputs.map ClaimWords.claim) slot output)

theorem verified_step_settles_claim {view : SettlementView} {history : List Event}
    {resolve : NoteClaim → OutputRef} {verify : WordVerifier} {role : ArtifactPin → Action → Prop}
    (compiler : StepCompiler view history resolve verify role)
    {pin : ArtifactPin} {action parents output}
    (checked : step verify role pin action parents output) :
    SettledClaim view history resolve action parents output := by
  obtain ⟨inputs, outputs, slot, purpose, arity, links, selected, verified⟩ := checked
  obtain ⟨rows⟩ := compiler pin action inputs outputs slot output purpose arity selected verified
  have slotBound : slot < outputs.length := by
    by_cases inside : slot < outputs.length
    · exact inside
    · have empty := List.getElem?_eq_none (l := outputs) (i := slot) (by omega)
      simp [empty] at selected
  have ledgerArity := amount_rows_arity rows.amounts
  have outBound : slot < rows.event.amounts.length := by
    have length : rows.event.amounts.length = rows.outputNotes.length := by simp [rows.ledger.outputAmounts]
    have same : rows.outputNotes.length = outputs.length := by
      rw [rows.correctAction, arity] at ledgerArity
      exact (Prod.mk.inj ledgerArity).2.symm
    omega
  exact links ▸ checked_step_rows_settle_claim rows outBound

/-- Apply the checked local relation in every branch of the ranked adapter.
    Merge inherits both smaller parent ranks from the explicit Pair proof. -/
theorem settled_decomposition_from_verified_wrappers {registry : List ArtifactPin}
    {view : SettlementView} {history : List Event} {resolve : NoteClaim → OutputRef}
    {verify : WordVerifier} {role : ArtifactPin → Action → Prop}
    (unique : UniqueVerifiers registry)
    (checked : ∀ pin ∈ registry, ArtifactPin.check registry pin pin = true)
    (openWrapper : ∀ pin ∈ registry, ∀ claim, note verify pin claim →
      NoteTrace registry (note verify) (step verify role) pin claim)
    (compiler : StepCompiler view history resolve verify role) :
    LocalDecomposition (RegisteredAcceptance registry (note verify)) (SettledClaim view history resolve) :=
  local_decomposition_of_refined_trace unique checked openWrapper
    (fun _ _ _ _ _ valid => verified_step_settles_claim compiler valid)

end FormalCash.PCD.FriAcceptedSettlement
