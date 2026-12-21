import FormalCash.PCD.Backend.FriPayImport

namespace FormalCash.PCD.FriBatchStages

open Fri (ArtifactPin)
open FriPayImport (BatchBody)

structure OpeningRequest (Claims Domains : Type) where
  commitments : Claims
  quotientDomains : Domains
  preprocessedIndex : Option Nat

/-- Abstract operations in the execution order of the pinned verifier.
    Both consumers receive the complete request from the same builder. -/
structure Verifier (Sizes Transcript Claims Domains : Type) where
  supportedAir : ArtifactPin → Bool
  shape : ArtifactPin → List UInt32 → BatchBody → Option Sizes
  transcript : ArtifactPin → List UInt32 → BatchBody → Sizes → Option Transcript
  openingRequest : ArtifactPin → BatchBody → Sizes → Transcript → Option (OpeningRequest Claims Domains)
  checkPcs : BatchBody → Transcript → OpeningRequest Claims Domains → Bool
  checkAtZeta : ArtifactPin → List UInt32 → BatchBody → Sizes → Transcript →
    OpeningRequest Claims Domains → Bool
  checkTerminals : BatchBody → Bool

variable {Sizes Transcript Claims Domains : Type}

/-- The pin, public values and batch are part of the execution's type. -/
structure BatchExecution (Sizes Transcript Claims Domains : Type)
    (_pin : ArtifactPin) (_words : List UInt32) (_batch : BatchBody) where
  sizes : Sizes
  transcript : Transcript
  request : OpeningRequest Claims Domains

variable {pin : ArtifactPin} {statement : List UInt32} {batch : BatchBody}

structure BatchExecution.Valid (execution : BatchExecution Sizes Transcript Claims Domains pin statement batch)
    (verifier : Verifier Sizes Transcript Claims Domains) : Prop where
  supported : verifier.supportedAir pin = true
  shape : verifier.shape pin statement batch = some execution.sizes
  transcript : verifier.transcript pin statement batch execution.sizes = some execution.transcript
  openings : verifier.openingRequest pin batch execution.sizes execution.transcript = some execution.request
  pcs : verifier.checkPcs batch execution.transcript execution.request = true
  atZeta : verifier.checkAtZeta pin statement batch execution.sizes execution.transcript execution.request = true
  terminal : verifier.checkTerminals batch = true

def Verifier.prepare (verifier : Verifier Sizes Transcript Claims Domains)
    (pin : ArtifactPin) (statement : List UInt32) (batch : BatchBody) :
    Option (BatchExecution Sizes Transcript Claims Domains pin statement batch) := do
  if !verifier.supportedAir pin then return ← none
  let sizes ← verifier.shape pin statement batch
  let transcript ← verifier.transcript pin statement batch sizes
  let request ← verifier.openingRequest pin batch sizes transcript
  return ⟨sizes, transcript, request⟩

def Verifier.execute (verifier : Verifier Sizes Transcript Claims Domains)
    (pin : ArtifactPin) (statement : List UInt32) (batch : BatchBody) :
    Option (BatchExecution Sizes Transcript Claims Domains pin statement batch) := do
  let execution ← verifier.prepare pin statement batch
  if !verifier.checkPcs batch execution.transcript execution.request then return ← none
  if !verifier.checkAtZeta pin statement batch execution.sizes execution.transcript execution.request then
    return ← none
  if verifier.checkTerminals batch then some execution else none

def Verifier.run (verifier : Verifier Sizes Transcript Claims Domains)
    (pin : ArtifactPin) (statement : List UInt32) (batch : BatchBody) : Option Unit :=
  (verifier.execute pin statement batch).map fun _ => ()

private theorem prepared_inputs {verifier : Verifier Sizes Transcript Claims Domains}
    {execution : BatchExecution Sizes Transcript Claims Domains pin statement batch}
    (prepared : verifier.prepare pin statement batch = some execution) :
    verifier.supportedAir pin = true ∧ verifier.shape pin statement batch = some execution.sizes ∧
    verifier.transcript pin statement batch execution.sizes = some execution.transcript ∧
    verifier.openingRequest pin batch execution.sizes execution.transcript = some execution.request := by
  cases supported : verifier.supportedAir pin <;> simp [Verifier.prepare, supported] at prepared
  case true =>
    cases shape : verifier.shape pin statement batch <;> simp [shape] at prepared
    case some sizes =>
      cases replay : verifier.transcript pin statement batch sizes <;> simp [replay] at prepared
      case some state =>
        cases request : verifier.openingRequest pin batch sizes state <;> simp [request] at prepared
        case some openings =>
          subst execution
          exact ⟨rfl, rfl, replay, request⟩

theorem execute_iff_valid {verifier : Verifier Sizes Transcript Claims Domains}
    {execution : BatchExecution Sizes Transcript Claims Domains pin statement batch} :
    verifier.execute pin statement batch = some execution ↔ execution.Valid verifier := by
  constructor
  · intro executed
    cases prepared : verifier.prepare pin statement batch with
    | none => simp [Verifier.execute, prepared] at executed
    | some proposed =>
      cases pcs : verifier.checkPcs batch proposed.transcript proposed.request <;>
        simp [Verifier.execute, prepared, pcs] at executed
      case true =>
        cases zeta : verifier.checkAtZeta pin statement batch proposed.sizes proposed.transcript proposed.request <;>
          simp [zeta] at executed
        case true =>
          cases terminal : verifier.checkTerminals batch <;> simp [terminal] at executed
          case true =>
            subst execution
            obtain ⟨air, shape, replay, request⟩ := prepared_inputs prepared
            exact ⟨air, shape, replay, request, pcs, zeta, terminal⟩
  · intro valid
    rcases execution with ⟨sizes, transcript, request⟩
    rcases valid with ⟨air, shape, replay, openings, pcs, zeta, terminal⟩
    simp [Verifier.execute, Verifier.prepare, air, shape, replay, openings, pcs, zeta, terminal] at *

theorem verified_batch_iff_execution {verifier : Verifier Sizes Transcript Claims Domains} :
    verifier.run pin statement batch = some () ↔
      ∃ execution : BatchExecution Sizes Transcript Claims Domains pin statement batch, execution.Valid verifier := by
  unfold Verifier.run
  constructor
  · intro accepted
    cases executed : verifier.execute pin statement batch with
    | none => simp [executed] at accepted
    | some execution => exact ⟨execution, execute_iff_valid.mp executed⟩
  · rintro ⟨execution, valid⟩
    rw [execute_iff_valid.mpr valid]
    rfl

theorem verified_batch_exposes_checks {verifier : Verifier Sizes Transcript Claims Domains}
    (accepts : verifier.run pin statement batch = some ()) :
    ∃ execution : BatchExecution Sizes Transcript Claims Domains pin statement batch, execution.Valid verifier :=
  verified_batch_iff_execution.mp accepts

def Verifier.verify {Key : Type} (verifier : Verifier Sizes Transcript Claims Domains)
    (pinOf : Key → ArtifactPin) (key : Key) (words : List UInt32) (body : BatchBody) : Bool :=
  (verifier.run (pinOf key) words body).isSome

theorem admitted_pay_exposes_checks {Key : Type}
    {verifier : Verifier Sizes Transcript Claims Domains} {pinOf : Key → ArtifactPin}
    {decodeVerifier : List UInt8 → Option Key}
    {approved provided bytes : List UInt8} {key : Key}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved provided statement bytes = some (key, batch)) :
    approved = provided ∧ decodeVerifier approved = some key ∧
    FriPayImport.decodePay bytes = some (statement, batch) ∧
    ∃ execution : BatchExecution Sizes Transcript Claims Domains (pinOf key) statement batch,
      execution.Valid verifier := by
  obtain ⟨same, keyRead, bodyRead, verified⟩ :=
    FriPayImport.checked_pay_import_binds_decoded_batch accepted
  have runs : verifier.run (pinOf key) statement batch = some () := by
    cases run : verifier.run (pinOf key) statement batch with
    | none => simp [Verifier.verify, run] at verified
    | some value => cases value; rfl
  exact ⟨same, keyRead, bodyRead, verified_batch_exposes_checks runs⟩

/-- Provisioning supplies the expected bytes and registry pin independently
    of the candidate proof and verifier presented to the importer. -/
structure ApprovedPayArtifact (registry : List ArtifactPin) where
  bytes : List UInt8
  pin : ArtifactPin
  registered : pin ∈ registry
  checked : pin.check registry pin = true

theorem approved_pay_exposes_pinned_execution {Key : Type}
    {verifier : Verifier Sizes Transcript Claims Domains} {pinOf : Key → ArtifactPin}
    {decodeVerifier : List UInt8 → Option Key} {registry : List ArtifactPin}
    (approved : ApprovedPayArtifact registry)
    (reconstructs : ∀ key, decodeVerifier approved.bytes = some key → pinOf key = approved.pin)
    {provided bytes : List UInt8} {key : Key}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved.bytes provided statement bytes = some (key, batch)) :
    approved.bytes = provided ∧ pinOf key = approved.pin ∧ approved.pin ∈ registry ∧
    FriPayImport.decodePay bytes = some (statement, batch) ∧
    ∃ execution : BatchExecution Sizes Transcript Claims Domains approved.pin statement batch,
      execution.Valid verifier := by
  obtain ⟨bytesMatch, keyRead, bodyRead, execution, valid⟩ := admitted_pay_exposes_checks accepted
  have keyPin := reconstructs key keyRead
  exact ⟨bytesMatch, keyPin, approved.registered, bodyRead, keyPin ▸ ⟨execution, valid⟩⟩

/-- The standalone PCS projection uses the same preparation as the full
    execution and remains defined even when a later check rejects. -/
def Verifier.native (verifier : Verifier Sizes Transcript Claims Domains) :
    FriAdmission.NativeInput (List UInt32 × BatchBody) where
  decode _ bytes := FriPayImport.decodePay bytes
  metadata pin statement proof := statement == proof.1 && verifier.supportedAir pin
  pcs pin statement proof :=
    ((verifier.prepare pin statement proof.2).map fun execution =>
      verifier.checkPcs proof.2 execution.transcript execution.request).getD false
  batch pin statement proof := (verifier.run pin statement proof.2).isSome

theorem valid_execution_binds_pcs {verifier : Verifier Sizes Transcript Claims Domains}
    {execution : BatchExecution Sizes Transcript Claims Domains pin statement batch}
    (valid : execution.Valid verifier) :
    verifier.prepare pin statement batch = some execution ∧
    verifier.native.pcs pin statement (statement, batch) = true := by
  have prepared : verifier.prepare pin statement batch = some execution := by
    rcases execution with ⟨sizes, transcript, request⟩
    simp [Verifier.prepare, valid.supported, valid.shape, valid.transcript, valid.openings]
  exact ⟨prepared, by simp [Verifier.native, prepared, valid.pcs]⟩

theorem checked_pay_implies_native_acceptance {Key : Type}
    {verifier : Verifier Sizes Transcript Claims Domains} {pinOf : Key → ArtifactPin}
    {decodeVerifier : List UInt8 → Option Key}
    {approved provided bytes : List UInt8} {key : Key}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved provided statement bytes = some (key, batch)) :
    verifier.native.accepts (pinOf key) statement bytes = true := by
  obtain ⟨_, _, decode, execution, valid⟩ := admitted_pay_exposes_checks accepted
  have prepared := (valid_execution_binds_pcs valid).1
  have run := verified_batch_iff_execution.mpr ⟨execution, valid⟩
  simp [FriAdmission.NativeInput.accepts, Verifier.native, decode, valid.supported, prepared, valid.pcs, run]

end FormalCash.PCD.FriBatchStages
