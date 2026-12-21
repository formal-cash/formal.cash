import FormalCash.PCD.Backend.FriPayImport

namespace FormalCash.PCD.FriBatchStages

open Fri (ArtifactPin)
open FriPayImport (BatchBody)

/-- The execution order of the pinned batch verifier. The abstract stage
    functions hold the codec-independent inputs and outputs of each call. -/
structure Verifier (Sizes Transcript Claims Domains : Type) where
  supportedAir : ArtifactPin → Bool
  shape : ArtifactPin → List UInt32 → BatchBody → Option Sizes
  transcript : ArtifactPin → List UInt32 → BatchBody → Sizes → Option Transcript
  openingClaims : ArtifactPin → BatchBody → Sizes → Transcript → Option (Claims × Domains)
  checkPcs : BatchBody → Transcript → Claims → Bool
  checkAtZeta : ArtifactPin → List UInt32 → BatchBody → Sizes → Transcript → Domains → Bool
  checkTerminals : BatchBody → Bool

def Verifier.run {Sizes Transcript Claims Domains : Type}
    (verifier : Verifier Sizes Transcript Claims Domains)
    (pin : ArtifactPin) (statement : List UInt32) (batch : BatchBody) : Option Unit := do
  if !verifier.supportedAir pin then return ← none
  let sizes ← verifier.shape pin statement batch
  let transcript ← verifier.transcript pin statement batch sizes
  let (claims, domains) ← verifier.openingClaims pin batch sizes transcript
  if !verifier.checkPcs batch transcript claims then return ← none
  if !verifier.checkAtZeta pin statement batch sizes transcript domains then return ← none
  if verifier.checkTerminals batch then some () else none

/-- Acceptance exposes a single compatible set of stage results. In
    particular the PCS and quotient checks reuse the same transcript and
    the domains and opening claims come from the same construction. -/
theorem verified_batch_exposes_checks {Sizes Transcript Claims Domains : Type}
    {verifier : Verifier Sizes Transcript Claims Domains}
    {pin : ArtifactPin} {statement : List UInt32} {batch : BatchBody}
    (accepts : verifier.run pin statement batch = some ()) :
    verifier.supportedAir pin = true ∧
      ∃ sizes : Sizes, ∃ transcript : Transcript, ∃ claims : Claims, ∃ domains : Domains,
        verifier.shape pin statement batch = some sizes ∧
        verifier.transcript pin statement batch sizes = some transcript ∧
        verifier.openingClaims pin batch sizes transcript = some (claims, domains) ∧
        verifier.checkPcs batch transcript claims = true ∧
        verifier.checkAtZeta pin statement batch sizes transcript domains = true ∧
        verifier.checkTerminals batch = true := by
  unfold Verifier.run at accepts
  cases supported : verifier.supportedAir pin with
  | false => simp [supported] at accepts
  | true =>
    cases shape : verifier.shape pin statement batch with
    | none => simp [supported, shape] at accepts
    | some sizes =>
      cases replay : verifier.transcript pin statement batch sizes with
      | none => simp [supported, shape, replay] at accepts
      | some transcript =>
        cases requests : verifier.openingClaims pin batch sizes transcript with
        | none => simp [supported, shape, replay, requests] at accepts
        | some result =>
          obtain ⟨claims, domains⟩ := result
          cases pcs : verifier.checkPcs batch transcript claims with
          | false => simp [supported, shape, replay, requests, pcs] at accepts
          | true =>
            cases atZeta : verifier.checkAtZeta pin statement batch sizes transcript domains with
            | false => simp [supported, shape, replay, requests, pcs, atZeta] at accepts
            | true =>
              have terminals : verifier.checkTerminals batch = true := by
                simpa [supported, shape, replay, requests, pcs, atZeta] using accepts
              exact ⟨rfl, sizes, transcript, claims, domains, rfl, replay, requests, pcs, atZeta, terminals⟩

def Verifier.verify {Key Sizes Transcript Claims Domains : Type}
    (verifier : Verifier Sizes Transcript Claims Domains) (pinOf : Key → ArtifactPin)
    (key : Key) (words : List UInt32) (body : BatchBody) : Bool :=
  (verifier.run (pinOf key) words body).isSome

/-- Connect the checked Pay decoder to the structural verifier, keeping
    the decoded batch and the statement fixed across the boundary. -/
theorem admitted_pay_exposes_checks {Key Sizes Transcript Claims Domains : Type}
    {verifier : Verifier Sizes Transcript Claims Domains} {pinOf : Key → ArtifactPin}
    {decodeVerifier : List UInt8 → Option Key}
    {approved provided bytes : List UInt8} {statement : List UInt32} {key : Key} {batch : BatchBody}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved provided statement bytes = some (key, batch)) :
    approved = provided ∧ decodeVerifier approved = some key ∧
    FriPayImport.decodePay bytes = some (statement, batch) ∧
    verifier.supportedAir (pinOf key) = true ∧
    ∃ sizes transcript claims domains,
      verifier.shape (pinOf key) statement batch = some sizes ∧
      verifier.transcript (pinOf key) statement batch sizes = some transcript ∧
      verifier.openingClaims (pinOf key) batch sizes transcript = some (claims, domains) ∧
      verifier.checkPcs batch transcript claims = true ∧
      verifier.checkAtZeta (pinOf key) statement batch sizes transcript domains = true ∧
      verifier.checkTerminals batch = true := by
  obtain ⟨same, keyRead, bodyRead, verified⟩ :=
    FriPayImport.checked_pay_import_binds_decoded_batch accepted
  have runs : verifier.run (pinOf key) statement batch = some () := by
    cases run : verifier.run (pinOf key) statement batch with
    | none => simp [Verifier.verify, run] at verified
    | some value => cases value; rfl
  exact ⟨same, keyRead, bodyRead, verified_batch_exposes_checks runs⟩

/-- The proof-system interface uses the exact batch and attached words
    returned by the Pay reader. The PCS projection stops before the
    quotient and terminal checks. -/
def Verifier.native {Sizes Transcript Claims Domains : Type}
    (verifier : Verifier Sizes Transcript Claims Domains) :
    FriAdmission.NativeInput (List UInt32 × BatchBody) where
  decode _ bytes := FriPayImport.decodePay bytes
  metadata pin statement proof := statement == proof.1 && verifier.supportedAir pin
  pcs pin statement proof :=
    ((do
      let sizes ← verifier.shape pin statement proof.2
      let transcript ← verifier.transcript pin statement proof.2 sizes
      let (claims, _) ← verifier.openingClaims pin proof.2 sizes transcript
      return verifier.checkPcs proof.2 transcript claims) : Option Bool).getD false
  batch pin statement proof := (verifier.run pin statement proof.2).isSome

theorem checked_pay_implies_native_acceptance {Key Sizes Transcript Claims Domains : Type}
    {verifier : Verifier Sizes Transcript Claims Domains} {pinOf : Key → ArtifactPin}
    {decodeVerifier : List UInt8 → Option Key}
    {approved provided bytes : List UInt8} {statement : List UInt32} {key : Key} {batch : BatchBody}
    (accepted : FriPayImport.checkedPayImport decodeVerifier (verifier.verify pinOf)
      approved provided statement bytes = some (key, batch)) :
    verifier.native.accepts (pinOf key) statement bytes = true := by
  obtain ⟨_, _, decode, verified⟩ := FriPayImport.checked_pay_import_binds_decoded_batch accepted
  obtain ⟨_, _, _, supported, sizes, transcript, claims, domains, shape, replay, requests, pcs, _, _⟩ :=
    admitted_pay_exposes_checks accepted
  simpa [FriAdmission.NativeInput.accepts, Verifier.native, decode, supported, shape,
    replay, requests, pcs, Verifier.verify] using verified

end FormalCash.PCD.FriBatchStages
