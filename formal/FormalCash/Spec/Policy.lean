/-
  FormalCash/Spec/Policy.lean

  FormalCash note, spend-authorization, programmable policy, and transition
  validity specification:
  - `SpendAuth` (`bonsaiCarrier | slhDsa | mlDsa | policy` — NO one-time `wotsPlus`)
  - `Policy` (`unconditional | vesting | htlc | threshold`)
  - `Note`, `SpendWitness`, `Transition` (NO free `txDigest` field; deterministic `bodyHashCall`/`bodyDigest`)
  - `validTransition`: enforces `Nodup` on input seals & L1 outpoints, `amount > 0`,
    value conservation, SpendAuth, HTLC preimage/timeout rules, and aggregated
    multi-input vesting preservation.
-/

import FormalCash.Spec.ZcashV7

namespace FormalCash.Spec

open FormalCash

/-! ### Spend Authorization & Programmable Policies -/

/-- Stateless spend authorization modes (ADR-003: NO one-time `wotsPlus`). -/
inductive SpendAuth where
  | bonsaiCarrier
  | slhDsa (pubkey : Hash32)
  | mlDsa (pubkey : Hash32)
  | policy
  deriving DecidableEq, Repr, BEq

namespace SpendAuth

def toTag : SpendAuth → UInt8
  | .bonsaiCarrier => 0x01
  | .slhDsa _      => 0x02
  | .mlDsa _       => 0x03
  | .policy        => 0x04

def encodePayload : SpendAuth → List UInt8
  | .bonsaiCarrier => []
  | .slhDsa pk     => pk.toBytes
  | .mlDsa pk      => pk.toBytes
  | .policy        => []

end SpendAuth

/-- Programmable note covenants supported in Phase 1. -/
inductive Policy where
  | unconditional
  | vesting (grantId : Hash32) (beneficiary : Hash32)
            (cliffHeight : Nat) (endHeight : Nat) (totalGrant : Nat)
  | htlc (hashlock : Hash32) (recipient : Hash32)
         (refund : Hash32) (timeoutHeight : Nat)
  | threshold (m : Nat) (signers : List Hash32)
  deriving DecidableEq, Repr, BEq

namespace Policy

/-- Canonical deterministic encoding of `Policy` for note commitments. -/
def encode : Policy → List UInt8
  | .unconditional => [0x00]
  | .vesting grantId beneficiary cliffHeight endHeight totalGrant =>
      0x01 :: (grantId.toBytes ++ beneficiary.toBytes ++
        u64LeBytes (UInt64.ofNat cliffHeight) ++
        u64LeBytes (UInt64.ofNat endHeight) ++
        u64LeBytes (UInt64.ofNat totalGrant))
  | .htlc hashlock recipient refund timeoutHeight =>
      0x02 :: (hashlock.toBytes ++ recipient.toBytes ++ refund.toBytes ++
        u64LeBytes (UInt64.ofNat timeoutHeight))
  | .threshold m signers =>
      0x03 :: (u64LeBytes (UInt64.ofNat m) ++ encodeList Hash32.toBytes signers)

end Policy

/-! ### Vesting Schedule Arithmetic -/

/-- Linear cliff-vesting unlocked amount at `blockHeight`. -/
def vestedAmount (cliffHeight endHeight totalAmount blockHeight : Nat) : Nat :=
  if blockHeight < cliffHeight then
    0
  else if endHeight ≤ blockHeight then
    totalAmount
  else
    totalAmount * (blockHeight - cliffHeight) / (endHeight - cliffHeight)

/-- Required remaining locked (unvested) amount at `blockHeight`. -/
def unvestedAmount (cliffHeight endHeight totalAmount blockHeight : Nat) : Nat :=
  totalAmount - vestedAmount cliffHeight endHeight totalAmount blockHeight

theorem vestedAmount_before_cliff {cliffHeight endHeight totalAmount blockHeight : Nat}
    (h : blockHeight < cliffHeight) :
    vestedAmount cliffHeight endHeight totalAmount blockHeight = 0 := by
  simp [vestedAmount, h]

theorem unvestedAmount_before_cliff {cliffHeight endHeight totalAmount blockHeight : Nat}
    (h : blockHeight < cliffHeight) :
    unvestedAmount cliffHeight endHeight totalAmount blockHeight = totalAmount := by
  simp [unvestedAmount, vestedAmount_before_cliff h]

theorem vestedAmount_le_total (cliffHeight endHeight totalAmount blockHeight : Nat) :
    vestedAmount cliffHeight endHeight totalAmount blockHeight ≤ totalAmount := by
  unfold vestedAmount
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · rename_i h1 h2
      have hpos : 0 < endHeight - cliffHeight := by omega
      have hmul : totalAmount * (blockHeight - cliffHeight) ≤
                  totalAmount * (endHeight - cliffHeight) :=
        Nat.mul_le_mul_left totalAmount (by omega)
      calc totalAmount * (blockHeight - cliffHeight) / (endHeight - cliffHeight)
          ≤ totalAmount * (endHeight - cliffHeight) / (endHeight - cliffHeight) :=
            Nat.div_le_div_right hmul
        _ = totalAmount := Nat.mul_div_cancel totalAmount hpos

/-! ### Notes, Witnesses, and Transitions -/

/-- A single CSV asset note bound to a blinded PQ Bonsai seal. -/
structure Note where
  assetId : Hash32
  amount : Nat
  ownerSeal : BlindedSeal
  spendAuth : SpendAuth
  policy : Policy
  nonce : Hash32
  deriving DecidableEq, Repr, BEq

namespace Note

/-- Canonical `HashCall.note` committing to every field of `Note`. -/
def hashCall (n : Note) : HashCall :=
  HashCall.note n.assetId (UInt64.ofNat n.amount) n.ownerSeal n.spendAuth.toTag
    (encodeBytes n.spendAuth.encodePayload ++ n.policy.encode) n.nonce

/-- Deterministic note commitment under a `HashCall` evaluator. -/
def commitment (eval : HashCall → Hash32) (n : Note) : Hash32 :=
  eval n.hashCall

/-- Extract the vesting `grantId` if this note is subject to a vesting policy. -/
def vestingGrantId? (n : Note) : Option Hash32 :=
  match n.policy with
  | .vesting g _ _ _ _ => some g
  | _ => none

/-- Proportional unvested portion of this note at `blockHeight`. -/
def unvestedShare (n : Note) (blockHeight : Nat) : Nat :=
  match n.policy with
  | .vesting _ _ cliff end_ _ => unvestedAmount cliff end_ n.amount blockHeight
  | _ => 0

/-- Full grant unvested floor implied by this note's vesting schedule at `blockHeight`. -/
def unvestedGrantFloor (n : Note) (blockHeight : Nat) : Nat :=
  match n.policy with
  | .vesting _ _ cliff end_ totalGrant => unvestedAmount cliff end_ totalGrant blockHeight
  | _ => 0

/-- Basic well-formedness for a note belonging to `assetId`. -/
def isWellFormed (assetId : Hash32) (n : Note) : Prop :=
  n.assetId = assetId ∧
  n.amount > 0 ∧
  n.amount < 2 ^ 64 ∧
  n.ownerSeal.isValid ∧
  n.nonce.isValid ∧
  (encodeBytes n.spendAuth.encodePayload ++ n.policy.encode).length < 2 ^ 32

end Note

/-- Spend authorization witness attached to a transition input. -/
inductive AuthProof where
  | bonsaiCarrierWitness (txid : Hash32) (vout : UInt32)
  | slhDsaSig (sig : Hash32)
  | mlDsaSig (sig : Hash32)
  | policyOnly
  deriving DecidableEq, Repr, BEq

/-- Policy satisfaction witness attached to a transition input. -/
inductive PolicyWitness where
  | none
  | vestingClaim (beneficiarySig : Hash32)
  | htlcClaim (preimage : List UInt8) (recipientSig : Hash32)
  | htlcRefund (refundSig : Hash32)
  | thresholdSigs (sigs : List (Hash32 × Hash32))
  deriving DecidableEq, Repr, BEq

/-- Full spend witness opening a blinded seal and satisfying auth + policy. -/
structure SpendWitness where
  sealOpening : Seal
  authProof : AuthProof
  policyWitness : PolicyWitness
  deriving DecidableEq, Repr, BEq

/-- A single spent input note paired with its witness. -/
structure TransitionInput where
  note : Note
  witness : SpendWitness
  deriving DecidableEq, Repr, BEq

/--
  Off-chain CSV state transition.
  Intentionally carries **NO free `txDigest` field**: the digest is derived
  deterministically from `genesisId`, `assetId`, input/output note commitments,
  `burnAmount`, and `blockHeight` via `bodyHashCall` / `bodyDigest`.
-/
structure Transition where
  inputs : List TransitionInput
  outputs : List Note
  burnAmount : Nat
  blockHeight : Nat
  deriving DecidableEq, Repr, BEq

/-- Deterministic `HashCall.body` for a transition (binds genesis, asset, inputs, outputs, burn, height). -/
def bodyHashCall (eval : HashCall → Hash32) (genesisId assetId : Hash32)
    (tx : Transition) : HashCall :=
  HashCall.body genesisId assetId
    (tx.inputs.map (fun inp => inp.note.commitment eval))
    (tx.outputs.map (fun out => out.commitment eval))
    (UInt64.ofNat tx.burnAmount)
    (UInt64.ofNat tx.blockHeight)

/-- Deterministic transition body digest. -/
def bodyDigest (eval : HashCall → Hash32) (genesisId assetId : Hash32)
    (tx : Transition) : Hash32 :=
  eval (bodyHashCall eval genesisId assetId tx)

/-! ### Sum & Aggregation Helpers -/

/-- Total asset amount across a list of notes. -/
def sumAmounts (notes : List Note) : Nat :=
  notes.foldr (fun n acc => n.amount + acc) 0

theorem sumAmounts_nil : sumAmounts [] = 0 := rfl

theorem sumAmounts_cons (n : Note) (ns : List Note) :
    sumAmounts (n :: ns) = n.amount + sumAmounts ns := rfl

theorem sumAmounts_append (xs ys : List Note) :
    sumAmounts (xs ++ ys) = sumAmounts xs + sumAmounts ys := by
  induction xs with
  | nil => simp [sumAmounts]
  | cons x xs ih =>
    simp only [List.cons_append, sumAmounts_cons, ih]
    omega

/-- Sum of proportional unvested shares across a list of notes. -/
def sumUnvestedShares (notes : List Note) (blockHeight : Nat) : Nat :=
  notes.foldr (fun n acc => n.unvestedShare blockHeight + acc) 0

theorem sumUnvestedShares_nil (h : Nat) : sumUnvestedShares [] h = 0 := rfl

theorem sumUnvestedShares_cons (n : Note) (ns : List Note) (h : Nat) :
    sumUnvestedShares (n :: ns) h = n.unvestedShare h + sumUnvestedShares ns h := rfl

/-- Filter notes matching a specific vesting `grantId`. -/
def vestingInputsForGrant (notes : List Note) (grantId : Hash32) : List Note :=
  notes.filter (fun n => n.vestingGrantId? == some grantId)

/-- Filter notes matching an exact vesting policy (prevents parameter downgrade). -/
def outputsWithPolicy (notes : List Note) (p : Policy) : List Note :=
  notes.filter (fun n => n.policy == p)

/--
  Aggregated minimum locked vesting output balance required for a set of
  input notes sharing a `grantId` at `blockHeight`.
  Takes the maximum of:
  1. Sum of proportional unvested shares across ALL inputs for that `grantId`
     (equals the full input sum before cliff, blocking multi-input drain), and
  2. The per-grant unvested floor capped at the spent input sum (blocking
     repeated partial post-cliff re-spend drains).
-/
def requiredVestingLocked (grantInputs : List Note) (blockHeight : Nat) : Nat :=
  let shareReq := sumUnvestedShares grantInputs blockHeight
  let inSum := sumAmounts grantInputs
  let grantFloor := grantInputs.foldr
    (fun n acc => max (min inSum (n.unvestedGrantFloor blockHeight)) acc) 0
  max shareReq grantFloor

/-! ### Cryptographic Environment & Transition Validity -/

/-- Abstract cryptographic verification primitives (hash oracle + PQ signatures). -/
structure CryptoEnv where
  evalHash : HashCall → Hash32
  hashPreimage : List UInt8 → Hash32
  verifySig : Hash32 → Hash32 → Hash32 → Prop

/-- SpendAuth verification against the deterministic `bodyDigest`. -/
def validSpendAuth (env : CryptoEnv) (digest : Hash32)
    (n : Note) (w : SpendWitness) : Prop :=
  match n.spendAuth, w.authProof with
  | .bonsaiCarrier, .bonsaiCarrierWitness txid vout =>
      w.sealOpening.coinKind = CoinKind.pqBonsai ∧
      w.sealOpening.outpoint = ⟨txid, vout⟩
  | .slhDsa pk, .slhDsaSig sig =>
      env.verifySig pk digest sig
  | .mlDsa pk, .mlDsaSig sig =>
      env.verifySig pk digest sig
  | .policy, .policyOnly =>
      True
  | _, _ => False

/-- Per-input policy witness verification against `bodyDigest` and `blockHeight`. -/
def validPolicyWitness (env : CryptoEnv) (digest : Hash32) (blockHeight : Nat)
    (p : Policy) (pw : PolicyWitness) : Prop :=
  match p, pw with
  | .unconditional, .none =>
      True
  | .vesting _ beneficiary _ _ _, .vestingClaim sig =>
      env.verifySig beneficiary digest sig
  | .htlc hashlock recipient _ _, .htlcClaim preimage sig =>
      preimage.length < 2 ^ 32 ∧
      env.hashPreimage preimage = hashlock ∧
      env.verifySig recipient digest sig
  | .htlc _ _ refund timeoutHeight, .htlcRefund sig =>
      timeoutHeight ≤ blockHeight ∧
      env.verifySig refund digest sig
  | .threshold m signers, .thresholdSigs sigs =>
      m > 0 ∧
      sigs.length ≥ m ∧
      (sigs.map Prod.fst).Nodup ∧
      ∀ entry ∈ sigs, entry.1 ∈ signers ∧ env.verifySig entry.1 digest entry.2
  | _, _ => False

/-- All inputs sharing a vesting `grantId` must agree on the full vesting policy parameters. -/
def vestingInputsConsistent (inputNotes : List Note) : Prop :=
  ∀ n1 ∈ inputNotes, ∀ n2 ∈ inputNotes, ∀ g : Hash32,
    n1.vestingGrantId? = some g →
    n2.vestingGrantId? = some g →
    n1.policy = n2.policy

/-- Aggregated multi-input vesting check across every `grantId` present in `tx.inputs`. -/
def validAggregatedVesting (tx : Transition) : Prop :=
  let inputNotes := tx.inputs.map TransitionInput.note
  vestingInputsConsistent inputNotes ∧
  ∀ inp ∈ tx.inputs, ∀ g b cliff end_ totalGrant,
    inp.note.policy = Policy.vesting g b cliff end_ totalGrant →
    sumAmounts (outputsWithPolicy tx.outputs inp.note.policy) ≥
      requiredVestingLocked (vestingInputsForGrant inputNotes g) tx.blockHeight

/--
  Normative CSV transition validity predicate.
  Enforces:
  - Non-empty inputs with `Nodup` spent blinded seals AND `Nodup` L1 outpoints
  - Strict PQ Bonsai seal openings matching each input's blinded seal
  - Positive `amount > 0` (and `< 2^64`) on all inputs and outputs
  - Exact conservation: `sum(inputs) = sum(outputs) + burnAmount`
  - SpendAuth and Policy witness validity against deterministic `bodyDigest`
  - Aggregated multi-input vesting preservation
-/
structure validTransition (env : CryptoEnv) (genesisId assetId : Hash32)
    (tx : Transition) : Prop where
  inputsNonEmpty : tx.inputs ≠ []
  inputsLenBound : tx.inputs.length < 2 ^ 32
  outputsLenBound : tx.outputs.length < 2 ^ 32
  burnBound : tx.burnAmount < 2 ^ 64
  heightBound : tx.blockHeight < 2 ^ 64
  sealsNodup : (tx.inputs.map (fun inp => inp.note.ownerSeal)).Nodup
  outpointsNodup : (tx.inputs.map (fun inp => inp.witness.sealOpening.outpoint)).Nodup
  outputSealsNodup : (tx.outputs.map Note.ownerSeal).Nodup
  inputsWellFormed : ∀ inp ∈ tx.inputs, inp.note.isWellFormed assetId
  outputsWellFormed : ∀ out ∈ tx.outputs, out.isWellFormed assetId
  sealsOpenValid : ∀ inp ∈ tx.inputs,
    inp.witness.sealOpening.isValidPq ∧
    env.evalHash (sealHashCall inp.witness.sealOpening) = inp.note.ownerSeal
  conservation :
    sumAmounts (tx.inputs.map TransitionInput.note) =
      sumAmounts tx.outputs + tx.burnAmount
  authValid : ∀ inp ∈ tx.inputs,
    validSpendAuth env (bodyDigest env.evalHash genesisId assetId tx) inp.note inp.witness
  policyValid : ∀ inp ∈ tx.inputs,
    validPolicyWitness env (bodyDigest env.evalHash genesisId assetId tx) tx.blockHeight
      inp.note.policy inp.witness.policyWitness
  vestingValid : validAggregatedVesting tx

end FormalCash.Spec
