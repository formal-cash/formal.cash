/-
  FormalCash/Model/ConsignmentDAG.lean

  Abstract protocol model for FormalCash over Zcash NU8 Bonsai L1:
  - `HashOracle` with `CollisionResistant` assumption and `evalCall_injective`
  - `CanonicalZcashChain` modeling unique L1 outpoint spend, PQ Bonsai carriers,
    and unique opaque 32-byte `OP_RETURN` commitments
  - `AssetGenesis`, rolling `MintSealState`, `ValidMintStep`, `ValidMintChain`
  - Inductive `ValidConsignment` DAG predicate back to asset genesis tracking
    active notes, spent seals, anchored spend records, total minted, and total burned.
-/

import FormalCash.Spec.Policy

namespace FormalCash.Model

open FormalCash
open FormalCash.Spec

/-! ### Hash Oracle Abstraction -/

/-- Abstract 32-byte hash oracle operating on canonical byte encodings. -/
structure HashOracle where
  eval : List UInt8 → Hash32
  eval_valid : ∀ bs, (eval bs).isValid

namespace HashOracle

/-- Evaluate a typed `HashCall` via its canonical byte encoding. -/
def evalCall (H : HashOracle) (c : HashCall) : Hash32 :=
  H.eval (HashCall.encode c)

/-- Cryptographic collision-resistance assumption on the underlying hash function. -/
def CollisionResistant (H : HashOracle) : Prop :=
  ∀ bs1 bs2 : List UInt8, H.eval bs1 = H.eval bs2 → bs1 = bs2

theorem evalCall_isValid (H : HashOracle) (c : HashCall) :
    (H.evalCall c).isValid :=
  H.eval_valid _

/-- Typed `HashCall` injectivity lifted from `CollisionResistant` and `HashCall.encode_injective`. -/
theorem evalCall_injective {H : HashOracle}
    (hCR : H.CollisionResistant) {c1 c2 : HashCall}
    (hg1 : HashCall.GoodHashCall c1) (hg2 : HashCall.GoodHashCall c2)
    (heq : H.evalCall c1 = H.evalCall c2) : c1 = c2 :=
  HashCall.encode_injective c1 c2 hg1 hg2 (hCR _ _ heq)

/-- Derive a `CryptoEnv` for `validTransition` from a `HashOracle` and signature verifier. -/
def toCryptoEnv (H : HashOracle)
    (verifySig : Hash32 → Hash32 → Hash32 → Prop) : CryptoEnv where
  evalHash := H.evalCall
  hashPreimage := H.eval
  verifySig := verifySig

end HashOracle

/-! ### Canonical Zcash NU8 L1 Chain & Witness Anchors -/

/--
  External L1 consensus assumption (ADR-001 / TCB Ledger):
  a canonical Zcash NU8 chain confirms each L1 outpoint spend at most once and
  enforces unique opaque 32-byte `OP_RETURN` extraction.
-/
structure CanonicalZcashChain where
  confirmed : ZcashV7Tx → Prop
  unique_outpoint_spend :
    ∀ tx1 tx2 op ck1 ck2,
      confirmed tx1 → confirmed tx2 →
      (op, ck1) ∈ tx1.inputs → (op, ck2) ∈ tx2.inputs →
      tx1 = tx2
  unique_opret :
    ∀ tx, confirmed tx → tx.opret = extractUniqueOpret tx.outputs
  valid_txid :
    ∀ tx, confirmed tx → tx.txid.isValid

/-- L1 Zcash v7 witness transaction paired with its sorted `assetId → txDigest` Merkle map. -/
structure WitnessAnchor where
  zcashTx : ZcashV7Tx
  entries : List MerkleEntry
  opretVersion : UInt32
  deriving DecidableEq, Repr, BEq

/-- Witness anchor commitment predicate tying `(assetId, txDigest)` into a confirmed Zcash `OP_RETURN`. -/
def WitnessAnchor.anchors (H : HashOracle) (chain : CanonicalZcashChain)
    (anchor : WitnessAnchor) (assetId txDigest : Hash32) : Prop :=
  chain.confirmed anchor.zcashTx ∧
  isSortedUnique anchor.entries = true ∧
  (⟨assetId, txDigest⟩ : MerkleEntry) ∈ anchor.entries ∧
  (∀ e ∈ anchor.entries, e.assetId.isValid ∧ e.txDigest.isValid) ∧
  anchor.zcashTx.opret =
    some (H.evalCall (.opret anchor.opretVersion (merkleMapRoot H.evalCall anchor.entries)))

/--
  Two anchors sharing the same confirmed Zcash v7 transaction under a
  collision-resistant `HashOracle` must commit to the exact same sorted Merkle
  map and therefore the exact same `txDigest` for any `assetId`.
-/
theorem WitnessAnchor.unique_txDigest {H : HashOracle} {chain : CanonicalZcashChain}
    (hCR : H.CollisionResistant)
    {a1 a2 : WitnessAnchor} {assetId d1 d2 : Hash32}
    (h1 : a1.anchors H chain assetId d1)
    (h2 : a2.anchors H chain assetId d2)
    (htx : a1.zcashTx = a2.zcashTx) :
    a1.entries = a2.entries ∧ d1 = d2 := by
  rcases h1 with ⟨_, hsort1, hmem1, hval1, hop1⟩
  rcases h2 with ⟨_, _, hmem2, hval2, hop2⟩
  rw [htx] at hop1
  rw [hop1] at hop2
  injection hop2 with hopEq
  have hrootValid1 : (merkleMapRoot H.evalCall a1.entries).isValid :=
    merkleMapRoot_isValid H.evalCall H.evalCall_isValid a1.entries
  have hrootValid2 : (merkleMapRoot H.evalCall a2.entries).isValid :=
    merkleMapRoot_isValid H.evalCall H.evalCall_isValid a2.entries
  have hopCall := H.evalCall_injective hCR
    (c1 := .opret a1.opretVersion (merkleMapRoot H.evalCall a1.entries))
    (c2 := .opret a2.opretVersion (merkleMapRoot H.evalCall a2.entries))
    hrootValid1 hrootValid2 hopEq
  injection hopCall with _ hrootEq
  have hne1 : a1.entries ≠ [] := by intro h; rw [h] at hmem1; cases hmem1
  have hne2 : a2.entries ≠ [] := by intro h; rw [h] at hmem2; cases hmem2
  have hentries : a1.entries = a2.entries :=
    merkleMapRoot_injective H.evalCall_isValid (fun _ _ hg1 hg2 heq => H.evalCall_injective hCR hg1 hg2 heq)
      hne1 hne2 hval1 hval2 hrootEq
  rw [← hentries] at hmem2
  have hd : d1 = d2 :=
    isSortedUnique_unique_txDigest hsort1 hmem1 hmem2 rfl
  exact ⟨hentries, hd⟩

/-! ### Asset Genesis & Rolling Mint-Authority Seal Chain -/

/-- Immutable genesis parameters for a FormalCash asset. -/
structure AssetGenesis where
  genesisId : Hash32
  assetId : Hash32
  cap : Nat
  initialMintSeal : BlindedSeal
  deriving DecidableEq, Repr, BEq

/-- Well-formedness of an `AssetGenesis`. -/
def AssetGenesis.isValid (g : AssetGenesis) : Prop :=
  g.genesisId.isValid ∧ g.assetId.isValid ∧ g.cap < 2 ^ 64 ∧ g.initialMintSeal.isValid

/-- Rolling state of the single-use Mint-Authority Seal UTXO. -/
structure MintSealState where
  currentSeal : BlindedSeal
  totalMinted : Nat
  mintNonce : Nat
  deriving DecidableEq, Repr, BEq

/-- Single rolling mint step spending the current PQ Bonsai mint seal and rolling it forward. -/
structure MintStep where
  spentSealOpening : Seal
  nextMintSeal : BlindedSeal
  mintedOutputs : List Note
  blockHeight : Nat
  anchor : WitnessAnchor
  deriving DecidableEq, Repr, BEq

namespace MintStep

/-- Typed `HashCall.mintSeal` binding genesis, asset, cap, cumulative supply, nonce, and next seal. -/
def mintHashCall (genesis : AssetGenesis) (st : MintSealState)
    (step : MintStep) : HashCall :=
  HashCall.mintSeal genesis.genesisId genesis.assetId
    (UInt64.ofNat genesis.cap)
    (UInt64.ofNat (st.totalMinted + sumAmounts step.mintedOutputs))
    (UInt64.ofNat (st.mintNonce + 1))
    step.nextMintSeal

/-- Deterministic rolling mint-seal commitment digest. -/
def mintDigest (H : HashOracle) (genesis : AssetGenesis)
    (st : MintSealState) (step : MintStep) : Hash32 :=
  H.evalCall (step.mintHashCall genesis st)

end MintStep

/-- Validity predicate for a single rolling Mint-Authority Seal transition. -/
structure ValidMintStep (H : HashOracle) (chain : CanonicalZcashChain)
    (genesis : AssetGenesis) (st : MintSealState) (step : MintStep) : Prop where
  outputsNonEmpty : step.mintedOutputs ≠ []
  outputsWellFormed : ∀ out ∈ step.mintedOutputs, out.isWellFormed genesis.assetId
  outputSealsNodup : (step.mintedOutputs.map Note.ownerSeal).Nodup
  nextSealValid : step.nextMintSeal.isValid
  nonceBound : st.mintNonce + 1 < 2 ^ 64
  respectsCap : st.totalMinted + sumAmounts step.mintedOutputs ≤ genesis.cap
  sealOpeningPq : step.spentSealOpening.isValidPq
  sealMatchesCurrent : H.evalCall (sealHashCall step.spentSealOpening) = st.currentSeal
  spendsPqCarrier : step.anchor.zcashTx.spendsPqCarrier step.spentSealOpening.outpoint
  anchored : step.anchor.anchors H chain genesis.assetId (step.mintDigest H genesis st)

/-- Next rolling mint state produced by a `MintStep`. -/
def MintSealState.advance (st : MintSealState) (step : MintStep) : MintSealState where
  currentSeal := step.nextMintSeal
  totalMinted := st.totalMinted + sumAmounts step.mintedOutputs
  mintNonce := st.mintNonce + 1

/--
  Inductive rolling Mint-Authority Seal chain back to `AssetGenesis`.
  Tracks monotonically increasing `totalMinted`, minted notes, and spent mint seals.
-/
inductive ValidMintChain (H : HashOracle) (chain : CanonicalZcashChain)
    (genesis : AssetGenesis) :
    MintSealState → List Note → List BlindedSeal → Prop where
  | init (hGen : genesis.isValid) :
      ValidMintChain H chain genesis
        { currentSeal := genesis.initialMintSeal, totalMinted := 0, mintNonce := 0 }
        [] []
  | step {st : MintSealState} {mintedNotes : List Note} {spentMintSeals : List BlindedSeal}
      (hPrev : ValidMintChain H chain genesis st mintedNotes spentMintSeals)
      (s : MintStep)
      (hValid : ValidMintStep H chain genesis st s)
      (hFresh : st.currentSeal ∉ spentMintSeals) :
      ValidMintChain H chain genesis
        (st.advance s)
        (mintedNotes ++ s.mintedOutputs)
        (st.currentSeal :: spentMintSeals)

/-! ### Exact Note Consumption & Consignment DAG -/

/-- Remove one exact matching element from a list. -/
def removeOne {α : Type} [DecidableEq α] : List α → α → Option (List α)
  | [], _ => none
  | x :: xs, y =>
    if x = y then some xs
    else (removeOne xs y).map (x :: ·)

/-- Remove a list of spent notes from the active UTXO note set. -/
def removeNotes : List Note → List Note → Option (List Note)
  | active, [] => some active
  | active, n :: ns =>
    match removeOne active n with
    | none => none
    | some rest => removeNotes rest ns

theorem removeOne_sumAmounts {xs rest : List Note} {n : Note}
    (h : removeOne xs n = some rest) :
    sumAmounts xs = n.amount + sumAmounts rest := by
  induction xs generalizing rest with
  | nil => cases h
  | cons x xs ih =>
    unfold removeOne at h
    split at h
    · rename_i hxn
      injection h with hrest
      subst hxn; subst hrest
      rfl
    · cases hrem : removeOne xs n with
      | none => rw [hrem] at h; cases h
      | some rest' =>
        rw [hrem] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have ih' := ih hrem
        simp only [sumAmounts_cons]
        omega

theorem removeNotes_sumAmounts {active spent rest : List Note}
    (h : removeNotes active spent = some rest) :
    sumAmounts active = sumAmounts spent + sumAmounts rest := by
  induction spent generalizing active with
  | nil =>
    simp only [removeNotes, Option.some.injEq] at h
    subst h
    simp [sumAmounts]
  | cons n ns ih =>
    unfold removeNotes at h
    cases h1 : removeOne active n with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      have hsum1 := removeOne_sumAmounts h1
      have hsum2 := ih h
      simp only [sumAmounts_cons]
      omega

/-- Record of a spent blinded seal anchored to a confirmed Zcash v7 witness transaction. -/
structure SpentRecord where
  blindedSeal : BlindedSeal
  sealOpening : Seal
  txDigest : Hash32
  anchor : WitnessAnchor
  deriving DecidableEq, Repr, BEq

/-- Invariant asserting that a `SpentRecord` is validly opened and anchored on `chain`. -/
def SpentRecord.isAnchored (H : HashOracle) (chain : CanonicalZcashChain)
    (assetId : Hash32) (r : SpentRecord) : Prop :=
  r.sealOpening.isValidPq ∧
  H.evalCall (sealHashCall r.sealOpening) = r.blindedSeal ∧
  r.anchor.zcashTx.spendsPqCarrier r.sealOpening.outpoint ∧
  r.anchor.anchors H chain assetId r.txDigest

/-- Full state tracked along a FormalCash consignment DAG. -/
structure ConsignmentState where
  mintState : MintSealState
  activeNotes : List Note
  spentSeals : List BlindedSeal
  spentRecords : List SpentRecord
  totalMinted : Nat
  totalBurned : Nat
  deriving DecidableEq, Repr, BEq

/-- Initial consignment state at asset genesis. -/
def ConsignmentState.init (genesis : AssetGenesis) : ConsignmentState where
  mintState := { currentSeal := genesis.initialMintSeal, totalMinted := 0, mintNonce := 0 }
  activeNotes := []
  spentSeals := []
  spentRecords := []
  totalMinted := 0
  totalBurned := 0

/--
  Inductive consignment DAG validity predicate back to `AssetGenesis`.
  Supports:
  - `genesis`: initializes empty active set and rolling mint-authority seal
  - `mint`: advances the rolling mint seal under `ValidMintStep` (bounded by `genesis.cap`)
  - `transfer`: consumes active notes under `validTransition` and anchors every spent PQ
    Bonsai carrier seal to a confirmed Zcash v7 witness transaction.
-/
inductive ValidConsignment (H : HashOracle) (chain : CanonicalZcashChain)
    (verifySig : Hash32 → Hash32 → Hash32 → Prop) (genesis : AssetGenesis) :
    ConsignmentState → Prop where
  | genesis (hGen : genesis.isValid) :
      ValidConsignment H chain verifySig genesis (ConsignmentState.init genesis)
  | mint {st : ConsignmentState}
      (hPrev : ValidConsignment H chain verifySig genesis st)
      (s : MintStep)
      (hValid : ValidMintStep H chain genesis st.mintState s)
      (hFreshMintSeal : st.mintState.currentSeal ∉ st.spentSeals) :
      ValidConsignment H chain verifySig genesis
        { mintState := st.mintState.advance s
        , activeNotes := st.activeNotes ++ s.mintedOutputs
        , spentSeals := st.mintState.currentSeal :: st.spentSeals
        , spentRecords :=
            { blindedSeal := st.mintState.currentSeal
            , sealOpening := s.spentSealOpening
            , txDigest := s.mintDigest H genesis st.mintState
            , anchor := s.anchor } :: st.spentRecords
        , totalMinted := st.totalMinted + sumAmounts s.mintedOutputs
        , totalBurned := st.totalBurned }
  | transfer {st : ConsignmentState} {remaining : List Note}
      (hPrev : ValidConsignment H chain verifySig genesis st)
      (tx : Transition)
      (anchor : WitnessAnchor)
      (hTx : validTransition (H.toCryptoEnv verifySig) genesis.genesisId genesis.assetId tx)
      (hRemove : removeNotes st.activeNotes (tx.inputs.map TransitionInput.note) = some remaining)
      (hFreshSeals : ∀ inp ∈ tx.inputs, inp.note.ownerSeal ∉ st.spentSeals)
      (hSpendsCarriers : ∀ inp ∈ tx.inputs,
        anchor.zcashTx.spendsPqCarrier inp.witness.sealOpening.outpoint)
      (hAnchored : anchor.anchors H chain genesis.assetId
        (bodyDigest H.evalCall genesis.genesisId genesis.assetId tx)) :
      ValidConsignment H chain verifySig genesis
        { mintState := st.mintState
        , activeNotes := remaining ++ tx.outputs
        , spentSeals := (tx.inputs.map (fun inp => inp.note.ownerSeal)) ++ st.spentSeals
        , spentRecords :=
            (tx.inputs.map (fun inp =>
              { blindedSeal := inp.note.ownerSeal
              , sealOpening := inp.witness.sealOpening
              , txDigest := bodyDigest H.evalCall genesis.genesisId genesis.assetId tx
              , anchor := anchor })) ++ st.spentRecords
        , totalMinted := st.totalMinted
        , totalBurned := st.totalBurned + tx.burnAmount }

end FormalCash.Model
