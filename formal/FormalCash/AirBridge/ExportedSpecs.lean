/-
  FormalCash/AirBridge/ExportedSpecs.lean

  `PrimeIR`-compatible AIR specification structures (`RowFlag`, `IrOp`, `AirMetadata`),
  exact exported dimensions for `TransferAir`, `MintAir`, `PolicyAir`, and `FoldAir`
  matching `crates/fc-air` (`export_air_spec`) and `fixtures/air_specs/`, plus
  exact KoalaBear row-0 polynomial + `"range_u16"` constraint predicates (`TransferAirSatisfied`,
  `MintAirSatisfied`, `PolicyAirSatisfied`, `FoldAirSatisfied`).
-/

import FormalCash.AirBridge.KoalaField
import FormalCash.Spec.Policy

namespace FormalCash.AirBridge

open FormalCash.Spec

/-! ### PrimeIR-Compatible Symbolic AIR Specification (`crates/fc-air/src/ir.rs`) -/

/-- Row flag selector matching `fc_air::ir::RowFlag`. -/
inductive RowFlag where
  | firstRow
  | lastRow
  | transition
  deriving DecidableEq, Repr, BEq

/-- Single symbolic DAG operation matching `fc_air::ir::IrOp` tags `0..10`. -/
inductive IrOp where
  | const (v : Nat)
  | mainLocal (col : Nat)
  | mainNext (col : Nat)
  | prepLocal (col : Nat)
  | prepNext (col : Nat)
  | publicVal (idx : Nat)
  | flag (f : RowFlag)
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  deriving DecidableEq, Repr, BEq

/-- Encoded triple `[tag, a, b]` matching `fc_air::ir::IrOp::to_triple`. -/
def IrOp.toTriple : IrOp → Nat × Nat × Nat
  | .const v => (0, v, 0)
  | .mainLocal c => (1, c, 0)
  | .mainNext c => (2, c, 0)
  | .prepLocal c => (3, c, 0)
  | .prepNext c => (4, c, 0)
  | .publicVal i => (5, i, 0)
  | .flag .firstRow => (6, 0, 0)
  | .flag .lastRow => (6, 1, 0)
  | .flag .transition => (6, 2, 0)
  | .add a b => (7, a, b)
  | .sub a b => (8, a, b)
  | .mul a b => (9, a, b)
  | .neg a => (10, a, 0)

/-- Row evaluation context for `PrimeIR` DAG evaluation mod `KOALABEAR_P`. -/
structure IrRowEnv where
  mainLocal : Nat → Nat
  mainNext : Nat → Nat
  prepLocal : Nat → Nat
  prepNext : Nat → Nat
  publicVal : Nat → Nat
  isFirst : Bool
  isLast : Bool
  isTransition : Bool

/-- Evaluate an array/list of `IrOp` nodes sequentially in `F_P`. -/
def evalIrProgram (env : IrRowEnv) (ops : List IrOp) : List Nat :=
  ops.foldl (fun acc op =>
    let get (idx : Nat) : Nat := acc[idx]?.getD 0
    let v := match op with
      | .const c => c % KOALABEAR_P
      | .mainLocal c => env.mainLocal c % KOALABEAR_P
      | .mainNext c => env.mainNext c % KOALABEAR_P
      | .prepLocal c => env.prepLocal c % KOALABEAR_P
      | .prepNext c => env.prepNext c % KOALABEAR_P
      | .publicVal i => env.publicVal i % KOALABEAR_P
      | .flag .firstRow => if env.isFirst then 1 else 0
      | .flag .lastRow => if env.isLast then 1 else 0
      | .flag .transition => if env.isTransition then 1 else 0
      | .add a b => (get a + get b) % KOALABEAR_P
      | .sub a b => (get a + KOALABEAR_P - get b % KOALABEAR_P) % KOALABEAR_P
      | .mul a b => (get a * get b) % KOALABEAR_P
      | .neg a => (KOALABEAR_P - get a % KOALABEAR_P) % KOALABEAR_P
    acc ++ [v]) []

/-- Exported metadata dimensions matching `fc_air::ir::ConstraintSpec` (`air_metadata.lean`). -/
structure AirMetadata where
  name : String
  fieldPrime : Nat
  height : Nat
  mainCols : Nat
  prepCols : Nat
  publicWidth : Nat
  constraintCount : Nat
  busSendCount : Nat
  maxDegree : Nat
  irOpCount : Nat
  deriving DecidableEq, Repr

/-- Exported `TransferAir` specification dimensions (from `fc-air::export_air_spec`). -/
def transferAirSpec : AirMetadata :=
  { name := "TransferAir"
    fieldPrime := KOALABEAR_P
    height := 512
    mainCols := 156
    prepCols := 43
    publicWidth := 36
    constraintCount := 757
    busSendCount := 28
    maxDegree := 4
    irOpCount := 2207 }

/-- Exported `MintAir` specification dimensions (from `fc-air::export_air_spec`). -/
def mintAirSpec : AirMetadata :=
  { name := "MintAir"
    fieldPrime := KOALABEAR_P
    height := 512
    mainCols := 99
    prepCols := 39
    publicWidth := 36
    constraintCount := 505
    busSendCount := 30
    maxDegree := 4
    irOpCount := 1582 }

/-- Exported `PolicyAir` specification dimensions (from `fc-air::export_air_spec`). -/
def policyAirSpec : AirMetadata :=
  { name := "PolicyAir"
    fieldPrime := KOALABEAR_P
    height := 1024
    mainCols := 369
    prepCols := 52
    publicWidth := 41
    constraintCount := 1642
    busSendCount := 234
    maxDegree := 4
    irOpCount := 4781 }

/-- Exported `FoldAir` specification dimensions (from `fc-air::export_air_spec`). -/
def foldAirSpec : AirMetadata :=
  { name := "FoldAir"
    fieldPrime := KOALABEAR_P
    height := 512
    mainCols := 203
    prepCols := 41
    publicWidth := 48
    constraintCount := 915
    busSendCount := 68
    maxDegree := 4
    irOpCount := 2677 }

def allAirSpecs : List AirMetadata :=
  [transferAirSpec, mintAirSpec, policyAirSpec, foldAirSpec]

/-- Deterministic `AIR_SPEC` line format shared between `Vectors.lean` and `fc-air` tests. -/
def formatAirSpecLine (m : AirMetadata) : String :=
  s!"AIR_SPEC|{m.name}|{m.fieldPrime}|{m.height}|{m.mainCols}|{m.prepCols}|{m.publicWidth}|{m.constraintCount}|{m.busSendCount}|{m.maxDegree}|{m.irOpCount}"

/-! ### Reusable Polynomial & `"range_u16"` Constraint Predicates (`builder.rs`) -/

/-- Boolean field constraint `x * (x - 1) ≡ 0 (mod P)` with `x < P`. -/
def KbBoolProp (x : Nat) : Prop :=
  x < KOALABEAR_P ∧ (x * (x + KOALABEAR_P - 1)) % KOALABEAR_P = 0

/-- Three boolean carry wires used in 4-limb non-overflow addition. -/
structure Carries3 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq, Repr

/-- 4-limb addition without overflow (`a + b + init = sum`, top carry `0`). -/
def U64AddNoOverflowProp (a b sum : Limbs4) (init : Nat) (c : Carries3) : Prop :=
  a.isU16 ∧ b.isU16 ∧ sum.isU16 ∧
  (init = 0 ∨ init = 1) ∧ KbBoolProp c.c0 ∧ KbBoolProp c.c1 ∧ KbBoolProp c.c2 ∧
  (a.l0 + b.l0 + init) % KOALABEAR_P = (sum.l0 + 65536 * c.c0) % KOALABEAR_P ∧
  (a.l1 + b.l1 + c.c0) % KOALABEAR_P = (sum.l1 + 65536 * c.c1) % KOALABEAR_P ∧
  (a.l2 + b.l2 + c.c1) % KOALABEAR_P = (sum.l2 + 65536 * c.c2) % KOALABEAR_P ∧
  (a.l3 + b.l3 + c.c2) % KOALABEAR_P = sum.l3 % KOALABEAR_P

/-- `assert_u64_active_nonzero` (`builder.rs`): active flag gates non-zero sum, inactive zeros limbs. -/
def U64ActiveNonZeroProp (active : Nat) (x : Limbs4) (invSum : Nat) : Prop :=
  x.isU16 ∧ KbBoolProp active ∧ invSum < KOALABEAR_P ∧
  ((x.l0 + x.l1 + x.l2 + x.l3) * invSum) % KOALABEAR_P = active % KOALABEAR_P ∧
  ((KOALABEAR_P + 1 - active) * x.l0) % KOALABEAR_P = 0 ∧
  ((KOALABEAR_P + 1 - active) * x.l1) % KOALABEAR_P = 0 ∧
  ((KOALABEAR_P + 1 - active) * x.l2) % KOALABEAR_P = 0 ∧
  ((KOALABEAR_P + 1 - active) * x.l3) % KOALABEAR_P = 0

/-- `assert_digest_neq_when` (`builder.rs`): 8-lane `IsZero` inequality gadget. -/
def DigestNeqWhenProp (active : Nat) (a b eq diffInv : Fin 8 → Nat) (neqInv : Nat) : Prop :=
  KbBoolProp active ∧
  (∀ j, a j < KOALABEAR_P ∧ b j < KOALABEAR_P ∧ eq j < KOALABEAR_P ∧ diffInv j < KOALABEAR_P) ∧
  neqInv < KOALABEAR_P ∧
  (∀ j : Fin 8,
    (eq j + ((a j + KOALABEAR_P - b j) * diffInv j)) % KOALABEAR_P = 1) ∧
  (∀ j : Fin 8,
    ((a j + KOALABEAR_P - b j) * eq j) % KOALABEAR_P = 0) ∧
  (((8 + 8 * KOALABEAR_P -
      (eq 0 + eq 1 + eq 2 + eq 3 + eq 4 + eq 5 + eq 6 + eq 7)) * neqInv) % KOALABEAR_P =
    active % KOALABEAR_P)

/-! ### `TransferAir` Extracted State & Satisfaction Predicate (`transfer.rs`) -/

def COIN_KIND_PQ_TAG : Nat := 1

/-- Row-0 witness + public projection of `TransferAir`. -/
structure TransferAirState where
  in0Limbs : Limbs4
  in1Limbs : Limbs4
  out0Limbs : Limbs4
  out1Limbs : Limbs4
  burnLimbs : Limbs4
  sumLimbs : Limbs4
  in1ActiveBit : Nat
  out0ActiveBit : Nat
  out1ActiveBit : Nat
  cin0 : Nat
  cin1 : Nat
  cin2 : Nat
  cin3 : Nat
  cout0 : Nat
  cout1 : Nat
  cout2 : Nat
  cout3 : Nat
  in0InvSum : Nat
  in1InvSum : Nat
  out0InvSum : Nat
  out1InvSum : Nat
  inSeal0 : Fin 8 → Nat
  inSeal1 : Fin 8 → Nat
  sealEq : Fin 8 → Nat
  sealDiffInv : Fin 8 → Nat
  sealNeqInv : Nat
  in0CoinTag : Nat
  in1CoinTag : Nat

def TransferAirState.in0Val (st : TransferAirState) : Nat := u64OfLimbs st.in0Limbs
def TransferAirState.in1Val (st : TransferAirState) : Nat := u64OfLimbs st.in1Limbs
def TransferAirState.out0Val (st : TransferAirState) : Nat := u64OfLimbs st.out0Limbs
def TransferAirState.out1Val (st : TransferAirState) : Nat := u64OfLimbs st.out1Limbs
def TransferAirState.burnVal (st : TransferAirState) : Nat := u64OfLimbs st.burnLimbs
def TransferAirState.in1Active (st : TransferAirState) : Bool := st.in1ActiveBit == 1

/-- Exact row-0 polynomial + `"range_u16"` constraints enforced by `TransferAir::eval`. -/
def TransferAirSatisfied (st : TransferAirState) : Prop :=
  st.in0Limbs.isU16 ∧ st.in1Limbs.isU16 ∧ st.out0Limbs.isU16 ∧
  st.out1Limbs.isU16 ∧ st.burnLimbs.isU16 ∧ st.sumLimbs.isU16 ∧
  KbBoolProp st.in1ActiveBit ∧ KbBoolProp st.out0ActiveBit ∧ KbBoolProp st.out1ActiveBit ∧
  KbBoolProp st.cin0 ∧ KbBoolProp st.cin1 ∧ KbBoolProp st.cin2 ∧ KbBoolProp st.cin3 ∧
  (st.cout0 = 0 ∨ st.cout0 = 1 ∨ st.cout0 = 2) ∧
  (st.cout1 = 0 ∨ st.cout1 = 1 ∨ st.cout1 = 2) ∧
  (st.cout2 = 0 ∨ st.cout2 = 1 ∨ st.cout2 = 2) ∧
  (st.cout3 = 0 ∨ st.cout3 = 1 ∨ st.cout3 = 2) ∧
  st.cin3 = st.cout3 ∧
  (st.in0Limbs.l0 + st.in1Limbs.l0) % KOALABEAR_P = (st.sumLimbs.l0 + 65536 * st.cin0) % KOALABEAR_P ∧
  (st.in0Limbs.l1 + st.in1Limbs.l1 + st.cin0) % KOALABEAR_P = (st.sumLimbs.l1 + 65536 * st.cin1) % KOALABEAR_P ∧
  (st.in0Limbs.l2 + st.in1Limbs.l2 + st.cin1) % KOALABEAR_P = (st.sumLimbs.l2 + 65536 * st.cin2) % KOALABEAR_P ∧
  (st.in0Limbs.l3 + st.in1Limbs.l3 + st.cin2) % KOALABEAR_P = (st.sumLimbs.l3 + 65536 * st.cin3) % KOALABEAR_P ∧
  (st.out0Limbs.l0 + st.out1Limbs.l0 + st.burnLimbs.l0) % KOALABEAR_P = (st.sumLimbs.l0 + 65536 * st.cout0) % KOALABEAR_P ∧
  (st.out0Limbs.l1 + st.out1Limbs.l1 + st.burnLimbs.l1 + st.cout0) % KOALABEAR_P = (st.sumLimbs.l1 + 65536 * st.cout1) % KOALABEAR_P ∧
  (st.out0Limbs.l2 + st.out1Limbs.l2 + st.burnLimbs.l2 + st.cout1) % KOALABEAR_P = (st.sumLimbs.l2 + 65536 * st.cout2) % KOALABEAR_P ∧
  (st.out0Limbs.l3 + st.out1Limbs.l3 + st.burnLimbs.l3 + st.cout2) % KOALABEAR_P = (st.sumLimbs.l3 + 65536 * st.cout3) % KOALABEAR_P ∧
  U64ActiveNonZeroProp 1 st.in0Limbs st.in0InvSum ∧
  U64ActiveNonZeroProp st.in1ActiveBit st.in1Limbs st.in1InvSum ∧
  U64ActiveNonZeroProp st.out0ActiveBit st.out0Limbs st.out0InvSum ∧
  U64ActiveNonZeroProp st.out1ActiveBit st.out1Limbs st.out1InvSum ∧
  DigestNeqWhenProp st.in1ActiveBit st.inSeal0 st.inSeal1 st.sealEq st.sealDiffInv st.sealNeqInv ∧
  st.in0CoinTag < KOALABEAR_P ∧ st.in1CoinTag < KOALABEAR_P ∧
  st.in0CoinTag % KOALABEAR_P = COIN_KIND_PQ_TAG % KOALABEAR_P ∧
  st.in1CoinTag % KOALABEAR_P = COIN_KIND_PQ_TAG % KOALABEAR_P

/-! ### `MintAir` Extracted State & Satisfaction Predicate (`mint.rs`) -/

/-- Row-0 witness + public projection of `MintAir`. -/
structure MintAirState where
  capLimbs : Limbs4
  oldTotalLimbs : Limbs4
  mintAmountLimbs : Limbs4
  newTotalLimbs : Limbs4
  remainingCapLimbs : Limbs4
  oldNonceLimbs : Limbs4
  newNonceLimbs : Limbs4
  cTotal : Carries3
  cCap : Carries3
  cNonce : Carries3
  amountInvSum : Nat
  carrierCoinTag : Nat

def MintAirState.cap (st : MintAirState) : Nat := u64OfLimbs st.capLimbs
def MintAirState.oldTotal (st : MintAirState) : Nat := u64OfLimbs st.oldTotalLimbs
def MintAirState.mintAmount (st : MintAirState) : Nat := u64OfLimbs st.mintAmountLimbs
def MintAirState.newTotal (st : MintAirState) : Nat := u64OfLimbs st.newTotalLimbs
def MintAirState.oldNonce (st : MintAirState) : Nat := u64OfLimbs st.oldNonceLimbs
def MintAirState.newNonce (st : MintAirState) : Nat := u64OfLimbs st.newNonceLimbs

/-- Exact row-0 polynomial + `"range_u16"` constraints enforced by `MintAir::eval`. -/
def MintAirSatisfied (st : MintAirState) : Prop :=
  U64AddNoOverflowProp st.oldTotalLimbs st.mintAmountLimbs st.newTotalLimbs 0 st.cTotal ∧
  U64AddNoOverflowProp st.newTotalLimbs st.remainingCapLimbs st.capLimbs 0 st.cCap ∧
  U64AddNoOverflowProp st.oldNonceLimbs Limbs4.zero st.newNonceLimbs 1 st.cNonce ∧
  U64ActiveNonZeroProp 1 st.mintAmountLimbs st.amountInvSum ∧
  st.carrierCoinTag < KOALABEAR_P ∧
  st.carrierCoinTag % KOALABEAR_P = COIN_KIND_PQ_TAG % KOALABEAR_P

/-! ### `PolicyAir` Extracted State & Satisfaction Predicate (`policy.rs`) -/

/-- Row-0 witness + public projection of `PolicyAir`. -/
structure PolicyAirState where
  mode : Nat
  beforeCliffBit : Nat
  inLinearBit : Nat
  afterEndBit : Nat
  isClaimBit : Nat
  isRefundBit : Nat
  blockHeightLimbs : Limbs4
  cliffLimbs : Limbs4
  endLimbs : Limbs4
  timeoutLimbs : Limbs4
  in0Limbs : Limbs4
  in1Limbs : Limbs4
  out0Limbs : Limbs4
  sumLimbs : Limbs4
  diffCliffLimbs : Limbs4
  cCliff : Carries3
  diffEndLimbs : Limbs4
  cEnd : Carries3
  diffTimeoutLimbs : Limbs4
  cTimeout : Carries3
  reqUnvestedLimbs : Limbs4
  excessLockedLimbs : Limbs4
  cLock : Carries3
  scheduleSpanLimbs : Limbs4
  cScheduleSpan : Carries3
  elapsedLimbs : Limbs4
  remBlocksLimbs : Limbs4
  durationLimbs : Limbs4
  vestedLimbs : Limbs4
  remLimbs : Limbs4
  diffRemLimbs : Limbs4
  cElapsed : Carries3
  cRemBlocks : Carries3
  cDuration : Carries3
  cRemLt : Carries3
  cUnvested : Carries3
  cin : Carries3
  totalBytes : Fin 8 → Nat
  elapsedBytes : Fin 8 → Nat
  vestedBytes : Fin 8 → Nat
  durBytes : Fin 8 → Nat
  remBytes : Fin 8 → Nat
  prodBytes : Fin 16 → Nat
  mulCarryL : Fin 15 → Nat
  mulCarryR : Fin 15 → Nat
  hashlock : Fin 8 → Nat
  preimage : Fin 8 → Nat
  computedPreimageDigest : Fin 8 → Nat

def PolicyAirState.blockHeight (st : PolicyAirState) : Nat := u64OfLimbs st.blockHeightLimbs
def PolicyAirState.cliffHeight (st : PolicyAirState) : Nat := u64OfLimbs st.cliffLimbs
def PolicyAirState.endHeight (st : PolicyAirState) : Nat := u64OfLimbs st.endLimbs
def PolicyAirState.timeoutHeight (st : PolicyAirState) : Nat := u64OfLimbs st.timeoutLimbs
def PolicyAirState.in0Val (st : PolicyAirState) : Nat := u64OfLimbs st.in0Limbs
def PolicyAirState.in1Val (st : PolicyAirState) : Nat := u64OfLimbs st.in1Limbs
def PolicyAirState.out0Val (st : PolicyAirState) : Nat := u64OfLimbs st.out0Limbs
def PolicyAirState.elapsed (st : PolicyAirState) : Nat := u64OfLimbs st.elapsedLimbs
def PolicyAirState.duration (st : PolicyAirState) : Nat := u64OfLimbs st.durationLimbs
def PolicyAirState.vested (st : PolicyAirState) : Nat := u64OfLimbs st.vestedLimbs
def PolicyAirState.rem (st : PolicyAirState) : Nat := u64OfLimbs st.remLimbs
def PolicyAirState.isClaim (st : PolicyAirState) : Bool := st.isClaimBit == 1
def PolicyAirState.preimageMatches (st : PolicyAirState) : Prop :=
  ∀ j : Fin 8, st.computedPreimageDigest j = st.hashlock j

private def ByteRecompProp (l : Limbs4) (b : Fin 8 → Nat) : Prop :=
  (∀ i, b i < 256) ∧ l.isU16 ∧
  l.l0 % KOALABEAR_P = (b 0 + 256 * b 1) % KOALABEAR_P ∧
  l.l1 % KOALABEAR_P = (b 2 + 256 * b 3) % KOALABEAR_P ∧
  l.l2 % KOALABEAR_P = (b 4 + 256 * b 5) % KOALABEAR_P ∧
  l.l3 % KOALABEAR_P = (b 6 + 256 * b 7) % KOALABEAR_P

/-- Exact row-0 polynomial + `"range_u16"` constraints enforced by `PolicyAir::eval`. -/
def PolicyAirSatisfied (st : PolicyAirState) : Prop :=
  KbBoolProp st.mode ∧
  KbBoolProp st.beforeCliffBit ∧ KbBoolProp st.inLinearBit ∧ KbBoolProp st.afterEndBit ∧
  KbBoolProp st.isClaimBit ∧ KbBoolProp st.isRefundBit ∧
  (st.beforeCliffBit + st.inLinearBit + st.afterEndBit) % KOALABEAR_P =
    (KOALABEAR_P + 1 - st.mode) % KOALABEAR_P ∧
  (st.isClaimBit + st.isRefundBit) % KOALABEAR_P = st.mode % KOALABEAR_P ∧
  U64AddNoOverflowProp st.in0Limbs st.in1Limbs st.sumLimbs 0 st.cin ∧
  st.blockHeightLimbs.isU16 ∧ st.cliffLimbs.isU16 ∧ st.endLimbs.isU16 ∧
  st.timeoutLimbs.isU16 ∧ st.out0Limbs.isU16 ∧
  (st.beforeCliffBit = 1 →
    U64AddNoOverflowProp st.blockHeightLimbs st.diffCliffLimbs st.cliffLimbs 1 st.cCliff ∧
    st.reqUnvestedLimbs = st.sumLimbs) ∧
  (st.afterEndBit = 1 →
    U64AddNoOverflowProp st.endLimbs st.diffEndLimbs st.blockHeightLimbs 0 st.cEnd ∧
    st.reqUnvestedLimbs = Limbs4.zero) ∧
  (st.inLinearBit = 1 →
    U64AddNoOverflowProp st.cliffLimbs st.elapsedLimbs st.blockHeightLimbs 0 st.cElapsed ∧
    U64AddNoOverflowProp st.blockHeightLimbs st.remBlocksLimbs st.endLimbs 1 st.cRemBlocks ∧
    U64AddNoOverflowProp st.elapsedLimbs st.remBlocksLimbs st.durationLimbs 1 st.cDuration ∧
    U64AddNoOverflowProp st.remLimbs st.diffRemLimbs st.durationLimbs 1 st.cRemLt ∧
    U64AddNoOverflowProp st.reqUnvestedLimbs st.vestedLimbs st.sumLimbs 0 st.cUnvested) ∧
  ByteRecompProp st.sumLimbs st.totalBytes ∧
  ByteRecompProp st.elapsedLimbs st.elapsedBytes ∧
  ByteRecompProp st.vestedLimbs st.vestedBytes ∧
  ByteRecompProp st.durationLimbs st.durBytes ∧
  ByteRecompProp st.remLimbs st.remBytes ∧
  (∀ i, st.prodBytes i < 256) ∧ (∀ i, st.mulCarryL i < 65536) ∧ (∀ i, st.mulCarryR i < 65536) ∧
  (∀ k : Fin 16,
    (mulConvAt st.totalBytes st.elapsedBytes k.val + 0 +
      (if hk0 : k.val > 0 then st.mulCarryL ⟨k.val - 1, by omega⟩ else 0)) % KOALABEAR_P =
    (st.prodBytes k + (if hk15 : k.val < 15 then 256 * st.mulCarryL ⟨k.val, hk15⟩ else 0)) % KOALABEAR_P) ∧
  (∀ k : Fin 16,
    (mulConvAt st.vestedBytes st.durBytes k.val +
      (if hk8 : k.val < 8 then st.remBytes ⟨k.val, hk8⟩ else 0) +
      (if hk0 : k.val > 0 then st.mulCarryR ⟨k.val - 1, by omega⟩ else 0)) % KOALABEAR_P =
    (st.prodBytes k + (if hk15 : k.val < 15 then 256 * st.mulCarryR ⟨k.val, hk15⟩ else 0)) % KOALABEAR_P) ∧
  (st.mode = 0 →
    U64AddNoOverflowProp st.reqUnvestedLimbs st.excessLockedLimbs st.out0Limbs 0 st.cLock) ∧
  (st.mode = 0 →
    U64AddNoOverflowProp st.cliffLimbs st.scheduleSpanLimbs st.endLimbs 0 st.cScheduleSpan) ∧
  (st.isRefundBit = 1 →
    U64AddNoOverflowProp st.timeoutLimbs st.diffTimeoutLimbs st.blockHeightLimbs 0 st.cTimeout) ∧
  (st.isClaimBit = 1 →
    ∀ j : Fin 8, st.computedPreimageDigest j < KOALABEAR_P ∧ st.hashlock j < KOALABEAR_P ∧
      st.computedPreimageDigest j % KOALABEAR_P = st.hashlock j % KOALABEAR_P)

/-! ### `FoldAir` Extracted State & Satisfaction Predicate (`fold.rs`) -/

/-- Row-0 witness + public projection of `FoldAir`. -/
structure FoldAirState where
  child0ActiveBit : Nat
  child1ActiveBit : Nat
  c0Claim : Fin 8 → Nat
  c1Claim : Fin 8 → Nat
  c0DepthLimbs : Limbs4
  c1DepthLimbs : Limbs4
  maxDepthLimbs : Limbs4
  depthDiffLimbs : Limbs4
  curDepthLimbs : Limbs4
  depthChooseC1Bit : Nat
  cDepthCmp : Carries3
  cCurDepth : Carries3
  c0MintedLimbs : Limbs4
  c1MintedLimbs : Limbs4
  sumChildrenMintedLimbs : Limbs4
  stepMintedLimbs : Limbs4
  totalMintedLimbs : Limbs4
  remainingCapLimbs : Limbs4
  capLimbs : Limbs4
  cMintChildren : Carries3
  cMintTotal : Carries3
  cCap : Carries3
  childEq : Fin 8 → Nat
  childDiffInv : Fin 8 → Nat
  childNeqInv : Nat

def FoldAirState.child0Active (st : FoldAirState) : Bool := st.child0ActiveBit == 1
def FoldAirState.child1Active (st : FoldAirState) : Bool := st.child1ActiveBit == 1
def FoldAirState.bothActive (st : FoldAirState) : Prop := st.child0Active = true ∧ st.child1Active = true
def FoldAirState.c0Depth (st : FoldAirState) : Nat := u64OfLimbs st.c0DepthLimbs
def FoldAirState.c1Depth (st : FoldAirState) : Nat := u64OfLimbs st.c1DepthLimbs
def FoldAirState.curDepth (st : FoldAirState) : Nat := u64OfLimbs st.curDepthLimbs
def FoldAirState.totalMinted (st : FoldAirState) : Nat := u64OfLimbs st.totalMintedLimbs
def FoldAirState.cap (st : FoldAirState) : Nat := u64OfLimbs st.capLimbs

/-- Exact row-0 polynomial + `"range_u16"` constraints enforced by `FoldAir::eval`. -/
def FoldAirSatisfied (st : FoldAirState) : Prop :=
  KbBoolProp st.child0ActiveBit ∧ KbBoolProp st.child1ActiveBit ∧
  (st.child1ActiveBit * (KOALABEAR_P + 1 - st.child0ActiveBit)) % KOALABEAR_P = 0 ∧
  st.c0DepthLimbs.isU16 ∧ st.c1DepthLimbs.isU16 ∧ st.maxDepthLimbs.isU16 ∧
  st.depthDiffLimbs.isU16 ∧ st.curDepthLimbs.isU16 ∧
  KbBoolProp st.depthChooseC1Bit ∧
  ((KOALABEAR_P + 1 - st.child1ActiveBit) * st.depthChooseC1Bit) % KOALABEAR_P = 0 ∧
  (st.depthChooseC1Bit = 0 → st.maxDepthLimbs = st.c0DepthLimbs ∧
    U64AddNoOverflowProp st.c1DepthLimbs st.depthDiffLimbs st.maxDepthLimbs 0 st.cDepthCmp) ∧
  (st.depthChooseC1Bit = 1 → st.maxDepthLimbs = st.c1DepthLimbs ∧
    U64AddNoOverflowProp st.c0DepthLimbs st.depthDiffLimbs st.maxDepthLimbs 1 st.cDepthCmp) ∧
  U64AddNoOverflowProp st.maxDepthLimbs Limbs4.zero st.curDepthLimbs 1 st.cCurDepth ∧
  U64AddNoOverflowProp st.c0MintedLimbs st.c1MintedLimbs st.sumChildrenMintedLimbs 0 st.cMintChildren ∧
  U64AddNoOverflowProp st.sumChildrenMintedLimbs st.stepMintedLimbs st.totalMintedLimbs 0 st.cMintTotal ∧
  U64AddNoOverflowProp st.totalMintedLimbs st.remainingCapLimbs st.capLimbs 0 st.cCap ∧
  DigestNeqWhenProp st.child1ActiveBit st.c0Claim st.c1Claim st.childEq st.childDiffInv st.childNeqInv

end FormalCash.AirBridge
