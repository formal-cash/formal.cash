import FormalCash.PCD.SettlementHash
import FormalCash.Model.ConsignmentDAG

namespace FormalCash.PCD

open FormalCash

def historyDepth : Nat := 24
def eventDepth : Nat := 12
def historyCapacity : Nat := 2 ^ historyDepth
def eventCapacity : Nat := 2 ^ eventDepth

structure Carrier where
  txid : Hash32
  vout : UInt32
  kind : UInt8
  deriving DecidableEq, Repr

def Carrier.encode (carrier : Carrier) : List UInt8 :=
  carrier.txid.toBytes ++ u32LeBytes carrier.vout ++ [carrier.kind]

def Carrier.sameOutpoint (left right : Carrier) : Bool :=
  left.txid == right.txid && left.vout == right.vout

structure Checkpoint where
  network : UInt8
  height : UInt32
  blockId : Hash32

structure TxEffects where
  txid : Hash32
  inputs : List Carrier
  oprets : List (List UInt8)

structure BlockEffects where
  height : UInt32
  blockId : Hash32
  previousBlock : Hash32
  transactions : List TxEffects

structure EventFactV1 where
  network : UInt8
  blockId : Hash32
  height : UInt32
  txPosition : UInt32
  txid : Hash32
  anchor : Hash32
  first : Carrier
  second : Option Carrier
  deriving DecidableEq, Repr

def EventFactV1.encode (fact : EventFactV1) : List UInt8 :=
  "FCE1".toUTF8.data.toList ++ [fact.network] ++ fact.blockId.toBytes ++
    u32LeBytes fact.height ++ u32LeBytes fact.txPosition ++ fact.txid.toBytes ++
    fact.anchor.toBytes ++ [if fact.second.isSome then 2 else 1] ++ fact.first.encode ++
    (fact.second.map Carrier.encode).getD (List.replicate 37 0)

def project (network : UInt8) (block : BlockEffects) (position : Nat)
    (tx : TxEffects) : Option EventFactV1 := do
  let [payload] := tx.oprets | none
  let anchor ← Hash32.ofBytes? payload
  let (first, second) ← match tx.inputs.filter (·.kind == 1) with
    | [first] => some (first, none)
    | [first, second] =>
      if first.sameOutpoint second then none else some (first, some second)
    | _ => none
  if position ≥ 2 ^ 32 then none else
    some ⟨network, block.blockId, block.height, UInt32.ofNat position, tx.txid, anchor, first, second⟩

def facts (network : UInt8) (block : BlockEffects) : List EventFactV1 :=
  block.transactions.zipIdx.filterMap fun (tx, index) => project network block index tx

def checkpointRoot (checkpoint : Checkpoint) : Digest :=
  hashBytes 3 ([checkpoint.network] ++ u32LeBytes checkpoint.height ++ checkpoint.blockId.toBytes)

def blockBytes (network : UInt8) (block : BlockEffects) (prev events : Digest) (count : Nat) :
    List UInt8 :=
  "FCB1".toUTF8.data.toList ++ [network] ++ block.blockId.toBytes ++ u32LeBytes block.height ++
    digestBytes prev ++ u32LeBytes (UInt32.ofNat count) ++ digestBytes events

inductive TreeKind where
  | event
  | history

def TreeKind.depth : TreeKind → Nat
  | .event => eventDepth
  | .history => historyDepth

def TreeKind.emptyDomain : TreeKind → UInt64
  | .event => 6
  | .history => 7

def TreeKind.nodeDomain : TreeKind → UInt64
  | .event => 8
  | .history => 9

def TreeKind.rootDomain : TreeKind → UInt64
  | .event => 10
  | .history => 11

def node (kind : TreeKind) (left right : Digest) : Digest :=
  hashWords kind.nodeDomain (left.toList ++ right.toList)

private def level (kind : TreeKind) (empty : Digest) : List Digest → List Digest
  | [] => []
  | [left] => [node kind left empty]
  | left :: right :: rest => node kind left right :: level kind empty rest

def treeRoot (kind : TreeKind) (leaves : List Digest) : Option Digest := Id.run do
  if leaves.length > 2 ^ kind.depth then return none
  let mut empty := hashWords kind.emptyDomain []
  let mut layer := leaves
  for _ in [:kind.depth] do
    layer := level kind empty layer
    empty := node kind empty empty
  return some (hashWords kind.rootDomain (u32Words leaves.length ++ (layer.head?.getD empty).toList))

structure IndexedBlock where
  height : UInt32
  prefixRoot : Digest
  facts : List EventFactV1

def projectPrefix (checkpoint : Checkpoint) (blocks : List BlockEffects) : Option (List IndexedBlock) := do
  let mut height := checkpoint.height.toNat
  let mut previous := checkpoint.blockId
  let mut prefixRoot := checkpointRoot checkpoint
  let mut history := []
  let mut out := []
  for block in blocks do
    if block.height.toNat != height + 1 || block.previousBlock != previous then return ← (none : Option (List IndexedBlock))
    let events := facts checkpoint.network block
    let eventsRoot ← treeRoot .event (events.map fun fact => hashBytes 1 fact.encode)
    let entry := blockBytes checkpoint.network block prefixRoot eventsRoot events.length
    history := history ++ [hashBytes 2 entry]
    prefixRoot ← treeRoot .history history
    out := ⟨block.height, prefixRoot, events⟩ :: out
    height := block.height.toNat
    previous := block.blockId
  return out.reverse

/-! A reference index derives uniqueness from the validated-input projection and L1
consensus. The explicit origin conditions record what an index builder must establish. -/
structure IndexFaithful (chain : Model.CanonicalZcashChain)
    (indexed : EventFactV1 → Prop) (factFor : Spec.ZcashV7Tx → Option EventFactV1) where
  origin : ∀ f, indexed f → ∃ tx, chain.confirmed tx ∧ factFor tx = some f
  carrier_origin : ∀ tx f op, factFor tx = some f →
    (f.first.txid = op.txid ∧ f.first.vout = op.vout ∨
      ∃ c ∈ f.second.toList, c.txid = op.txid ∧ c.vout = op.vout) →
    ∃ kind, (op, kind) ∈ tx.inputs

def Consumes (fact : EventFactV1) (op : Spec.ZcashOutpoint) : Prop :=
  fact.first.txid = op.txid ∧ fact.first.vout = op.vout ∨
    ∃ carrier ∈ fact.second.toList, carrier.txid = op.txid ∧ carrier.vout = op.vout

theorem IndexFaithful.unique_spend {chain : Model.CanonicalZcashChain}
    {indexed : EventFactV1 → Prop} {factFor : Spec.ZcashV7Tx → Option EventFactV1}
    (index : IndexFaithful chain indexed factFor) {f g : EventFactV1}
    {op : Spec.ZcashOutpoint} (hf : indexed f) (hg : indexed g)
    (sf : Consumes f op) (sg : Consumes g op) : f = g := by
  obtain ⟨tx, canonical, projected⟩ := index.origin f hf
  obtain ⟨ty, canonical', projected'⟩ := index.origin g hg
  obtain ⟨kind, present⟩ := index.carrier_origin tx f op projected sf
  obtain ⟨kind', present'⟩ := index.carrier_origin ty g op projected' sg
  have same := chain.unique_outpoint_spend tx ty op kind kind' canonical canonical' present present'
  rw [← same, projected] at projected'
  exact Option.some.inj projected'

theorem IndexFaithful.unique_asset_digest_of_shared_carrier
    {H : Model.HashOracle} {chain : Model.CanonicalZcashChain}
    {indexed : EventFactV1 → Prop} {factFor : Spec.ZcashV7Tx → Option EventFactV1}
    (index : IndexFaithful chain indexed factFor) (binding : H.CollisionResistant)
    {left right : Model.WitnessAnchor} {f g : EventFactV1}
    {asset d₁ d₂ : Hash32} {op : Spec.ZcashOutpoint}
    (hl : left.anchors H chain asset d₁) (hr : right.anchors H chain asset d₂)
    (fl : factFor left.zcashTx = some f) (fr : factFor right.zcashTx = some g)
    (sl : Consumes f op) (sr : Consumes g op) : d₁ = d₂ := by
  obtain ⟨kind, leftInput⟩ := index.carrier_origin left.zcashTx f op fl sl
  obtain ⟨kind', rightInput⟩ := index.carrier_origin right.zcashTx g op fr sr
  have same := chain.unique_outpoint_spend left.zcashTx right.zcashTx op kind kind'
    hl.1 hr.1 leftInput rightInput
  exact (Model.WitnessAnchor.unique_txDigest binding hl hr same).2

example : historyCapacity = 16777216 ∧ eventCapacity = 4096 := by decide

end FormalCash.PCD
