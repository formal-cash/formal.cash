import FormalCash.PCD.Backend.FriSettlement
import FormalCash.PCD.Backend.FriClaimWire
import FormalCash.PCD.Backend.FriLocalStep
import FormalCash.PCD.AuthenticatedReplay

namespace FormalCash.PCD.FriSettlementWitness

open Qualification FriSettlement FriClaimWire FriLocalStep AuthenticatedReplay

structure CanonicalFact (fact : EventFactV1) : Prop where
  block : fact.blockId.isValid
  tx : fact.txid.isValid
  anchor : fact.anchor.isValid
  first : fact.first.txid.isValid
  second : ∀ carrier ∈ fact.second.toList, carrier.txid.isValid

private theorem carrierSize {carrier : Carrier} (valid : carrier.txid.isValid) :
    carrier.encode.length = 37 := by
  simp only [Carrier.encode, List.length_append, u32LeBytes_length, List.length_cons,
    List.length_nil, Hash32.toBytes]
  change carrier.txid.bytes.length = 32 at valid
  rw [valid]

private theorem sizedHash {a b : Hash32} (ha : a.isValid) (hb : b.isValid) :
    a.toBytes.length = b.toBytes.length := ha.trans hb.symm

theorem canonical_fact_encoding_injective {a b : EventFactV1}
    (ha : CanonicalFact a) (hb : CanonicalFact b)
    (same : a.encode = b.encode) : a = b := by
  simp only [EventFactV1.encode, List.append_assoc] at same
  have record := (List.append_right_inj ("FCE1".toUTF8.data.toList)).mp same
  simp only [List.cons_append, List.nil_append] at record
  obtain ⟨network, rest⟩ := List.cons.inj record
  obtain ⟨block, rest⟩ := List.append_inj rest (sizedHash ha.block hb.block)
  obtain ⟨height, rest⟩ := List.append_inj rest (by simp only [u32LeBytes_length])
  obtain ⟨position, rest⟩ := List.append_inj rest (by simp only [u32LeBytes_length])
  obtain ⟨transaction, rest⟩ := List.append_inj rest (sizedHash ha.tx hb.tx)
  obtain ⟨anchor, rest⟩ := List.append_inj rest (sizedHash ha.anchor hb.anchor)
  obtain ⟨count, rest⟩ := List.cons.inj rest
  obtain ⟨first, second⟩ :=
    List.append_inj rest ((carrierSize ha.first).trans (carrierSize hb.first).symm)
  have sameSecond : a.second = b.second := by
    cases la : a.second <;> cases lb : b.second
    · rfl
    · simp [la, lb] at count
    · simp [la, lb] at count
    · rename_i l r
      simp only [la, lb, Option.map_some, Option.getD_some] at second
      exact congrArg some (carrier_encoding_injective (ha.second l (by simp [la]))
        (hb.second r (by simp [lb])) second)
  have sameBlock := Hash32.ext block
  have sameHeight := u32LeBytes_injective height
  have samePosition := u32LeBytes_injective position
  have sameTransaction := Hash32.ext transaction
  have sameAnchor := Hash32.ext anchor
  have sameFirst := carrier_encoding_injective ha.first hb.first first
  cases a
  cases b
  simp_all

/-- The block entry fields which bind an event tree. `prefixBytes` contains
    the fixed block header and its preceding history prefix on the wire. -/
structure BlockEntry where
  prefixBytes : List UInt8
  eventCount : UInt32
  eventRoot : Digest

def BlockEntry.encode (entry : BlockEntry) : List UInt8 :=
  entry.prefixBytes ++ (u32LeBytes entry.eventCount ++ digestBytes entry.eventRoot)

def CanonicalEntry (entry : BlockEntry) : Prop :=
  entry.eventRoot.size = 8 ∧ ∀ word ∈ entry.eventRoot.toList, word.toNat < 2 ^ 32

private theorem block_binds_event_tree {a b : BlockEntry}
    (ha : CanonicalEntry a) (hb : CanonicalEntry b) (same : a.encode = b.encode) :
    a.eventCount = b.eventCount ∧ a.eventRoot = b.eventRoot := by
  unfold BlockEntry.encode at same
  have rootWidth : (digestBytes a.eventRoot).length = (digestBytes b.eventRoot).length := by
    rw [digest_bytes_length, digest_bytes_length, ha.1, hb.1]
  have suffixLength :
      (u32LeBytes a.eventCount ++ digestBytes a.eventRoot).length =
      (u32LeBytes b.eventCount ++ digestBytes b.eventRoot).length := by
    simp only [List.length_append, u32LeBytes_length, rootWidth]
  obtain ⟨_, suffix⟩ := List.append_inj' same suffixLength
  obtain ⟨count, root⟩ := List.append_inj suffix (by simp only [u32LeBytes_length])
  exact ⟨u32LeBytes_injective count, digest_bytes_injective ha.2 hb.2 root⟩

structure FactPaths where
  entry : BlockEntry
  fact : EventFactV1
  historyPath : Path Digest
  eventPath : Path Digest

def FactPaths.historyLeaf (paths : FactPaths) : Digest :=
  hashBytes 2 paths.entry.encode

def FactPaths.eventLeaf (paths : FactPaths) : Digest :=
  hashBytes 1 paths.fact.encode

structure Authenticates (paths : FactPaths) (count blockIndex eventIndex : Nat) (historyRoot : Digest) : Prop where
  entryCanonical : CanonicalEntry paths.entry
  factCanonical : CanonicalFact paths.fact
  history : BoundOpening .history count blockIndex historyRoot paths.historyLeaf paths.historyPath
  event : BoundOpening .event paths.entry.eventCount.toNat eventIndex paths.entry.eventRoot
    paths.eventLeaf paths.eventPath

/-- Only the specific pairs of calls compared in the two openings need
    binding. The canonical reference is supplied by the authenticated index. -/
structure ComparedOpenings (a b : FactPaths) (count : Nat) : Prop where
  historyPath : PathBinding (node .history) a.historyLeaf b.historyLeaf a.historyPath b.historyPath
  historyRoot : rootCommitment .history count (pathRoot (node .history) a.historyLeaf a.historyPath) =
      rootCommitment .history count (pathRoot (node .history) b.historyLeaf b.historyPath) →
    pathRoot (node .history) a.historyLeaf a.historyPath = pathRoot (node .history) b.historyLeaf b.historyPath
  historyLeaf : a.historyLeaf = b.historyLeaf → a.entry.encode = b.entry.encode
  eventPath : PathBinding (node .event) a.eventLeaf b.eventLeaf a.eventPath b.eventPath
  eventRoot : rootCommitment .event a.entry.eventCount.toNat (pathRoot (node .event) a.eventLeaf a.eventPath) =
      rootCommitment .event a.entry.eventCount.toNat (pathRoot (node .event) b.eventLeaf b.eventPath) →
    pathRoot (node .event) a.eventLeaf a.eventPath = pathRoot (node .event) b.eventLeaf b.eventPath
  eventLeaf : a.eventLeaf = b.eventLeaf → a.fact.encode = b.fact.encode

theorem authenticated_fact_matches_index {a b : FactPaths} {count blockIndex eventIndex : Nat}
    {root : Digest} (bindings : ComparedOpenings a b count)
    (observed : Authenticates a count blockIndex eventIndex root)
    (canonical : Authenticates b count blockIndex eventIndex root) :
    a.fact = b.fact := by
  have history := bound_openings_agree bindings.historyPath bindings.historyRoot
    observed.history canonical.history
  obtain ⟨count_eq, root_eq⟩ := block_binds_event_tree observed.entryCanonical canonical.entryCanonical
    (bindings.historyLeaf history)
  have event := canonical.event
  rw [← count_eq, ← root_eq] at event
  have leaf := bound_openings_agree bindings.eventPath bindings.eventRoot observed.event event
  exact canonical_fact_encoding_injective observed.factCanonical canonical.factCanonical
    (bindings.eventLeaf leaf)

theorem settlement_witness_from_authenticated_fact {view : SettlementView} {event : Event}
    {a b : FactPaths} {count blockIndex eventIndex : Nat} {root : Digest}
    (bindings : ComparedOpenings a b count)
    (observed : Authenticates a count blockIndex eventIndex root)
    (canonical : Authenticates b count blockIndex eventIndex root)
    {anchor : Model.WitnessAnchor} {transition : Hash32}
    (txAt : view.txAt event.ordinal = some anchor.zcashTx)
    (indexed : view.factFor anchor.zcashTx = some b.fact)
    (authority : anchor.anchors view.hash view.chain view.asset transition)
    (projection : view.project a.fact transition = some event)
    (carriers : ∀ ref ∈ event.inputs, Consumes a.fact (view.carrierFor ref)) :
    Settled view event := by
  have same := authenticated_fact_matches_index bindings observed canonical
  exact ⟨anchor, a.fact, transition, txAt, by rw [same]; exact indexed,
    authority, projection, carriers⟩

/-- A checked carrier byte equality at a specified wire position. -/
def CarrierAt (fact : EventFactV1) (outpoint : Spec.ZcashOutpoint) (second : Bool) : Prop :=
  ∃ carrier,
    (if second then fact.second = some carrier
     else fact.first = carrier ∧ fact.second = none) ∧
    carrier.txid.isValid ∧ carrier.txid = outpoint.txid ∧
    carrier.vout = outpoint.vout ∧ carrier.kind = 1

private theorem carrier_at_single_consumes {fact : EventFactV1} {op : Spec.ZcashOutpoint}
    (checked : CarrierAt fact op false) : Consumes fact op := by
  obtain ⟨carrier, ⟨first, _⟩, _, txid, vout, _⟩ := checked
  exact .inl ⟨(congrArg Carrier.txid first).trans txid, (congrArg Carrier.vout first).trans vout⟩

/-- The two orders permitted by the compiled Merge relation. The
    first-slot check is paired with an occupied second slot. -/
def CarrierPair (fact : EventFactV1) (first second : Spec.ZcashOutpoint) : Prop :=
  fact.first.txid = first.txid ∧ fact.first.vout = first.vout ∧
  fact.first.kind = 1 ∧ CarrierAt fact second true ∧ first ≠ second

private theorem carrier_pair_consumes {fact : EventFactV1} {first second : Spec.ZcashOutpoint}
    (checked : CarrierPair fact first second) : Consumes fact first ∧ Consumes fact second := by
  obtain ⟨txid, vout, _, secondSlot, _⟩ := checked
  obtain ⟨carrier, slot, _, txid', vout', _⟩ := secondSlot
  have same : fact.second = some carrier := by simpa using slot
  exact ⟨.inl ⟨txid, vout⟩, .inr ⟨carrier, by simp [same], txid', vout'⟩⟩

/-- Checked public-action arity and selected carrier slots for the compiled
    monetary relation. Mint checks the registered authority outpoint even
    though it has no parent notes. -/
inductive CarrierSlots (carrierFor : OutputRef → Spec.ZcashOutpoint)
    (genesisAuthority : Spec.ZcashOutpoint) (fact : EventFactV1) :
    Action → List OutputRef → Prop
  | mint : CarrierAt fact genesisAuthority false → CarrierSlots carrierFor genesisAuthority fact .mint []
  | pay (input : OutputRef) : CarrierAt fact (carrierFor input) false →
      CarrierSlots carrierFor genesisAuthority fact .pay [input]
  | split (input : OutputRef) : CarrierAt fact (carrierFor input) false →
      CarrierSlots carrierFor genesisAuthority fact .split [input]
  | merge (left right : OutputRef) :
      (CarrierPair fact (carrierFor left) (carrierFor right) ∨
        CarrierPair fact (carrierFor right) (carrierFor left)) →
      CarrierSlots carrierFor genesisAuthority fact .merge [left, right]

theorem carrier_slots_consume_inputs {carrierFor : OutputRef → Spec.ZcashOutpoint}
    {genesisAuthority : Spec.ZcashOutpoint} {fact : EventFactV1}
    {action : Action} {inputs : List OutputRef}
    (slots : CarrierSlots carrierFor genesisAuthority fact action inputs) :
    (∀ ref ∈ inputs, Consumes fact (carrierFor ref)) ∧
    (action = .mint → Consumes fact genesisAuthority) := by
  cases slots with
  | mint checked =>
    exact ⟨by simp, fun _ => carrier_at_single_consumes checked⟩
  | pay input checked | split input checked =>
    refine ⟨?_, by simp⟩
    intro ref member
    have same : ref = input := by simpa using member
    exact same ▸ carrier_at_single_consumes checked
  | merge left right checked =>
    have both : Consumes fact (carrierFor left) ∧ Consumes fact (carrierFor right) := by
      rcases checked with forward | reverse
      · exact carrier_pair_consumes forward
      · exact (carrier_pair_consumes reverse).symm
    refine ⟨?_, by simp⟩
    intro ref member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact both.1
    · exact both.2

theorem carrier_slots_shape {carrierFor : OutputRef → Spec.ZcashOutpoint}
    {genesisAuthority : Spec.ZcashOutpoint} {fact : EventFactV1}
    {action : Action} {inputs : List OutputRef}
    (slots : CarrierSlots carrierFor genesisAuthority fact action inputs) :
    inputs.length = action.arity.1 ∧ inputs.Nodup := by
  cases slots with
  | mint _ | pay _ _ | split _ _ => simp [Action.arity]
  | merge left right checked =>
    have different : left ≠ right := by
      intro same
      subst right
      rcases checked with forward | reverse
      · exact forward.2.2.2.2 rfl
      · exact reverse.2.2.2.2 rfl
    simp [Action.arity, different]

/-- These are the remaining ledger links once checked amount and carrier
    rows supply the action arity, number of inputs, and their distinctness. -/
structure LedgerLinks (history : List Event) (event : Event)
    (inputs outputs : List (List Nat)) : Prop where
  inputAmounts : ((CanonicalReplay.allOutputs history).filter event.spends).map Prod.snd =
    inputs.map FriAmounts.amount
  outputAmounts : event.amounts = outputs.map FriAmounts.amount
  mintPosition : event.action = .mint ↔ event.ordinal = 0
  producers : ∀ ref ∈ event.inputs, ∃ entry ∈ CanonicalReplay.allOutputs history, entry.1 = ref
  chronology : ∀ ref ∈ event.inputs, ref.1 < event.ordinal
  positiveOpening : ∀ note ∈ outputs, ∃ inverse,
    (note.sum * inverse) % AirBridge.KOALABEAR_P = 1

theorem ledger_projection_from_checked_rows {view : SettlementView} {history : List Event}
    {event : Event} {inputs outputs : List (List Nat)} {fact : EventFactV1}
    {genesisAuthority : Spec.ZcashOutpoint}
    (amounts : AmountRows event.action inputs outputs)
    (slots : CarrierSlots view.carrierFor genesisAuthority fact event.action event.inputs)
    (links : LedgerLinks history event inputs outputs) :
    LedgerProjection history event inputs outputs := by
  obtain ⟨count, distinct⟩ := carrier_slots_shape slots
  have arity := amount_rows_arity amounts
  have outLength : event.amounts.length = outputs.length := by simp [links.outputAmounts]
  have inLength : event.inputs.length = inputs.length := by simpa [arity] using count
  have sources := congrArg List.length links.inputAmounts
  simp only [List.length_map] at sources
  refine ⟨links.inputAmounts, links.outputAmounts, ?_, sources.trans inLength.symm, distinct,
    links.mintPosition, links.producers, links.chronology, links.positiveOpening⟩
  simpa only [outLength, inLength] using arity

/-- The local replay witness combines arithmetic legality with authenticated
    settlement. Each premise corresponds to a separate circuit projection. -/
theorem monetary_settlement_witness {view : SettlementView} {event : Event}
    {history : List Event} {inputs outputs : List (List Nat)}
    (amounts : AmountRows event.action inputs outputs)
    (ledger : LedgerProjection history event inputs outputs)
    {a b : FactPaths} {count blockIndex eventIndex : Nat} {root : Digest}
    (bindings : ComparedOpenings a b count)
    (observed : Authenticates a count blockIndex eventIndex root)
    (canonical : Authenticates b count blockIndex eventIndex root)
    {anchor : Model.WitnessAnchor} {transition : Hash32}
    (txAt : view.txAt event.ordinal = some anchor.zcashTx)
    (indexed : view.factFor anchor.zcashTx = some b.fact)
    (authority : anchor.anchors view.hash view.chain view.asset transition)
    (projection : view.project a.fact transition = some event)
    (carriers : ∀ ref ∈ event.inputs, Consumes a.fact (view.carrierFor ref)) :
    CanonicalReplay.Local history event ∧ Settled view event :=
  ⟨projected_monetary_rows_legal amounts ledger,
    settlement_witness_from_authenticated_fact bindings observed canonical txAt indexed authority projection carriers⟩

theorem monetary_settlement_witness_from_slots {view : SettlementView} {event : Event}
    {history : List Event} {inputs outputs : List (List Nat)}
    (amounts : AmountRows event.action inputs outputs)
    (ledger : LedgerProjection history event inputs outputs)
    {a b : FactPaths} {count blockIndex eventIndex : Nat} {root : Digest}
    (bindings : ComparedOpenings a b count)
    (observed : Authenticates a count blockIndex eventIndex root)
    (canonical : Authenticates b count blockIndex eventIndex root)
    {anchor : Model.WitnessAnchor} {transition : Hash32}
    (txAt : view.txAt event.ordinal = some anchor.zcashTx)
    (indexed : view.factFor anchor.zcashTx = some b.fact)
    (authority : anchor.anchors view.hash view.chain view.asset transition)
    (projection : view.project a.fact transition = some event)
    {genesisAuthority : Spec.ZcashOutpoint}
    (slots : CarrierSlots view.carrierFor genesisAuthority a.fact event.action event.inputs) :
    CanonicalReplay.Local history event ∧ Settled view event ∧
      (event.action = .mint → Consumes b.fact genesisAuthority) := by
  have carriers := carrier_slots_consume_inputs slots
  have same := authenticated_fact_matches_index bindings observed canonical
  have localWitness := monetary_settlement_witness amounts ledger bindings observed canonical txAt indexed
    authority projection carriers.1
  exact ⟨localWitness.1, localWitness.2, fun mint => same ▸ carriers.2 mint⟩

theorem monetary_settlement_from_checked_rows {view : SettlementView} {event : Event}
    {history : List Event} {inputs outputs : List (List Nat)}
    (amounts : AmountRows event.action inputs outputs)
    (ledger : LedgerLinks history event inputs outputs)
    {a b : FactPaths} {count blockIndex eventIndex : Nat} {root : Digest}
    (bindings : ComparedOpenings a b count)
    (observed : Authenticates a count blockIndex eventIndex root)
    (canonical : Authenticates b count blockIndex eventIndex root)
    {anchor : Model.WitnessAnchor} {transition : Hash32}
    (txAt : view.txAt event.ordinal = some anchor.zcashTx)
    (indexed : view.factFor anchor.zcashTx = some b.fact)
    (authority : anchor.anchors view.hash view.chain view.asset transition)
    (projection : view.project a.fact transition = some event)
    {genesisAuthority : Spec.ZcashOutpoint}
    (slots : CarrierSlots view.carrierFor genesisAuthority a.fact event.action event.inputs) :
    CanonicalReplay.Local history event ∧ Settled view event ∧
      (event.action = .mint → Consumes b.fact genesisAuthority) :=
  monetary_settlement_witness_from_slots amounts (ledger_projection_from_checked_rows amounts slots ledger)
    bindings observed canonical txAt indexed authority projection slots

end FormalCash.PCD.FriSettlementWitness
