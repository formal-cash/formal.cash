import FormalCash.PCD.CanonicalReplay

namespace FormalCash.PCD.AuthenticatedReplay

open Qualification CanonicalReplay

/-- The event projection authenticates one record for an asset transition.
    An accepted input reference resolves to the same carrier across histories
    checked against this canonical prefix. -/
structure SettlementView where
  chain : Model.CanonicalZcashChain
  hash : Model.HashOracle
  indexed : EventFactV1 → Prop
  factFor : Spec.ZcashV7Tx → Option EventFactV1
  txAt : Nat → Option Spec.ZcashV7Tx
  carrierFor : OutputRef → Spec.ZcashOutpoint
  asset : Hash32
  project : EventFactV1 → Hash32 → Option Event

def Settled (view : SettlementView) (event : Event) : Prop :=
  ∃ anchor : Model.WitnessAnchor, ∃ fact : EventFactV1, ∃ digest : Hash32,
    view.txAt event.ordinal = some anchor.zcashTx ∧
    view.factFor anchor.zcashTx = some fact ∧
    anchor.anchors view.hash view.chain view.asset digest ∧
    view.project fact digest = some event ∧
    ∀ ref ∈ event.inputs, Consumes fact (view.carrierFor ref)

/-- Local accepted history data consists of the individual records' monetary
    checks and authenticated settlement at a common canonical prefix. -/
structure AcceptedHistory (view : SettlementView) (history : List Event) : Prop where
  localSteps : HistoryLocal history
  settlement : ∀ event ∈ history, Settled view event

private theorem record_agreement {view : SettlementView} (binding : view.hash.CollisionResistant)
    {a b : Event} {left right : Model.WitnessAnchor} {f g : EventFactV1} {d e : Hash32}
    (fl : view.factFor left.zcashTx = some f) (fr : view.factFor right.zcashTx = some g)
    (hl : left.anchors view.hash view.chain view.asset d)
    (hr : right.anchors view.hash view.chain view.asset e)
    (pl : view.project f d = some a) (pr : view.project g e = some b)
    (sameTx : left.zcashTx = right.zcashTx) : a = b := by
  have sameDigest := (Model.WitnessAnchor.unique_txDigest binding hl hr sameTx).2
  have sameFact : f = g := Option.some.inj (fl.symm.trans (congrArg view.factFor sameTx |>.trans fr))
  rw [sameFact, sameDigest] at pl
  exact Option.some.inj (pl.symm.trans pr)

theorem settled_position_agrees {view : SettlementView} (binding : view.hash.CollisionResistant)
    {a b : Event} (ha : Settled view a) (hb : Settled view b) (position : a.ordinal = b.ordinal) :
    a = b := by
  obtain ⟨left, f, d, atLeft, fl, hl, pl, _⟩ := ha
  obtain ⟨right, g, e, atRight, fr, hr, pr, _⟩ := hb
  rw [position] at atLeft
  exact record_agreement binding fl fr hl hr pl pr (Option.some.inj (atLeft.symm.trans atRight))

theorem settled_shared_input_agrees {view : SettlementView}
    (faithful : IndexFaithful view.chain view.indexed view.factFor)
    (binding : view.hash.CollisionResistant)
    {a b : Event} (ha : Settled view a) (hb : Settled view b)
    {ref : OutputRef} (leftUses : ref ∈ a.inputs) (rightUses : ref ∈ b.inputs) : a = b := by
  obtain ⟨left, f, d, _, fl, hl, pl, inputsLeft⟩ := ha
  obtain ⟨right, g, e, _, fr, hr, pr, inputsRight⟩ := hb
  obtain ⟨leftKind, leftSpend⟩ := faithful.carrier_origin _ _ _ fl (inputsLeft ref leftUses)
  obtain ⟨rightKind, rightSpend⟩ := faithful.carrier_origin _ _ _ fr (inputsRight ref rightUses)
  have sameTx := view.chain.unique_outpoint_spend _ _ _ leftKind rightKind
    hl.1 hr.1 leftSpend rightSpend
  exact record_agreement binding fl fr hl hr pl pr sameTx

/-- Both branches use one fixed settlement predicate for the same asset and chain view.
    The ledger supplies local producer checks and coverage independently. -/
structure SettlementAgreement (valid : Event → Prop) : Prop where
  position : ∀ {a b}, valid a → valid b → a.ordinal = b.ordinal → a = b
  consumer : ∀ {a b} {ref : OutputRef}, valid a → valid b →
    ref ∈ a.inputs → ref ∈ b.inputs → a = b

theorem fce1_agreement {view : SettlementView}
    (faithful : IndexFaithful view.chain view.indexed view.factFor)
    (binding : view.hash.CollisionResistant) : SettlementAgreement (Settled view) where
  position := settled_position_agrees binding
  consumer := fun ha hb => settled_shared_input_agrees faithful binding ha hb

theorem compatible_of_agreement {valid : Event → Prop} {left right : List Event}
    (sound : SettlementAgreement valid)
    (leftLocal : HistoryLocal left) (rightLocal : HistoryLocal right)
    (leftSettled : ∀ event ∈ left, valid event) (rightSettled : ∀ event ∈ right, valid event)
    {endOrdinal : Nat} (coverage : ∀ ordinal, ordinal < endOrdinal ↔
      ∃ event ∈ left ++ right, event.ordinal = ordinal) : Compatible left right := by
  have settled : ∀ a ∈ left ++ right, valid a := by
    intro a member
    exact (List.mem_append.mp member).elim
      (leftSettled a) (rightSettled a)
  have agreement : ∀ a ∈ left ++ right, ∀ b ∈ left ++ right, a.ordinal = b.ordinal → a = b :=
    fun a ha b hb => sound.position (settled a ha) (settled b hb)
  refine ⟨agreement, union_dense_of_coverage agreement coverage,
    fun _ member => union_local_of_history leftLocal rightLocal agreement member,
    ?_⟩
  intro a ha b hb distinct ref leftUses rightUses
  exact distinct (sound.consumer
    (settled a (List.mem_append.mpr (mem_union.mp ha)))
    (settled b (List.mem_append.mpr (mem_union.mp hb))) leftUses rightUses)

/-- The two histories can be joined if they cover the no-gap replay interval
    of the qualification ledger. Canonical settlement supplies agreement and
    unique spending. Local producer closure supplies the input values. -/
theorem authenticated_histories_compatible {view : SettlementView} {left right : List Event}
    (faithful : IndexFaithful view.chain view.indexed view.factFor)
    (binding : view.hash.CollisionResistant)
    (acceptedLeft : AcceptedHistory view left) (acceptedRight : AcceptedHistory view right)
    {endOrdinal : Nat} (coverage : ∀ ordinal, ordinal < endOrdinal ↔
      ∃ event ∈ left ++ right, event.ordinal = ordinal) : Compatible left right :=
  compatible_of_agreement (fce1_agreement faithful binding)
    acceptedLeft.localSteps acceptedRight.localSteps
    acceptedLeft.settlement acceptedRight.settlement coverage

theorem authenticated_histories_replay {view : SettlementView} {left right : List Event}
    (faithful : IndexFaithful view.chain view.indexed view.factFor)
    (binding : view.hash.CollisionResistant)
    (acceptedLeft : AcceptedHistory view left) (acceptedRight : AcceptedHistory view right)
    {endOrdinal : Nat} (coverage : ∀ ordinal, ordinal < endOrdinal ↔
      ∃ event ∈ left ++ right, event.ordinal = ordinal) :
    (union left right).foldlM apply ⟨0, 0, []⟩ = some (state (union left right)) :=
  compatible_branches_replay
    (authenticated_histories_compatible faithful binding acceptedLeft acceptedRight coverage)

end FormalCash.PCD.AuthenticatedReplay
