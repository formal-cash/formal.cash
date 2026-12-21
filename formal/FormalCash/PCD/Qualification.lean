import FormalCash.PCD.Header
import FormalCash.PCD.Settlement

namespace FormalCash.PCD.Qualification

open FormalCash.PCD

/-- The internal ordered Pair constructor preserves both original claims. -/
theorem pair_elim {left right : NoteClaim} {pair : PairClaim}
    (accepted : PairClaim.mkOrdered left right = some pair) :
    pair.left = left ∧ pair.right = right ∧ left.context = right.context ∧ outputLT left right := by
  unfold PairClaim.mkOrdered at accepted
  split at accepted
  · rename_i ordered
    cases accepted
    exact ⟨rfl, rfl, ordered.1, ordered.2⟩
  · contradiction

/-- A common carrier anchors one event ID within a fixed application context.
    Split projections still have their own output slots. -/
theorem unique_asset_event_of_shared_carrier
    {H : Model.HashOracle} {chain : Model.CanonicalZcashChain}
    {indexed : EventFactV1 → Prop} {factFor : Spec.ZcashV7Tx → Option EventFactV1}
    (index : IndexFaithful chain indexed factFor) (binding : H.CollisionResistant)
    {context : ClaimContext} {left right : Model.WitnessAnchor} {f g : EventFactV1}
    {d₁ d₂ : Hash32} {op : Spec.ZcashOutpoint}
    (hl : left.anchors H chain context.asset d₁) (hr : right.anchors H chain context.asset d₂)
    (fl : factFor left.zcashTx = some f) (fr : factFor right.zcashTx = some g)
    (sl : Consumes f op) (sr : Consumes g op) :
    eventId context left.zcashTx.txid d₁ = eventId context right.zcashTx.txid d₂ := by
  obtain ⟨kind, leftInput⟩ := index.carrier_origin left.zcashTx f op fl sl
  obtain ⟨kind', rightInput⟩ := index.carrier_origin right.zcashTx g op fr sr
  have same := chain.unique_outpoint_spend left.zcashTx right.zcashTx op kind kind'
    hl.1 hr.1 leftInput rightInput
  have digest := (Model.WitnessAnchor.unique_txDigest binding hl hr same).2
  rw [same, digest]

abbrev OutputRef := Nat × Nat
abbrev Entry := OutputRef × Nat

inductive Action where
  | mint | pay | split | merge
  deriving DecidableEq, Repr

def Action.arity : Action → Nat × Nat
  | .mint => (0, 1)
  | .pay => (1, 1)
  | .split => (1, 2)
  | .merge => (2, 1)

structure Event where
  action : Action
  ordinal : Nat
  inputs : List OutputRef
  amounts : List Nat
  deriving DecidableEq, Repr

structure Ledger where
  next : Nat
  issued : Nat
  live : List Entry
  deriving DecidableEq, Repr

def total (entries : List Entry) : Nat := (entries.map Prod.snd).sum

def Event.outputs (event : Event) : List Entry :=
  event.amounts.zipIdx.map fun (amount, slot) => ((event.ordinal, slot), amount)

def Event.spends (event : Event) (entry : Entry) : Bool := event.inputs.contains entry.1

def Event.issuance (event : Event) : Nat :=
  match event.action with
  | .mint => 100
  | _ => 0

def apply (state : Ledger) (event : Event) : Option Ledger :=
  let spent := state.live.filter event.spends
  let remaining := state.live.filter (fun entry => !event.spends entry)
  let output := event.outputs
  let issuance := event.issuance
  if event.ordinal = state.next ∧ event.action.arity = (event.inputs.length, event.amounts.length)
      ∧ event.inputs.Nodup ∧ (event.inputs.all fun ref => state.live.any (fun entry => entry.1 == ref))
      ∧ spent.length = event.inputs.length
      ∧ event.amounts.all (fun amount => 0 < amount)
      ∧ (event.action = .mint ↔ state.next = 0 ∧ state.issued = 0 ∧ state.live = [])
      ∧ total output = total spent + issuance then
    some ⟨state.next + 1, state.issued + issuance, remaining ++ output⟩
  else none

/-- Pair creation has no application transition or ledger entry. -/
def pairAction (state : Ledger) (_pair : PairClaim) : Ledger := state

theorem pair_no_ledger_effect (state : Ledger) (pair : PairClaim) :
    pairAction state pair = state := rfl

private theorem partition_total (keep : Entry → Bool) (entries : List Entry) :
    total entries = total (entries.filter keep) + total (entries.filter (fun entry => !keep entry)) := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    cases test : keep entry <;> simp [total, test] at * <;> omega

theorem apply_preserves_supply {state result : Ledger} {event : Event}
    (balanced : total state.live = state.issued)
    (applied : apply state event = some result) : total result.live = result.issued := by
  dsimp only [apply] at applied
  split at applied
  · rename_i guards
    have conserved := guards.2.2.2.2.2.2.2
    cases applied
    have partition := partition_total event.spends state.live
    simp only [total, List.map_append, List.sum_append] at *
    omega
  · contradiction

theorem apply_preserves_untouched_output {state result : Ledger} {event : Event}
    {entry : Entry} (live : entry ∈ state.live) (untouched : event.spends entry = false)
    (applied : apply state event = some result) : entry ∈ result.live := by
  dsimp only [apply] at applied
  split at applied
  · cases applied
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨live, by simp [untouched]⟩)
  · contradiction

theorem apply_rejects_event_replay {state result : Ledger} {event : Event}
    (applied : apply state event = some result) : apply result event = none := by
  dsimp only [apply] at applied
  split at applied
  · rename_i guards
    cases applied
    have ordinal : event.ordinal ≠ state.next + 1 := by have := guards.1; omega
    simp [apply, ordinal]
  · contradiction

theorem apply_live_exactly {state result : Ledger} {event : Event} {entry : Entry}
    (applied : apply state event = some result) :
    entry ∈ result.live ↔
      (entry ∈ state.live ∧ event.spends entry = false) ∨ entry ∈ event.outputs := by
  dsimp only [apply] at applied
  split at applied
  · cases applied
    simp
  · contradiction

/-- The accepted replay removes any spent slot from an earlier event, even
    when both Merge parents are consumed by the same transition. -/
theorem apply_removes_earlier_input {state result : Ledger} {event : Event} {ref : OutputRef}
    (applied : apply state event = some result) (spent : ref ∈ event.inputs)
    (earlier : ref.1 < event.ordinal) (amount : Nat) : (ref, amount) ∉ result.live := by
  intro live
  rcases (apply_live_exactly applied).mp live with retained | produced
  · have spentSlot : event.spends (ref, amount) = true := by simp [Event.spends, spent]
    rw [spentSlot] at retained
    exact Bool.noConfusion retained.2
  · obtain ⟨⟨value, slot⟩, _, same⟩ := List.mem_map.mp produced
    have equalOrdinal := congrArg (fun entry : Entry => entry.1.1) same
    simp at equalOrdinal
    omega

/-- Accepted outputs, including the Merge continuation, are ordinary live slots. -/
theorem apply_output_live {state result : Ledger} {event : Event} {entry : Entry}
    (applied : apply state event = some result) (output : entry ∈ event.outputs) :
    entry ∈ result.live := (apply_live_exactly applied).mpr (.inr output)

def qualificationEvents : List Event :=
  [⟨.mint, 0, [], [100]⟩] ++
  (List.range 64).map (fun i => ⟨.pay, i + 1, [(i, 0)], [100]⟩) ++
  [⟨.split, 65, [(64, 0)], [60, 40]⟩,
   ⟨.pay, 66, [(65, 0)], [60]⟩, ⟨.pay, 67, [(65, 1)], [40]⟩,
   ⟨.pay, 68, [(66, 0)], [60]⟩, ⟨.pay, 69, [(67, 0)], [40]⟩,
   ⟨.pay, 70, [(68, 0)], [60]⟩, ⟨.pay, 71, [(69, 0)], [40]⟩,
   ⟨.pay, 72, [(70, 0)], [60]⟩, ⟨.pay, 73, [(71, 0)], [40]⟩,
   ⟨.pay, 74, [(73, 0)], [40]⟩, ⟨.pay, 75, [(74, 0)], [40]⟩,
   ⟨.pay, 76, [(75, 0)], [40]⟩, ⟨.merge, 77, [(72, 0), (76, 0)], [100]⟩,
   ⟨.pay, 78, [(77, 0)], [100]⟩]

theorem qualification_schedule_replays :
    qualificationEvents.foldlM apply ⟨0, 0, []⟩ = some ⟨79, 100, [((78, 0), 100)]⟩ ∧
    (qualificationEvents.map (fun event => event.amounts.length)).sum = 80 ∧
    (qualificationEvents.map (fun event => event.inputs.length)).sum = 79 := by
  decide

theorem qualification_before_merge :
    (qualificationEvents.take 77).foldlM apply ⟨0, 0, []⟩ =
      some ⟨77, 100, [((72, 0), 60), ((76, 0), 40)]⟩ := by
  decide

end FormalCash.PCD.Qualification

namespace FormalCash.PCD.Qualification

/-- One accepted node decomposes into a locally legal step and strictly smaller
    accepted inputs. The relation can include authorization and settlement evidence. -/
def LocalDecomposition (accepted : Nat → NoteClaim → Prop)
    (legal : Action → List NoteClaim → NoteClaim → Prop) : Prop :=
  ∀ rank claim, accepted rank claim →
    (rank = 0 ∧ legal .mint [] claim) ∨
    (∃ parentRank parent, parentRank < rank ∧ accepted parentRank parent ∧
      legal .pay [parent] claim) ∨
    (∃ parentRank parent, parentRank < rank ∧ accepted parentRank parent ∧
      legal .split [parent] claim) ∨
    (∃ leftRank rightRank left right pair, leftRank < rank ∧ rightRank < rank ∧
      accepted leftRank left ∧ accepted rightRank right ∧ PairClaim.mkOrdered left right = some pair ∧
      legal .merge [left, right] claim)

/-- A finite provenance tree. Turning its common prefixes into one replay
    requires a separate compatibility theorem. -/
inductive Provenance (legal : Action → List NoteClaim → NoteClaim → Prop) : NoteClaim → Prop where
  | mint (legalStep : legal .mint [] claim) : Provenance legal claim
  | pay (parent : Provenance legal input) (legalStep : legal .pay [input] claim) : Provenance legal claim
  | split (parent : Provenance legal input) (legalStep : legal .split [input] claim) : Provenance legal claim
  | merge (left : Provenance legal l) (right : Provenance legal r)
      (ordered : PairClaim.mkOrdered l r = some pair) (legalStep : legal .merge [l, r] claim) :
      Provenance legal claim

theorem accepted_has_provenance {accepted : Nat → NoteClaim → Prop}
    {legal : Action → List NoteClaim → NoteClaim → Prop}
    (law : LocalDecomposition accepted legal)
    (rank : Nat) (claim : NoteClaim) (ok : accepted rank claim) : Provenance legal claim := by
  induction rank using Nat.strongRecOn generalizing claim with
  | ind rank ih =>
    rcases law rank claim ok with mint | pay | split | merge
    · exact .mint mint.2
    · obtain ⟨r, p, smaller, accepted, step⟩ := pay
      exact .pay (ih r smaller p accepted) step
    · obtain ⟨r, p, smaller, accepted, step⟩ := split
      exact .split (ih r smaller p accepted) step
    · obtain ⟨lr, rr, l, r, pair, ls, rs, la, ra, ordered, step⟩ := merge
      exact .merge (ih lr ls l la) (ih rr rs r ra) ordered step

end FormalCash.PCD.Qualification
