import FormalCash.PCD.ReceiptReplay
import FormalCash.PCD.Backend.FriAdmission
import FormalCash.PCD.Backend.FriLocalStep

namespace FormalCash.PCD.FriNative

open Qualification NativeSettlement ReceiptReplay FriLocalStep FriAdmission

/-- Decoding by a canonical candidate and exact re-encoding. The policy,
    reserved rank and slot restrictions are part of ClaimV2.Valid. -/
def Decodes (bytes : List UInt8) (q : ClaimV2.Claim) : Prop :=
  ClaimV2.Valid q ∧ ClaimV2.encode q = bytes

theorem canonical_decode {bytes : List UInt8} {a b : ClaimV2.Claim}
    (left : Decodes bytes a) (right : Decodes bytes b) :
    a = b ∧ bytes.length = 210 :=
  ⟨ClaimV2.claim_injective left.1 right.1 (left.2.trans right.2.symm),
    left.2 ▸ ClaimV2.claim_length left.1⟩

def fold (ctx : ClaimContext) (id : Hash32) (parents : List Digest) : Digest :=
  hashBytes 38 ([ctx.network] ++ ctx.genesis.toBytes ++ ctx.asset.toBytes ++
    [UInt8.ofNat parents.length] ++ parents.flatMap digestBytes ++ id.toBytes)

/-- The local profile fixes leaf relations and partial compilation. The
    selected receipt supplies action and input slots by effect ID. -/
structure Compiler where
  mint : Hash32
  pay : Hash32 → Option Hash32
  split : Hash32 → Option (Hash32 × Hash32)
  pair : Hash32 → Hash32 → Option Hash32
  merge : Hash32 → Option Hash32
  isSplit : Hash32 → Bool
  slot : Hash32 → Nat → Nat

abbrev Artifacts := Option (List Hash32)

def Compiler.unary (c : Compiler) (id : Hash32) (parent : Artifacts) : Artifacts := do
  let input ← (← parent)[c.slot id 0]?
  if c.isSplit id then
    let (l, r) ← c.split input
    return [l, r]
  else
    return [← c.pay input]

def Compiler.join (c : Compiler) (id : Hash32) (left right : Artifacts) : Artifacts := do
  let l ← (← left)[c.slot id 0]?
  let r ← (← right)[c.slot id 1]?
  let pair ← c.pair l r
  return [← c.merge pair]

def Compiler.replay (c : Compiler) : Tree → Artifacts
  | .mint _ => some [c.mint]
  | .unary k p => c.unary k (c.replay p)
  | .merge k l r => c.join k (c.replay l) (c.replay r)

/-- The map stores both projections together. A local equation reads only
    the ordered parents of the current effect. -/
def Compiler.row (c : Compiler) (m : Hash32 → Artifacts) : Tree → Prop
  | .mint k => m k = some [c.mint]
  | .unary k p => m k = c.unary k (m p.id)
  | .merge k l r => m k = c.join k (m l.id) (m r.id)

theorem derived_artifacts (c : Compiler) (m : Hash32 → Artifacts) (t : Tree)
    (checked : t.closed (c.row m)) : m t.id = c.replay t := by
  induction t with
  | mint k => exact checked
  | unary k p ih =>
    exact checked.1.trans (congrArg (c.unary k) (ih checked.2))
  | merge k l r il ir =>
    have h : m k = c.join k (m l.id) (m r.id) := checked.1
    rw [il checked.2.1, ir checked.2.2] at h
    exact h

theorem lineage_artifact {hash : Hash32 → List Digest → Digest} {allowed : Tree → Prop}
    (binding : Binding hash allowed) {certified delivered : Tree}
    (hc : certified.closed allowed) (hd : delivered.closed allowed)
    (same : certified.root hash = delivered.root hash)
    (c : Compiler) (m : Hash32 → Artifacts) (checked : delivered.closed (c.row m))
    {slot : Nat} {artifact : Hash32}
    (accepted : (m delivered.id).bind (fun outputs => outputs[slot]?) = some artifact) :
    (c.replay certified).bind (fun outputs => outputs[slot]?) = some artifact := by
  rw [ordered_lineage binding hc hd same, ← derived_artifacts c m delivered checked]
  exact accepted

structure Witness where
  event : Event
  receipt : Receipt
  effect : Effect
  transition : Hash32
  token : Hash32

/-- One fixed view and schedule. effectId reconstructs the FCE2 preimage,
    including the selected action, transition and ordered output references. -/
structure Checked (v : View) (s : Schedule) (effectId : Witness → Hash32)
    (key : Hash32) (w : Witness) : Prop where
  keyMatches : effectId w = key
  ordinal : s.keys[w.event.ordinal]? = some key
  clock : s.position key = w.effect.height
  selected : v.atOrdinal w.event.ordinal = some w.effect
  observed : Observed w.receipt w.effect w.token
  digest : commitment v.mode w.effect = some w.transition
  projected : v.project w.effect w.transition = some w.event

/-- A precomputed successor is indexed by the complete parent identity.
    The qualification premise is checked for every table entry in Rust.
    A missing entry uses the original compiler. -/
def withPayIndex (c : Compiler) (index : Hash32 → Option Hash32) : Compiler :=
  { c with pay := fun parent => (index parent).or (c.pay parent) }

theorem indexed_replay (c : Compiler) (index : Hash32 → Option Hash32)
    (exactHit : ∀ p q, index p = some q → c.pay p = some q) (t : Tree) :
    (withPayIndex c index).replay t = c.replay t := by
  have same : (fun parent => (index parent).or (c.pay parent)) = c.pay := by
    funext p
    cases h : index p with
    | none => rfl
    | some q => exact (exactHit p q h).symm
  unfold withPayIndex
  rw [same]

/-- Matching an authenticated anchor must imply agreement on selected
    effects through its height, under the same projection and schedule.
    A fork above that anchor need not extend the entire previous view. -/
structure PrefixAgreement (old next : View) (height : Nat) : Prop where
  mode : old.mode = next.mode
  project : old.project = next.project
  selected : ∀ i tx, old.atOrdinal i = some tx → tx.height ≤ height →
    next.atOrdinal i = some tx

theorem cached_receipt {old next : View} {height : Nat} {s : Schedule}
    {id : Witness → Hash32} {k : Hash32} {w : Witness}
    (anchor : PrefixAgreement old next height)
    (below : w.effect.height ≤ height) (prior : Checked old s id k w) :
    Checked next s id k w := by
  refine ⟨prior.keyMatches, prior.ordinal, prior.clock,
    anchor.selected _ _ prior.selected below, prior.observed, ?_, ?_⟩
  · rw [← anchor.mode]
    exact prior.digest
  · rw [← anchor.project]
    exact prior.projected

/-- Input resolution is the application readout obligation. It includes the
    private seal opening and the fixed authority for issuance. -/
inductive Carrier (v : View) (tx : Effect) (token : Hash32) : Action → List OutputRef → Prop where
  | mint (authority : token = v.authority) : Carrier v tx token .mint []
  | pay (ref : OutputRef) (opening : token = v.resolve ref) : Carrier v tx token .pay [ref]

  | split (ref : OutputRef) (opening : token = v.resolve ref) : Carrier v tx token .split [ref]
  | merge (left right : OutputRef) (opening : token = v.resolve left)
      (distinct : token ≠ v.resolve right)
      (second : ∃ r, Observed r tx (v.resolve right)) :
      Carrier v tx token .merge [left, right]

/-- The recursive Pair exports both complete FCQ2 statements. Equality of
    their concatenation binds each input in place, including its output slot. -/
theorem ordered_pair_links {a b x y : ClaimV2.Claim} {l r u w : List Nat}
    (va : ClaimV2.Valid a) (vb : ClaimV2.Valid b) (vx : ClaimV2.Valid x) (vy : ClaimV2.Valid y)
    (al : Fri.packWords (ClaimV2.encode a) = some l)
    (br : Fri.packWords (ClaimV2.encode b) = some r)
    (xu : Fri.packWords (ClaimV2.encode x) = some u)
    (yw : Fri.packWords (ClaimV2.encode y) = some w)
    (linked : l ++ r = u ++ w) :
    a = x ∧ b = y ∧ (l ++ r).length = 210 := by
  have len := ClaimV2.words_length va al
  obtain ⟨left, right⟩ := List.append_inj linked (len.trans (ClaimV2.words_length vx xu).symm)
  exact ⟨(linked_parent va vx al xu left).1, (linked_parent vb vy br yw right).1,
    by rw [List.length_append, len, ClaimV2.words_length vb br]⟩

theorem merge_distinct {v : View} {tx : Effect} {nf : Hash32} {l r : OutputRef}
    (slots : Carrier v tx nf .merge [l, r]) : l ≠ r ∧ v.resolve l ≠ v.resolve r := by
  cases slots with
  | merge _ _ eq ne _ =>
    rw [eq] at ne
    exact ⟨fun same => ne (congrArg v.resolve same), ne⟩

theorem receipt_to_local {v : View} {s : Schedule} {id : Witness → Hash32}
    {key : Hash32} {w : Witness} {history : List Event} {inputs outputs : List (List Nat)}
    (checked : Checked v s id key w)
    (carrier : Carrier v w.effect w.token w.event.action w.event.inputs)
    (amounts : AmountRows w.event.action inputs outputs)
    (ledger : LedgerProjection history w.event inputs outputs) :
    CanonicalReplay.Local history w.event ∧ Settled v w.event := by
  refine ⟨projected_monetary_rows_legal amounts ledger, w.effect, w.transition,
    checked.selected, checked.digest, checked.projected, ?_, ?_⟩
  · intro mint
    rw [mint] at carrier
    generalize w.event.inputs = refs at carrier
    cases carrier with
    | mint eq => exact ⟨w.receipt, eq ▸ checked.observed⟩
  · generalize w.event.inputs = refs at carrier ⊢
    generalize w.event.action = action at carrier
    cases carrier with
    | mint => simp
    | pay ref eq | split ref eq =>
      intro r h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨w.receipt, eq ▸ checked.observed⟩

    | merge left right eq _ second =>
      intro r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨w.receipt, eq ▸ checked.observed⟩
      · exact second

private theorem root_member (t : Tree) : t.id ∈ t.ids := by
  cases t <;> simp [Tree.id, Tree.ids]

/-- The trace supplies the certified tree and the application equations.
    The receipt verifier independently supplies the observed tree and map. -/
structure Readout (v : View) (s : Schedule) (id : Witness → Hash32)
    (lookup : Hash32 → Witness) (history : List Event) (q : ClaimV2.Claim) where
  certified : Tree
  observed : Tree
  allowed : Tree → Prop
  binding : Binding (fold q.fields.context) allowed
  compiled : certified.closed allowed
  visited : observed.closed allowed
  claimId : certified.id = q.fields.eventId
  certifiedRoot : certified.root (fold q.fields.context) = q.fields.prefixRoot
  receiptRoot : observed.root (fold q.fields.context) = q.fields.prefixRoot
  bundle : Bundle (fun k => Checked v s id k (lookup k)) observed
  height : q.fields.height.toNat = (lookup q.fields.eventId).receipt.height
  position : q.fields.txPosition.toNat = (lookup q.fields.eventId).receipt.txPosition
  inputs : List (List Nat)
  outputs : List (List Nat)
  carrier : Carrier v (lookup q.fields.eventId).effect (lookup q.fields.eventId).token (lookup q.fields.eventId).event.action
    (lookup q.fields.eventId).event.inputs
  rows : AmountRows (lookup q.fields.eventId).event.action inputs outputs
  ledger : LedgerProjection history (lookup q.fields.eventId).event inputs outputs

def Conclusion (v : View) (s : Schedule) (lookup : Hash32 → Witness)
    (history : List Event) (q : ClaimV2.Claim) : Prop :=
  let w := lookup q.fields.eventId
  CanonicalReplay.Local history w.event ∧ Settled v w.event ∧
    q.fields.height.toNat = w.effect.height ∧ q.fields.txPosition.toNat = w.effect.txPosition ∧
    s.ref q.fields.eventId q.fields.outputIndex.toNat = (w.event.ordinal, q.fields.outputIndex.toNat)

theorem lineage_settles {v : View} {s : Schedule} {id : Witness → Hash32}
    {lookup : Hash32 → Witness} {history : List Event} {q : ClaimV2.Claim}
    (r : Readout v s id lookup history q) : Conclusion v s lookup history q := by
  have coverage := exact_coverage r.binding r.compiled r.visited
    (r.certifiedRoot.trans r.receiptRoot.symm) r.bundle
  have checked := coverage.2.2 q.fields.eventId (r.claimId ▸ root_member r.certified)
  have step := receipt_to_local checked r.carrier r.rows r.ledger
  exact ⟨step.1, step.2, r.height.trans checked.observed.1,
    r.position.trans checked.observed.2.2.1, stable_reference s checked.ordinal _⟩

/-- Conditional on the existing admission protocol and on readout from a
    satisfying trace of this exact pinned program and public statement. -/
theorem accepted_settles {Proof F : Type} [Lean.Grind.CommRing F]
    {native : NativeInput Proof} (protocol : Protocol (F := F) native)
    {registry : List Fri.ArtifactPin} {expected observed : Fri.ArtifactPin}
    {bytes proofBytes : List UInt8} {words : List Nat} {q : ClaimV2.Claim}
    {v : View} {s : Schedule} {id : Witness → Hash32} {lookup : Hash32 → Witness}
    {history : List Event}
    (pin : Fri.ArtifactPin.check registry expected observed = true)
    (width : expected.width = 105) (decoded : Decodes bytes q)
    (packed : Fri.packWords bytes = some words)
    (accepted : native.accepts observed (words.map UInt32.ofNat) proofBytes = true)
    (readout : ∀ proof trace, protocol.commitsTrace expected (words.map UInt32.ofNat) proof trace →
      trace.tables.map Table.shape = protocol.shape expected →
      trace.tables.map (fun table => (table.base, table.extension)) = protocol.programs expected →
      SatisfyingTrace trace → Nonempty (Readout v s id lookup history q)) :
    expected = observed ∧ words.length = expected.width ∧ Fri.unpackWords words = bytes ∧
      Conclusion v s lookup history q := by
  simp only [Fri.ArtifactPin.check, Bool.and_eq_true, decide_eq_true_eq] at pin
  obtain rfl := pin.1.1
  obtain ⟨proof, trace, _, committed, shape, programs, ok⟩ :=
    accepted_bytes_satisfy_compiled_trace protocol accepted
  obtain ⟨r⟩ := readout proof trace committed shape programs ok
  exact ⟨rfl, (ClaimV2.words_length decoded.1 (decoded.2.symm ▸ packed)).trans width.symm,
    Fri.unpack_pack_words packed, lineage_settles r⟩

open CanonicalReplay in
theorem replay_extension {old next : View} (extension : Extends old next)
    {left right : List Event}
    (l : ∀ e ∈ left, Local (unique left) e ∧ Settled old e)
    (r : ∀ e ∈ right, Local (unique right) e ∧ Settled next e)
    {endOrdinal : Nat} (coverage : ∀ i, i < endOrdinal ↔ ∃ e ∈ left ++ right, e.ordinal = i) :
    (union left right).foldlM Qualification.apply ⟨0, 0, []⟩ = some (state (union left right)) :=
  compatible_branches_replay (AuthenticatedReplay.compatible_of_agreement (native_agreement next)
    (fun e h => (l e h).1) (fun e h => (r e h).1)
    (fun e h => settled_extends extension (l e h).2) (fun e h => (r e h).2) coverage)

/- Every key in the common schedule occurs in the union. Each branch supplies
    the ordinal witness from receipt checking, so neither branch needs its own
    numbering, and no coverage condition on block heights is imposed. -/
open CanonicalReplay in
theorem replay_closed_union {old next : View} (extension : Extends old next)
    (s : Schedule) {left right : List Event}
    (l : ∀ e ∈ left, Local (unique left) e ∧ Settled old e ∧ ∃ k, s.keys[e.ordinal]? = some k)
    (r : ∀ e ∈ right, Local (unique right) e ∧ Settled next e ∧ ∃ k, s.keys[e.ordinal]? = some k)
    (closed : ∀ k ∈ s.keys, ∃ e ∈ left ++ right, s.keys[e.ordinal]? = some k) :
    (union left right).foldlM Qualification.apply ⟨0, 0, []⟩ = some (state (union left right)) := by
  refine replay_extension (endOrdinal := s.keys.length) extension
    (fun e h => ⟨(l e h).1, (l e h).2.1⟩) (fun e h => ⟨(r e h).1, (r e h).2.1⟩) ?_
  intro i
  constructor
  · intro hi
    obtain ⟨e, he, atKey⟩ := closed s.keys[i] (List.getElem_mem hi)
    have eq := (stable_reference s atKey 0).symm.trans
      (stable_reference s (List.getElem?_eq_getElem hi) 0)
    exact ⟨e, he, congrArg Prod.fst eq⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨_, key⟩ := (List.mem_append.mp he).elim
      (fun h => (l e h).2.2) (fun h => (r e h).2.2)
    exact (List.getElem?_eq_some_iff.mp key).choose

end FormalCash.PCD.FriNative
