import FormalCash.PCD.AuthenticatedReplay
import FormalCash.PCD.ClaimV2

namespace FormalCash.PCD.NativeSettlement

open Qualification AuthenticatedReplay

inductive Pool where
  | orchard
  | ironwood
  deriving DecidableEq

structure Token where
  pool : Pool
  nf : Hash32

inductive Mode where
  | opret
  | memo

/-- Consensus-validated projection supplied by the selected chain view.
    A list of matching payloads preserves ambiguity instead of picking a winner. -/
structure Effect where
  height : Nat
  blockId : Hash32
  txPosition : Nat
  txid : Hash32
  actions : List Token
  oprets : List Hash32
  memos : List Hash32
  transparentOutputs : Nat

def commitment (mode : Mode) (tx : Effect) : Option Hash32 :=
  match mode, tx.transparentOutputs, tx.oprets, tx.memos with
  | .opret, 1, [d], _ => some d
  | .memo, 0, [], [d] => some d
  | _, _, _, _ => none

/-- A receipt only locates data. The selected view owns the transaction and
    ordinals. In particular a wallet cannot supply a replacement chain fact. -/
structure Receipt where
  height : Nat
  blockId : Hash32
  txPosition : Nat
  txid : Hash32
  action : Nat

def Observed (r : Receipt) (tx : Effect) (nf : Hash32) : Prop :=
  r.height = tx.height ∧ r.blockId = tx.blockId ∧ r.txPosition = tx.txPosition ∧
  r.txid = tx.txid ∧ tx.actions[r.action]? = some ⟨.ironwood, nf⟩

structure View where
  mode : Mode
  atOrdinal : Nat → Option Effect
  authority : Hash32
  resolve : OutputRef → Hash32
  project : Effect → Hash32 → Option Event
  /-- L1 uniqueness in one canonical history. Pool is part of equality. -/
  unique : ∀ i j a b t, atOrdinal i = some a → atOrdinal j = some b →
    t ∈ a.actions → t ∈ b.actions → a = b

structure Accepted (v : View) (e : Event) (tx : Effect) (d : Hash32) : Prop where
  canonical : v.atOrdinal e.ordinal = some tx
  binds : commitment v.mode tx = some d
  projected : v.project tx d = some e
  mint : e.action = .mint → ∃ r, Observed r tx v.authority
  inputs : ∀ ref ∈ e.inputs, ∃ r, Observed r tx (v.resolve ref)

def Settled (v : View) (e : Event) : Prop := ∃ tx d, Accepted v e tx d

theorem observed_member {r : Receipt} {tx : Effect} {nf : Hash32}
    (h : Observed r tx nf) : Token.mk .ironwood nf ∈ tx.actions :=
  List.mem_of_getElem? h.2.2.2.2

theorem same_effect {v : View} {a b : Event} {tx : Effect} {d f : Hash32}
    (ha : Accepted v a tx d) (hb : Accepted v b tx f) : a = b := by
  have eq := Option.some.inj (ha.binds.symm.trans hb.binds)
  subst f
  exact Option.some.inj (ha.projected.symm.trans hb.projected)

/-- One canonical view cannot settle different transitions consuming the same
    observed Ironwood resource, even if the locators differ. -/
theorem shared_token {v : View} {a b : Event} {x y : Effect} {d f nf : Hash32}
    {r s : Receipt} (ha : Accepted v a x d) (hb : Accepted v b y f)
    (left : Observed r x nf) (right : Observed s y nf) : a = b := by
  have eq := v.unique _ _ _ _ _ ha.canonical hb.canonical (observed_member left) (observed_member right)
  subst y
  exact same_effect ha hb

/-- The seal hash must bind the two particular openings in the fixed scope.
    No global injectivity of a finite hash is assumed. -/
def sealHash (scope : List UInt8) (nf blind : Hash32) : Digest :=
  hashBytes 34 (scope ++ nf.toBytes ++ blind.toBytes)

theorem fixed_opening {scope : List UInt8} {nf other blind salt : Hash32}
    (valid : nf.isValid) (validOther : other.isValid)
    (binding : sealHash scope nf blind = sealHash scope other salt →
      scope ++ nf.toBytes ++ blind.toBytes = scope ++ other.toBytes ++ salt.toBytes)
    (same : sealHash scope nf blind = sealHash scope other salt) : nf = other := by
  have bytes := binding same
  rw [List.append_assoc, List.append_assoc, List.append_right_inj] at bytes
  exact Hash32.ext (List.append_inj bytes (valid.trans validOther.symm)).1

/-- The linked left claim is the complete Pay input, including its lineage.
    The premise is the equality of the two verified Statement slices. -/
theorem linked_parent {a b : ClaimV2.Claim} {left right : List Nat}
    (ha : ClaimV2.Valid a) (hb : ClaimV2.Valid b)
    (l : Fri.packWords (ClaimV2.encode a) = some left)
    (r : Fri.packWords (ClaimV2.encode b) = some right) (eq : left = right) :
    a = b ∧ left.length = 105 := by
  subst right
  exact ⟨ClaimV2.words_injective ha hb l r, ClaimV2.words_length ha l⟩

/-- Extension preserves authenticated positions and the immutable application
    profile. A reorg does not in general establish this relation. -/
structure Extends (old next : View) : Prop where
  positions : ∀ i tx, old.atOrdinal i = some tx → next.atOrdinal i = some tx
  mode : next.mode = old.mode
  authority : next.authority = old.authority
  resolve : next.resolve = old.resolve
  project : next.project = old.project

theorem settled_extends {old next : View} {e : Event}
    (extension : Extends old next) (accepted : Settled old e) : Settled next e := by
  obtain ⟨tx, d, h⟩ := accepted
  refine ⟨tx, d, extension.positions _ _ h.canonical, ?_, ?_, ?_, ?_⟩
  · rw [extension.mode]
    exact h.binds
  · rw [extension.project]
    exact h.projected
  · rw [extension.authority]
    exact h.mint
  · rw [extension.resolve]
    exact h.inputs

theorem unique_mint {v : View} {a b : Event} (ha : Settled v a) (hb : Settled v b)
    (ma : a.action = .mint) (mb : b.action = .mint) : a = b := by
  obtain ⟨x, _, ax⟩ := ha
  obtain ⟨y, _, by'⟩ := hb
  obtain ⟨_, hx⟩ := ax.mint ma
  obtain ⟨_, hy⟩ := by'.mint mb
  exact shared_token ax by' hx hy

theorem native_agreement (v : View) : SettlementAgreement (Settled v) where
  position := by
    rintro a b ⟨x, _, ax⟩ ⟨y, _, by'⟩ eq
    have same := Option.some.inj
      (ax.canonical.symm.trans ((congrArg v.atOrdinal eq).trans by'.canonical))
    subst y
    exact same_effect ax by'
  consumer := by
    rintro a b ref ⟨x, _, ax⟩ ⟨y, _, by'⟩ ha hb
    obtain ⟨_, hx⟩ := ax.inputs ref ha
    obtain ⟨_, hy⟩ := by'.inputs ref hb
    exact shared_token ax by' hx hy

end FormalCash.PCD.NativeSettlement
