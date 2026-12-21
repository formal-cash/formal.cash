import FormalCash.PCD.AuthenticatedReplay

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

theorem unique_mint {v : View} {a b : Event} (ha : Settled v a) (hb : Settled v b)
    (ma : a.action = .mint) (mb : b.action = .mint) : a = b := by
  obtain ⟨x, _, ax⟩ := ha
  obtain ⟨y, _, by'⟩ := hb
  obtain ⟨_, hx⟩ := ax.mint ma
  obtain ⟨_, hy⟩ := by'.mint mb
  have eq := v.unique _ _ _ _ _ ax.canonical by'.canonical (observed_member hx) (observed_member hy)
  subst y
  exact same_effect ax by'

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
    have eq := v.unique _ _ _ _ _ ax.canonical by'.canonical (observed_member hx) (observed_member hy)
    subst y
    exact same_effect ax by'

end FormalCash.PCD.NativeSettlement
