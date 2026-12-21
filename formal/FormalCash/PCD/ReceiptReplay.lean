import FormalCash.PCD.NativeSettlement

namespace FormalCash.PCD.ReceiptReplay

/-- Logical unfolding only. The effect ID binds the transition, selected position
    and ordered parent output IDs (including slots). Storage is keyed by ID. -/
inductive Tree where
  | mint (id : Hash32)
  | unary (id : Hash32) (parent : Tree)
  | merge (id : Hash32) (left right : Tree)

def Tree.id : Tree → Hash32
  | .mint k | .unary k _ | .merge k _ _ => k

def Tree.ids : Tree → List Hash32
  | .mint k => [k]
  | .unary k p => k :: p.ids
  | .merge k l r => k :: (l.ids ++ r.ids)

def Tree.closed (allowed : Tree → Prop) : Tree → Prop
  | .mint k => allowed (.mint k)
  | .unary k p => allowed (.unary k p) ∧ p.closed allowed
  | .merge k l r => allowed (.merge k l r) ∧ l.closed allowed ∧ r.closed allowed

def Tree.root (fold : Hash32 → List Digest → Digest) : Tree → Digest
  | .mint k => fold k []
  | .unary k p => fold k [p.root fold]
  | .merge k l r => fold k [l.root fold, r.root fold]

def Tree.parents (fold : Hash32 → List Digest → Digest) : Tree → List Digest
  | .mint _ => []
  | .unary _ p => [p.root fold]
  | .merge _ l r => [l.root fold, r.root fold]

/-- Restrict binding to calls made by the two compared derivations. -/
def Binding (fold : Hash32 → List Digest → Digest) (allowed : Tree → Prop) : Prop :=
  ∀ a b, allowed a → allowed b → a.root fold = b.root fold →
    a.id = b.id ∧ a.parents fold = b.parents fold

private theorem allowed_here {t : Tree} {p : Tree → Prop} (h : t.closed p) : p t := by
  cases t <;> simp only [Tree.closed] at h <;> simp_all

theorem ordered_lineage {fold : Hash32 → List Digest → Digest} {allowed : Tree → Prop}
    (binding : Binding fold allowed) {a b : Tree} (ha : a.closed allowed)
    (hb : b.closed allowed) (same : a.root fold = b.root fold) : a = b := by
  induction a generalizing b with
  | mint k =>
    have h := binding _ _ (allowed_here ha) (allowed_here hb) same
    cases b <;> simp_all [Tree.id, Tree.parents]
  | unary k p ih =>
    have h := binding _ _ (allowed_here ha) (allowed_here hb) same
    cases b <;> simp only [Tree.id, Tree.parents, List.cons.injEq, and_true,
      reduceCtorEq, and_false] at h
    rw [h.1, ih ha.2 hb.2 h.2]
  | merge k l r il ir =>
    have h := binding _ _ (allowed_here ha) (allowed_here hb) same
    cases b <;> simp only [Tree.id, Tree.parents, List.cons.injEq, and_true,
      reduceCtorEq, and_false] at h
    rw [h.1, il ha.2.1 hb.2.1 h.2.1, ir ha.2.2 hb.2.2 h.2.2]

/-- The checked map enumerates only the reachable keys. A single lookup for
    each key must validate the effect preimage and its ordered parent slots. -/
structure Bundle (checked : Hash32 → Prop) (t : Tree) where
  keys : List Hash32
  distinct : keys.Nodup
  reachable : ∀ k, k ∈ keys ↔ k ∈ t.ids
  validated : ∀ k ∈ keys, checked k

theorem exact_coverage {fold : Hash32 → List Digest → Digest} {allowed : Tree → Prop}
    {checked : Hash32 → Prop} {a b : Tree} (binding : Binding fold allowed)
    (ha : a.closed allowed) (hb : b.closed allowed) (same : a.root fold = b.root fold)
    (bundle : Bundle checked b) :
    bundle.keys.Nodup ∧ (∀ k, k ∈ bundle.keys ↔ k ∈ a.ids) ∧ ∀ k ∈ a.ids, checked k := by
  rw [ordered_lineage binding ha hb same]
  exact ⟨bundle.distinct, bundle.reachable, fun k h => bundle.validated k ((bundle.reachable k).mpr h)⟩

/-- Use the same ordered list for the entire union. Heights need not be dense. -/
structure Schedule where
  keys : List Hash32
  distinct : keys.Nodup
  position : Hash32 → Nat
  ordered : keys.Pairwise (fun a b => position a < position b)

def Schedule.ref (s : Schedule) (k : Hash32) (slot : Nat) : Qualification.OutputRef :=
  (s.keys.idxOf k, slot)

theorem stable_reference (s : Schedule) {i : Nat} {k : Hash32} (atKey : s.keys[i]? = some k)
    (slot : Nat) : s.ref k slot = (i, slot) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp atKey
  exact Prod.ext (s.distinct.idxOf_getElem i hi) rfl

theorem sparse_order (s : Schedule) {i j : Nat} {k l : Hash32}
    (a : s.keys[i]? = some k) (b : s.keys[j]? = some l) :
    i < j ↔ s.position k < s.position l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp b
  have ordered := List.pairwise_iff_getElem.mp s.ordered
  refine ⟨ordered i j hi hj, fun h => ?_⟩
  by_cases rev : j < i
  · exact False.elim (Nat.lt_asymm h (ordered j i hj hi rev))
  by_cases eq : i = j
  · subst j
    exact False.elim (Nat.lt_irrefl _ h)
  omega

end FormalCash.PCD.ReceiptReplay
