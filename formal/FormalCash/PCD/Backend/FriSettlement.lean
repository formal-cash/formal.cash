import FormalCash.PCD.Settlement

namespace FormalCash.PCD.FriSettlement

/-- A shared path circuit expands the union of the requested branches and
    uses a supplied root for an unopened subtree. The depth is fixed at every
    fork. -/
inductive Frontier (α : Type) : Nat → Type where
  | supplied {depth : Nat} (root : α) : Frontier α depth
  | leaf (value : α) : Frontier α 0
  | fork {depth : Nat} (left right : Frontier α depth) : Frontier α (depth + 1)

def Frontier.root {α : Type} (hash : α → α → α) : {depth : Nat} → Frontier α depth → α
  | _, .supplied root => root
  | _, .leaf value => value
  | _, .fork left right => hash (left.root hash) (right.root hash)

abbrev Path (α : Type) := List (Bool × α)

/-- Paths are represented root first. The last entry is the first
    compression performed by the bottom-up circuit. -/
def pathRoot {α : Type} (hash : α → α → α) (leaf : α) : Path α → α
  | [] => leaf
  | (false, sibling) :: rest => hash (pathRoot hash leaf rest) sibling
  | (true, sibling) :: rest => hash sibling (pathRoot hash leaf rest)

/-- Traverse the opened leaves in binary order. A supplied subtree provides a
    sibling root and does not produce an opening for one of its own leaves. -/
def Frontier.extract {α : Type} (hash : α → α → α) :
    {depth : Nat} → Frontier α depth → Nat → Option (α × Path α)
  | _, .supplied _, _ => none
  | _, .leaf value, index => if index = 0 then some (value, []) else none
  | depth + 1, .fork left right, index =>
    if index < 2 ^ depth then
      (left.extract hash index).map fun (value, path) => (value, (false, right.root hash) :: path)
    else
      (right.extract hash (index - 2 ^ depth)).map fun (value, path) =>
        (value, (true, left.root hash) :: path)

def directions : Nat → Nat → List Bool
  | 0, _ => []
  | depth + 1, index =>
    if index < 2 ^ depth then
      false :: directions depth index
    else
      true :: directions depth (index - 2 ^ depth)

theorem extracted_path_refines {α : Type} {hash : α → α → α} {depth : Nat}
    {tree : Frontier α depth} {index : Nat} {leaf : α} {path : Path α}
    (opened : tree.extract hash index = some (leaf, path)) :
    index < 2 ^ depth ∧ path.map Prod.fst = directions depth index ∧
      pathRoot hash leaf path = tree.root hash := by
  induction tree generalizing index leaf path with
  | supplied value => simp [Frontier.extract] at opened
  | leaf value =>
    by_cases atZero : index = 0
    · simp only [Frontier.extract, atZero, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at opened
      obtain ⟨rfl, rfl⟩ := opened
      simp [atZero, directions, pathRoot, Frontier.root]
    · simp [Frontier.extract, atZero] at opened
  | @fork depth left right leftIH rightIH =>
    by_cases atLeft : index < 2 ^ depth
    · simp only [Frontier.extract, atLeft, ↓reduceIte] at opened
      cases inner : left.extract hash index with
      | none => simp [inner] at opened
      | some entry =>
        obtain ⟨value, tail⟩ := entry
        simp only [inner, Option.map_some, Option.some.injEq, Prod.mk.injEq] at opened
        obtain ⟨rfl, rfl⟩ := opened
        obtain ⟨_, order, root⟩ := leftIH inner
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.pow_succ]; omega
        · simp [directions, atLeft, order]
        · simp [pathRoot, root, Frontier.root]
    · simp only [Frontier.extract, atLeft, ↓reduceIte] at opened
      cases inner : right.extract hash (index - 2 ^ depth) with
      | none => simp [inner] at opened
      | some entry =>
        obtain ⟨value, tail⟩ := entry
        simp only [inner, Option.map_some, Option.some.injEq, Prod.mk.injEq] at opened
        obtain ⟨rfl, rfl⟩ := opened
        obtain ⟨within, order, root⟩ := rightIH inner
        refine ⟨?_, ?_, ?_⟩
        · rw [Nat.pow_succ]; omega
        · simp [directions, atLeft, order]
        · simp [pathRoot, root, Frontier.root]

def rootCommitment (kind : TreeKind) (count : Nat) (root : Digest) : Digest :=
  hashWords kind.rootDomain (u32Words count ++ root.toList)

def BoundOpening (kind : TreeKind) (count index : Nat) (root leaf : Digest)
    (path : Path Digest) : Prop :=
  count ≤ 2 ^ kind.depth ∧ index < count ∧ path.map Prod.fst = directions kind.depth index ∧
  rootCommitment kind count (pathRoot (node kind) leaf path) = root

theorem shared_paths_bind_all_roles {kind : TreeKind} {count : Nat}
    {tree : Frontier Digest kind.depth} {root : Digest}
    (bounded : count ≤ 2 ^ kind.depth)
    (pinned : rootCommitment kind count (tree.root (node kind)) = root) :
    ∀ index < count, ∀ leaf path, tree.extract (node kind) index = some (leaf, path) →
      BoundOpening kind count index root leaf path := by
  intro index within leaf path opened
  obtain ⟨_, route, sameRoot⟩ := extracted_path_refines opened
  exact ⟨bounded, within, route, sameRoot ▸ pinned⟩

/-- A coincident entry authenticates the same leaf and route for each role. -/
theorem coincident_paths_agree {α : Type} {hash : α → α → α} {depth : Nat}
    {tree : Frontier α depth} {index : Nat} {a b : α} {left right : Path α}
    (h₁ : tree.extract hash index = some (a, left))
    (h₂ : tree.extract hash index = some (b, right)) :
    a = b ∧ left = right :=
  Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))

private theorem carrier_encoding_injective {a b : Carrier}
    (av : a.txid.isValid) (bv : b.txid.isValid) (encoded : a.encode = b.encode) : a = b := by
  simp only [Carrier.encode, List.append_assoc] at encoded
  obtain ⟨txid, rest⟩ := List.append_inj encoded (av.trans bv.symm)
  obtain ⟨vout, kind⟩ := List.append_inj rest (by simp only [u32LeBytes_length])
  have tid := Hash32.ext txid
  have index := u32LeBytes_injective vout
  have tag := (List.cons.inj kind).1
  cases a
  cases b
  simp_all

/-- The byte equality enforced at either selected carrier slot entails that
    the authenticated fact spends the note's concrete outpoint. -/
theorem checked_carrier_slot_consumes {fact : EventFactV1} {carrier : Carrier}
    {outpoint : Spec.ZcashOutpoint}
    (link : carrier.txid = outpoint.txid ∧ carrier.vout = outpoint.vout)
    (valid : carrier.txid.isValid)
    (slot :
      (fact.first.txid.isValid ∧ fact.first.encode = carrier.encode) ∨
      (∃ second, fact.second = some second ∧ second.txid.isValid ∧ second.encode = carrier.encode)) :
    Consumes fact outpoint := by
  rcases slot with ⟨firstValid, equal⟩ | ⟨second, member, secondValid, equal⟩
  · have first := carrier_encoding_injective firstValid valid equal
    exact .inl (first ▸ link)
  · exact .inr ⟨second, by simp [member], (carrier_encoding_injective secondValid valid equal) ▸ link⟩

/-- Binding hypotheses for only the compression calls compared by these two
    paths. There is no injectivity premise over the entire digest space. -/
def PathBinding {α : Type} (hash : α → α → α) (a b : α) : Path α → Path α → Prop
  | [], [] => True
  | (false, l) :: left, (false, r) :: right =>
    (hash (pathRoot hash a left) l = hash (pathRoot hash b right) r →
      pathRoot hash a left = pathRoot hash b right) ∧ PathBinding hash a b left right
  | (true, l) :: left, (true, r) :: right =>
    (hash l (pathRoot hash a left) = hash r (pathRoot hash b right) →
      pathRoot hash a left = pathRoot hash b right) ∧ PathBinding hash a b left right
  | _, _ => False

theorem same_position_same_leaf {α : Type} {hash : α → α → α}
    {a b : α} {left right : Path α}
    (binding : PathBinding hash a b left right)
    (position : left.map Prod.fst = right.map Prod.fst)
    (roots : pathRoot hash a left = pathRoot hash b right) : a = b := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact roots
    | cons head tail => simp at position
  | cons head tail ih =>
    cases right with
    | nil => simp at position
    | cons other rest =>
      obtain ⟨bit, sibling⟩ := head
      obtain ⟨otherBit, otherSibling⟩ := other
      obtain ⟨sameBit, sameTail⟩ := List.cons.inj position
      change bit = otherBit at sameBit
      subst otherBit
      cases bit with
      | false => exact ih binding.2 sameTail (binding.1 roots)
      | true => exact ih binding.2 sameTail (binding.1 roots)

/-- Count, domain, and position are fixed by the compiled settlement path.
    The two openings used in this comparison require their own binding premises. -/
theorem bound_openings_agree {kind : TreeKind} {count index : Nat} {root a b : Digest}
    {left right : Path Digest}
    (nodes : PathBinding (node kind) a b left right)
    (rootBinding :
      rootCommitment kind count (pathRoot (node kind) a left) =
          rootCommitment kind count (pathRoot (node kind) b right) →
        pathRoot (node kind) a left = pathRoot (node kind) b right)
    (la : BoundOpening kind count index root a left)
    (lb : BoundOpening kind count index root b right) : a = b := by
  obtain ⟨_, _, positionA, rootA⟩ := la
  obtain ⟨_, _, positionB, rootB⟩ := lb
  exact same_position_same_leaf nodes (positionA.trans positionB.symm)
    (rootBinding (rootA.trans rootB.symm))

end FormalCash.PCD.FriSettlement
