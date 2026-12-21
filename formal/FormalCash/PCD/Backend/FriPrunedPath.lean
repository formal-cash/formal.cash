import FormalCash.PCD.Backend.FriMmcs

namespace FormalCash.PCD.FriPrunedPath

open FriMmcs (Level levelRoot queryRoot)

/-- The two filled children of a parent in a binary frontier level.
    Both may come from open queries. Otherwise one comes from the shared
    frontier's sibling data. Shorter matrix rows enter after compression. -/
structure Children (α Digest : Type) where
  left : Digest
  right : Digest
  rows : List (List α)

abbrev Layer (α Digest : Type) := Nat → Option (Children α Digest)

def Children.forQuery (children : Children α Digest) (query : Nat) : Level α Digest :=
  if query % 2 = 0 then ⟨false, children.right, children.rows⟩
  else ⟨true, children.left, children.rows⟩

def Children.atQuery (children : Children α Digest) (query : Nat) : Digest :=
  if query % 2 = 0 then children.left else children.right

def Children.parent (children : Children α Digest)
    (hash : List α → Digest) (compress : Digest → Digest → Digest) : Digest :=
  let branch := compress children.left children.right
  if children.rows.isEmpty then branch else compress branch (hash children.rows.flatten)

theorem projected_step_is_parent (children : Children α Digest)
    (hash : List α → Digest) (compress : Digest → Digest → Digest) (query : Nat) :
    levelRoot hash compress (children.forQuery query) (children.atQuery query) =
      children.parent hash compress := by
  by_cases left : query % 2 = 0 <;>
    simp [Children.forQuery, Children.atQuery, Children.parent,
      levelRoot, FriMmcs.compressSibling, left]

/-- Recompute the group digest at each level for one query. The equality
    check connects the current digest to the selected filled child. -/
def follow [DecidableEq Digest] (hash : List α → Digest)
    (compress : Digest → Digest → Digest) :
    List (Layer α Digest) → Nat → Digest → Option (Nat × Digest)
  | [], query, current => some (query, current)
  | layer :: rest, query, current => do
    let children ← layer (query / 2)
    if current = children.atQuery query then
      follow hash compress rest (query / 2) (children.parent hash compress)
    else none

def singlePath : List (Layer α Digest) → Nat → Option (List (Level α Digest))
  | [], _ => some []
  | layer :: rest, query => do
    let children ← layer (query / 2)
    let tail ← singlePath rest (query / 2)
    return children.forQuery query :: tail

theorem projected_path_matches_frontier [DecidableEq Digest]
    {hash : List α → Digest} {compress : Digest → Digest → Digest}
    {layers : List (Layer α Digest)} {query slot : Nat} {current root : Digest}
    (finished : follow hash compress layers query current = some (slot, root)) :
    slot = FriMmcs.rowIndex query layers.length ∧
      ∃ path, singlePath layers query = some path ∧ path.length = layers.length ∧
        path.foldl (fun digest opening => levelRoot hash compress opening digest) current = root := by
  induction layers generalizing query current with
  | nil =>
    simp [follow] at finished
    obtain ⟨rfl, rfl⟩ := finished
    exact ⟨by simp [FriMmcs.rowIndex], [], rfl, rfl, rfl⟩
  | cons layer rest ih =>
    cases available : layer (query / 2) with
    | none => simp [follow, available] at finished
    | some children =>
      by_cases selected : current = children.atQuery query
      · have continued : follow hash compress rest (query / 2) (children.parent hash compress) =
            some (slot, root) := by simpa [follow, available, selected] using finished
        obtain ⟨indexed, tail, restored, height, digest⟩ := ih continued
        refine ⟨?_, children.forQuery query :: tail, ?_, by simp [height], ?_⟩
        · rw [indexed]
          simpa [FriMmcs.rowIndex, Nat.add_comm] using FriMmcs.row_index_shift_agrees query 1 rest.length
        · simp [singlePath, available, restored]
        · simp only [List.foldl_cons, selected, projected_step_is_parent]
          exact digest
      · simp [follow, available, selected] at finished

/-- Once the native frontier has been read as filled children, a cap
    comparison for a group yields the corresponding single-path check. -/
theorem verified_frontier_projects_single_path [DecidableEq Digest]
    {hash : List α → Digest} {compress : Digest → Digest → Digest}
    {layers : List (Layer α Digest)} {query slot : Nat} {base : List (List α)}
    {cap : List Digest} {root : Digest}
    (finished : follow hash compress layers query (hash base.flatten) = some (slot, root))
    (checkedCap : cap[slot]? = some root) :
    ∃ path, singlePath layers query = some path ∧ path.length = layers.length ∧
      cap[FriMmcs.rowIndex query path.length]? = some (queryRoot hash compress base path) := by
  obtain ⟨indexed, path, restored, height, digest⟩ := projected_path_matches_frontier finished
  refine ⟨path, restored, height, ?_⟩
  rw [height, ← indexed, queryRoot, digest, checkedCap]

end FormalCash.PCD.FriPrunedPath
