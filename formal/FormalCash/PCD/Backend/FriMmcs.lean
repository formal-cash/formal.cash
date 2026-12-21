import FormalCash.PCD.Backend.FriOpeningLayout

namespace FormalCash.PCD.FriMmcs

/-- A matrix at a shorter height uses the query index with the corresponding
    low bits removed. The native and recursive MMCS compare that same row. -/
def rowIndex (query drop : Nat) : Nat := query / 2 ^ drop

theorem row_index_shift_agrees (query preceding extra : Nat) :
    rowIndex (rowIndex query preceding) extra = rowIndex query (preceding + extra) := by
  simp only [rowIndex, Nat.div_div_eq_div_mul, Nat.pow_add]

/-- An MMCS height group hashes rows in matrix order. The prescribed widths
    make that concatenation injective before hashing. -/
theorem grouped_rows_unambiguous {α : Type} {left right : List (List α)}
    (widths : left.map List.length = right.map List.length)
    (flat : left.flatten = right.flatten) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons row tail ih =>
    cases right with
    | nil => simp at widths
    | cons other rest =>
      have dims := List.cons.inj widths
      obtain ⟨head, remaining⟩ := List.append_inj flat dims.1
      rw [head, ih dims.2 remaining]

structure Level (α Digest : Type) where
  rightChild : Bool
  sibling : Digest
  rows : List (List α)

/-- The MMCS compresses the directed sibling first, then injects the hash of
    any rows introduced at that height. The qualification cap has one entry. -/
def compressSibling {α Digest : Type} (compress : Digest → Digest → Digest)
    (opening : Level α Digest) (value : Digest) : Digest :=
  if opening.rightChild then compress opening.sibling value else compress value opening.sibling

def levelRoot {α Digest : Type} (hash : List α → Digest) (compress : Digest → Digest → Digest)
    (opening : Level α Digest) (value : Digest) : Digest :=
  let branch := compressSibling compress opening value
  if opening.rows.isEmpty then branch else compress branch (hash opening.rows.flatten)

def queryRoot {α Digest : Type} (hash : List α → Digest) (compress : Digest → Digest → Digest)
    (base : List (List α)) (levels : List (Level α Digest)) : Digest :=
  levels.foldl (fun root opening => levelRoot hash compress opening root) (hash base.flatten)

/-- A binding premise for the specific pair of compressions that occur at
    this opening level, together with the compared row-group hashes. -/
structure LevelBinding {α Digest : Type} (hash : List α → Digest) (compress : Digest → Digest → Digest)
    (a b : Level α Digest) (left right : Digest) : Prop where
  geometry : a.rows.map List.length = b.rows.map List.length
  direction : a.rightChild = b.rightChild
  branch : compressSibling compress a left = compressSibling compress b right → left = right
  injectRows : compress (compressSibling compress a left) (hash a.rows.flatten) =
      compress (compressSibling compress b right) (hash b.rows.flatten) →
    compressSibling compress a left = compressSibling compress b right ∧
      hash a.rows.flatten = hash b.rows.flatten
  rowHash : hash a.rows.flatten = hash b.rows.flatten → a.rows.flatten = b.rows.flatten

theorem mmcs_level_binds_rows {α Digest : Type} {hash : List α → Digest}
    {compress : Digest → Digest → Digest} {a b : Level α Digest} {left right : Digest}
    (binding : LevelBinding hash compress a b left right)
    (same : levelRoot hash compress a left = levelRoot hash compress b right) :
    left = right ∧ a.rows = b.rows := by
  cases h₁ : a.rows with
  | nil =>
    have h₂ : b.rows = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa [h₁] using congrArg List.length binding.geometry.symm
    have reduced : compressSibling compress a left = compressSibling compress b right := by
      simpa [levelRoot, h₁, h₂] using same
    exact ⟨binding.branch reduced, h₂.symm⟩
  | cons head tail =>
    have nonempty : b.rows.isEmpty = false := by
      cases h₂ : b.rows with
      | nil =>
        have dims := binding.geometry
        simp [h₁, h₂] at dims
      | cons => rfl
    have injected := binding.injectRows (by simpa [levelRoot, h₁, nonempty] using same)
    refine ⟨binding.branch injected.1, ?_⟩
    simpa only [h₁] using grouped_rows_unambiguous binding.geometry (binding.rowHash injected.2)

inductive QueryBinding {α Digest : Type} (hash : List α → Digest) (compress : Digest → Digest → Digest) :
    Digest → Digest → List (Level α Digest) → List (Level α Digest) → Prop where
  | done {left right} : QueryBinding hash compress left right [] []
  | more {left right} {a b : Level α Digest} {rest other : List (Level α Digest)}
      (layer : LevelBinding hash compress a b left right)
      (following : QueryBinding hash compress (levelRoot hash compress a left)
        (levelRoot hash compress b right) rest other) :
    QueryBinding hash compress left right (a :: rest) (b :: other)

theorem same_mmcs_cap_binds_groups {α Digest : Type} {hash : List α → Digest}
    {compress : Digest → Digest → Digest} {left right : Digest} {a b : List (Level α Digest)}
    (binding : QueryBinding hash compress left right a b)
    (cap : a.foldl (fun root opening => levelRoot hash compress opening root) left =
      b.foldl (fun root opening => levelRoot hash compress opening root) right) :
    left = right ∧ a.map Level.rows = b.map Level.rows := by
  induction binding with
  | done => exact ⟨cap, rfl⟩
  | more layer _ ih =>
    obtain ⟨root, sameRows⟩ := ih cap
    obtain ⟨previous, rows⟩ := mmcs_level_binds_rows layer root
    exact ⟨previous, by simp only [List.map_cons, rows, sameRows]⟩

/-- With binding for the compared MMCS hash calls, one approved cap and one
    request identify the opened rows at every level, including the leaf. -/
theorem same_mmcs_cap_binds_query {α Digest : Type} {hash : List α → Digest}
    {compress : Digest → Digest → Digest}
    {baseA baseB : List (List α)} {a b : List (Level α Digest)}
    (binding : QueryBinding hash compress (hash baseA.flatten) (hash baseB.flatten) a b)
    (baseWidths : baseA.map List.length = baseB.map List.length)
    (baseHash : hash baseA.flatten = hash baseB.flatten → baseA.flatten = baseB.flatten)
    (cap : queryRoot hash compress baseA a = queryRoot hash compress baseB b) :
    baseA = baseB ∧ a.map Level.rows = b.map Level.rows := by
  obtain ⟨base, levels⟩ := same_mmcs_cap_binds_groups binding cap
  exact ⟨grouped_rows_unambiguous baseWidths (baseHash base), levels⟩

end FormalCash.PCD.FriMmcs
