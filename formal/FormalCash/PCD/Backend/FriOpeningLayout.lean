import FormalCash.PCD.Backend.FriRecursive

namespace FormalCash.PCD.FriOpeningLayout

open Fri

inductive Role where
  | trace | quotient | preprocessing | permutation
  deriving DecidableEq, Repr

def roleCode : Role → Nat
  | .trace => 0
  | .quotient => 1
  | .preprocessing => 2
  | .permutation => 3

structure Table where
  degree : Nat
  traceWidth : Nat
  traceNext : Bool
  prepWidth : Nat
  prepNext : Bool
  quotientLog : Nat
  lookups : Nat
  weight : Nat
  deriving DecidableEq, Repr

structure Layout where
  verifier : Hash32
  preprocessing : Hash32
  tables : List Table
  prepOrder : List Nat
  deriving DecidableEq, Repr

structure Request where
  role : Role
  instanceId : Nat
  ordinal : Nat
  degree : Nat
  widths : List Nat
  deriving DecidableEq, Repr

private def atPoints (next : Bool) (width : Nat) : List Nat :=
  if next then [width, width] else [width]

def traceRequests (layout : Layout) : List Request :=
  layout.tables.zipIdx.map fun (table, id) =>
    ⟨.trace, id, 0, table.degree, atPoints table.traceNext table.traceWidth⟩

def quotientRequests (layout : Layout) : List Request :=
  layout.tables.zipIdx.flatMap fun (table, id) =>
    (List.range (2 ^ table.quotientLog)).map fun chunk =>
      ⟨.quotient, id, chunk, table.degree, [4]⟩

def prepRequests (layout : Layout) : List Request :=
  layout.prepOrder.zipIdx.filterMap fun (id, matrix) =>
    layout.tables[id]?.map fun table =>
      ⟨.preprocessing, id, matrix, table.degree, atPoints table.prepNext table.prepWidth⟩

def permutationRequests (layout : Layout) : List Request :=
  layout.tables.zipIdx.filterMap fun (table, id) =>
    if table.lookups = 0 then none else
      some ⟨.permutation, id, 0, table.degree, atPoints true (4 * (1 + table.lookups))⟩

def requests (layout : Layout) : List Request :=
  traceRequests layout ++ quotientRequests layout ++ prepRequests layout ++ permutationRequests layout

def lookupBudget (layout : Layout) : Nat :=
  (layout.tables.map fun table => table.weight * 2 ^ table.degree).sum

def Layout.WellFormed (layout : Layout) : Prop :=
  !layout.tables.isEmpty ∧
  layout.tables.all (fun table => table.traceWidth > 0 && table.degree ≤ 20 && table.quotientLog ≤ 12) = true ∧
  layout.prepOrder.eraseDups = layout.prepOrder ∧
  layout.prepOrder.all (fun i => (layout.tables[i]?.map (fun table => decide (table.prepWidth > 0))).getD false) = true ∧
  layout.prepOrder.length = (layout.tables.filter (·.prepWidth > 0)).length ∧
  lookupBudget layout < FormalCash.AirBridge.KOALABEAR_P

def Layout.wellFormed (layout : Layout) : Bool :=
  !layout.tables.isEmpty &&
    layout.tables.all (fun table => table.traceWidth > 0 && table.degree ≤ 20 && table.quotientLog ≤ 12) &&
    decide (layout.prepOrder.eraseDups = layout.prepOrder) &&
    layout.prepOrder.all (fun i => (layout.tables[i]?.map (fun table => decide (table.prepWidth > 0))).getD false) &&
    (layout.prepOrder.length == (layout.tables.filter (·.prepWidth > 0)).length) &&
    decide (lookupBudget layout < FormalCash.AirBridge.KOALABEAR_P)

theorem checked_layout {layout : Layout} (checked : layout.wellFormed = true) : layout.WellFormed := by
  simpa only [Layout.wellFormed, Layout.WellFormed, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_assoc] using checked

structure Report where
  parent : Hash32
  slot : Nat
  child : Hash32
  preprocessing : Hash32
  matrices : List Request
  deriving DecidableEq, Repr

def Report.check (parent child : ArtifactPin) (layout : Layout) (report : Report) : Bool :=
  layout.wellFormed &&
    decide (parent.binding.verifier = report.parent ∧
      parent.children[report.slot]? = some report.child ∧
      child.binding.verifier = report.child ∧
      layout.verifier = report.child ∧
      child.binding.preprocessing = report.preprocessing ∧
      layout.preprocessing = report.preprocessing ∧
      report.matrices = requests layout)

/-- The request list and preprocessing identity are selected by the ordered
    child slot. Every matrix request is fixed by the retained child metadata. -/
theorem checked_request_binding {parent child : ArtifactPin} {layout : Layout} {report : Report}
    (checked : report.check parent child layout = true) :
    parent.children[report.slot]? = some child.binding.verifier ∧
    report.preprocessing = child.binding.preprocessing ∧
    report.matrices = requests layout ∧ layout.WellFormed := by
  simp only [Report.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  rcases checked with ⟨well, _, slot, childId, _, preprocessing, _, geometry⟩
  exact ⟨childId ▸ slot, preprocessing.symm, geometry, checked_layout well⟩

/-- The preprocessing commitment comes from the approved child even though
    the other commitments are supplied by the child proof. -/
structure Commitments where
  trace : Hash32
  quotient : Hash32
  permutation : Hash32

def rootFor (child : ArtifactPin) (proof : Commitments) : Role → Hash32
  | .trace => proof.trace
  | .quotient => proof.quotient
  | .preprocessing => child.binding.preprocessing
  | .permutation => proof.permutation

def pointsFor {F : Type} (nextPoint : Nat → F → F) (zeta : F) (request : Request) : List F :=
  if request.widths.length = 2 then [zeta, nextPoint request.degree zeta] else [zeta]

/-- An opening checker keyed by a report uses the approved commitment and
    transcript points for each of the child's required matrices. -/
theorem checked_openings_bind_child {F Value : Type} {parent child : ArtifactPin}
    {layout : Layout} {report : Report} (checked : report.check parent child layout = true)
    (proof : Commitments) (nextPoint : Nat → F → F) (zeta : F)
    (verify : Hash32 → Request → List F → Value → Prop)
    (values : Request → Value)
    (openings : ∀ request ∈ report.matrices,
      verify (rootFor child proof request.role) request (pointsFor nextPoint zeta request) (values request)) :
    ∀ request ∈ requests layout,
      verify (rootFor child proof request.role) request (pointsFor nextPoint zeta request) (values request) := by
  obtain ⟨_, _, matrices, _⟩ := checked_request_binding checked
  intro request present
  exact openings request (matrices.symm ▸ present)

end FormalCash.PCD.FriOpeningLayout
