import FormalCash.PCD.Backend.FriWrappers

namespace FormalCash.PCD.FriRecursive

open Qualification Fri FriDecomposition FriWrappers

/-- The scalar operations used by recursive batch verification. Only the
    multiplicative laws needed to check a quotient connection are required. -/
structure Scalars (F : Type) where
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mulOne : ∀ a, mul a one = a

/-- Native and recursive verification fold the base constraints followed
    by the extension and lookup constraints in their relative order. -/
def foldRows {F : Type} (ops : Scalars F) (alpha : F) (base extension : List F) : F :=
  let step := fun acc term => ops.add (ops.mul acc alpha) term
  extension.foldl step (base.foldl step ops.zero)

theorem fold_rows_order {F : Type} (ops : Scalars F) (alpha : F) (base extension : List F) :
    foldRows ops alpha base extension =
      (base ++ extension).foldl (fun acc term => ops.add (ops.mul acc alpha) term) ops.zero := by
  simp only [foldRows, List.foldl_append]

/-- The recursive verifier multiplies by the inverse vanishing evaluation and
    connects the result to the opened quotient. The native check multiplies
    the quotient by the vanishing evaluation. -/
theorem quotient_connection_refines {F : Type} (ops : Scalars F)
    {folded quotient vanishing inverse : F}
    (domain : ops.mul inverse vanishing = ops.one)
    (connection : ops.mul folded inverse = quotient) :
    folded = ops.mul quotient vanishing := by
  rw [← connection, ops.assoc, domain, ops.mulOne]

structure TableOpening (F : Type) where
  baseConstraints : List F
  extensionConstraints : List F
  quotient : F
  vanishing : F
  inverseVanishing : F

def TableOpening.connected {F : Type} (table : TableOpening F) (ops : Scalars F) (alpha : F) : Prop :=
  ops.mul table.inverseVanishing table.vanishing = ops.one ∧
  ops.mul (foldRows ops alpha table.baseConstraints table.extensionConstraints)
    table.inverseVanishing = table.quotient

def TableOpening.nativeEquality {F : Type} (table : TableOpening F) (ops : Scalars F) (alpha : F) :
    Prop :=
  foldRows ops alpha table.baseConstraints table.extensionConstraints =
    ops.mul table.quotient table.vanishing

/-- These are the algebraic checks following the FRI opening check. The
    opening relation is a separate protocol boundary, instantiated with the
    pinned commitments, query transcript, and statement of the child. -/
structure BatchChecks (F : Type) where
  alpha : F
  tables : List (TableOpening F)
  terminals : List F

def BatchChecks.recursive {F : Type} (ops : Scalars F) (batch : BatchChecks F) : Prop :=
  (∀ table ∈ batch.tables, table.connected ops batch.alpha) ∧
    batch.terminals.foldl ops.add ops.zero = ops.zero

def BatchChecks.native {F : Type} (ops : Scalars F) (batch : BatchChecks F) : Prop :=
  (∀ table ∈ batch.tables, table.nativeEquality ops batch.alpha) ∧
    batch.terminals.foldl ops.add ops.zero = ops.zero

theorem batch_equations_refine {F : Type} {ops : Scalars F} {batch : BatchChecks F}
    (compiled : batch.recursive ops) : batch.native ops := by
  refine ⟨?_, compiled.2⟩
  intro table member
  obtain ⟨domain, connection⟩ := compiled.1 table member
  exact quotient_connection_refines ops domain connection

/-- For this child call the transcript and opening obligations bind the pin
    and the exact child statement. They are intentionally independent of the
    algebraic quotient and terminal checks. -/
structure ChildCall (F Proof : Type) where
  pin : ArtifactPin
  words : List Nat
  proof : Proof
  checks : BatchChecks F

theorem checked_child_call {F Proof : Type} {ops : Scalars F}
    {opens : ChildCall F Proof → Prop} {verify : WordVerifier}
    (native : ∀ call, opens call → call.checks.native ops → verify call.pin call.words)
    {call : ChildCall F Proof} (opening : opens call) (compiled : call.checks.recursive ops) :
    verify call.pin call.words :=
  native call opening (batch_equations_refine compiled)

/-- Two exact child calls occupy the two ordered dependency slots. -/
structure OrderedCalls {F Proof : Type} (registry : List ArtifactPin)
    (parent : ArtifactPin) (left right : ChildCall F Proof) : Prop where
  leftRegistered : left.pin ∈ registry
  rightRegistered : right.pin ∈ registry
  slots : parent.children = [left.pin.binding.verifier, right.pin.binding.verifier]

private theorem OrderedCalls.leftEdge {F Proof : Type} {registry : List ArtifactPin}
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (calls : OrderedCalls registry parent left right) : Child registry parent left.pin :=
  ⟨calls.leftRegistered, by simp [calls.slots]⟩

private theorem OrderedCalls.rightEdge {F Proof : Type} {registry : List ArtifactPin}
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (calls : OrderedCalls registry parent left right) : Child registry parent right.pin :=
  ⟨calls.rightRegistered, by simp [calls.slots]⟩

/-- Interpret both nested verifier calls once their FRI opening and
    transcript relation has been established. -/
theorem ordered_child_statements_verified {F Proof : Type} {ops : Scalars F}
    {opens : ChildCall F Proof → Prop} {verify : WordVerifier}
    (native : ∀ call, opens call → call.checks.native ops → verify call.pin call.words)
    {left right : ChildCall F Proof}
    (leftOpen : opens left) (rightOpen : opens right)
    (leftRows : left.checks.recursive ops) (rightRows : right.checks.recursive ops) :
    verify left.pin left.words ∧ verify right.pin right.words :=
  ⟨checked_child_call native leftOpen leftRows, checked_child_call native rightOpen rightRows⟩

theorem recursive_pair_trace {F Proof : Type} {ops : Scalars F}
    {opens : ChildCall F Proof → Prop} {verify : WordVerifier} {registry : List ArtifactPin}
    (native : ∀ call, opens call → call.checks.native ops → verify call.pin call.words)
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (checked : ArtifactPin.check registry parent parent = true)
    (calls : OrderedCalls registry parent left right)
    (leftOpen : opens left) (rightOpen : opens right)
    (leftRows : left.checks.recursive ops) (rightRows : right.checks.recursive ops)
    {a b p q : ClaimWords} {pair : PairClaim}
    (leftInput : left.words = a.words) (rightInput : right.words = b.words)
    (output : a.words ++ b.words = p.words ++ q.words)
    (ordered : PairClaim.mkOrdered a.claim b.claim = some pair) :
    PairTrace registry (note verify) parent p.claim q.claim := by
  obtain ⟨hl, hr⟩ := ordered_child_statements_verified native leftOpen rightOpen leftRows rightRows
  exact pair_words_refine checked calls.leftEdge calls.rightEdge
    (leftInput ▸ hl) (rightInput ▸ hr) output ordered

theorem recursive_pay_trace {F Proof : Type} {ops : Scalars F}
    {opens : ChildCall F Proof → Prop} {verify : WordVerifier} {registry : List ArtifactPin}
    {role : ArtifactPin → Action → Prop}
    (native : ∀ call, opens call → call.checks.native ops → verify call.pin call.words)
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (calls : OrderedCalls registry parent left right)
    (leftOpen : opens left) (rightOpen : opens right)
    (leftRows : left.checks.recursive ops) (rightRows : right.checks.recursive ops)
    {prior input output exported : ClaimWords}
    (parentWords : left.words = prior.words)
    (stepWords : right.words = input.words ++ output.words)
    (purpose : role right.pin .pay) (inputLink : prior.words = input.words)
    (outputLink : output.words = exported.words) :
    NoteTrace registry (note verify) (step verify role) parent exported.claim := by
  obtain ⟨hl, hr⟩ := ordered_child_statements_verified native leftOpen rightOpen leftRows rightRows
  exact pay_words_refine calls.leftEdge calls.rightEdge
    (parentWords ▸ hl) (stepWords ▸ hr) purpose inputLink outputLink

theorem recursive_split_trace {F Proof : Type} {ops : Scalars F}
    {opens : ChildCall F Proof → Prop} {verify : WordVerifier} {registry : List ArtifactPin}
    {role : ArtifactPin → Action → Prop}
    (native : ∀ call, opens call → call.checks.native ops → verify call.pin call.words)
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (calls : OrderedCalls registry parent left right)
    (leftOpen : opens left) (rightOpen : opens right)
    (leftRows : left.checks.recursive ops) (rightRows : right.checks.recursive ops)
    {prior input a b projected exported : ClaimWords} {slot : Nat}
    (parentWords : left.words = prior.words)
    (stepWords : right.words = input.words ++ (a.words ++ b.words))
    (purpose : role right.pin .split) (inputLink : prior.words = input.words)
    (projection : ([a, b] : List ClaimWords)[slot]? = some projected)
    (outputLink : projected.words = exported.words) :
    NoteTrace registry (note verify) (step verify role) parent exported.claim := by
  obtain ⟨hl, hr⟩ := ordered_child_statements_verified native leftOpen rightOpen leftRows rightRows
  exact split_words_refine calls.leftEdge calls.rightEdge
    (parentWords ▸ hl) (stepWords ▸ hr) purpose inputLink projection outputLink

/-- The Pair on the left of Merge can be interpreted only through its own
    smaller approved verifier. Both child Notes are retained by the Pair trace. -/
theorem recursive_merge_trace {F Proof : Type} {ops : Scalars F}
    {opens : ChildCall F Proof → Prop} {verify : WordVerifier} {registry : List ArtifactPin}
    {role : ArtifactPin → Action → Prop}
    (native : ∀ call, opens call → call.checks.native ops → verify call.pin call.words)
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (calls : OrderedCalls registry parent left right)
    (leftOpen : opens left) (rightOpen : opens right)
    (leftRows : left.checks.recursive ops) (rightRows : right.checks.recursive ops)
    {pairLeft pairRight inputLeft inputRight output exported : ClaimWords}
    (pairWords : left.words = pairLeft.words ++ pairRight.words)
    (openPair : verify left.pin (pairLeft.words ++ pairRight.words) →
      PairTrace registry (note verify) left.pin pairLeft.claim pairRight.claim)
    (stepWords : right.words = (inputLeft.words ++ inputRight.words) ++ output.words)
    (purpose : role right.pin .merge)
    (inputLink : pairLeft.words ++ pairRight.words = inputLeft.words ++ inputRight.words)
    (outputLink : output.words = exported.words) :
    NoteTrace registry (note verify) (step verify role) parent exported.claim := by
  obtain ⟨hl, hr⟩ := ordered_child_statements_verified native leftOpen rightOpen leftRows rightRows
  exact merge_words_refine calls.leftEdge calls.rightEdge (openPair (pairWords ▸ hl))
    (stepWords ▸ hr) purpose inputLink outputLink

theorem calls_use_smaller_verifiers {F Proof : Type} {registry : List ArtifactPin}
    {parent : ArtifactPin} {left right : ChildCall F Proof}
    (unique : UniqueVerifiers registry)
    (parentChecked : ArtifactPin.check registry parent parent = true)
    (calls : OrderedCalls registry parent left right) :
    left.pin.rank < parent.rank ∧ right.pin.rank < parent.rank := by
  exact ⟨registered_child_decreases unique parentChecked
    ⟨calls.leftRegistered, by simp [calls.slots]⟩,
    registered_child_decreases unique parentChecked ⟨calls.rightRegistered, by simp [calls.slots]⟩⟩

end FormalCash.PCD.FriRecursive
