import FormalCash.PCD.Backend.FriActionWiring

namespace FormalCash.PCD.FriPayTrace

open Fri (ArtifactPin)
open FriAdmission FriLookupBounds FriLinks FriChildOpeningWitness FriAcceptedChildren
open FriActionWiring FriActionReadout FriWrappers FriDecomposition
open AirBridge (KOALABEAR_P)

/-- Like SP1's interaction-bus readout, the consumer supplies its address
    and tuple, and the shared balanced bus recovers the producer's value. -/
structure ScalarRead (trace : List (Term WitnessTuple)) (wire word : Nat) : Prop where
  received : ∃ tail, (wire, word :: tail) ∈ expand true trace
  canonical : word < KOALABEAR_P

def scalarValue (assignment : Assignment) (wire : Nat) : Nat :=
  ((assignment wire).getD []).headD 0 % KOALABEAR_P

private theorem scalar_read {terms : List (Term WitnessTuple)} {assignment : Assignment}
    (connected : ∀ wire coefficients, (wire, coefficients) ∈ expand true terms →
      assignment wire = some coefficients) {wire word}
    (read : ScalarRead terms wire word) : scalarValue assignment wire = word := by
  obtain ⟨tail, received⟩ := read.received
  simp [scalarValue, connected _ _ received, Nat.mod_eq_of_lt read.canonical]

structure Channel (terms : List (Term WitnessTuple)) (wires words : List Nat) : Prop where
  length : wires.length = words.length
  reads : ∀ n (hw : n < wires.length) (hv : n < words.length),
    ScalarRead terms wires[n] words[n]

private theorem read_channel {terms : List (Term WitnessTuple)} {assignment : Assignment}
    (connected : ∀ wire coefficients, (wire, coefficients) ∈ expand true terms →
      assignment wire = some coefficients)
    {wires words : List Nat} (channel : Channel terms wires words) :
    wires.map (scalarValue assignment) = words := by
  apply List.ext_getElem
  · simpa only [List.length_map] using channel.length
  · intro n hw hv
    rw [List.getElem_map]
    exact scalar_read connected (channel.reads n (by simpa only [List.length_map] using hw) hv)

structure AddReads (terms : List (Term WitnessTuple)) (row : AddRow) where
  air : FriStatement.AluRoots
  source : FriStatement.Row
  checked : FriStatement.checkAluRoots air = true
  selected : source.prep 1 = 1
  constraints : ∀ root ∈ air.1, root.eval source = 0
  left : ScalarRead terms row.left (source.main 0)
  right : ScalarRead terms row.right (source.main 4)
  out : ScalarRead terms row.out (source.main 12)

private theorem add_holds {terms : List (Term WitnessTuple)} {assignment : Assignment}
    (connected : ∀ wire coefficients, (wire, coefficients) ∈ expand true terms →
      assignment wire = some coefficients) {row : AddRow} (reads : AddReads terms row) :
    row.Holds (scalarValue assignment) := by
  unfold AddRow.Holds
  rw [scalar_read connected reads.left, scalar_read connected reads.right,
    scalar_read connected reads.out]
  exact FriStatement.checked_alu_add reads.checked reads.selected (by decide : 0 < 4)
    reads.constraints reads.out.canonical

private theorem scalar_canonical (assignment : Assignment) (wire : Nat) :
    scalarValue assignment wire < KOALABEAR_P :=
  Nat.mod_lt _ (by decide)

/-- Pay's monetary leaf lowers the input/output amount equality through
    the same Add links as the wrapper, but uses the leaf's own bus. -/
theorem satisfying_pay_leaf_recovers_amounts {F : Type} [Lean.Grind.CommRing F]
    {trace : Trace F} {links : List Link} {rows : List AddRow} {zeroes input output : List Nat}
    (satisfied : SatisfyingTrace trace)
    (checked : links.all (checkLink rows zeroes) = true)
    (add : ∀ row ∈ rows, Nonempty (AddReads trace.terms row))
    (zero : ∀ wire ∈ zeroes, ScalarRead trace.terms wire 0)
    (inputReads : Channel trace.terms (links.map Link.left) input)
    (outputReads : Channel trace.terms (links.map Link.right) output) :
    FriLocalStep.AmountRows .pay [input] [output] := by
  obtain ⟨assignment, common⟩ := exact_trace_bus_recovers_witness satisfied.writers satisfied.exactBus
  have connected wire coefficients (read : (wire, coefficients) ∈ expand true trace.terms) :=
    common wire coefficients (.inr read)
  have same := compiled_link_statement checked
    (fun row present => by
      obtain ⟨reads⟩ := add row present
      exact add_holds (assignment := assignment) connected reads)
    (fun wire present => scalar_read connected (zero wire present))
    (scalar_canonical assignment)
  change links.map (scalarValue assignment ∘ Link.left) =
    links.map (scalarValue assignment ∘ Link.right) at same
  rw [← List.map_map, ← List.map_map, read_channel connected inputReads,
    read_channel connected outputReads] at same
  exact .pay same

structure StatementReadout (terms : List (Term WitnessTuple)) (wires words : List Nat) where
  air : FriStatement.Air
  source : FriStatement.Row
  length : wires.length = words.length
  checked : air.check words.length = true
  active : source.prep 0 = 1
  constraints : ∀ root ∈ air.equations, root.eval source = 0
  receives : ∀ call ∈ air.calls, FriStatement.Receives source (expand true terms) call
  mainCanonical : ∀ n < words.length, source.main n < KOALABEAR_P
  inputCanonical : ∀ n < words.length, source.input n < KOALABEAR_P
  wireOrder : ∀ n (h : n < wires.length), wires[n] = source.prep (n + 1)
  inputs : ∀ n (h : n < words.length), words[n] = source.input n

theorem statement_reads_from_air {terms : List (Term WitnessTuple)} {wires words : List Nat}
    (readout : StatementReadout terms wires words) : Channel terms wires words := by
  refine ⟨readout.length, ?_⟩
  intro n hw hv
  obtain ⟨roots, calls⟩ := FriStatement.checked_statement_air_matches readout.checked
  have root : FriStatement.active n ∈ readout.air.equations := by
    rw [roots]
    exact List.mem_flatMap.mpr ⟨n, List.mem_range.mpr hv, by simp⟩
  have call : FriStatement.witnessCall n ∈ readout.air.calls := by
    rw [calls]
    exact List.mem_map.mpr ⟨n, List.mem_range.mpr hv, rfl⟩
  have equation := readout.constraints _ root
  have main := readout.mainCanonical n hv
  have input := readout.inputCanonical n hv
  have equal : readout.source.main n = readout.source.input n := by
    simp only [FriStatement.active, FriStatement.Expr.eval, readout.active,
      Nat.one_mul, Nat.mod_mod, KOALABEAR_P] at equation
    simp only [KOALABEAR_P] at main input
    omega
  have received := readout.receives _ call (readout.source.prep (n + 1))
    [readout.source.main n, 0, 0, 0] rfl
    (by simp only [FriStatement.witnessCall, FriStatement.Expr.eval, readout.active]; decide)
  rw [readout.wireOrder n hw, readout.inputs n hv]
  exact ⟨⟨[0, 0, 0], equal ▸ received⟩, input⟩

/-- Readout obligations for the compiled Pay wrapper. Each value is read
    from an identified receive on the same bus, including the three cells
    of every Add row and the public Statement sink. -/
structure PayReadout {Proof F : Type} [Lean.Grind.CommRing F]
    {registry : List ArtifactPin} {pin : ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol Proof F} {trace : Trace F}
    (wrapper : WrapperReadout registry pin ops opening trace)
    (role : ArtifactPin → Qualification.Action → Prop) (exported : ClaimWords) where
  wires : Wires
  rows : List AddRow
  zeroes : List Nat
  layout : wires.check rows zeroes 1 1 0 = true
  prior : ClaimWords
  input : ClaimWords
  output : ClaimWords
  parentWords : wrapper.left.call.words = prior.words
  stepWords : wrapper.right.call.words = input.words ++ output.words
  purpose : role wrapper.right.call.pin .pay
  left : Channel trace.terms wires.left wrapper.left.call.words
  right : Channel trace.terms wires.right wrapper.right.call.words
  statement : StatementReadout trace.terms wires.statement exported.words
  add : ∀ row ∈ rows, Nonempty (AddReads trace.terms row)
  zero : ∀ wire ∈ zeroes, ScalarRead trace.terms wire 0

theorem pay_calls_from_assignment {Proof F : Type} [Lean.Grind.CommRing F]
    {registry : List ArtifactPin} {pin : ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol Proof F} {trace : Trace F}
    {wrapper : WrapperReadout registry pin ops opening trace}
    {role : ArtifactPin → Qualification.Action → Prop} {exported : ClaimWords}
    {assignment : Assignment}
    (common : ∀ wire coefficients,
      ((wire, coefficients) ∈ expand false trace.terms ∨ (wire, coefficients) ∈ expand true trace.terms) →
      assignment wire = some coefficients)
    (readout : PayReadout wrapper role exported)
    : wrapper.left.Authenticated opening assignment ∧
      wrapper.right.Authenticated opening assignment ∧
      readout.prior.claim = readout.input.claim ∧ readout.output.claim = exported.claim := by
  have connected wire coefficients (read : (wire, coefficients) ∈ expand true trace.terms) :=
    common wire coefficients (.inr read)
  obtain ⟨links, slot⟩ := checked_action_words readout.layout
    (fun row present => by
      obtain ⟨reads⟩ := readout.add row present
      exact add_holds (assignment := assignment) connected reads)
    (fun wire present => scalar_read connected (readout.zero wire present))
    (scalar_canonical assignment)
  obtain ⟨inputLink, outputLink⟩ := pay_wires_equal readout.parentWords readout.stepWords
    (read_channel connected readout.left) (read_channel connected readout.right)
    (read_channel connected (statement_reads_from_air readout.statement)) links (by simpa using slot)
  have recover matrix (present : matrix ∈ wrapper.left.matrices ++ wrapper.right.matrices) :
      readMatrix assignment matrix = some matrix.values :=
    matrix_reads_match_values (fun row rowMember tuple tupleMember =>
      connected tuple.1 tuple.2 (wrapper.reads matrix present row rowMember tuple tupleMember))
  have left : wrapper.left.Authenticated opening assignment :=
    recovered_argument_authenticates_requests wrapper.leftRouted.1 _ wrapper.leftRouted.2 assignment
      (fun matrix member => recover matrix (List.mem_append_left _ member))
      (opening.commitments wrapper.left.call.proof) opening.nextPoint
      (opening.zeta wrapper.left.call) opening.verify wrapper.leftOpening
  have right : wrapper.right.Authenticated opening assignment :=
    recovered_argument_authenticates_requests wrapper.rightRouted.1 _ wrapper.rightRouted.2 assignment
      (fun matrix member => recover matrix (List.mem_append_right _ member))
      (opening.commitments wrapper.right.call.proof) opening.nextPoint
      (opening.zeta wrapper.right.call) opening.verify wrapper.rightOpening
  exact ⟨left, right, same_words_same_claim inputLink, same_words_same_claim outputLink⟩

theorem pay_reads_from_assignment {Proof F : Type} [Lean.Grind.CommRing F]
    {registry : List ArtifactPin} {pin : ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol Proof F} {trace : Trace F}
    {wrapper : WrapperReadout registry pin ops opening trace}
    {role : ArtifactPin → Qualification.Action → Prop} {exported : ClaimWords} {verify : WordVerifier}
    {assignment : Assignment}
    (common : ∀ wire coefficients,
      ((wire, coefficients) ∈ expand false trace.terms ∨ (wire, coefficients) ∈ expand true trace.terms) →
      assignment wire = some coefficients)
    (readout : PayReadout wrapper role exported)
    (nativeChild : ∀ (child : ChildReadout Proof F) (assignment : Assignment),
      child.Authenticated opening assignment → child.call.checks.native ops →
      verify child.call.pin child.call.words) :
    wrapper.left.Authenticated opening assignment ∧
      wrapper.right.Authenticated opening assignment ∧
      note verify wrapper.left.call.pin readout.input.claim ∧
      step verify role wrapper.right.call.pin .pay [readout.input.claim] exported.claim := by
  obtain ⟨left, right, inputClaim, outputClaim⟩ := pay_calls_from_assignment common readout
  have acceptedParent := nativeChild _ _ left (FriRecursive.batch_equations_refine wrapper.leftBatch)
  have acceptedLeaf := nativeChild _ _ right (FriRecursive.batch_equations_refine wrapper.rightBatch)
  refine ⟨left, right, ⟨readout.prior, inputClaim, readout.parentWords ▸ acceptedParent⟩,
    [readout.input], [readout.output], 0, readout.purpose, rfl, rfl, ?_, ?_⟩
  · simpa using outputClaim
  · simpa using readout.stepWords ▸ acceptedLeaf

theorem satisfying_pay_trace_reads {Proof F : Type} [Lean.Grind.CommRing F]
    {registry : List ArtifactPin} {pin : ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol Proof F} {trace : Trace F}
    {wrapper : WrapperReadout registry pin ops opening trace}
    {role : ArtifactPin → Qualification.Action → Prop} {exported : ClaimWords} {verify : WordVerifier}
    (satisfied : SatisfyingTrace trace)
    (readout : PayReadout wrapper role exported)
    (nativeChild : ∀ (child : ChildReadout Proof F) (assignment : Assignment),
      child.Authenticated opening assignment → child.call.checks.native ops →
      verify child.call.pin child.call.words) :
    ∃ assignment, wrapper.left.Authenticated opening assignment ∧
      wrapper.right.Authenticated opening assignment ∧
      note verify wrapper.left.call.pin readout.input.claim ∧
      step verify role wrapper.right.call.pin .pay [readout.input.claim] exported.claim := by
  obtain ⟨assignment, common⟩ := exact_trace_bus_recovers_witness satisfied.writers satisfied.exactBus
  exact ⟨assignment, pay_reads_from_assignment common readout nativeChild⟩

theorem satisfying_pay_trace_projects {Proof F : Type} [Lean.Grind.CommRing F]
    {registry : List ArtifactPin} {pin : ArtifactPin} {ops : FriRecursive.Scalars F}
    {opening : OpeningProtocol Proof F} {trace : Trace F}
    {wrapper : WrapperReadout registry pin ops opening trace}
    {role : ArtifactPin → Qualification.Action → Prop} {exported : ClaimWords} {verify : WordVerifier}
    (satisfied : SatisfyingTrace trace)
    (readout : PayReadout wrapper role exported)
    (nativeChild : ∀ (child : ChildReadout Proof F) (assignment : Assignment),
      child.Authenticated opening assignment → child.call.checks.native ops →
      verify child.call.pin child.call.words) :
    ∃ assignment, wrapper.left.Authenticated opening assignment ∧
      wrapper.right.Authenticated opening assignment ∧
      NoteTrace registry (note verify) (step verify role) pin exported.claim := by
  obtain ⟨assignment, left, right, prior, transition⟩ :=
    satisfying_pay_trace_reads satisfied readout nativeChild
  have leftEdge : Child registry pin wrapper.left.call.pin :=
    ⟨wrapper.ordered.leftRegistered, by simp [wrapper.ordered.slots]⟩
  have rightEdge : Child registry pin wrapper.right.call.pin :=
    ⟨wrapper.ordered.rightRegistered, by simp [wrapper.ordered.slots]⟩
  exact ⟨assignment, left, right, .pay leftEdge rightEdge prior transition⟩

end FormalCash.PCD.FriPayTrace
