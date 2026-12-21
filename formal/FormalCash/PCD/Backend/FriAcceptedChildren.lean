import FormalCash.PCD.Backend.FriAdmission

namespace FormalCash.PCD.FriAcceptedChildren

open Fri (ArtifactPin)
open FriAdmission FriOpeningLayout FriChildOpeningWitness FriRecursive
open FriLookupBounds (expand)
open FriWrappers (WordVerifier)

variable {Proof F : Type} [Lean.Grind.CommRing F]

structure OpeningProtocol (Proof F : Type) where
  commitments : Proof → Commitments
  nextPoint : Nat → F → F
  zeta : ChildCall F Proof → F
  verify : Hash32 → Request → List F → List (List (List Nat)) → Prop

structure ChildReadout (Proof F : Type) where
  call : ChildCall F Proof
  layout : Layout
  report : Report
  matrices : List MatrixRows

def ChildReadout.Routed (parent : ArtifactPin) (child : ChildReadout Proof F) : Prop :=
  child.report.check parent child.call.pin child.layout = true ∧
    child.matrices.map MatrixRows.request = child.report.matrices

def ChildReadout.NativeOpenings (opening : OpeningProtocol Proof F) (child : ChildReadout Proof F) : Prop :=
  ∀ matrix ∈ child.matrices, opening.verify
    (rootFor child.call.pin (opening.commitments child.call.proof) matrix.request.role)
    matrix.request (pointsFor opening.nextPoint (opening.zeta child.call) matrix.request) matrix.values

def ChildReadout.Authenticated (opening : OpeningProtocol Proof F) (assignment : Assignment)
    (child : ChildReadout Proof F) : Prop :=
  ∀ request ∈ requests child.layout,
    ∃ matrix ∈ child.matrices, matrix.request = request ∧
      ∃ values, readMatrix assignment matrix = some values ∧ opening.verify
        (rootFor child.call.pin (opening.commitments child.call.proof) request.role)
        request (pointsFor opening.nextPoint (opening.zeta child.call) request) values

structure WrapperReadout (registry : List ArtifactPin) (parent : ArtifactPin)
    (ops : Scalars F) (opening : OpeningProtocol Proof F) (trace : Trace F) where
  left : ChildReadout Proof F
  right : ChildReadout Proof F
  ordered : OrderedCalls registry parent left.call right.call
  leftRouted : left.Routed parent
  rightRouted : right.Routed parent
  reads : ∀ matrix ∈ left.matrices ++ right.matrices, ∀ row ∈ matrix.points, ∀ tuple ∈ row,
    tuple ∈ expand true trace.terms
  leftOpening : left.NativeOpenings opening
  rightOpening : right.NativeOpenings opening
  leftBatch : left.call.checks.recursive ops
  rightBatch : right.call.checks.recursive ops

/-- Once the compiler readout is given, the same trace assignment supplies
    both authenticated child arguments. The per-call quotient and terminal
    checks then yield native acceptance of the two pinned child statements. -/
theorem satisfying_trace_yields_verified_children {registry : List ArtifactPin} {parent : ArtifactPin}
    {ops : Scalars F} {opening : OpeningProtocol Proof F} {trace : Trace F}
    (satisfied : SatisfyingTrace trace)
    (wrapper : WrapperReadout registry parent ops opening trace)
    {verify : WordVerifier}
    (nativeChild : ∀ (child : ChildReadout Proof F) (assignment : Assignment), child.Authenticated opening assignment →
      child.call.checks.native ops → verify child.call.pin child.call.words) :
    ∃ assignment, wrapper.left.Authenticated opening assignment ∧
      wrapper.right.Authenticated opening assignment ∧
      verify wrapper.left.call.pin wrapper.left.call.words ∧
      verify wrapper.right.call.pin wrapper.right.call.words := by
  obtain ⟨assignment, recovered⟩ := exact_bus_recovers_both_child_arguments satisfied.writers
    satisfied.exactBus wrapper.left.matrices wrapper.right.matrices wrapper.reads
  have left : wrapper.left.Authenticated opening assignment :=
    recovered_argument_authenticates_requests wrapper.leftRouted.1 _ wrapper.leftRouted.2 assignment
      (fun matrix member => recovered matrix (List.mem_append_left _ member))
      (opening.commitments wrapper.left.call.proof) opening.nextPoint
      (opening.zeta wrapper.left.call) opening.verify wrapper.leftOpening
  have right : wrapper.right.Authenticated opening assignment :=
    recovered_argument_authenticates_requests wrapper.rightRouted.1 _ wrapper.rightRouted.2 assignment
      (fun matrix member => recovered matrix (List.mem_append_right _ member))
      (opening.commitments wrapper.right.call.proof) opening.nextPoint
      (opening.zeta wrapper.right.call) opening.verify wrapper.rightOpening
  exact ⟨assignment, left, right, nativeChild _ _ left (batch_equations_refine wrapper.leftBatch),
    nativeChild _ _ right (batch_equations_refine wrapper.rightBatch)⟩

/-- Interface for the Rust typed import plus its recursive compiled wrapper.
    Rust correspondence covers raw bytes. The compiler readout is a separate
    obligation on the committed trace recovered by the PCS and batch model. -/
theorem rust_accepted_wrapper_refines {native : NativeInput Proof}
    (protocol : Protocol (F := F) native)
    (rustAccepts : ArtifactPin → List UInt32 → List UInt8 → Prop)
    (importRefines : ∀ pin words bytes, rustAccepts pin words bytes → native.accepts pin words bytes = true)
    {registry : List ArtifactPin} {ops : Scalars F} {opening : OpeningProtocol Proof F}
    (compilerReadout : ∀ pin words proof trace, protocol.commitsTrace pin words proof trace →
      SatisfyingTrace trace → Nonempty (WrapperReadout registry pin ops opening trace))
    {verify : WordVerifier}
    (nativeChild : ∀ (child : ChildReadout Proof F) (assignment : Assignment), child.Authenticated opening assignment →
      child.call.checks.native ops → verify child.call.pin child.call.words)
    {pin : ArtifactPin} {words : List UInt32} {bytes : List UInt8}
    (accepted : rustAccepts pin words bytes) :
    ∃ proof trace, native.decode pin bytes = some proof ∧ protocol.commitsTrace pin words proof trace ∧
      SatisfyingTrace trace ∧ ∃ wrapper : WrapperReadout registry pin ops opening trace,
        ∃ assignment, wrapper.left.Authenticated opening assignment ∧
          wrapper.right.Authenticated opening assignment ∧
          verify wrapper.left.call.pin wrapper.left.call.words ∧
          verify wrapper.right.call.pin wrapper.right.call.words := by
  obtain ⟨proof, trace, decoded, committed, _, _, satisfied⟩ :=
    accepted_bytes_satisfy_compiled_trace protocol (importRefines pin words bytes accepted)
  obtain ⟨wrapper⟩ := compilerReadout pin words proof trace committed satisfied
  exact ⟨proof, trace, decoded, committed, satisfied, wrapper,
    satisfying_trace_yields_verified_children satisfied wrapper nativeChild⟩

end FormalCash.PCD.FriAcceptedChildren
