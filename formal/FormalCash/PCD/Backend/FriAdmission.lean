import FormalCash.PCD.Backend.FriTraceStatement
import FormalCash.PCD.Backend.FriChildOpeningWitness

namespace FormalCash.PCD.FriAdmission

open Fri (ArtifactPin)
open FriWrappers (ClaimWords)
open FriLinks (WitnessTuple)
open FriLookupBounds (Term expand total producers)

/-- Portable statements use the canonical little-endian u32 bytes of
    the base-field words, after the caller fixes their count. -/
def statementBytes (words : List UInt32) : List UInt8 := words.flatMap u32LeBytes

theorem statement_bytes_injective {a b : List UInt32}
    (same : statementBytes a = statementBytes b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons head tail =>
      have length := congrArg List.length same
      simp [statementBytes, u32LeBytes_length] at length <;> omega
  | cons head tail ih =>
    cases b with
    | nil =>
      have length := congrArg List.length same
      simp [statementBytes, u32LeBytes_length] at length <;> omega
    | cons other rest =>
      change u32LeBytes head ++ statementBytes tail = u32LeBytes other ++ statementBytes rest at same
      obtain ⟨first, suffix⟩ := List.append_inj same (by simp only [u32LeBytes_length])
      rw [u32LeBytes_injective first, ih suffix]

theorem packed_claim_schedule_injective {a b : List ClaimWords}
    (same : a.flatMap ClaimWords.words = b.flatMap ClaimWords.words) :
    a.map ClaimWords.claim = b.map ClaimWords.claim := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons head tail =>
      have length := congrArg List.length same
      simp [head.width] at length <;> omega
  | cons head tail ih =>
    cases b with
    | nil =>
      have length := congrArg List.length same
      simp [head.width] at length <;> omega
    | cons other rest =>
      have widths := head.width.trans other.width.symm
      obtain ⟨first, remaining⟩ := List.append_inj same widths
      simp only [List.map_cons, FriWrappers.same_words_same_claim first, ih remaining]

private theorem packed_word_range {bytes : List UInt8} {words : List Nat}
    (packed : Fri.packWords bytes = some words) : ∀ word ∈ words, word < 65536 := by
  induction bytes using Fri.packWords.induct generalizing words with
  | case1 => simp [Fri.packWords] at packed; subst words; simp
  | case2 _ => simp [Fri.packWords] at packed
  | case3 lo hi rest ih =>
    cases result : Fri.packWords rest with
    | none => simp [Fri.packWords, result] at packed
    | some suffix =>
      simp [Fri.packWords, result] at packed
      subst words
      intro word present
      rcases List.mem_cons.mp present with rfl | remaining
      · have hlo : lo.toNat < 256 := lo.toNat_lt
        have hhi : hi.toNat < 256 := hi.toNat_lt
        unfold Fri.packPair
        omega
      · exact ih result word remaining

private theorem claim_words_round_trip (claim : ClaimWords) :
    (claim.words.map UInt32.ofNat).map UInt32.toNat = claim.words := by
  rw [List.map_map]
  calc
    _ = claim.words.map id := by
      apply List.map_congr_left
      intro word present
      change (UInt32.ofNat word).toNat = word
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt]
      have range := packed_word_range claim.packed word present
      omega
    _ = claim.words := List.map_id _

/-- The portable byte serialization of a full claim's packed words binds
    the original claim, including through the u32 transport conversion. -/
theorem portable_statement_binds_claim {a b : ClaimWords}
    (same : statementBytes (a.words.map UInt32.ofNat) = statementBytes (b.words.map UInt32.ofNat)) :
    a.claim = b.claim := by
  apply FriWrappers.same_words_same_claim
  have words := congrArg (List.map UInt32.toNat) (statement_bytes_injective same)
  simpa only [claim_words_round_trip] using words

/-- The native adapter imports against a locally approved verifier. The
    decoder's output feeds the metadata, PCS, and batch equation checks. -/
structure NativeInput (Proof : Type) where
  decode : ArtifactPin → List UInt8 → Option Proof
  metadata : ArtifactPin → List UInt32 → Proof → Bool
  pcs : ArtifactPin → List UInt32 → Proof → Bool
  batch : ArtifactPin → List UInt32 → Proof → Bool

def NativeInput.accepts {Proof : Type} (native : NativeInput Proof)
    (approved : ArtifactPin) (words : List UInt32) (bytes : List UInt8) : Bool :=
  ((native.decode approved bytes).map fun proof =>
    native.metadata approved words proof && native.pcs approved words proof &&
      native.batch approved words proof).getD false

theorem admission_checks {Proof : Type} {native : NativeInput Proof}
    {pin : ArtifactPin} {words : List UInt32} {bytes : List UInt8}
    (accepted : native.accepts pin words bytes = true) :
    ∃ proof, native.decode pin bytes = some proof ∧ native.metadata pin words proof = true ∧
      native.pcs pin words proof = true ∧ native.batch pin words proof = true := by
  cases decoded : native.decode pin bytes with
  | none => simp [NativeInput.accepts, decoded] at accepted
  | some proof =>
    simp only [NativeInput.accepts, decoded, Option.map_some, Option.getD_some,
      Bool.and_eq_true] at accepted
    exact ⟨proof, rfl, accepted.1.1, accepted.1.2, accepted.2⟩

/-- Word verification for an in-circuit child whose structured proof has
    already been read through the compiled wires. -/
def NativeInput.verifiesWords {Proof : Type} (native : NativeInput Proof)
    (pin : ArtifactPin) (words : List Nat) : Prop :=
  let statement := words.map UInt32.ofNat
  ∃ proof, native.metadata pin statement proof = true ∧
    native.pcs pin statement proof = true ∧ native.batch pin statement proof = true

theorem accepted_portable_words_verify {Proof : Type} {native : NativeInput Proof}
    {pin : ArtifactPin} {words : List Nat} {bytes : List UInt8}
    (accepted : native.accepts pin (words.map UInt32.ofNat) bytes = true) :
    native.verifiesWords pin words := by
  obtain ⟨proof, _, metadata, pcs, batch⟩ := admission_checks accepted
  exact ⟨proof, metadata, pcs, batch⟩

theorem native_child_reencodes_to_accepted_bytes {Proof : Type} {native : NativeInput Proof}
    (encode : ArtifactPin → Proof → List UInt8)
    (roundTrip : ∀ pin proof, native.decode pin (encode pin proof) = some proof)
    {pin : ArtifactPin} {words : List Nat} (verified : native.verifiesWords pin words) :
    ∃ bytes, native.accepts pin (words.map UInt32.ofNat) bytes = true := by
  obtain ⟨proof, metadata, pcs, batch⟩ := verified
  exact ⟨encode pin proof, by simp [NativeInput.accepts, roundTrip, metadata, pcs, batch]⟩

open FriTraceWindow (Columns Domain Expr window)

structure TableShape where
  height : Nat
  mainWidth : Nat
  preprocessingWidth : Nat
  permutationWidth : Nat
  deriving DecidableEq

structure Table (F : Type) [Lean.Grind.CommRing F] where
  domain : Domain F
  columns : Columns F
  base : List (Expr F)
  extension : List (Expr F)

def Table.shape {F : Type} [Lean.Grind.CommRing F] (table : Table F) : TableShape :=
  ⟨table.domain.height, table.columns.main.length, table.columns.prep.length,
    table.columns.permutation.length⟩

def Table.QuotientIdentity {F : Type} [Lean.Grind.CommRing F] (table : Table F) : Prop :=
  ∃ inverse : F, inverse * table.domain.shift = 1 ∧
    ∃ values coefficients : Fin table.domain.height → List F,
      ∀ row, (table.base ++ table.extension).mapM (Expr.eval (window table.domain table.columns row)) =
        some (values row) ∧ FriQuotient.DivisibleCoefficients
          (table.domain.vanishing inverse (table.domain.point row.val)) (values row) (coefficients row)

def Table.Satisfies {F : Type} [Lean.Grind.CommRing F] (table : Table F) : Prop :=
  ∀ row : Fin table.domain.height,
    (∀ root ∈ table.base, root.eval (window table.domain table.columns row) = some 0) ∧
      (∀ root ∈ table.extension, root.eval (window table.domain table.columns row) = some 0)

theorem table_identity_satisfies {F : Type} [Lean.Grind.CommRing F] {table : Table F}
    (identity : table.QuotientIdentity) : table.Satisfies := by
  obtain ⟨inverse, shift, values, coefficients, checked⟩ := identity
  exact FriTraceWindow.recovered_columns_satisfy_compiled_air table.domain table.columns
    table.base table.extension inverse shift values coefficients (fun row => (checked row).1)
    (fun row => (checked row).2)

structure Trace (F : Type) [Lean.Grind.CommRing F] where
  tables : List (Table F)
  terms : List (Term WitnessTuple)

/-- Cryptographic handoff for one native verifier and one trace
    commitment relation. These premises require the deployed PCS,
    quotient and LogUp soundness arguments. The verifier's deterministic
    stage checks alone supply none of these premises. -/
structure ProofSystemAssumptions {Proof F : Type} [Lean.Grind.CommRing F]
    (native : NativeInput Proof)
    (commitsTrace : ArtifactPin → List UInt32 → Proof → Trace F → Prop) where
  pcsSound : ∀ pin words proof, native.metadata pin words proof = true →
    native.pcs pin words proof = true →
    ∃ trace, commitsTrace pin words proof trace
  batchSound : ∀ pin words proof trace, commitsTrace pin words proof trace →
    native.batch pin words proof = true →
    ∀ table ∈ trace.tables, table.QuotientIdentity
  lookupSound : ∀ pin words proof trace, commitsTrace pin words proof trace →
    native.batch pin words proof = true →
    ∃ (_laws : FriLookupPolynomial.FieldLaws F) (embed : AirBridge.Kb → F)
      (key : WitnessTuple → F) (labels : List WitnessTuple),
      embed AirBridge.Kb.zero = 0 ∧ (∀ a b, embed a = embed b → a = b) ∧
      (∀ label, label ∈ expand false trace.terms ∨ label ∈ expand true trace.terms → label ∈ labels) ∧
      (labels.map key).Nodup ∧ (∀ x, FriLookupPolynomial.numerator x
        (FriLookupPolynomial.groupedRows embed key (expand false trace.terms) (expand true trace.terms) labels) = 0)

/-- Static verifier binding and the proof-system handoff use the same
    trace commitment relation. -/
structure ProtocolCore {Proof F : Type} [Lean.Grind.CommRing F]
    (native : NativeInput Proof) where
  shape : ArtifactPin → List TableShape
  programs : ArtifactPin → List (List (Expr F) × List (Expr F))
  commitsTrace : ArtifactPin → List UInt32 → Proof → Trace F → Prop
  verifierBinding : ∀ pin words proof trace, commitsTrace pin words proof trace →
    trace.tables.map Table.shape = shape pin ∧
      trace.tables.map (fun table => (table.base, table.extension)) = programs pin
  soundness : ProofSystemAssumptions native commitsTrace

/-- The trace's lookup bounds and unique writers are supplied by the
    approved preprocessing layout, independently of the proof system. -/
structure Protocol {Proof F : Type} [Lean.Grind.CommRing F]
    (native : NativeInput Proof) extends ProtocolCore (F := F) native where
  preprocessing : ∀ pin words proof trace, commitsTrace pin words proof trace →
    total false trace.terms < AirBridge.KOALABEAR_P ∧ total true trace.terms < AirBridge.KOALABEAR_P ∧
      ((producers trace.terms).map fun term => term.label.1).Nodup

structure SatisfyingTrace {F : Type} [Lean.Grind.CommRing F] (trace : Trace F) : Prop where
  rows : ∀ table ∈ trace.tables, table.Satisfies
  exactBus : (expand false trace.terms).Perm (expand true trace.terms)
  writers : ((producers trace.terms).map fun term => term.label.1).Nodup

theorem accepted_bytes_satisfy_compiled_trace {Proof F : Type} [Lean.Grind.CommRing F]
    {native : NativeInput Proof} (protocol : Protocol (F := F) native)
    {pin : ArtifactPin} {words : List UInt32} {bytes : List UInt8}
    (accepted : native.accepts pin words bytes = true) :
    ∃ proof trace, native.decode pin bytes = some proof ∧ protocol.commitsTrace pin words proof trace ∧
      trace.tables.map Table.shape = protocol.shape pin ∧
      trace.tables.map (fun table => (table.base, table.extension)) = protocol.programs pin ∧
      SatisfyingTrace trace := by
  obtain ⟨proof, decoder, metadata, pcs, batch⟩ := admission_checks accepted
  obtain ⟨trace, committed⟩ := protocol.soundness.pcsSound pin words proof metadata pcs
  obtain ⟨shape, programs⟩ := protocol.verifierBinding pin words proof trace committed
  obtain ⟨laws, embed, key, labels, zero, faithful, covers, separate, identity⟩ :=
    protocol.soundness.lookupSound pin words proof trace committed batch
  obtain ⟨sentBound, receivedBound, writers⟩ := protocol.preprocessing pin words proof trace committed
  have exactBus := FriLookupBounds.trace_lookup_exact_of_cleared_identity laws embed zero faithful key trace.terms labels
    covers separate identity sentBound receivedBound
  have rows := protocol.soundness.batchSound pin words proof trace committed batch
  exact ⟨proof, trace, decoder, committed, shape, programs,
    fun table present => table_identity_satisfies (rows table present), exactBus, writers⟩

/-- Handoff from the proof-system layer to compiler and settlement
    readout. Public words and table columns belong to the same committed
    trace, and every active lookup reads the shared witness assignment. -/
structure TraceHandoff {Proof F : Type} [Lean.Grind.CommRing F]
    {native : NativeInput Proof} (protocol : Protocol (F := F) native)
    (pin : ArtifactPin) (words : List UInt32) (proof : Proof) (trace : Trace F) where
  committed : protocol.commitsTrace pin words proof trace
  shape : trace.tables.map Table.shape = protocol.shape pin
  programs : trace.tables.map (fun table => (table.base, table.extension)) = protocol.programs pin
  satisfied : SatisfyingTrace trace
  sentBound : total false trace.terms < AirBridge.KOALABEAR_P
  receivedBound : total true trace.terms < AirBridge.KOALABEAR_P
  assignment : FriChildOpeningWitness.Assignment
  connected : ∀ wire coefficients,
    ((wire, coefficients) ∈ expand false trace.terms ∨ (wire, coefficients) ∈ expand true trace.terms) →
    assignment wire = some coefficients

theorem accepted_bytes_supply_trace_handoff {Proof F : Type} [Lean.Grind.CommRing F]
    {native : NativeInput Proof} (protocol : Protocol (F := F) native)
    {pin : ArtifactPin} {words : List UInt32} {bytes : List UInt8}
    (accepted : native.accepts pin words bytes = true) :
    ∃ proof trace, native.decode pin bytes = some proof ∧
      Nonempty (TraceHandoff protocol pin words proof trace) := by
  obtain ⟨proof, trace, decoded, committed, shape, programs, satisfied⟩ :=
    accepted_bytes_satisfy_compiled_trace protocol accepted
  obtain ⟨sent, received, _⟩ := protocol.preprocessing pin words proof trace committed
  obtain ⟨assignment, connected⟩ := FriLookupBounds.exact_trace_bus_recovers_witness
    satisfied.writers satisfied.exactBus
  exact ⟨proof, trace, decoded, ⟨⟨committed, shape, programs, satisfied, sent, received,
    assignment, connected⟩⟩⟩

end FormalCash.PCD.FriAdmission
