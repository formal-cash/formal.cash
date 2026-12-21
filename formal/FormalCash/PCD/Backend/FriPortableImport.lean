import FormalCash.PCD.Backend.FriAdmission

namespace FormalCash.PCD.FriPortableImport

open Fri (ArtifactPin)
open FriAdmission (NativeInput statementBytes)
open FriWrappers (ClaimWords)

def preamble (kind : UInt8) : List UInt8 :=
  [80, 51, 82, 67, 65, 82, 84, 0, 2, 0, kind, 3, 1]

def verifierLimit : Nat := 16 * 2 ^ 20
def proofLimit : Nat := 64 * 2 ^ 20

def frameHeader (kind : UInt8) (bodyLength : Nat) : List UInt8 :=
  preamble kind ++ u32LeBytes (UInt32.ofNat bodyLength)

theorem frame_header_length (kind : UInt8) (length : Nat) :
    (frameHeader kind length).length = 17 := rfl

/-- Envelope check for the pinned binary KoalaBear FRI suite. The body
    length is recovered from the actual input length and compared bytewise
    with the encoded length, so consumption is exact. -/
def openFrame (kind : UInt8) (limit : Nat) (bytes : List UInt8) : Option (List UInt8) :=
  if 17 ≤ bytes.length ∧ bytes.length ≤ limit ∧
      bytes.take 17 = frameHeader kind (bytes.length - 17) then some (bytes.drop 17)
  else none

theorem opened_frame_binds_header {kind : UInt8} {limit : Nat} {bytes body : List UInt8}
    (opened : openFrame kind limit bytes = some body) :
    bytes = frameHeader kind body.length ++ body ∧ bytes.length ≤ limit := by
  unfold openFrame at opened
  split at opened
  · rename_i checked
    cases opened
    have split := List.take_append_drop 17 bytes
    rw [checked.2.2] at split
    exact ⟨by simpa only [List.length_drop] using split.symm, checked.2.1⟩
  · contradiction

private theorem decode_word_bytes (a b c d : UInt8) :
    u32LeBytes (Spec.decodeU32Le a b c d) = [a, b, c, d] := by
  unfold u32LeBytes Spec.decodeU32Le
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have value : (UInt32.ofNat (a.toNat + b.toNat * 256 + c.toNat * 65536 +
        d.toNat * 16777216)).toNat =
      a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216 := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [value]
  have byte (original : UInt8) (n : Nat) (eq : n = original.toNat) :
      UInt8.ofNat n = original := by rw [eq, UInt8.ofNat_toNat]
  simp only [List.cons.injEq, and_true]
  exact ⟨byte a _ (by omega), byte b _ (by omega), byte c _ (by omega), byte d _ (by omega)⟩

def word (bytes : List UInt8) : Option UInt32 :=
  match bytes with
  | [a,b,c,d] => some (Spec.decodeU32Le a b c d)
  | _ => none

theorem read_word_exact {bytes : List UInt8} {value : UInt32}
    (read : word bytes = some value) : u32LeBytes value = bytes := by
  unfold word at read
  split at read
  · cases read
    exact decode_word_bytes _ _ _ _
  · contradiction

def statementWords : List UInt8 → Option (List UInt32)
  | [] => some []
  | a :: b :: c :: d :: rest => do
    let value := Spec.decodeU32Le a b c d
    if value.toNat < AirBridge.KOALABEAR_P then
      return value :: (← statementWords rest)
    else none
  | _ => none

theorem statement_words_roundtrip {bytes : List UInt8} {words : List UInt32}
    (read : statementWords bytes = some words) : statementBytes words = bytes := by
  induction bytes using statementWords.induct generalizing words with
  | case1 =>
    simp [statementWords] at read
    subst words
    rfl
  | case2 a b c d rest _ canonical ih =>
    change (Spec.decodeU32Le a b c d).toNat < AirBridge.KOALABEAR_P at canonical
    cases tail : statementWords rest with
    | none => simp [statementWords, canonical, tail] at read
    | some suffix =>
      simp [statementWords, canonical, tail] at read
      subst words
      change u32LeBytes (Spec.decodeU32Le a b c d) ++ statementBytes suffix = _
      rw [decode_word_bytes, ih tail]
      rfl
  | case3 a b c d rest _ noncanonical =>
    change ¬(Spec.decodeU32Le a b c d).toNat < AirBridge.KOALABEAR_P at noncanonical
    simp [statementWords, noncanonical] at read
  | case4 bytes notEmpty notQuad =>
    unfold statementWords at read
    split at read <;> first | contradiction | exact (notQuad _ _ _ _ _ rfl).elim

structure PrefixRead where
  words : List UInt32
  remainder : List UInt8

/-- The current protocol revision has an attached statement count followed
    by that many canonical field words. The rest is the native batch proof. -/
def readProofPrefix (width : Nat) (body : List UInt8) : Option PrefixRead := do
  let 1 :: 0 :: tail := body | none
  let count ← word (tail.take 4)
  if count.toNat != width then return ← none
  let words ← statementWords ((tail.drop 4).take (width * 4))
  if words.length != width then return ← none
  return ⟨words, (tail.drop 4).drop (width * 4)⟩

def expectedProofPrefix (length : Nat) (words : List UInt32) : List UInt8 :=
  frameHeader 2 (length - 17) ++ [1, 0] ++ u32LeBytes (UInt32.ofNat words.length) ++ statementBytes words

theorem read_proof_prefix_binds_statement {width : Nat} {body : List UInt8} {read : PrefixRead}
    (decoded : readProofPrefix width body = some read) :
    read.words.length = width ∧
      body = [1,0] ++ u32LeBytes (UInt32.ofNat width) ++ statementBytes read.words ++ read.remainder := by
  unfold readProofPrefix at decoded
  split at decoded
  · next tail =>
    simp only [Option.bind_eq_bind] at decoded
    cases countWord : word (tail.take 4) with
    | none => simp [countWord] at decoded
    | some count =>
      simp only [countWord, Option.bind_some] at decoded
      split at decoded
      · simp at decoded
      · rename_i checkCount
        have countEq : count.toNat = width := by simpa using checkCount
        cases statement : statementWords ((tail.drop 4).take (width * 4)) with
        | none => simp [statement] at decoded
        | some words =>
          simp only [statement, Option.bind_some] at decoded
          split at decoded
          · simp at decoded
          · rename_i checkWidth
            have wordCount : words.length = width := by simpa using checkWidth
            cases decoded
            refine ⟨wordCount, ?_⟩
            rw [← countEq, UInt32.ofNat_toNat, countEq, read_word_exact countWord,
              statement_words_roundtrip statement]
            simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
            rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · contradiction

/-- The checked public part of a typed import. The callback represents
    decoding and verifying the remaining native batch proof under the
    selected key. -/
def checkedImport {Key Proof : Type} (decodeVerifier : List UInt8 → Option Key)
    (decodeBatch : Key → List UInt32 → List UInt8 → Option Proof)
    (approved provided : List UInt8) (statement : List UInt32) (proofBytes : List UInt8) :
    Option (Key × Proof) := do
  if approved != provided then return ← none
  let _ ← openFrame 1 verifierLimit provided
  let key ← decodeVerifier provided
  let body ← openFrame 2 proofLimit proofBytes
  let read ← readProofPrefix statement.length body
  if read.words != statement then return ← none
  let proof ← decodeBatch key statement read.remainder
  return (key, proof)

theorem checked_import_binds_exact_inputs {Key Proof : Type}
    {decodeVerifier : List UInt8 → Option Key}
    {decodeBatch : Key → List UInt32 → List UInt8 → Option Proof}
    {approved provided bytes : List UInt8} {statement : List UInt32} {key : Key} {proof : Proof}
    (accepted : checkedImport decodeVerifier decodeBatch approved provided statement bytes = some (key, proof)) :
    approved = provided ∧ decodeVerifier approved = some key ∧
    ∃ body read, openFrame 2 proofLimit bytes = some body ∧
      readProofPrefix statement.length body = some read ∧
      read.words = statement ∧ decodeBatch key statement read.remainder = some proof := by
  unfold checkedImport at accepted
  split at accepted
  · simp at accepted
  · rename_i chosen
    have same : approved = provided := by simpa using chosen
    rw [← same] at accepted
    cases frame : openFrame 1 verifierLimit approved with
    | none => simp [frame] at accepted
    | some _ =>
      cases decoded : decodeVerifier approved with
      | none => simp [frame, decoded] at accepted
      | some decodedKey =>
        cases outer : openFrame 2 proofLimit bytes with
        | none => simp [frame, decoded, outer] at accepted
        | some body =>
          cases inner : readProofPrefix statement.length body with
          | none => simp [frame, decoded, outer, inner] at accepted
          | some read =>
            simp only [Option.bind_eq_bind, frame, decoded, outer, inner, Option.bind_some] at accepted
            split at accepted
            · simp at accepted
            · rename_i checked
              have words : read.words = statement := by simpa using checked
              cases verified : decodeBatch decodedKey statement read.remainder with
              | none => simp [verified] at accepted
              | some decodedProof =>
                simp [verified] at accepted
                obtain ⟨rfl, rfl⟩ := accepted
                exact ⟨same, rfl, body, read, rfl, inner, words, verified⟩

theorem admitted_proof_contains_expected_statement {bytes body : List UInt8} {read : PrefixRead}
    {statement : List UInt32}
    (framed : openFrame 2 proofLimit bytes = some body)
    (decoded : readProofPrefix statement.length body = some read) (same : read.words = statement) :
    bytes = expectedProofPrefix bytes.length statement ++ read.remainder := by
  obtain ⟨framing, _⟩ := opened_frame_binds_header framed
  have length : body.length = bytes.length - 17 := by
    have size := congrArg List.length framing
    simp only [List.length_append, frame_header_length] at size
    omega
  calc
    bytes = frameHeader 2 body.length ++ body := framing
    _ = expectedProofPrefix bytes.length statement ++ read.remainder := by
      rw [length, (read_proof_prefix_binds_statement decoded).2, same]
      simp only [expectedProofPrefix, List.append_assoc]

/-- The native verifier's checks are run on the very proof returned by
    the body reader and on the Statement vector selected by the import. -/
def verifyBody {Key Proof : Type} (native : NativeInput Proof)
    (pinOf : Key → ArtifactPin) (readBatch : Key → List UInt8 → Option Proof)
    (key : Key) (statement : List UInt32) (payload : List UInt8) : Option Proof := do
  let proof ← readBatch key payload
  if native.metadata (pinOf key) statement proof && native.pcs (pinOf key) statement proof &&
      native.batch (pinOf key) statement proof then some proof else none

/-- The concrete frame parser hands the exact remaining bytes to the
    native body reader. The codec seam is equality of that native reader
    with the decoder exposed by the proof-system interface. -/
theorem portable_import_refines_native_admission {Key Proof : Type}
    (native : NativeInput Proof) (pinOf : Key → ArtifactPin)
    (decodeVerifier : List UInt8 → Option Key) (readBatch : Key → List UInt8 → Option Proof)
    {approved provided bytes : List UInt8} {statement : List UInt32}
    {approvedPin : ArtifactPin} {key : Key} {proof : Proof}
    (keyBinding : ∀ loaded, decodeVerifier approved = some loaded → pinOf loaded = approvedPin)
    (decoderBinding : ∀ body read, openFrame 2 proofLimit bytes = some body →
      readProofPrefix statement.length body = some read → read.words = statement →
      native.decode approvedPin bytes = readBatch key read.remainder)
    (accepted : checkedImport decodeVerifier (verifyBody native pinOf readBatch)
      approved provided statement bytes = some (key, proof)) :
    approved = provided ∧ native.decode approvedPin bytes = some proof ∧
      native.accepts approvedPin statement bytes = true ∧
      ∃ tail, bytes = expectedProofPrefix bytes.length statement ++ tail := by
  obtain ⟨identity, loaded, body, read, framed, decoded, words, verified⟩ :=
    checked_import_binds_exact_inputs accepted
  have sameKey := keyBinding key loaded
  have binding := decoderBinding body read framed decoded words
  unfold verifyBody at verified
  cases payload : readBatch key read.remainder with
  | none => simp [payload] at verified
  | some parsed =>
    simp only [Option.bind_eq_bind, payload, Option.bind_some] at verified
    split at verified
    · rename_i checks
      have parsedEq := Option.some.inj verified
      subst proof
      rw [sameKey] at checks
      refine ⟨identity, binding.trans payload, ?_, read.remainder,
        admitted_proof_contains_expected_statement framed decoded words⟩
      have decodedProof := binding.trans payload
      simp only [NativeInput.accepts, decodedProof, Option.map_some, Option.getD_some, checks]
    · contradiction

/-- Under the native proof-system premises, the trace belongs to the exact
    batch object returned by the admitted portable frame. -/
theorem portable_import_recovers_compiled_trace {Key Proof F : Type} [Lean.Grind.CommRing F]
    (native : NativeInput Proof) (protocol : FriAdmission.Protocol (F := F) native)
    (pinOf : Key → ArtifactPin) (decodeVerifier : List UInt8 → Option Key)
    (readBatch : Key → List UInt8 → Option Proof)
    {approved provided bytes : List UInt8} {statement : List UInt32}
    {approvedPin : ArtifactPin} {key : Key} {proof : Proof}
    (keyBinding : ∀ loaded, decodeVerifier approved = some loaded → pinOf loaded = approvedPin)
    (decoderBinding : ∀ body read, openFrame 2 proofLimit bytes = some body →
      readProofPrefix statement.length body = some read → read.words = statement →
      native.decode approvedPin bytes = readBatch key read.remainder)
    (accepted : checkedImport decodeVerifier (verifyBody native pinOf readBatch)
      approved provided statement bytes = some (key, proof)) :
    ∃ trace, protocol.commitsTrace approvedPin statement proof trace ∧
      FriAdmission.SatisfyingTrace trace := by
  obtain ⟨_, decoded, verified, _⟩ :=
    portable_import_refines_native_admission native pinOf decodeVerifier readBatch
      keyBinding decoderBinding accepted
  obtain ⟨recovered, trace, same, committed, _, _, satisfied⟩ :=
    FriAdmission.accepted_bytes_satisfy_compiled_trace protocol verified
  rw [decoded] at same
  cases same
  exact ⟨trace, committed, satisfied⟩

end FormalCash.PCD.FriPortableImport
