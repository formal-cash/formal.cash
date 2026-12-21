import FormalCash.PCD.Backend.FriRustBatchReader
import FormalCash.PCD.Backend.FriPayVerifierBinding

namespace FormalCash.PCD.FriRustPayImport

open FriPayImport FriPortableImport FriRustBatchReader FriPayVerifierBinding
open FriAdmission (statementBytes)

/-- The positional reader starts in the original proof body, after the
    protocol revision, attached count and 89 attached field elements. -/
def batchStart (body : List UInt8) : Position :=
  ⟨body, 2 + 4 + 89 * 4, payStatementUsage⟩

private theorem statement_bytes_length (words : List UInt32) :
    (statementBytes words).length = words.length * 4 := by
  induction words with
  | nil => rfl
  | cons head tail ih =>
    simp only [statementBytes, List.flatMap_cons, List.length_append, List.length_cons] at *
    change 4 + (tail.flatMap u32LeBytes).length = (tail.length + 1) * 4
    rw [ih]
    omega

theorem pay_batch_starts_at_attached_suffix {body : List UInt8} {attached : PrefixRead}
    (read : readProofPrefix 89 body = some attached) :
    (batchStart body).suffix = ⟨attached.remainder, payStatementUsage⟩ := by
  obtain ⟨width, split⟩ := read_proof_prefix_binds_statement read
  have headerLength :
      ([1, 0] ++ u32LeBytes (UInt32.ofNat 89) ++ statementBytes attached.words).length =
        2 + 4 + 89 * 4 := by
    simp [statement_bytes_length, u32LeBytes, width]
  unfold batchStart Position.suffix
  rw [split, ← headerLength, List.drop_left]

structure DecodedPay where
  key : Key
  words : List UInt32
  batch : BatchBody

/-- Deterministic source model of the pinned, provisioned first Pay import.
    The attached equality reflects the Statement check in
    `CircuitVerifier::verify`. The model stops at typed admission and
    does not interpret the subsequent batch-STARK acceptance. -/
def decodeApprovedPay (provided : List UInt8) (expected : List UInt32)
    (proof : List UInt8) : Option DecodedPay := do
  let key ← decodeFirstPay provided
  let body ← openFrame 2 proofLimit proof
  let attached ← readProofPrefix key.descriptor.statementWidth body
  if attached.words != expected then return ← none
  let (batch, next) ← readBatchProof.run (batchStart body)
  if !next.suffix.remaining.isEmpty then return ← none
  return ⟨key, attached.words, batch⟩

/-- The archive decoder consumes exactly the contents of a proof frame.
    A body read from a larger input still leaves that input's suffix
    untouched, with the identical typed value and wire usage. -/
theorem decoded_pay_refines_reader {provided proof : List UInt8} {expected : List UInt32}
    {decoded : DecodedPay} (opened : decodeApprovedPay provided expected proof = some decoded) :
    provided = firstPayApproved.bytes ∧
    decodeFirstPay provided = some decoded.key ∧ decoded.key.pin = firstPayPin ∧
    decoded.key.pin ∈ firstPayRegistry ∧ decoded.words = expected ∧
    ∃ payload usage,
      proof = expectedProofPrefix proof.length decoded.words ++ payload ∧
      decodePay proof = some (decoded.words, decoded.batch) ∧
      ∀ suffix, batchBody.read ⟨payload ++ suffix, payStatementUsage⟩ =
        some (decoded.batch, ⟨suffix, usage⟩) := by
  unfold decodeApprovedPay at opened
  cases loaded : decodeFirstPay provided with
  | none => simp [loaded] at opened
  | some key =>
    obtain ⟨approved, pin, registered, _⟩ := first_pay_verifier_binds_registry loaded
    have width : key.descriptor.statementWidth = 89 := by
      rw [approved, first_pay_verifier_reconstructs] at loaded
      cases loaded
      rfl
    cases frame : openFrame 2 proofLimit proof with
    | none => simp [loaded, frame] at opened
    | some body =>
      cases parsed : readProofPrefix 89 body with
      | none => simp [loaded, frame, width, parsed] at opened
      | some attached =>
        simp only [loaded, frame, width, parsed, Option.bind_eq_bind, Option.bind_some] at opened
        split at opened
        · simp at opened
        · rename_i agrees
          have words : attached.words = expected := by simpa using agrees
          cases read : readBatchProof.run (batchStart body) with
          | none => simp [read] at opened
          | some output =>
            obtain ⟨batch, next⟩ := output
            simp only [read, Option.bind_some] at opened
            split at opened
            · simp at opened
            · rename_i finished
              cases opened
              have empty : next.suffix.remaining = [] := by simpa using finished
              have exactRead := read_batch_proof_refines read
              rw [pay_batch_starts_at_attached_suffix parsed] at exactRead
              have cursor : next.suffix = ⟨[], next.usage⟩ := by
                change Cursor.mk (next.bytes.drop next.index) next.usage = _
                rw [show next.bytes.drop next.index = [] from empty]
              rw [cursor] at exactRead
              have wordCount := (read_proof_prefix_binds_statement parsed).1
              have sized : readProofPrefix attached.words.length body = some attached := by
                simpa only [wordCount] using parsed
              refine ⟨approved, rfl, pin, registered, words, attached.remainder, next.usage,
                admitted_proof_contains_expected_statement frame sized rfl, ?_, ?_⟩
              · simp [decodePay, frame, parsed, decodeBatchBody, exactRead]
              · intro suffix
                simpa [Cursor.append] using batch_read_preserves_suffix exactRead suffix

set_option maxRecDepth 4096 in
/-- The structural result supplies the admission input without a
    second batch decode hypothesis. The checked verifier step remains
    indexed by the same reconstructed key, statement and batch. -/
theorem decoded_pay_supplies_checked_import {provided proof : List UInt8} {expected : List UInt32}
    {verify : Key → List UInt32 → BatchBody → Bool} {decoded : DecodedPay}
    (opened : decodeApprovedPay provided expected proof = some decoded)
    (verified : verify decoded.key decoded.words decoded.batch = true) :
    checkedPayImport decodeFirstPay verify firstPayApproved.bytes provided expected proof =
      some (decoded.key, decoded.batch) := by
  obtain ⟨approved, decodedKey, _, _, publicWords, _, _, _, reader, _⟩ :=
    decoded_pay_refines_reader opened
  have verifierFrame : ∃ body, openFrame 1 verifierLimit provided = some body := by
    rw [approved]
    exact ⟨_, rfl⟩
  obtain ⟨body, frame⟩ := verifierFrame
  have supplied : verify decoded.key expected decoded.batch = true := publicWords ▸ verified
  rw [publicWords] at reader
  unfold decodePay at reader
  cases framed : openFrame 2 proofLimit proof with
  | none => simp [framed] at reader
  | some openedBody =>
    cases parsed : readProofPrefix 89 openedBody with
    | none => simp [framed, parsed] at reader
    | some attached =>
      cases decodedBody : decodeBatchBody attached.remainder with
      | none => simp [framed, parsed, decodedBody] at reader
      | some batch =>
        simp only [framed, parsed, decodedBody, Option.bind_eq_bind, Option.bind_some] at reader
        injection reader with pair
        have same : attached.words = expected := congrArg Prod.fst pair
        have wb : batch = decoded.batch := congrArg Prod.snd pair
        subst expected
        subst batch
        have width : decoded.words.length = 89 := same ▸ (read_proof_prefix_binds_statement parsed).1
        simp [checkedPayImport, checkedImport, width, ← approved, frame, decodedKey,
          framed, parsed, decodedBody, same, supplied]

end FormalCash.PCD.FriRustPayImport
