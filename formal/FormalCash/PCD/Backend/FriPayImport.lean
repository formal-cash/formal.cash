import FormalCash.PCD.Backend.FriPortableImport

namespace FormalCash.PCD.FriPayImport

open FriPortableImport

structure Usage where
  scalarElements : Nat
  containerEntries : Nat
  deriving DecidableEq, Repr

def Usage.within (usage : Usage) : Bool :=
  usage.scalarElements ≤ 2 ^ 24 && usage.containerEntries ≤ 2 ^ 20

/-- Rust charges the expected statement via its alternate reader and the
    attached statement via its counted vector before decoding the batch. -/
def payStatementUsage : Usage := ⟨2 * 89, 2 * (89 + 1)⟩

structure Cursor where
  remaining : List UInt8
  usage : Usage

def Cursor.append (cursor : Cursor) (suffix : List UInt8) : Cursor :=
  { cursor with remaining := cursor.remaining ++ suffix }

/-- A successful component read consumes a prefix and leaves any appended
    suffix untouched, including when it runs inside a longer artifact. -/
structure Parser (α : Type) where
  read : Cursor → Option (α × Cursor)
  consumes : ∀ {input value rest}, read input = some (value, rest) →
    ∃ encoded, input.remaining = encoded ++ rest.remaining
  preservesSuffix : ∀ {input value rest}, read input = some (value, rest) →
    ∀ suffix, read (input.append suffix) = some (value, rest.append suffix)

instance : Monad Parser where
  pure value := {
    read := fun cursor => some (value, cursor)
    consumes := by
      intro input _ rest parsed
      cases parsed
      exact ⟨[], rfl⟩
    preservesSuffix := by
      intro input _ rest parsed suffix
      cases parsed
      rfl }
  bind p next := {
    read := fun input => do
      let (value, rest) ← p.read input
      (next value).read rest
    consumes := by
      intro input value rest parsed
      cases first : p.read input with
      | none => simp [first] at parsed
      | some result =>
        obtain ⟨head, tail⟩ := result
        simp only [first] at parsed
        change (next head).read tail = some (value, rest) at parsed
        obtain ⟨prefixBytes, headEq⟩ := p.consumes first
        obtain ⟨tailBytes, tailEq⟩ := (next head).consumes parsed
        exact ⟨prefixBytes ++ tailBytes, by rw [headEq, tailEq, List.append_assoc]⟩
    preservesSuffix := by
      intro input value rest parsed suffix
      cases first : p.read input with
      | none => simp [first] at parsed
      | some result =>
        obtain ⟨head, tail⟩ := result
        simp only [first] at parsed
        change (next head).read tail = some (value, rest) at parsed
        rw [p.preservesSuffix first suffix]
        exact (next head).preservesSuffix parsed suffix }

private def reject : Parser α where
  read _ := none
  consumes := by intro _ _ _ parsed; contradiction
  preservesSuffix := by intro _ _ _ parsed; contradiction

private def require (ok : Bool) : Parser Unit :=
  if ok then pure () else reject

private def fixed (n : Nat) (decode : List UInt8 → Option α) : Parser α where
  read input := if (input.remaining.take n).length = n then
    (decode (input.remaining.take n)).map fun value =>
      (value, { input with remaining := input.remaining.drop n })
    else none
  consumes := by
    intro input value rest parsed
    split at parsed
    · cases decoded : decode (input.remaining.take n) with
      | none => simp [decoded] at parsed
      | some data =>
        simp [decoded] at parsed
        rw [← parsed.2]
        exact ⟨input.remaining.take n, (List.take_append_drop n input.remaining).symm⟩
    · contradiction

  preservesSuffix := by
    intro input value rest parsed suffix
    split at parsed
    · rename_i size
      have enough : n ≤ input.remaining.length := by
        simp [List.length_take] at size
        omega
      simp [Cursor.append, List.take_append_of_le_length enough, size,
        List.drop_append_of_le_length enough]
      cases decoded : decode (input.remaining.take n) with
      | none => simp [decoded] at parsed
      | some data =>
        simp [decoded] at parsed
        obtain ⟨rfl, rfl⟩ := parsed
        simp
    · contradiction

private def charge (scalars entries : Nat) : Parser Unit where
  read input :=
    let usage : Usage := ⟨input.usage.scalarElements + scalars, input.usage.containerEntries + entries⟩
    some ((), { input with usage := usage })
  consumes := by
    intro input value rest read
    cases read
    exact ⟨[], rfl⟩

  preservesSuffix := by
    intro input value rest parsed suffix
    cases parsed
    rfl

private def requireRemaining (size : Nat) : Parser Unit where
  read input :=
    if (input.remaining.take size).length = size then some ((), input) else none
  consumes := by
    intro input value rest read
    split at read
    · cases read
      exact ⟨[], rfl⟩
    · contradiction

  preservesSuffix := by
    intro input value rest parsed suffix
    split at parsed
    · rename_i bounded
      have enough : size ≤ input.remaining.length := by
        simp [List.length_take] at bounded
        omega
      cases parsed
      simp [Cursor.append, List.take_append_of_le_length enough, bounded]
    · contradiction

private def byte : Parser UInt8 := fixed 1 List.head?
private def count : Parser Nat := fixed 4 (fun bytes => (word bytes).map UInt32.toNat)
def readScalar : Parser UInt32 := do
  charge 1 0
  fixed 4 fun bytes => do
    let value ← word bytes
    if value.toNat < AirBridge.KOALABEAR_P then some value else none

theorem read_scalar_from_word {input rest : Cursor} {bytes : List UInt8} {word : UInt32}
    (decomposition : input.remaining = bytes ++ rest.remaining) (width : bytes.length = 4)
    (decoded : FriPortableImport.word bytes = some word)
    (canonical : word.toNat < AirBridge.KOALABEAR_P)
    (resources : rest.usage = ⟨input.usage.scalarElements + 1, input.usage.containerEntries⟩) :
    readScalar.read input = some (word, rest) := by
  have head : input.remaining.take 4 = bytes := by
    rw [decomposition, ← width, List.take_append_length]
  have tail : input.remaining.drop 4 = rest.remaining := by
    rw [decomposition, ← width, List.drop_append_length]
  change (if (input.remaining.take 4).length = 4 then
    ((FriPortableImport.word (input.remaining.take 4)).bind fun value =>
      if value.toNat < AirBridge.KOALABEAR_P then some value else none).map fun value =>
      (value, ⟨input.remaining.drop 4, ⟨input.usage.scalarElements + 1, input.usage.containerEntries⟩⟩)
    else none) = some (word, rest)
  rw [head, width, decoded, tail, ← resources]
  simp [canonical]

private def many (read : Parser α) : Nat → Parser (List α)
  | 0 => pure []
  | n + 1 => do
    let head ← read
    let tail ← many read n
    return head :: tail

private def vector (limit minimumItemBytes : Nat) (read : Parser α) : Parser (List α) := do
  let n ← count
  require (n ≤ limit)
  requireRemaining (n * minimumItemBytes)
  charge 0 (n + 1)
  many read n

private def optional (read : Parser α) : Parser (Option α) := do
  match ← byte with
  | 0 => pure none
  | 1 => some <$> read
  | _ => reject

private def roundLimit := 64
private def instancesLimit := 4096
private def queryLimit := 4096
private def widthLimit := 2 ^ 20

private def powerOfTwo (n : Nat) : Bool := n != 0 && n == 2 ^ n.log2
private def digest := many readScalar 8
private def extension := many readScalar 4
private def extensionVector := vector widthLimit 16 extension
private def frontier := vector (2 ^ 20) 32 digest

private def cap : Parser (List (List UInt32)) := do
  let roots ← vector (2 ^ 16) 32 digest
  require (powerOfTwo roots.length)
  return roots

structure OpenedInstance where
  traceLocal : List (List UInt32)
  traceNext : Option (List (List UInt32))
  preprocessedLocal : Option (List (List UInt32))
  preprocessedNext : Option (List (List UInt32))
  quotientChunks : List (List (List UInt32))
  random : Option (List (List UInt32))
  permutationLocal : List (List UInt32)
  permutationNext : List (List UInt32)
  deriving BEq, Repr

private def instanceReads : Parser OpenedInstance := do
  let localValues ← extensionVector
  let nextValues ← optional extensionVector
  let preprocessedLocal ← optional extensionVector
  let preprocessedNext ← optional extensionVector
  require (!preprocessedNext.isSome || preprocessedLocal.isSome)
  let quotientChunks ← vector roundLimit 4 extensionVector
  let random ← optional extensionVector
  let permutationLocal ← extensionVector
  let permutationNext ← extensionVector
  return ⟨localValues, nextValues, preprocessedLocal, preprocessedNext, quotientChunks, random,
    permutationLocal, permutationNext⟩

structure FriBody where
  batchWork : UInt32
  phaseCommitments : List (List (List UInt32))
  phaseWork : List UInt32
  inputOpenings : List (List (List (List UInt32)) × List (List UInt32))
  phaseOpenings : List (List (List (List UInt32)) × List (List UInt32))
  finalPolynomial : List (List UInt32)
  queryWork : UInt32
  deriving BEq, Repr

private def friBody : Parser FriBody := do
  let batchWork ← readScalar
  let commitments ← vector roundLimit 4 cap
  let phaseWork ← vector roundLimit 4 readScalar
  let inputOpenings ← vector instancesLimit 8 do
    let rows ← vector queryLimit 4 (vector instancesLimit 4 (vector widthLimit 4 readScalar))
    return (rows, ← frontier)
  let phaseOpenings ← vector roundLimit 9 do
    let rows ← vector queryLimit 4 extensionVector
    return (rows, ← frontier)
  let finalPolynomial ← extensionVector
  require (powerOfTwo finalPolynomial.length)
  return ⟨batchWork, commitments, phaseWork, inputOpenings, phaseOpenings, finalPolynomial, ← readScalar⟩

structure BatchBody where
  main : List (List UInt32)
  permutation : Option (List (List UInt32))
  quotient : List (List UInt32)
  random : Option (List (List UInt32))
  instances : List OpenedInstance
  fri : FriBody
  lookupTerminals : List (Option (List UInt32))
  degreeBits : List Nat
  lookupWork : Option UInt32
  oodWork : UInt32
  deriving BEq, Repr

/-- Field and container order from the pinned native batch, FRI and Merkle
    readers, including minimum remaining bytes per vector. The reader
    records resource charges independently of semantic acceptance. -/
def batchBody : Parser BatchBody := do
  let main ← cap
  let permutation ← optional cap
  let quotient ← cap
  let random ← optional cap
  let instances ← vector instancesLimit 4 instanceReads
  let fri ← friBody
  let terminals ← vector instancesLimit 1 (optional extension)
  let degreeBits ← vector instancesLimit 4 do
    let degree ← count
    require (degree ≤ 32)
    return degree
  require (instances.length == terminals.length && instances.length == degreeBits.length)
  let lookupWork ← optional readScalar
  return ⟨main, permutation, quotient, random, instances, fri, terminals, degreeBits, lookupWork, ← readScalar⟩

/-- The typed body reader leaves the same unread suffix even inside a
    larger stream. Wire resource charges are independent of that suffix. -/
theorem batch_read_preserves_suffix {input rest : Cursor} {body : BatchBody}
    (read : batchBody.read input = some (body, rest)) (suffix : List UInt8) :
    batchBody.read (input.append suffix) = some (body, rest.append suffix) :=
  batchBody.preservesSuffix read suffix

def decodeBatchBodyWithUsage (bytes : List UInt8) : Option (BatchBody × Usage) := do
  let (body, rest) ← batchBody.read ⟨bytes, payStatementUsage⟩
  if rest.remaining.isEmpty && rest.usage.within then some (body, rest.usage) else none

def decodeBatchBody (bytes : List UInt8) : Option BatchBody := do
  let (body, rest) ← batchBody.read ⟨bytes, payStatementUsage⟩
  if rest.remaining.isEmpty then some body else none

theorem batch_read_checks_wire_budget {bytes : List UInt8} {batch : BatchBody} {usage : Usage}
    (decoded : decodeBatchBodyWithUsage bytes = some (batch, usage)) :
    usage.scalarElements ≤ 2 ^ 24 ∧ usage.containerEntries ≤ 2 ^ 20 ∧
      batchBody.read ⟨bytes, payStatementUsage⟩ = some (batch, ⟨[], usage⟩) := by
  unfold decodeBatchBodyWithUsage at decoded
  cases parsed : batchBody.read ⟨bytes, payStatementUsage⟩ with
  | none => simp [parsed] at decoded
  | some result =>
    obtain ⟨value, rest⟩ := result
    obtain ⟨remaining, actual⟩ := rest
    cases remaining with
    | cons b more => simp [parsed] at decoded
    | nil =>
      simp [parsed, Usage.within] at decoded
      obtain ⟨bounds, rfl, rfl⟩ := decoded
      exact ⟨bounds.1, bounds.2, rfl⟩

/-- Resource admission refines the semantic body decoder. The checked
    Pay statement theorem only uses the semantic result. -/
theorem decoded_batch_has_wire_budget {bytes : List UInt8} {batch : BatchBody} {usage : Usage}
    (decoded : decodeBatchBodyWithUsage bytes = some (batch, usage)) :
    decodeBatchBody bytes = some batch ∧
      usage.scalarElements ≤ 2 ^ 24 ∧ usage.containerEntries ≤ 2 ^ 20 := by
  obtain ⟨scalars, entries, body⟩ := batch_read_checks_wire_budget decoded
  exact ⟨by simp [decodeBatchBody, body], scalars, entries⟩

def decodePay (bytes : List UInt8) : Option (List UInt32 × BatchBody) := do
  let body ← openFrame 2 proofLimit bytes
  let read ← readProofPrefix 89 body
  let batch ← decodeBatchBody read.remainder
  return (read.words, batch)

theorem parsed_pay_consumes_body {bytes : List UInt8} {words : List UInt32} {batch : BatchBody}
    (decoded : decodePay bytes = some (words, batch)) :
    words.length = 89 ∧ ∃ payload,
      bytes = expectedProofPrefix bytes.length words ++ payload ∧
        ∃ usage, batchBody.read ⟨payload, payStatementUsage⟩ = some (batch, ⟨[], usage⟩) := by
  unfold decodePay at decoded
  cases frame : openFrame 2 proofLimit bytes with
  | none => simp [frame] at decoded
  | some opened =>
    cases prefixRead : readProofPrefix 89 opened with
    | none => simp [frame, prefixRead] at decoded
    | some read =>
      cases batchRead : decodeBatchBody read.remainder with
      | none => simp [frame, prefixRead, batchRead] at decoded
      | some value =>
        simp [frame, prefixRead, batchRead] at decoded
        obtain ⟨rfl, rfl⟩ := decoded
        have width := (read_proof_prefix_binds_statement prefixRead).1
        have sized : readProofPrefix read.words.length opened = some read := by
          simpa only [width] using prefixRead
        refine ⟨width, read.remainder,
          admitted_proof_contains_expected_statement frame sized rfl, ?_⟩
        unfold decodeBatchBody at batchRead
        cases parsed : batchBody.read ⟨read.remainder, payStatementUsage⟩ with
        | none => simp [parsed] at batchRead
        | some result =>
          obtain ⟨body, cursor⟩ := result
          obtain ⟨remaining, usage⟩ := cursor
          cases remaining with
          | cons head tail => simp [parsed] at batchRead
          | nil =>
            simp [parsed] at batchRead
            subst body
            exact ⟨usage, rfl⟩

/-- Verified admission shares the structural batch decoder with the
    standalone wire reader. Its callback interprets the typed body under
    the approved key and checks the selected public words. -/
def checkedPayImport {Key : Type} (decodeVerifier : List UInt8 → Option Key)
    (verify : Key → List UInt32 → BatchBody → Bool) (approved provided : List UInt8)
    (statement : List UInt32) (bytes : List UInt8) : Option (Key × BatchBody) :=
  if statement.length = 89 then
    checkedImport decodeVerifier (fun key words payload => do
      let batch ← decodeBatchBody payload
      if verify key words batch then some batch else none)
      approved provided statement bytes
  else none

theorem checked_pay_import_binds_decoded_batch {Key : Type}
    {decodeVerifier : List UInt8 → Option Key} {verify : Key → List UInt32 → BatchBody → Bool}
    {approved provided bytes : List UInt8} {statement : List UInt32} {key : Key} {batch : BatchBody}
    (admitted : checkedPayImport decodeVerifier verify approved provided statement bytes = some (key, batch)) :
    approved = provided ∧ decodeVerifier approved = some key ∧
      decodePay bytes = some (statement, batch) ∧ verify key statement batch = true := by
  unfold checkedPayImport at admitted
  split at admitted
  · rename_i width
    obtain ⟨same, decodedKey, body, read, frame, parsed, words, checked⟩ :=
      checked_import_binds_exact_inputs admitted
    cases decodedBody : decodeBatchBody read.remainder with
    | none => simp [decodedBody] at checked
    | some decodedBatch =>
      simp only [decodedBody, Option.bind_eq_bind, Option.bind_some] at checked
      split at checked
      · rename_i verified
        cases checked
        rw [width] at parsed
        exact ⟨same, decodedKey, by simp [decodePay, frame, parsed, words, decodedBody], verified⟩
      · contradiction
  · contradiction

end FormalCash.PCD.FriPayImport
