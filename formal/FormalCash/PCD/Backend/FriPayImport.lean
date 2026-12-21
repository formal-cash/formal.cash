import FormalCash.PCD.Backend.FriPortableImport

namespace FormalCash.PCD.FriPayImport

open FriPortableImport

/-- Zhabu Hydrogen's PrimeFriWire consumption discipline, specialized to
    typed values and the portable artifact's fixed little-endian counts. -/
structure Parser (α : Type) where
  run : List UInt8 → Option (α × List UInt8)
  consumes : ∀ {bytes value rest}, run bytes = some (value, rest) →
    ∃ encoded, bytes = encoded ++ rest

instance : Monad Parser where
  pure value := ⟨fun bytes => some (value, bytes), by
    intro bytes _ rest read
    cases read
    exact ⟨[], rfl⟩⟩
  bind p next := ⟨fun bytes => do
    let (value, rest) ← p.run bytes
    (next value).run rest, by
      intro bytes value rest read
      cases first : p.run bytes with
      | none => simp [first] at read
      | some result =>
        obtain ⟨head, tail⟩ := result
        simp only [first] at read
        change (next head).run tail = some (value, rest) at read
        obtain ⟨prefixBytes, headEq⟩ := p.consumes first
        obtain ⟨tailBytes, tailEq⟩ := (next head).consumes read
        exact ⟨prefixBytes ++ tailBytes, by rw [headEq, tailEq, List.append_assoc]⟩⟩

private def reject : Parser α :=
  ⟨fun _ => none, by intro _ _ _ read; contradiction⟩

private def require (ok : Bool) : Parser Unit :=
  if ok then pure () else reject

private def fixed (n : Nat) (decode : List UInt8 → Option α) : Parser α where
  run bytes := if (bytes.take n).length = n then
    (decode (bytes.take n)).map fun value => (value, bytes.drop n)
    else none
  consumes := by
    intro bytes value rest read
    split at read
    · cases decoded : decode (bytes.take n) with
      | none => simp [decoded] at read
      | some data =>
        simp [decoded] at read
        exact ⟨bytes.take n, by rw [← read.2, List.take_append_drop]⟩
    · contradiction

private def byte : Parser UInt8 := fixed 1 List.head?
private def count : Parser Nat := fixed 4 (fun bytes => (word bytes).map UInt32.toNat)
private def scalar : Parser UInt32 := fixed 4 fun bytes => do
  let value ← word bytes
  if value.toNat < AirBridge.KOALABEAR_P then some value else none

private def many (read : Parser α) : Nat → Parser (List α)
  | 0 => pure []
  | n + 1 => do
    let head ← read
    let tail ← many read n
    return head :: tail

private def vector (limit : Nat) (read : Parser α) : Parser (List α) := do
  let n ← count
  require (n ≤ limit)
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
private def digest := many scalar 8
private def extension := many scalar 4
private def extensionVector := vector widthLimit extension
private def frontier := vector (2 ^ 20) digest

private def cap : Parser (List (List UInt32)) := do
  let roots ← vector (2 ^ 16) digest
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
  let quotientChunks ← vector roundLimit extensionVector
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
  let batchWork ← scalar
  let commitments ← vector roundLimit cap
  let phaseWork ← vector roundLimit scalar
  let inputOpenings ← vector instancesLimit do
    let rows ← vector queryLimit (vector instancesLimit (vector widthLimit scalar))
    return (rows, ← frontier)
  let phaseOpenings ← vector roundLimit do
    let rows ← vector queryLimit extensionVector
    return (rows, ← frontier)
  let finalPolynomial ← extensionVector
  require (powerOfTwo finalPolynomial.length)
  return ⟨batchWork, commitments, phaseWork, inputOpenings, phaseOpenings, finalPolynomial, ← scalar⟩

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
    readers. Aggregate resource accounting remains a Rust obligation. -/
def batchBody : Parser BatchBody := do
  let main ← cap
  let permutation ← optional cap
  let quotient ← cap
  let random ← optional cap
  let instances ← vector instancesLimit instanceReads
  let fri ← friBody
  let terminals ← vector instancesLimit (optional extension)
  let degreeBits ← vector instancesLimit do
    let degree ← count
    require (degree ≤ 32)
    return degree
  require (instances.length == terminals.length && instances.length == degreeBits.length)
  let lookupWork ← optional scalar
  return ⟨main, permutation, quotient, random, instances, fri, terminals, degreeBits, lookupWork, ← scalar⟩

def decodeBatchBody (bytes : List UInt8) : Option BatchBody := do
  let (body, []) ← batchBody.run bytes | none
  return body

def decodePay (bytes : List UInt8) : Option (List UInt32 × BatchBody) := do
  let body ← openFrame 2 proofLimit bytes
  let read ← readProofPrefix 89 body
  let batch ← decodeBatchBody read.remainder
  return (read.words, batch)

theorem parsed_pay_consumes_body {bytes : List UInt8} {words : List UInt32} {batch : BatchBody}
    (decoded : decodePay bytes = some (words, batch)) :
    words.length = 89 ∧ ∃ payload,
      bytes = expectedProofPrefix bytes.length words ++ payload ∧ batchBody.run payload = some (batch, []) := by
  unfold decodePay at decoded
  cases frame : openFrame 2 proofLimit bytes with
  | none => simp [frame] at decoded
  | some opened =>
    cases prefixRead : readProofPrefix 89 opened with
    | none => simp [frame, prefixRead] at decoded
    | some read =>
      cases batchRead : batchBody.run read.remainder with
      | none => simp [frame, prefixRead, decodeBatchBody, batchRead] at decoded
      | some result =>
        obtain ⟨value, tail⟩ := result
        cases tail with
        | cons head tail => simp [frame, prefixRead, decodeBatchBody, batchRead] at decoded
        | nil =>
          simp [frame, prefixRead, decodeBatchBody, batchRead] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          have width := (read_proof_prefix_binds_statement prefixRead).1
          have sized : readProofPrefix read.words.length opened = some read := by simpa only [width] using prefixRead
          exact ⟨width, read.remainder,
            admitted_proof_contains_expected_statement frame sized rfl, batchRead⟩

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
