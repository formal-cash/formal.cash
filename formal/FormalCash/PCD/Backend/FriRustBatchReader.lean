import FormalCash.PCD.Backend.FriPayImport

namespace FormalCash.PCD.FriRustBatchReader

open FriPayImport

/-- Source model for the pinned Rust Reader cursor on a 64-bit target.
    The archive buffer is shared. A successful read advances the index. -/
structure Position where
  bytes : List UInt8
  index : Nat
  usage : Usage

def Position.suffix (input : Position) : Cursor :=
  ⟨input.bytes.drop input.index, input.usage⟩

def readBytes (input : Position) (count : Nat) : Option (List UInt8 × Position) :=
  let next := input.index + count
  if next < 2 ^ 64 ∧ next ≤ input.bytes.length then
    some ((input.bytes.drop input.index).take count, { input with index := next })
  else none

def readU32 (input : Position) : Option (UInt32 × Position) := do
  let (bytes, next) ← readBytes input 4
  let word ← FriPortableImport.word bytes
  return (word, next)

def readKoalaBear (input : Position) : Option (UInt32 × Position) := do
  let charged := { input with usage.scalarElements := input.usage.scalarElements + 1 }
  if charged.usage.scalarElements > 2 ^ 24 then return ← none
  let (word, next) ← readU32 charged
  if word.toNat < AirBridge.KOALABEAR_P then some (word, next) else none

theorem position_read_preserves_suffix {input next : Position} {bytes : List UInt8} {count : Nat}
    (read : readBytes input count = some (bytes, next)) :
    bytes.length = count ∧ input.suffix.remaining = bytes ++ next.suffix.remaining ∧
      next.usage = input.usage := by
  unfold readBytes at read
  dsimp only at read
  split at read
  · rename_i valid
    cases read
    have enough : count ≤ (input.bytes.drop input.index).length := by
      simpa only [List.length_drop] using (show count ≤ input.bytes.length - input.index by omega)
    refine ⟨by rw [List.length_take, Nat.min_eq_left enough], ?_, rfl⟩
    simp only [Position.suffix, ← List.drop_drop, List.take_append_drop]
  · contradiction

theorem position_koalabear_read_refines {input next : Position} {word : UInt32}
    (read : readKoalaBear input = some (word, next)) :
    readScalar.read input.suffix = some (word, next.suffix) := by
  unfold readKoalaBear at read
  let charged : Position := { input with usage.scalarElements := input.usage.scalarElements + 1 }
  change (if charged.usage.scalarElements > 2 ^ 24 then none else _) = _ at read
  split at read
  · contradiction
  · rename_i bounded
    cases u32Read : readU32 charged with
    | none => simp [charged, u32Read] at read
    | some result =>
      obtain ⟨value, pos⟩ := result
      change (readU32 charged >>= fun (value, pos) =>
        if value.toNat < AirBridge.KOALABEAR_P then some (value, pos) else none) = _ at read
      simp only [u32Read] at read
      change (if value.toNat < AirBridge.KOALABEAR_P then some (value, pos) else none) = _ at read
      split at read
      · rename_i canonical
        cases read
        unfold readU32 at u32Read
        cases raw : readBytes charged 4 with
        | none => simp [raw] at u32Read
        | some framed =>
          obtain ⟨bytes, rest⟩ := framed
          cases decoded : FriPortableImport.word bytes with
          | none => simp [raw, decoded] at u32Read
          | some data =>
            simp [raw, decoded] at u32Read
            obtain ⟨rfl, rfl⟩ := u32Read
            obtain ⟨width, decomposition, resources⟩ := position_read_preserves_suffix raw
            exact read_scalar_from_word decomposition width decoded canonical resources
      · contradiction

/-- The positioned source model advances an index into an unchanged
    buffer. Its successful calls refine the suffix parser. -/
abbrev Reader := StateT Position Option

structure ReaderRefinement (α : Type) where
  rust : Reader α
  lean : Parser α
  refines : ∀ {input value next}, rust.run input = some (value, next) →
    lean.read input.suffix = some (value, next.suffix)

instance : Monad ReaderRefinement where
  pure value := ⟨pure value, pure value, by
    intro input _ _ read
    cases read
    rfl⟩
  bind first next := ⟨first.rust >>= fun value => (next value).rust,
    first.lean >>= fun value => (next value).lean, by
      intro input value stop read
      change (first.rust.run input >>= fun result => (next result.1).rust.run result.2) = _ at read
      cases started : first.rust.run input with
      | none => simp [started] at read
      | some result =>
        obtain ⟨head, middle⟩ := result
        change (do
          let (head, middle) ← first.lean.read input.suffix
          (next head).lean.read middle) = _
        rw [first.refines started]
        rw [started] at read
        exact (next head).refines read⟩

private def checked (ok : Bool) : ReaderRefinement Unit :=
  ⟨fun input => if ok then some ((), input) else none, require ok, by
    intro input value next read
    cases ok <;> cases read <;> rfl⟩

private def fixedRefinement (n : Nat) (decode : List UInt8 → Option α) : ReaderRefinement α :=
  ⟨fun input => readBytes input n >>= fun result =>
    (decode result.1).map (fun value => (value, result.2)), fixed n decode, by
      intro input value stop read
      change (readBytes input n >>= fun result => (decode result.1).map (fun value => (value, result.2))) = _ at read
      cases raw : readBytes input n with
      | none => simp [raw] at read
      | some result =>
        obtain ⟨bytes, next⟩ := result
        cases decoded : decode bytes with
        | none => simp [raw, decoded] at read
        | some content =>
          simp [raw, decoded] at read
          obtain ⟨rfl, rfl⟩ := read
          obtain ⟨width, decomposition, resources⟩ := position_read_preserves_suffix raw
          have head : input.suffix.remaining.take n = bytes := by
            rw [decomposition, ← width, List.take_append_length]
          have tail : input.suffix.remaining.drop n = next.suffix.remaining := by
            rw [decomposition, ← width, List.drop_append_length]
          change (if (input.suffix.remaining.take n).length = n then
            (decode (input.suffix.remaining.take n)).map
              (fun value => (value, (⟨input.suffix.remaining.drop n, input.suffix.usage⟩ : Cursor)))
            else none) = _
          rw [head, width, tail, decoded]
          simp [Position.suffix, resources]⟩

private def countRefinement : ReaderRefinement Nat :=
  fixedRefinement 4 fun bytes => (FriPortableImport.word bytes).map UInt32.toNat

private def byteRefinement : ReaderRefinement UInt8 :=
  fixedRefinement 1 List.head?

private def scalarRefinement : ReaderRefinement UInt32 :=
  ⟨readKoalaBear, readScalar, position_koalabear_read_refines⟩

private def space (size : Nat) : ReaderRefinement Unit :=
  ⟨fun input => if size < 2 ^ 64 ∧ input.index + size ≤ input.bytes.length
    then some ((), input) else none, requireRemaining size, by
    intro input value stop read
    change (if size < 2 ^ 64 ∧ input.index + size ≤ input.bytes.length
      then some ((), input) else none) = _ at read
    split at read
    · rename_i available
      cases read
      have enough : size ≤ input.suffix.remaining.length := by
        simp only [Position.suffix, List.length_drop]
        omega
      simp [requireRemaining, Nat.min_eq_left enough]
    · contradiction⟩

/-- Host allocation failures can reject a Rust read. The modeled charge
    retains the native wire budgets and erases allocator outcomes. -/
private def entries (n : Nat) : ReaderRefinement Unit :=
  ⟨fun input =>
      let used := input.usage.containerEntries + n
      if used ≤ 2 ^ 20 then some ((), { input with usage.containerEntries := used }) else none,
    charge 0 n, by
      intro input value stop read
      change (if input.usage.containerEntries + n ≤ 2 ^ 20 then
        some ((), { input with usage.containerEntries := input.usage.containerEntries + n })
        else none) = _ at read
      split at read
      · cases read
        simp [charge, Position.suffix]
      · contradiction⟩

private def repeatRefinement (read : ReaderRefinement α) : Nat → ReaderRefinement (List α)
  | 0 => pure []
  | n + 1 => do
    let head ← read
    let tail ← repeatRefinement read n
    return head :: tail

private theorem repeat_reads (read : ReaderRefinement α) (n : Nat) :
    (repeatRefinement read n).lean = many read.lean n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (read.lean >>= fun head => (repeatRefinement read n).lean >>= fun tail => pure (head :: tail)) =
      (read.lean >>= fun head => many read.lean n >>= fun tail => pure (head :: tail))
    rw [ih]

/-- The native vector reader checks the count and the minimum remaining
    bytes before charging the container and running the item loop. -/
private def vectorRefinement (limit minimumItemBytes : Nat) (read : ReaderRefinement α) :
    ReaderRefinement (List α) := do
  let n ← countRefinement
  checked (n ≤ limit)
  space (n * minimumItemBytes)
  entries (n + 1)
  repeatRefinement read n

private theorem vector_reads (limit minimumItemBytes : Nat) (read : ReaderRefinement α) :
    (vectorRefinement limit minimumItemBytes read).lean = vector limit minimumItemBytes read.lean := by
  change (count >>= fun n => require (n ≤ limit) >>= fun _ =>
      requireRemaining (n * minimumItemBytes) >>= fun _ => charge 0 (n + 1) >>= fun _ =>
      (repeatRefinement read n).lean) = _
  unfold vector
  simp only [repeat_reads]

private def rejectRefinement : ReaderRefinement α :=
  ⟨fun _ => none, reject, by intro _ _ _ no; contradiction⟩

private def optionRefinement (read : ReaderRefinement α) : ReaderRefinement (Option α) := do
  let tag ← byteRefinement
  if tag = 0 then pure none
  else if tag = 1 then do return some (← read)
  else rejectRefinement

private theorem option_reads (read : ReaderRefinement α) :
    (optionRefinement read).lean = FriPayImport.optional read.lean := by
  unfold optionRefinement FriPayImport.optional
  change (byte >>= fun tag =>
    (if tag = 0 then pure none
      else if tag = 1 then do return some (← read)
      else rejectRefinement).lean) = _
  congr 1
  funext tag
  by_cases zero : tag = 0
  · simp [zero]
    rfl
  · by_cases one : tag = 1
    · simp [one]
      rfl
    · simp [zero, one, rejectRefinement]

private theorem lean_bind (reader : ReaderRefinement α) (next : α → ReaderRefinement β) :
    (reader >>= next).lean = (reader.lean >>= fun value => (next value).lean) := rfl

private theorem lean_pure (value : α) : (pure value : ReaderRefinement α).lean = pure value := rfl

private theorem lean_checked (ok : Bool) : (checked ok).lean = require ok := rfl
private theorem lean_scalar : scalarRefinement.lean = readScalar := rfl
private theorem lean_count : countRefinement.lean = count := rfl

private def digestRefinement := repeatRefinement scalarRefinement 8
private def extensionRefinement := repeatRefinement scalarRefinement 4
private def extensionVectorRefinement := vectorRefinement (2 ^ 20) 16 extensionRefinement
private def frontierRefinement := vectorRefinement (2 ^ 20) 32 digestRefinement

private theorem digest_reads : digestRefinement.lean = many readScalar 8 :=
  repeat_reads scalarRefinement 8

private theorem extension_reads : extensionRefinement.lean = extension :=
  repeat_reads scalarRefinement 4

private theorem extension_vector_reads : extensionVectorRefinement.lean = extensionVector := by
  simp only [extensionVectorRefinement, vector_reads, extension_reads, extensionVector]
  rfl

private theorem frontier_reads : frontierRefinement.lean = frontier := by
  simp only [frontierRefinement, vector_reads, digest_reads, frontier]
  rfl

private def capRefinement : ReaderRefinement (List (List UInt32)) := do
  let roots ← vectorRefinement (2 ^ 16) 32 digestRefinement
  checked (powerOfTwo roots.length)
  return roots

private theorem cap_reads : capRefinement.lean = cap := by
  simp only [capRefinement, lean_bind, vector_reads, digest_reads, lean_checked, lean_pure, cap]
  rfl

private def instanceRefinement : ReaderRefinement OpenedInstance := do
  let localValues ← extensionVectorRefinement
  let nextValues ← optionRefinement extensionVectorRefinement
  let preprocessedLocal ← optionRefinement extensionVectorRefinement
  let preprocessedNext ← optionRefinement extensionVectorRefinement
  checked (!preprocessedNext.isSome || preprocessedLocal.isSome)
  let quotientChunks ← vectorRefinement 64 4 extensionVectorRefinement
  let random ← optionRefinement extensionVectorRefinement
  let permutationLocal ← extensionVectorRefinement
  let permutationNext ← extensionVectorRefinement
  return ⟨localValues, nextValues, preprocessedLocal, preprocessedNext, quotientChunks, random,
    permutationLocal, permutationNext⟩

private theorem instance_reads : instanceRefinement.lean = instanceReads := by
  simp only [instanceRefinement, lean_bind, option_reads, vector_reads, extension_vector_reads,
    lean_checked, lean_pure, instanceReads]
  rfl

private def friRefinement : ReaderRefinement FriBody := do
  let batchWork ← scalarRefinement
  let commitments ← vectorRefinement 64 4 capRefinement
  let phaseWork ← vectorRefinement 64 4 scalarRefinement
  let inputOpenings ← vectorRefinement 4096 8 do
    let rows ← vectorRefinement 4096 4 (vectorRefinement 4096 4 (vectorRefinement (2 ^ 20) 4 scalarRefinement))
    return (rows, ← frontierRefinement)
  let phaseOpenings ← vectorRefinement 64 9 do
    let rows ← vectorRefinement 4096 4 extensionVectorRefinement
    return (rows, ← frontierRefinement)
  let finalPolynomial ← extensionVectorRefinement
  checked (powerOfTwo finalPolynomial.length)
  return ⟨batchWork, commitments, phaseWork, inputOpenings, phaseOpenings,
    finalPolynomial, ← scalarRefinement⟩

private theorem fri_reads : friRefinement.lean = friBody := by
  simp only [friRefinement, lean_bind, vector_reads, cap_reads, extension_vector_reads,
    frontier_reads, lean_scalar, lean_checked, lean_pure, friBody]
  rfl

private def batchRefinement : ReaderRefinement BatchBody := do
  let main ← capRefinement
  let permutation ← optionRefinement capRefinement
  let quotient ← capRefinement
  let random ← optionRefinement capRefinement
  let instances ← vectorRefinement 4096 4 instanceRefinement
  let fri ← friRefinement
  let terminals ← vectorRefinement 4096 1 (optionRefinement extensionRefinement)
  let degreeBits ← vectorRefinement 4096 4 do
    let degree ← countRefinement
    checked (degree ≤ 32)
    return degree
  checked (instances.length == terminals.length && instances.length == degreeBits.length)
  let lookupWork ← optionRefinement scalarRefinement
  return ⟨main, permutation, quotient, random, instances, fri, terminals,
    degreeBits, lookupWork, ← scalarRefinement⟩

private theorem batch_reads : batchRefinement.lean = batchBody := by
  simp only [batchRefinement, lean_bind, option_reads, cap_reads, vector_reads,
    instance_reads, fri_reads, extension_reads, lean_count, lean_checked, lean_pure,
    lean_scalar, batchBody]
  rfl

/-- The positional source model of the pinned KoalaBear-D4 binary FRI
    batch body, with the canonical representation of scalars and
    coefficient order. Host-specific allocation failures are erased. -/
def readBatchProof : Reader BatchBody := batchRefinement.rust

/-- Every successful read of the positioned batch model yields the same
    typed proof, unread suffix and wire charges in the portable reader.
    No whole-buffer consumption premise is required. -/
theorem read_batch_proof_refines {input next : Position} {body : BatchBody}
    (read : readBatchProof.run input = some (body, next)) :
    batchBody.read input.suffix = some (body, next.suffix) := by
  rw [← batch_reads]
  exact batchRefinement.refines read

theorem read_batch_proof_preserves_suffix {input next : Position} {body : BatchBody}
    (read : readBatchProof.run input = some (body, next)) :
    ∃ consumed, input.suffix.remaining = consumed ++ next.suffix.remaining ∧
      ∀ suffix, batchBody.read (input.suffix.append suffix) = some (body, next.suffix.append suffix) := by
  have refined := read_batch_proof_refines read
  obtain ⟨consumed, split⟩ := batchBody.consumes refined
  exact ⟨consumed, split, batch_read_preserves_suffix refined⟩

end FormalCash.PCD.FriRustBatchReader
