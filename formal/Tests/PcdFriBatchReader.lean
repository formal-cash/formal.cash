import FormalCash.PCD.Backend.FriRustBatchReader

open FormalCash.PCD FriPayImport FriPortableImport FriRustBatchReader

def main (args : List String) : IO Unit := do
  let [artifact] := args | throw (IO.userError "expected a portable Pay artifact")
  let bytes := (← IO.FS.readBinFile artifact).toList
  let some frame := openFrame 2 proofLimit bytes | throw (IO.userError "invalid Pay frame")
  let some head := readProofPrefix 89 frame | throw (IO.userError "invalid Pay Statement")
  let start := bytes.length - head.remainder.length
  let suffix : List UInt8 := [17, 29, 61, 101]
  let positioned : Position := ⟨bytes ++ suffix, start, payStatementUsage⟩
  let some (rustBatch, rest) := readBatchProof.run positioned |
    throw (IO.userError "positioned model could not read the native batch")
  let some (leanBatch, leanRest) := batchBody.read positioned.suffix |
    throw (IO.userError "portable reader could not read the native batch")
  let some (words, complete) := decodePay bytes | throw (IO.userError "complete Pay decode failed")
  unless rustBatch == leanBatch && leanBatch == complete && words == head.words do
    throw (IO.userError "batch components differ")
  unless rest.index == bytes.length && rest.suffix.remaining == suffix &&
      leanRest.remaining == suffix && rest.usage == leanRest.usage do
    throw (IO.userError "remaining bytes or wire charges differ")
  IO.println s!"Checked the {bytes.length}-byte Pay artifact."
  IO.println s!"Both Lean readers matched every typed batch component, including {rustBatch.instances.length} AIR instances, {rustBatch.fri.inputOpenings.length} input rounds, {rustBatch.fri.phaseOpenings.length} FRI phases, and degrees {rustBatch.degreeBits}."
  IO.println s!"The modeled Reader consumed bytes {start} through {rest.index - 1}, preserved all {suffix.length} suffix bytes, and matched the {rest.usage.scalarElements} scalar and {rest.usage.containerEntries} container charges."
