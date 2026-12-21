import FormalCash.PCD.Backend.FriRustPayImport

open FormalCash.PCD FriPayImport FriPortableImport FriRustBatchReader
  FriPayVerifierBinding FriRustPayImport

def main (args : List String) : IO Unit := do
  let [verifierFile, wordsFile, proofFile] := args |
    throw (IO.userError "expected the approved verifier, expected statement and portable Pay proof")
  let verifier := (← IO.FS.readBinFile verifierFile).toList
  let some expected := statementWords (← IO.FS.readBinFile wordsFile).toList |
    throw (IO.userError "invalid independently supplied expected statement")
  let proof := (← IO.FS.readBinFile proofFile).toList
  let some decoded := decodeApprovedPay verifier expected proof |
    throw (IO.userError "positioned Pay import rejected the archived proof")
  let some (words, batch) := decodePay proof |
    throw (IO.userError "portable Pay decode rejected the archived proof")
  unless words == expected && decoded.words == expected && decoded.batch == batch &&
      decoded.key.pin == firstPayPin do
    throw (IO.userError "Pay import disagrees on the verifier, statement or batch")
  let some body := openFrame 2 proofLimit proof |
    throw (IO.userError "invalid proof frame")
  let suffix : List UInt8 := [17, 29, 61, 101]
  let start := batchStart (body ++ suffix)
  let some (bodyWithSuffix, next) := readBatchProof.run start |
    throw (IO.userError "positioned reader rejected the larger buffer")
  let some (leanBatch, rest) := batchBody.read start.suffix |
    throw (IO.userError "portable reader rejected the larger buffer")
  unless bodyWithSuffix == batch && leanBatch == batch && next.index == body.length &&
      next.suffix.remaining == suffix && rest.remaining == suffix && rest.usage == next.usage do
    throw (IO.userError "typed batch, unread suffix or wire charges differ")
  unless (decodeApprovedPay verifier expected (proof ++ suffix)).isNone &&
      (decodeApprovedPay [] expected proof).isNone &&
      (decodeApprovedPay verifier [] proof).isNone do
    throw (IO.userError "import accepted trailing bytes, an unapproved verifier or wrong words")
  IO.println s!"[pcd-fri] First Pay import matched the approved verifier, {expected.length} expected words and all batch fields."
  IO.println s!"[pcd-fri] The body read left {suffix.length} bytes at artifact offset {17 + next.index}; full import rejected trailing bytes."
