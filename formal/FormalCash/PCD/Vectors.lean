import FormalCash.PCD.ClaimV2
import FormalCash.PCD.Header
import FormalCash.PCD.Settlement

namespace FormalCash.PCD.Vectors

open FormalCash FormalCash.PCD
open FormalCash.Spec
private def bytesToHex (bytes : List UInt8) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (bytes.flatMap fun byte => [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!])

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

private def hex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: tail => do
    let high ← nibble a
    let low ← nibble b
    let rest ← hex tail
    return UInt8.ofNat (16 * high + low) :: rest
  | _ => none

private def parseHash (text : String) : Option Hash32 :=
  hex text.toList >>= Hash32.ofBytes?

private def parseU32 (text : String) : Option UInt32 := do
  let n ← text.toNat?
  if n < 2^32 then some (UInt32.ofNat n) else none

private def parseCarrier (text : String) : Option Carrier := do
  let [txid, vout, kind] := text.splitOn ":" | none
  let coin ← kind.toNat?
  if coin > 1 then none else
    return ⟨← parseHash txid, ← parseU32 vout, UInt8.ofNat coin⟩

private def parseTx (txid inputs outputs : String) : Option TxEffects := do
  let carriers ← if inputs == "-" then some [] else (inputs.splitOn ",").mapM parseCarrier
  let oprets ← if outputs == "-" then some [] else (outputs.splitOn ",").mapM (fun s => hex s.toList)
  return ⟨← parseHash txid, carriers, oprets⟩

private def parseFixture (source : String) : Option (Checkpoint × List BlockEffects) := do
  let first :: lines := (source.splitOn "\n").filter (· != "") | none
  let ["checkpoint", network, height, hash] := first.splitOn " " | none
  let network ← network.toNat?
  if !(1 ≤ network && network ≤ 3) then return ← none
  let checkpoint : Checkpoint := ⟨UInt8.ofNat network, ← parseU32 height, ← parseHash hash⟩
  let mut blocks : List BlockEffects := []
  for line in lines do
    match line.splitOn " " with
    | ["block", height, blockId, previous] =>
      let block : BlockEffects := ⟨← parseU32 height, ← parseHash blockId, ← parseHash previous, []⟩
      blocks := block :: blocks
    | ["tx", txid, inputs, outputs] =>
      let head :: tail := blocks | none
      let tx ← parseTx txid inputs outputs
      blocks := {head with transactions := head.transactions ++ [tx]} :: tail
    | _ => return ← none
  return (checkpoint, blocks.reverse)

private def renderProjection (blocks : List IndexedBlock) : String :=
  String.join (blocks.map fun block =>
    s!"prefix {block.height} {block.facts.length} {bytesToHex (digestBytes block.prefixRoot)}\n" ++
    String.join (block.facts.zipIdx.map fun (fact, rank) =>
      s!"fact {fact.height} {rank} {bytesToHex fact.encode}\n"))

private def id (tag : UInt8) (number : UInt32) : Hash32 :=
  ⟨u32LeBytes number ++ List.replicate 28 tag⟩

private def context : ClaimContext := ⟨3, ⟨List.replicate 32 254⟩, ⟨List.replicate 32 250⟩⟩

private def monetary (call : HashCall) : Hash32 :=
  ⟨digestBytes (hashBytes 12 call.encode)⟩

private def noteCommitment (number : UInt32) (amount : Nat) : Hash32 :=
  let owner := monetary (.seal (id 205 number) (65537 + number) 1 (id 151 number))
  let note : Spec.Note := ⟨context.asset, amount, owner, .bonsaiCarrier, .unconditional, id 220 number⟩
  monetary note.hashCall

private structure Seed where
  claim : NoteClaim
  carrierNumber : UInt32

private structure Request where
  label : String
  height : UInt32
  action : UInt8
  parents : List UInt32
  outputs : List (UInt32 × Nat)

private def schedule : List Request :=
  [⟨"authority", 201, 1, [], [(1,100)]⟩,
   ⟨"pay", 202, 2, [1], [(2,100)]⟩,
   ⟨"split", 204, 3, [2], [(3,60),(4,40)]⟩,
   ⟨"left", 205, 2, [3], [(5,60)]⟩,
   ⟨"right-1", 206, 2, [4], [(6,40)]⟩,
   ⟨"right-2", 207, 2, [6], [(7,40)]⟩,
   ⟨"merge", 208, 4, [5,7], [(8,100)]⟩,
   ⟨"respend", 209, 2, [8], [(9,100)]⟩]

private def encodeOutpoint (number : UInt32) : List UInt8 :=
  (id 205 number).toBytes ++ u32LeBytes (65537 + number)

private def encodeParent (seed : Seed) : List UInt8 :=
  seed.claim.eventId.toBytes ++ [seed.claim.outputIndex] ++ seed.claim.commitment.toBytes

private def renderClaims (blocks : List IndexedBlock) : Option String := do
  let mut live : List Seed := []
  let mut result := ""
  for request in schedule do
    let block ← blocks.find? (·.height == request.height)
    let [fact] := block.facts | none
    let selected ← request.parents.mapM fun n => live.find? (·.carrierNumber == n)
    let parents := selected.mergeSort (fun a b => outputLT a.claim b.claim)
    let spends := if parents.isEmpty then [0] else parents.map (·.carrierNumber)
    let noteDigests := request.outputs.map fun (number, amount) => noteCommitment number amount
    let bodyBytes :=
      "FCT1".toUTF8.data.toList ++ [context.network, request.action] ++ context.genesis.toBytes ++
      context.asset.toBytes ++ u32LeBytes (request.height - 1) ++
      [UInt8.ofNat parents.length, UInt8.ofNat request.outputs.length] ++
      parents.flatMap encodeParent ++ spends.flatMap encodeOutpoint ++
      noteDigests.flatMap Hash32.toBytes ++ u64LeBytes 0
    let body : Hash32 := ⟨digestBytes (hashBytes 5 bodyBytes)⟩
    let expectedAnchor := monetary (.opret 1 (monetary (.merkleLeaf context.asset body)))
    if expectedAnchor != fact.anchor then return ← none
    let carriers := fact.first :: fact.second.toList
    let slots ← spends.mapM fun number =>
      ((carriers.zipIdx).find? fun (carrier, _) => carrier.txid == id 205 number &&
        carrier.vout == 65537 + number).map Prod.snd
    if slots.length != carriers.length || slots.eraseDups.length != slots.length then return ← none
    result := result ++ s!"event {request.label} {bytesToHex body.toBytes} {String.intercalate "," (slots.map toString)}\n"
    if request.action == 4 then
      let [left, right] := parents | none
      let pair ← PairClaim.mkOrdered left.claim right.claim
      result := result ++ s!"pair {bytesToHex pair.encode}\n"
    live := live.filter (fun seed => !request.parents.contains seed.carrierNumber)
    let event := eventId context fact.txid body
    for ((number, commitment), index) in ((request.outputs.map Prod.fst).zip noteDigests).zipIdx do
      let claim : NoteClaim := ⟨context, event, UInt8.ofNat index, commitment, block.prefixRoot,
        block.height, fact.txPosition, 0⟩
      result := result ++ s!"claim {request.label} {bytesToHex claim.encode}\n"
      live := ⟨claim, number⟩ :: live
  if live.map (·.carrierNumber) != [9] then none else some result

def run (path : System.FilePath) : IO Unit := do
  let text ← IO.FS.readFile (path.toString ++ ".blocks")
  let some (checkpoint, blocks) := parseFixture text | throw (IO.userError "invalid block fixture")
  let some projected := projectPrefix checkpoint blocks | throw (IO.userError "invalid chain prefix")
  let expected ← IO.FS.readFile (path.toString ++ ".projection")
  if renderProjection projected != expected then
    throw (IO.userError s!"settlement projection differs for {path}")
  let some claims := renderClaims projected | throw (IO.userError s!"invalid monetary fixture for {path}")
  let expected ← IO.FS.readFile (path.toString ++ ".claims")
  if claims != expected then throw (IO.userError s!"canonical claims differ for {path}")
  let some first := (claims.splitOn "\n").find? (fun line => line.startsWith "claim authority ")
    | throw (IO.userError "missing authority claim")
  let [_, _, encoded] := first.splitOn " " | throw (IO.userError "invalid authority claim line")
  let some claim := hex encoded.toList | throw (IO.userError "invalid authority claim bytes")
  let envelope := "FCW1".toUTF8.data.toList ++ [1, 1] ++ List.replicate 32 2 ++ [1, 0, 0] ++
    claim ++ u32LeBytes 2 ++ u32LeBytes 2 ++ [1, 2, 3, 4]
  let envelopePath := path.parent.getD "." / "continuation.hex"
  let expectedEnvelope ← IO.FS.readFile envelopePath
  if bytesToHex envelope ++ "\n" != expectedEnvelope then
    throw (IO.userError "canonical envelope differs")
  IO.println s!"{path}: matched {projected.length} block prefixes, facts, claims and envelope bytes"

def runV2 (path : System.FilePath) : IO Unit := do
  let hash (n : UInt8) : Hash32 := ⟨List.replicate 32 n⟩
  let note : NoteClaim := ⟨⟨3, hash 1, hash 2⟩, hash 3, 1, hash 4,
    #[1,2,3,4,5,6,7,8], 0x11223344, 0x55667788, 0⟩
  let policy := digestBytes (hashBytes 32 [0])
  unless policy = ClaimV2.unconditional do
    throw (IO.userError "FCQ2 unconditional policy digest mismatch")
  let bytes := ClaimV2.encode ⟨note, ⟨policy⟩⟩
  let expected ← IO.FS.readBinFile path
  unless bytes = expected.data.toList do
    throw (IO.userError "canonical FCQ2 bytes differ")
  IO.println "FCQ2 matched all 210 bytes including the unconditional policy"

/-- Independent native application replay for the public dev_fast fixture. -/
def runNative (fixture run : System.FilePath) : IO Unit := do
  let lines (p : System.FilePath) := do
    return ((← IO.FS.readFile p).splitOn "\n").filter (!·.isEmpty)
  let some [authority, a, b, c] := (← lines (fixture / "regtest-seals.txt")).mapM parseHash
    | throw (IO.userError "expected four fixture seals")
  let some chain := parseHash "029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"
    | throw (IO.userError "invalid genesis")
  let asset := List.replicate 32 (2 : UInt8)
  let cap := u32LeBytes 100 ++ u32LeBytes 0
  let scope := "FCG2".toUTF8.data.toList ++ [2,0,3,1,2] ++ chain.toBytes ++ asset ++
    u32LeBytes 0 ++ chain.toBytes ++ authority.toBytes ++ cap
  let h := fun tag bytes => digestBytes (hashBytes tag bytes)
  let policy := h 32 [0]
  let note (i : UInt8) (token : Hash32) :=
    let owner := h 34 (scope ++ token.toBytes ++ List.replicate 32 (i + 10))
    "FCN2".toUTF8.data.toList ++ [2] ++ cap ++ List.replicate 32 i ++ owner ++ policy
  let genesis := h 33 (scope ++ note 1 a)
  let ctx := [3] ++ genesis ++ asset
  let positions ← lines (fixture / "inclusions.txt")
  unless positions.length == 3 do throw (IO.userError "expected three positions")
  let mut parent : Option ClaimV2.Claim := none
  let mut clock : UInt32 := 112
  let mut commits := []
  for line in positions, token in [authority,a,b], next in [a,b,c], i in [:3] do
    let [ht, bid, pos, tid, idx] := line.splitOn " " | throw (IO.userError "invalid position")
    let some (height, block, position, txid, action) := (do
      return (← parseU32 ht, ← parseHash bid, ← parseU32 pos, ← parseHash tid, ← parseU32 idx) : Option _)
      | throw (IO.userError "invalid native inclusion")
    unless clock < height do throw (IO.userError "non-increasing fixture heights")
    let n : UInt8 := if parent.isSome then 1 else 0
    let prior := fun f => (parent.map f).getD []
    let output := h 35 (ctx ++ note (UInt8.ofNat (i+1)) next)
    let body := h 36 ("FCT2".toUTF8.data.toList ++ ctx ++ [n+1] ++ u32LeBytes clock ++ [n,1] ++
      prior (fun q => h 39 (ClaimV2.encode q)) ++ token.toBytes ++ output ++
      prior (fun q => q.policy.toBytes) ++ policy ++ List.replicate 8 0)
    commits := commits ++ ["commit " ++ bytesToHex genesis ++ " " ++ bytesToHex token.toBytes ++
      " " ++ bytesToHex body]
    let event := h 37 ("FCE2".toUTF8.data.toList ++ ctx ++ block.toBytes ++ u32LeBytes height ++
      u32LeBytes position ++ txid.toBytes ++ [1] ++ u32LeBytes action ++ token.toBytes ++ [n] ++
      prior (fun q => q.fields.eventId.toBytes ++ [q.fields.outputIndex]) ++ body)
    let lineage := hashBytes 38 (ctx ++ [n] ++ prior (fun q => digestBytes q.fields.prefixRoot) ++ event)
    let q : ClaimV2.Claim := ⟨⟨⟨3,⟨genesis⟩,⟨asset⟩⟩,⟨event⟩,0,⟨output⟩,lineage,height,position,0⟩,⟨policy⟩⟩
    let bytes := ClaimV2.encode q
    let some words := Fri.packWords bytes | throw (IO.userError "odd statement")
    let packet ← IO.FS.readBinFile (run / s!"packet-{i}.bin")
    unless bytes == (← IO.FS.readBinFile (run / s!"claim-{i}.bin")).data.toList &&
        words.length == 105 && (packet.extract 0 424).data.toList ==
          "FCI2".toUTF8.data.toList ++ words.flatMap (fun w => u32LeBytes (UInt32.ofNat w)) do
      throw (IO.userError s!"native statement differs at {i}")
    parent := some q
    clock := height
  unless commits == (← lines (run / "commits.txt")) do throw (IO.userError "native transition mismatch")
  IO.println "Lean matched three native transitions, lineages and packed FCQ2 statements"

end FormalCash.PCD.Vectors

def main (args : List String) : IO Unit := do
  if let ["--native", fixture, run] := args then
    return ← FormalCash.PCD.Vectors.runNative fixture run
  if let ["--v2", path] := args then
    return ← FormalCash.PCD.Vectors.runV2 path
  if args.isEmpty then throw (IO.userError "expected fixture path(s) without their suffix")
  for path in args do
    FormalCash.PCD.Vectors.run path
