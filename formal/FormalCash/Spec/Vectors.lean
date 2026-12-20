/-
  FormalCash/Spec/Vectors.lean

  Executable deterministic test-vector generator (`lake exe vectors`) for
  Rust <-> Lean differential verification across:
  - Pure 256-bit vector hash (`pureHash`)
  - All 7 `HashCall` domains (`0x01`..`0x07`)
  - `packKoalaRoot` / `unpackKoalaRoot` (valid, `>= KOALABEAR_P`, non-zero top bit)
  - `extractUniqueOpret` (valid, 0 oprets, 2 oprets, wrong lengths)
  - `isValidCarrierOutput` (`pqBonsai` vs `legacyECDSA` vs `opReturn`)
  - Sorted Merkle map (`isSortedUnique`, `merkleMapRoot`, `verifyMerkleProof` positive + mutated)
  - `Policy.encode` and `vestedAmount` / `unvestedAmount`
-/

import FormalCash.HashCall
import FormalCash.Spec.ZcashV7
import FormalCash.Spec.Policy
import FormalCash.AirBridge.ExportedSpecs

namespace FormalCash.Spec.Vectors

open FormalCash
open FormalCash.Spec
open FormalCash.AirBridge

/-! ### Pure 256-bit Deterministic Sponge Hash (matches `fc_boundary::pure_hash`) -/

private def rotl64 (x : UInt64) (k : UInt64) : UInt64 :=
  (x <<< k) ||| (x >>> (64 - k))

private def purePermuteRound (st : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let (s0, s1, s2, s3) := st
  let s0 := s0 + s1
  let s1 := rotl64 s1 13 ^^^ s0
  let s0 := rotl64 s0 32
  let s2 := s2 + s3
  let s3 := rotl64 s3 17 ^^^ s2
  let s0 := s0 + s3
  let s3 := rotl64 s3 21 ^^^ s0
  let s2 := s2 + s1
  let s1 := rotl64 s1 15 ^^^ s2
  let s2 := rotl64 s2 32
  (s0, s1, s2, s3)

private def purePermute (st : UInt64 × UInt64 × UInt64 × UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  purePermuteRound (purePermuteRound (purePermuteRound (purePermuteRound st)))

/-- Deterministic 32-byte sponge hash matching `fc_boundary::pure_hash`. -/
def pureHash (data : List UInt8) : Hash32 :=
  let s0Init : UInt64 := 0x46435f5645435f30
  let s1Init : UInt64 := 0x46435f5645435f31
  let s2Init : UInt64 := 0x46435f5645435f32
  let s3Init : UInt64 := (UInt64.ofNat data.length) * 0x9e3779b97f4a7c15
  let (_, st) := data.foldl (fun (idx, (s0, s1, s2, s3)) b =>
    let shift : UInt64 := UInt64.ofNat ((idx % 8) * 8)
    let stepMix : UInt64 := (UInt64.ofNat (idx + 1)) * 0x517cc1b727220a95
    let laneIn : UInt64 := (b.toUInt64 <<< shift) ^^^ stepMix
    let next := purePermute (s0 ^^^ laneIn, s1, s2, s3)
    (idx + 1, next)) (0, (s0Init, s1Init, s2Init, s3Init))
  let (s0, s1, s2, s3) := st
  let s3Final := s3 ^^^ ((0xff : UInt64) ^^^ ((UInt64.ofNat data.length) <<< 32))
  let (f0, f1, f2, f3) := purePermute (purePermute (s0, s1, s2, s3Final))
  ⟨u64LeBytes f0 ++ u64LeBytes f1 ++ u64LeBytes f2 ++ u64LeBytes f3⟩

def evalPureCall (c : HashCall) : Hash32 :=
  pureHash (HashCall.encode c)

/-! ### Hex & Formatting Utilities -/

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def byteToHex (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

def bytesToHex (bs : List UInt8) : String :=
  String.join (bs.map byteToHex)

def hashToHex (h : Hash32) : String :=
  bytesToHex h.bytes

def boolStr (b : Bool) : String :=
  if b then "true" else "false"

def joinSep (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinSep sep xs

def sampleHash (seed : Nat) : Hash32 :=
  ⟨(List.range 32).map (fun i => UInt8.ofNat ((seed + i * 7) % 256))⟩

def flipFirstBit (h : Hash32) : Hash32 :=
  match h.bytes with
  | [] => h
  | b :: bs => ⟨(b ^^^ 0x01) :: bs⟩

/-! ### Merkle Proof Builder (Leaf-to-Root) -/

def buildMerkleProof (eval : HashCall → Hash32) (entries : List MerkleEntry) (idx : Nat) :
    Option MerkleProof :=
  match entries with
  | [] => none
  | [_] => if idx == 0 then some [] else none
  | e1 :: e2 :: rest =>
    let full := e1 :: e2 :: rest
    if idx >= full.length then none
    else
      let mid := full.length / 2
      let left := full.take mid
      let right := full.drop mid
      if idx < mid then
        (buildMerkleProof eval left idx).map (fun sub =>
          sub ++ [(MerkleSide.right, merkleMapRoot eval right)])
      else
        (buildMerkleProof eval right (idx - mid)).map (fun sub =>
          sub ++ [(MerkleSide.left, merkleMapRoot eval left)])
termination_by entries.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-! ### Line Formatters -/

private def formatOptHash : Option Hash32 → String
  | none => "NONE"
  | some h => hashToHex h

private def formatLimbs (xs : List UInt32) : String :=
  joinSep "," (xs.map (fun x => toString x.toNat))

private def formatOptKoala : Option KoalaRoot → String
  | none => "NONE"
  | some r => formatLimbs r.limbs

private def formatOutputSpec (o : ZcashOutput) : String :=
  let v := toString o.vout.toNat
  match o.kind with
  | .transparent .pqBonsai zat => s!"{v}:PQ:{zat.toNat}"
  | .transparent .legacyECDSA zat => s!"{v}:ECDSA:{zat.toNat}"
  | .opReturn data => s!"{v}:OPRET:{bytesToHex data}"

private def formatOutputs (outs : List ZcashOutput) : String :=
  if outs.isEmpty then "-" else joinSep ";" (outs.map formatOutputSpec)

private def formatEntries (es : List MerkleEntry) : String :=
  if es.isEmpty then "-"
  else joinSep ";" (es.map (fun e => s!"{hashToHex e.assetId}:{hashToHex e.txDigest}"))

private def formatProof (p : MerkleProof) : String :=
  if p.isEmpty then "-"
  else joinSep ";" (p.map (fun step =>
    let side := match step.1 with | .left => "L" | .right => "R"
    s!"{side}:{hashToHex step.2}"))

/-! ### Deterministic Vector Corpus Generation -/

def generateLines : List String := Id.run do
  let mut lines : List String := [
    "# FormalCash Phase 2 Lean 4 Differential Test Vectors",
    "# Generated deterministically by `lake exe vectors` (FormalCash.Spec.Vectors)"
  ]

  -- 1. Pure hash vectors
  let rawInputs : List (List UInt8) := [
    [],
    [0x61, 0x62, 0x63],
    [0x00, 0xff, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80],
    (List.range 65).map (fun i => UInt8.ofNat (i * 3 % 256))
  ]
  for msg in rawInputs do
    let d := pureHash msg
    lines := lines ++ [s!"PURE_HASH|{bytesToHex msg}|{hashToHex d}"]

  -- 2. All 7 HashCall domains
  let h1 := sampleHash 1
  let h2 := sampleHash 2
  let h3 := sampleHash 3
  let h4 := sampleHash 4

  let notePayloads : List (UInt64 × UInt8 × List UInt8) := [
    (0, 0x01, []),
    (1000000, 0x02, [0x01, 0xaa, 0xbb, 0xcc, 0xdd]),
    (18446744073709551615, 0x04, [0x00])
  ]
  for (amt, tag, pay) in notePayloads do
    let c := HashCall.note h1 amt h2 tag pay h3
    let enc := HashCall.encode c
    let dig := pureHash enc
    lines := lines ++ [
      s!"HASHCALL|note|{hashToHex h1}|{amt.toNat}|{hashToHex h2}|{tag.toNat}|{bytesToHex pay}|{hashToHex h3}|{c.domainTag.toNat}|{bytesToHex enc}|{hashToHex dig}"
    ]

  for (vout, ckTag) in [((0 : UInt32), (0x01 : UInt8)), ((7 : UInt32), (0x00 : UInt8)), ((4294967295 : UInt32), (0x01 : UInt8))] do
    let c := HashCall.«seal» h1 vout ckTag h2
    let enc := HashCall.encode c
    let dig := pureHash enc
    lines := lines ++ [
      s!"HASHCALL|seal|{hashToHex h1}|{vout.toNat}|{ckTag.toNat}|{hashToHex h2}|{c.domainTag.toNat}|{bytesToHex enc}|{hashToHex dig}"
    ]

  for (ver, root) in [((1 : UInt32), h3), ((2 : UInt32), Hash32.zero)] do
    let c := HashCall.opret ver root
    let enc := HashCall.encode c
    let dig := pureHash enc
    lines := lines ++ [
      s!"HASHCALL|opret|{ver.toNat}|{hashToHex root}|{c.domainTag.toNat}|{bytesToHex enc}|{hashToHex dig}"
    ]

  let bodyCases : List (List Hash32 × List Hash32 × UInt64 × UInt64) := [
    ([h1], [h2], 0, 100),
    ([h1, h2], [h3, h4], 500, 3100040),
    ([h4], [], 25000, 999999)
  ]
  for (ins, outs, burn, height) in bodyCases do
    let c := HashCall.body h1 h2 ins outs burn height
    let enc := HashCall.encode c
    let dig := pureHash enc
    let inSpec := if ins.isEmpty then "-" else joinSep "," (ins.map hashToHex)
    let outSpec := if outs.isEmpty then "-" else joinSep "," (outs.map hashToHex)
    lines := lines ++ [
      s!"HASHCALL|body|{hashToHex h1}|{hashToHex h2}|{inSpec}|{outSpec}|{burn.toNat}|{height.toNat}|{c.domainTag.toNat}|{bytesToHex enc}|{hashToHex dig}"
    ]

  let cLeaf := HashCall.merkleLeaf h2 h3
  lines := lines ++ [
    s!"HASHCALL|merkle_leaf|{hashToHex h2}|{hashToHex h3}|{cLeaf.domainTag.toNat}|{bytesToHex (HashCall.encode cLeaf)}|{hashToHex (evalPureCall cLeaf)}"
  ]

  let cNode := HashCall.merkleNode h3 h4
  lines := lines ++ [
    s!"HASHCALL|merkle_node|{hashToHex h3}|{hashToHex h4}|{cNode.domainTag.toNat}|{bytesToHex (HashCall.encode cNode)}|{hashToHex (evalPureCall cNode)}"
  ]

  for (cap, minted, nonce) in [((1000000 : UInt64), (250000 : UInt64), (1 : UInt64)), ((500 : UInt64), (500 : UInt64), (99 : UInt64))] do
    let cMint := HashCall.mintSeal h1 h2 cap minted nonce h4
    let enc := HashCall.encode cMint
    let dig := pureHash enc
    lines := lines ++ [
      s!"HASHCALL|mint_seal|{hashToHex h1}|{hashToHex h2}|{cap.toNat}|{minted.toNat}|{nonce.toNat}|{hashToHex h4}|{cMint.domainTag.toNat}|{bytesToHex enc}|{hashToHex dig}"
    ]

  -- 3. KoalaBear 8x31-bit root pack & unpack
  let pMinus1 : UInt32 := UInt32.ofNat (KOALABEAR_P - 1)
  let pExact : UInt32 := UInt32.ofNat KOALABEAR_P
  let topBit : UInt32 := 0x80000000
  let maxU32 : UInt32 := 0xffffffff

  let koalaLimbCases : List (List UInt32) := [
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 42, 123456, 999999, 2000000000, UInt32.ofNat (KOALABEAR_P - 2), pMinus1],
    [pMinus1, pMinus1, pMinus1, pMinus1, pMinus1, pMinus1, pMinus1, pMinus1],
    [pExact, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, pExact, 5, 6, 7, 8],
    [1, 2, 3, 4, 5, 6, 7, UInt32.ofNat (KOALABEAR_P + 17)],
    [topBit, 0, 0, 0, 0, 0, 0, 0],
    [1, 2, 3, 4, 5, 6, 7, maxU32]
  ]
  for limbs in koalaLimbCases do
    let r : KoalaRoot := ⟨limbs⟩
    let packed := packKoalaRoot r
    lines := lines ++ [s!"KOALA_PACK|{formatLimbs limbs}|{formatOptHash packed}"]
    -- Also emit raw 32B representation so unpackKoalaRoot is tested on valid, >= P, and top-bit inputs
    let rawBytes : Hash32 := ⟨limbs.flatMap u32LeBytes⟩
    let unpacked := unpackKoalaRoot rawBytes
    lines := lines ++ [s!"KOALA_UNPACK|{hashToHex rawBytes}|{formatOptKoala unpacked}"]

  -- 4. Carrier output check & OP_RETURN uniqueness extraction
  let outPq0 : ZcashOutput := ⟨0, .transparent .pqBonsai 50000⟩
  let outPq1 : ZcashOutput := ⟨1, .transparent .pqBonsai 0⟩
  let outEc0 : ZcashOutput := ⟨2, .transparent .legacyECDSA 50000⟩
  let outOp32A : ZcashOutput := ⟨3, .opReturn h1.bytes⟩
  let outOp32B : ZcashOutput := ⟨4, .opReturn h2.bytes⟩
  let outOp0 : ZcashOutput := ⟨5, .opReturn []⟩
  let outOp31 : ZcashOutput := ⟨6, .opReturn (h1.bytes.take 31)⟩
  let outOp33 : ZcashOutput := ⟨7, .opReturn (h1.bytes ++ [0x99])⟩

  for o in [outPq0, outPq1, outEc0, outOp32A, outOp31] do
    lines := lines ++ [s!"CARRIER_CHECK|{formatOutputSpec o}|{boolStr (isValidCarrierOutput o)}"]

  let opretCases : List (List ZcashOutput) := [
    [outPq0, outOp32A],
    [outPq0, outEc0, outOp32B, outPq1],
    [outOp32A],
    [],
    [outPq0, outPq1, outEc0],
    [outPq0, outOp32A, outOp32B],
    [outPq0, outOp32A, outOp31],
    [outPq0, outOp0],
    [outPq0, outOp31],
    [outPq0, outOp33]
  ]
  for outs in opretCases do
    lines := lines ++ [s!"OPRET_EXTRACT|{formatOutputs outs}|{formatOptHash (extractUniqueOpret outs)}"]

  -- 5. Sorted Merkle map: isSortedUnique, merkleMapRoot, verifyMerkleProof (positive + mutated)
  let e1 : MerkleEntry := ⟨sampleHash 10, sampleHash 110⟩
  let e2 : MerkleEntry := ⟨sampleHash 20, sampleHash 120⟩
  let e3 : MerkleEntry := ⟨sampleHash 30, sampleHash 130⟩
  let e4 : MerkleEntry := ⟨sampleHash 40, sampleHash 140⟩
  let e5 : MerkleEntry := ⟨sampleHash 50, sampleHash 150⟩
  let e1Dup : MerkleEntry := ⟨sampleHash 10, sampleHash 199⟩

  let sortedCases : List (List MerkleEntry) := [
    [],
    [e1],
    [e1, e2],
    [e1, e2, e3, e4, e5],
    [e1, e1Dup],
    [e2, e1],
    [e1, e3, e2, e4]
  ]
  for es in sortedCases do
    lines := lines ++ [s!"MERKLE_SORTED|{formatEntries es}|{boolStr (isSortedUnique es)}"]

  let treeSets : List (List MerkleEntry) := [
    [],
    [e1],
    [e1, e2],
    [e1, e2, e3],
    [e1, e2, e3, e4],
    [e1, e2, e3, e4, e5]
  ]
  for es in treeSets do
    let root := merkleMapRoot evalPureCall es
    lines := lines ++ [s!"MERKLE_ROOT|{formatEntries es}|{hashToHex root}"]
    for idx in List.range es.length do
      match es[idx]?, buildMerkleProof evalPureCall es idx with
      | some entry, some proof =>
        let ok := verifyMerkleProof evalPureCall root entry proof
        lines := lines ++ [
          s!"MERKLE_PROOF|{hashToHex root}|{hashToHex entry.assetId}:{hashToHex entry.txDigest}|{formatProof proof}|{boolStr ok}"
        ]
        -- Adversarial mutation 1: mutated txDigest
        let badEntry : MerkleEntry := ⟨entry.assetId, flipFirstBit entry.txDigest⟩
        let badOk1 := verifyMerkleProof evalPureCall root badEntry proof
        lines := lines ++ [
          s!"MERKLE_PROOF|{hashToHex root}|{hashToHex badEntry.assetId}:{hashToHex badEntry.txDigest}|{formatProof proof}|{boolStr badOk1}"
        ]
        -- Adversarial mutation 2: mutated root
        let badRoot := flipFirstBit root
        let badOk2 := verifyMerkleProof evalPureCall badRoot entry proof
        lines := lines ++ [
          s!"MERKLE_PROOF|{hashToHex badRoot}|{hashToHex entry.assetId}:{hashToHex entry.txDigest}|{formatProof proof}|{boolStr badOk2}"
        ]
        -- Adversarial mutation 3: flip first step side & mutate sibling if non-empty
        match proof with
        | [] =>
          let extraProof : MerkleProof := [(.left, h1)]
          let badOk3 := verifyMerkleProof evalPureCall root entry extraProof
          lines := lines ++ [
            s!"MERKLE_PROOF|{hashToHex root}|{hashToHex entry.assetId}:{hashToHex entry.txDigest}|{formatProof extraProof}|{boolStr badOk3}"
          ]
        | (side, sib) :: rest =>
          let flippedSide := match side with | .left => MerkleSide.right | .right => MerkleSide.left
          let flippedProof : MerkleProof := (flippedSide, sib) :: rest
          let badOk3 := verifyMerkleProof evalPureCall root entry flippedProof
          lines := lines ++ [
            s!"MERKLE_PROOF|{hashToHex root}|{hashToHex entry.assetId}:{hashToHex entry.txDigest}|{formatProof flippedProof}|{boolStr badOk3}"
          ]
          let mutSibProof : MerkleProof := (side, flipFirstBit sib) :: rest
          let badOk4 := verifyMerkleProof evalPureCall root entry mutSibProof
          lines := lines ++ [
            s!"MERKLE_PROOF|{hashToHex root}|{hashToHex entry.assetId}:{hashToHex entry.txDigest}|{formatProof mutSibProof}|{boolStr badOk4}"
          ]
      | _, _ => pure ()

  -- 6. Policy encoding & vesting arithmetic vectors (cross-checking fc-csv)
  let polUncond := Policy.unconditional
  let polVest := Policy.vesting h1 h2 100 200 1000
  let polHtlc := Policy.htlc h1 h2 h3 500
  let polThresh := Policy.threshold 2 [h1, h2, h3]
  lines := lines ++ [
    s!"POLICY_ENCODE|unconditional|-|{bytesToHex polUncond.encode}",
    s!"POLICY_ENCODE|vesting|{hashToHex h1},{hashToHex h2},100,200,1000|{bytesToHex polVest.encode}",
    s!"POLICY_ENCODE|htlc|{hashToHex h1},{hashToHex h2},{hashToHex h3},500|{bytesToHex polHtlc.encode}",
    s!"POLICY_ENCODE|threshold|2,{hashToHex h1};{hashToHex h2};{hashToHex h3}|{bytesToHex polThresh.encode}"
  ]

  for height in [0, 99, 100, 125, 150, 199, 200, 350] do
    let v := vestedAmount 100 200 1000 height
    let u := unvestedAmount 100 200 1000 height
    lines := lines ++ [s!"VESTING_MATH|100|200|1000|{height}|{v}|{u}"]

  -- 7. Exported AIR metadata parity vectors (cross-checked in fc-air)
  for m in allAirSpecs do
    lines := lines ++ [formatAirSpecLine m]

  return lines

end FormalCash.Spec.Vectors

def main : IO Unit := do
  for line in FormalCash.Spec.Vectors.generateLines do
    IO.println line
