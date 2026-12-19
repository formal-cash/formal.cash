/-
  FormalCash/Spec/ZcashV7.lean

  Zcash NU8 v7 Bonsai carrier specification (ZIP 273 / ZIP 274):
  - Strict `CoinKind.pqBonsai` carrier validation (rejects legacy ECDSA under ZIP 248)
  - Opaque 32-byte `OP_RETURN` uniqueness (`extractUniqueOpret`)
  - Canonical 8 × 31-bit KoalaBear Poseidon2 root codec (`packKoalaRoot` / `unpackKoalaRoot`)
  - Blinded seals (`Seal`, `BlindedSeal`, `sealHashCall`)
  - Sorted `assetId → txDigest` Merkle map (`MerkleEntry`, `isSortedUnique`, `merkleMapRoot`,
    `MerkleProof`, `verifyMerkleProof`) with injectivity and uniqueness lemmas.
-/

import FormalCash.HashCall

namespace FormalCash.Spec

open FormalCash

/-! ### Zcash NU8 v7 Transparent & OP_RETURN Outputs -/

/-- ZIP 273 / ZIP 248 transparent output coin kind discriminator. -/
inductive CoinKind where
  | legacyECDSA
  | pqBonsai
  deriving DecidableEq, Repr, BEq

namespace CoinKind

/-- Canonical 1-byte tag used inside blinded seal commitments. -/
def toTag : CoinKind → UInt8
  | .legacyECDSA => 0x00
  | .pqBonsai    => 0x01

theorem toTag_injective {a b : CoinKind} (h : a.toTag = b.toTag) : a = b := by
  cases a <;> cases b <;> simp [toTag] at h <;> rfl

end CoinKind

/-- Exact Zcash L1 UTXO outpoint `(txid, vout)` (ZIP 333 index-0 quarantine key). -/
structure ZcashOutpoint where
  txid : Hash32
  vout : UInt32
  deriving DecidableEq, Repr, BEq

/-- Transparent value output or opaque `OP_RETURN` payload output. -/
inductive ZcashOutputKind where
  | transparent (coinKind : CoinKind) (valueZat : UInt64)
  | opReturn (data : List UInt8)
  deriving DecidableEq, Repr, BEq

/-- A single Zcash v7 transaction output. -/
structure ZcashOutput where
  vout : UInt32
  kind : ZcashOutputKind
  deriving DecidableEq, Repr, BEq

/-- Strict ZIP 273 PQ Bonsai carrier validation (rejects `legacyECDSA` and `opReturn`). -/
def validCarrierOutput (out : ZcashOutput) : Prop :=
  ∃ valueZat : UInt64, out.kind = .transparent .pqBonsai valueZat

/-- Executable carrier validation matching `validCarrierOutput`. -/
def isValidCarrierOutput (out : ZcashOutput) : Bool :=
  match out.kind with
  | .transparent .pqBonsai _ => true
  | _ => false

theorem validCarrierOutput_iff (out : ZcashOutput) :
    validCarrierOutput out ↔ isValidCarrierOutput out = true := by
  unfold validCarrierOutput isValidCarrierOutput
  cases hk : out.kind with
  | transparent ck val =>
    cases ck <;> simp
  | opReturn data =>
    simp

/-- Collect all `OP_RETURN` payloads from a transaction's output list. -/
def opReturnPayloads (outs : List ZcashOutput) : List (List UInt8) :=
  outs.filterMap fun out =>
    match out.kind with
    | .opReturn data => some data
    | .transparent _ _ => none

/--
  Opaque 32-byte `OP_RETURN` uniqueness extractor.
  Returns `some h` iff there is **exactly one** `OP_RETURN` output and its
  payload is **exactly 32 bytes**; returns `none` if there are 0, ≥ 2, or
  wrong-length `OP_RETURN` outputs.
-/
def extractUniqueOpret (outs : List ZcashOutput) : Option Hash32 :=
  match opReturnPayloads outs with
  | [data] => Hash32.ofBytes? data
  | _ => none

theorem extractUniqueOpret_some_isValid {outs : List ZcashOutput} {h : Hash32}
    (heq : extractUniqueOpret outs = some h) : h.isValid := by
  unfold extractUniqueOpret at heq
  cases hp : opReturnPayloads outs with
  | nil => rw [hp] at heq; cases heq
  | cons d rest =>
    cases rest with
    | nil =>
      rw [hp] at heq
      exact (Hash32.ofBytes?_some_isValid heq).1
    | cons _ _ =>
      rw [hp] at heq; cases heq

theorem extractUniqueOpret_none_of_zero {outs : List ZcashOutput}
    (h0 : opReturnPayloads outs = []) : extractUniqueOpret outs = none := by
  simp [extractUniqueOpret, h0]

theorem extractUniqueOpret_none_of_ge_two {outs : List ZcashOutput}
    (h2 : (opReturnPayloads outs).length ≥ 2) : extractUniqueOpret outs = none := by
  unfold extractUniqueOpret
  cases hp : opReturnPayloads outs with
  | nil => simp [hp] at h2
  | cons d rest =>
    cases rest with
    | nil => simp [hp] at h2
    | cons _ _ => rfl

/-- Zcash NU8 v7 witness transaction model. -/
structure ZcashV7Tx where
  txid : Hash32
  inputs : List (ZcashOutpoint × CoinKind)
  outputs : List ZcashOutput
  opret : Option Hash32
  expiryHeight : Nat
  height : Nat
  deriving DecidableEq, Repr, BEq

namespace ZcashV7Tx

/-- Witness tx spends the given outpoint strictly as a PQ Bonsai input. -/
def spendsPqCarrier (tx : ZcashV7Tx) (op : ZcashOutpoint) : Prop :=
  (op, CoinKind.pqBonsai) ∈ tx.inputs

/-- Zcash v7 expiry height rule: `expiryHeight = 0` disables expiry; otherwise `height ≤ expiryHeight`. -/
def validExpiry (tx : ZcashV7Tx) : Prop :=
  tx.expiryHeight = 0 ∨ tx.height ≤ tx.expiryHeight

/-- Well-formedness of a Zcash v7 witness transaction. -/
def isValidWitnessTx (tx : ZcashV7Tx) : Prop :=
  tx.txid.isValid ∧
  tx.opret = extractUniqueOpret tx.outputs ∧
  tx.validExpiry ∧
  (tx.inputs.map Prod.fst).Nodup

end ZcashV7Tx

/-! ### Packed 8 × 31-bit KoalaBear Poseidon2 Root Codec -/

/-- KoalaBear prime `p = 2^31 - 2^24 + 1 = 2130706433`. -/
def KOALABEAR_P : Nat := 2130706433

/-- 8-limb KoalaBear Poseidon2 digest (31 bits/limb, serialized as 8 × 4-byte LE = 32 bytes). -/
structure KoalaRoot where
  limbs : List UInt32
  deriving DecidableEq, Repr, BEq

/-- Canonical KoalaBear root predicate: exactly 8 limbs, each strictly `< KOALABEAR_P`. -/
def KoalaRoot.isCanonical (r : KoalaRoot) : Prop :=
  r.limbs.length = 8 ∧ ∀ x ∈ r.limbs, x.toNat < KOALABEAR_P

/-- Decode 4 little-endian bytes into a `UInt32`. -/
def decodeU32Le (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

/-- Pack a canonical 8-limb KoalaBear root into an opaque 32-byte `Hash32`. -/
def packKoalaRoot (r : KoalaRoot) : Option Hash32 :=
  if r.limbs.length == 8 && r.limbs.all (fun x => decide (x.toNat < KOALABEAR_P)) then
    some ⟨r.limbs.flatMap u32LeBytes⟩
  else
    none

/-- Unpack an opaque 32-byte `Hash32` into a canonical 8-limb KoalaBear root. -/
def unpackKoalaRoot (h : Hash32) : Option KoalaRoot :=
  match h.bytes with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] =>
    let limbs :=
      [ decodeU32Le b0 b1 b2 b3, decodeU32Le b4 b5 b6 b7
      , decodeU32Le b8 b9 b10 b11, decodeU32Le b12 b13 b14 b15
      , decodeU32Le b16 b17 b18 b19, decodeU32Le b20 b21 b22 b23
      , decodeU32Le b24 b25 b26 b27, decodeU32Le b28 b29 b30 b31 ]
    if limbs.all (fun x => decide (x.toNat < KOALABEAR_P)) then some ⟨limbs⟩ else none
  | _ => none

private theorem decodeU32Le_u32LeBytes (x : UInt32) :
    decodeU32Le (UInt8.ofNat (x.toNat % 256)) (UInt8.ofNat ((x.toNat / 256) % 256))
      (UInt8.ofNat ((x.toNat / 65536) % 256)) (UInt8.ofNat ((x.toNat / 16777216) % 256)) = x := by
  unfold decodeU32Le
  have hx : x.toNat < 4294967296 := x.toNat_lt
  have hval : (UInt8.ofNat (x.toNat % 256)).toNat +
      (UInt8.ofNat ((x.toNat / 256) % 256)).toNat * 256 +
      (UInt8.ofNat ((x.toNat / 65536) % 256)).toNat * 65536 +
      (UInt8.ofNat ((x.toNat / 16777216) % 256)).toNat * 16777216 = x.toNat := by
    simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]; omega
  rw [hval]
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
    simp only [UInt32.toNat, UInt32.ofNat, BitVec.toNat_ofNat]; omega))

private theorem u32LeBytes_decodeU32Le (b0 b1 b2 b3 : UInt8) :
    u32LeBytes (decodeU32Le b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  unfold u32LeBytes decodeU32Le
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have hnat : (UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
    simp only [UInt32.toNat, UInt32.ofNat, BitVec.toNat_ofNat]; omega
  rw [hnat]
  have eqByte : ∀ (b : UInt8) (n : Nat), n = b.toNat → UInt8.ofNat n = b := by
    intro b n hn; subst hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      simp only [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]; have := b.toNat_lt; omega))
  simp only [List.cons.injEq, and_true]
  exact ⟨eqByte b0 _ (by omega), eqByte b1 _ (by omega),
         eqByte b2 _ (by omega), eqByte b3 _ (by omega)⟩

/-- Packing a canonical `KoalaRoot` produces a 32-byte `Hash32` that roundtrips via `unpackKoalaRoot`. -/
theorem packKoalaRoot_unpack_roundtrip {r : KoalaRoot} (hc : r.isCanonical) :
    ∃ h : Hash32, packKoalaRoot r = some h ∧ h.isValid ∧ unpackKoalaRoot h = some r := by
  rcases r with ⟨limbs⟩
  rcases hc with ⟨hlen, hall⟩
  rcases limbs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  cases rest with
  | cons _ _ => simp at hlen
  | nil =>
    have h0 := hall x0 (by simp); have h1 := hall x1 (by simp)
    have h2 := hall x2 (by simp); have h3 := hall x3 (by simp)
    have h4 := hall x4 (by simp); have h5 := hall x5 (by simp)
    have h6 := hall x6 (by simp); have h7 := hall x7 (by simp)
    refine ⟨⟨[x0, x1, x2, x3, x4, x5, x6, x7].flatMap u32LeBytes⟩,
      by simp [packKoalaRoot, h0, h1, h2, h3, h4, h5, h6, h7],
      by simp [Hash32.isValid, u32LeBytes], ?_⟩
    simp only [unpackKoalaRoot, List.flatMap_cons, List.flatMap_nil, u32LeBytes,
      List.cons_append, List.nil_append, decodeU32Le_u32LeBytes, List.all_cons, List.all_nil,
      decide_eq_true_eq, Bool.and_true, Bool.and_eq_true]
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Unpacking a 32-byte `Hash32` yields a canonical `KoalaRoot` that repacks identically. -/
theorem unpackKoalaRoot_pack_roundtrip {h : Hash32} {r : KoalaRoot}
    (hu : unpackKoalaRoot h = some r) :
    r.isCanonical ∧ packKoalaRoot r = some h := by
  rcases h with ⟨bs⟩
  unfold unpackKoalaRoot at hu
  dsimp only at hu
  split at hu
  · split at hu
    · rename_i hall
      injection hu with hr; subst hr
      refine ⟨⟨rfl, fun x hx => of_decide_eq_true (List.all_eq_true.mp hall x hx)⟩, ?_⟩
      simp only [packKoalaRoot, List.length_cons, List.length_nil, BEq.rfl, Bool.true_and,
        hall, ↓reduceIte, Option.some.injEq]
      apply Hash32.ext
      simp only [List.flatMap_cons, List.flatMap_nil, u32LeBytes_decodeU32Le,
        List.cons_append, List.nil_append]
    · cases hu
  · cases hu

/-! ### Blinded Seals -/

/-- Unblinded single-use seal anchored to a Zcash NU8 outpoint. -/
structure Seal where
  outpoint : ZcashOutpoint
  coinKind : CoinKind
  blinding : Hash32
  deriving DecidableEq, Repr, BEq

/-- Valid PQ Bonsai seal predicate. -/
def Seal.isValidPq (s : Seal) : Prop :=
  s.coinKind = CoinKind.pqBonsai ∧ s.outpoint.txid.isValid ∧ s.blinding.isValid

/-- Blinded seal digest (`Hash32`). -/
abbrev BlindedSeal := Hash32

/-- Typed `HashCall` committing to a blinded seal. -/
def sealHashCall (s : Seal) : HashCall :=
  HashCall.«seal» s.outpoint.txid s.outpoint.vout s.coinKind.toTag s.blinding

theorem sealHashCall_good {s : Seal} (hs : s.isValidPq) :
    HashCall.GoodHashCall (sealHashCall s) :=
  ⟨hs.2.1, hs.2.2⟩

theorem sealHashCall_injective {s1 s2 : Seal}
    (h : sealHashCall s1 = sealHashCall s2) : s1 = s2 := by
  rcases s1 with ⟨⟨tx1, v1⟩, ck1, b1⟩
  rcases s2 with ⟨⟨tx2, v2⟩, ck2, b2⟩
  unfold sealHashCall at h
  injection h with htx hv hck hb
  have hck' := CoinKind.toTag_injective hck
  subst htx; subst hv; subst hck'; subst hb
  rfl

/-! ### Sorted `assetId → txDigest` Merkle Map -/

/-- Single entry in a Zcash witness transaction's `assetId → txDigest` Merkle map. -/
structure MerkleEntry where
  assetId : Hash32
  txDigest : Hash32
  deriving DecidableEq, Repr, BEq

/-- Strict lexicographic ordering on byte lists. -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then bytesLt as bs else decide (a.toNat < b.toNat)

theorem bytesLt_irrefl (xs : List UInt8) : bytesLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bytesLt, ih]

theorem bytesLt_trans {xs ys zs : List UInt8}
    (h1 : bytesLt xs ys = true) (h2 : bytesLt ys zs = true) :
    bytesLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => simp [bytesLt] at h1
    | cons _ _ =>
      cases zs with
      | nil => simp [bytesLt] at h2
      | cons _ _ => rfl
  | cons a as ih =>
    cases ys with
    | nil => simp [bytesLt] at h1
    | cons b bs =>
      cases zs with
      | nil => simp [bytesLt] at h2
      | cons c cs =>
        unfold bytesLt at h1 h2 ⊢
        cases hab : (a == b)
        · simp only [hab, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
          cases hbc : (b == c)
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
            have hne : (a == c) = false := by
              cases hac : (a == c)
              · rfl
              · have heq : a = c := eq_of_beq hac; subst heq; omega
            simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            omega
          · have hbc' : b = c := eq_of_beq hbc
            subst hbc'
            simp only [hab, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
            exact h1
        · have hab' : a = b := eq_of_beq hab
          subst hab'
          simp only [BEq.rfl, ↓reduceIte] at h1
          cases hbc : (a == c)
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            exact h2
          · simp only [hbc, ↓reduceIte] at h2 ⊢
            exact ih h1 h2

/-- Checks that Merkle entries have strictly ascending (hence unique) `assetId` keys. -/
def isSortedUnique : List MerkleEntry → Bool
  | [] => true
  | [_] => true
  | e1 :: e2 :: rest =>
    bytesLt e1.assetId.bytes e2.assetId.bytes && isSortedUnique (e2 :: rest)

theorem isSortedUnique_tail {e : MerkleEntry} {rest : List MerkleEntry}
    (h : isSortedUnique (e :: rest) = true) : isSortedUnique rest = true := by
  cases rest with
  | nil => rfl
  | cons e2 rs =>
    simp only [isSortedUnique, Bool.and_eq_true] at h
    exact h.2

theorem isSortedUnique_head_lt {e : MerkleEntry} {rest : List MerkleEntry}
    (h : isSortedUnique (e :: rest) = true) :
    ∀ e' ∈ rest, bytesLt e.assetId.bytes e'.assetId.bytes = true := by
  induction rest generalizing e with
  | nil => intro _ hmem; cases hmem
  | cons e2 rs ih =>
    simp only [isSortedUnique, Bool.and_eq_true] at h
    intro e' hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact h.1
    · exact bytesLt_trans h.1 (ih h.2 e' hmem')

/-- In a strictly sorted Merkle map, every `assetId` maps to at most one `txDigest`. -/
theorem isSortedUnique_unique_txDigest {entries : List MerkleEntry}
    (hs : isSortedUnique entries = true)
    {e1 e2 : MerkleEntry} (hm1 : e1 ∈ entries) (hm2 : e2 ∈ entries)
    (hid : e1.assetId = e2.assetId) : e1.txDigest = e2.txDigest := by
  induction entries with
  | nil => cases hm1
  | cons e rs ih =>
    rcases List.mem_cons.mp hm1 with rfl | hm1' <;>
    rcases List.mem_cons.mp hm2 with rfl | hm2'
    · rfl
    · have hlt := isSortedUnique_head_lt hs e2 hm2'
      rw [hid, bytesLt_irrefl] at hlt
      cases hlt
    · have hlt := isSortedUnique_head_lt hs e1 hm1'
      rw [← hid, bytesLt_irrefl] at hlt
      cases hlt
    · exact ih (isSortedUnique_tail hs) hm1' hm2'

/-- Balanced binary Merkle tree root over a list of `MerkleEntry` values. -/
def merkleMapRoot (eval : HashCall → Hash32) (entries : List MerkleEntry) : Hash32 :=
  match h : entries with
  | [] => Hash32.zero
  | [e] => eval (.merkleLeaf e.assetId e.txDigest)
  | _ :: _ :: _ =>
    let mid := entries.length / 2
    let left := entries.take mid
    let right := entries.drop mid
    eval (.merkleNode (merkleMapRoot eval left) (merkleMapRoot eval right))
termination_by entries.length
decreasing_by
  all_goals
    subst h
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Sibling position in a Merkle authentication path. -/
inductive MerkleSide where
  | left
  | right
  deriving DecidableEq, Repr, BEq

/-- Merkle authentication path from leaf to root. -/
abbrev MerkleProof := List (MerkleSide × Hash32)

/-- Verify a Merkle inclusion proof against a root hash. -/
def verifyMerkleProof (eval : HashCall → Hash32) (root : Hash32)
    (entry : MerkleEntry) (proof : MerkleProof) : Bool :=
  let leaf := eval (.merkleLeaf entry.assetId entry.txDigest)
  let computed := proof.foldl (fun cur step =>
    match step.1 with
    | .left  => eval (.merkleNode step.2 cur)
    | .right => eval (.merkleNode cur step.2)) leaf
  computed == root

theorem merkleMapRoot_isValid (eval : HashCall → Hash32)
    (hEvalValid : ∀ c, (eval c).isValid) (entries : List MerkleEntry) :
    (merkleMapRoot eval entries).isValid := by
  cases entries with
  | nil => simp [merkleMapRoot, Hash32.zero_isValid]
  | cons e1 rest =>
    cases rest with
    | nil =>
      rw [merkleMapRoot]
      exact hEvalValid _
    | cons e2 rs =>
      rw [merkleMapRoot]
      exact hEvalValid _

private theorem ne_nil_of_length_pos {α : Type} {l : List α} (h : 0 < l.length) : l ≠ [] := by
  intro heq; subst heq; simp at h

/--
  Under an injective (collision-resistant) `HashCall` evaluator, two non-empty
  entry lists with the same `merkleMapRoot` must be identical.
-/
theorem merkleMapRoot_injective {eval : HashCall → Hash32}
    (hEvalValid : ∀ c, (eval c).isValid)
    (hInj : ∀ c1 c2, HashCall.GoodHashCall c1 → HashCall.GoodHashCall c2 →
      eval c1 = eval c2 → c1 = c2) :
    ∀ {xs ys : List MerkleEntry},
      xs ≠ [] → ys ≠ [] →
      (∀ e ∈ xs, e.assetId.isValid ∧ e.txDigest.isValid) →
      (∀ e ∈ ys, e.assetId.isValid ∧ e.txDigest.isValid) →
      merkleMapRoot eval xs = merkleMapRoot eval ys →
      xs = ys := by
  intro xs
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    intro ys hxs hys hvx hvy hroot
    cases xs with
    | nil => exact absurd rfl hxs
    | cons x1 xs' =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons y1 ys' =>
        cases xs' with
        | nil =>
          cases ys' with
          | nil =>
            simp only [merkleMapRoot] at hroot
            have hc := hInj (.merkleLeaf x1.assetId x1.txDigest)
              (.merkleLeaf y1.assetId y1.txDigest)
              (hvx x1 (List.mem_cons_self ..)) (hvy y1 (List.mem_cons_self ..)) hroot
            injection hc with ha hd
            cases x1; cases y1; simp at ha hd; subst ha; subst hd; rfl
          | cons y2 ys'' =>
            simp only [merkleMapRoot] at hroot
            have hgn : HashCall.GoodHashCall (.merkleNode
                (merkleMapRoot eval ((y1 :: y2 :: ys'').take ((y1 :: y2 :: ys'').length / 2)))
                (merkleMapRoot eval ((y1 :: y2 :: ys'').drop ((y1 :: y2 :: ys'').length / 2)))) :=
              ⟨merkleMapRoot_isValid eval hEvalValid _, merkleMapRoot_isValid eval hEvalValid _⟩
            cases hInj (.merkleLeaf x1.assetId x1.txDigest) _ (hvx x1 (List.mem_cons_self ..)) hgn hroot
        | cons x2 xs'' =>
          cases ys' with
          | nil =>
            simp only [merkleMapRoot] at hroot
            have hgn : HashCall.GoodHashCall (.merkleNode
                (merkleMapRoot eval ((x1 :: x2 :: xs'').take ((x1 :: x2 :: xs'').length / 2)))
                (merkleMapRoot eval ((x1 :: x2 :: xs'').drop ((x1 :: x2 :: xs'').length / 2)))) :=
              ⟨merkleMapRoot_isValid eval hEvalValid _, merkleMapRoot_isValid eval hEvalValid _⟩
            cases hInj _ (.merkleLeaf y1.assetId y1.txDigest) hgn (hvy y1 (List.mem_cons_self ..)) hroot
          | cons y2 ys'' =>
            simp only [merkleMapRoot] at hroot
            let lx := (x1 :: x2 :: xs'').take ((x1 :: x2 :: xs'').length / 2)
            let rx := (x1 :: x2 :: xs'').drop ((x1 :: x2 :: xs'').length / 2)
            let ly := (y1 :: y2 :: ys'').take ((y1 :: y2 :: ys'').length / 2)
            let ry := (y1 :: y2 :: ys'').drop ((y1 :: y2 :: ys'').length / 2)
            have hc := hInj (.merkleNode (merkleMapRoot eval lx) (merkleMapRoot eval rx))
              (.merkleNode (merkleMapRoot eval ly) (merkleMapRoot eval ry))
              ⟨merkleMapRoot_isValid eval hEvalValid _, merkleMapRoot_isValid eval hEvalValid _⟩
              ⟨merkleMapRoot_isValid eval hEvalValid _, merkleMapRoot_isValid eval hEvalValid _⟩ hroot
            injection hc with hL hR
            have heqL : lx = ly := ih lx.length
              (by subst hn; simp only [lx, List.length_take, List.length_cons]; omega) rfl
              (ne_nil_of_length_pos (by simp only [lx, List.length_take, List.length_cons]; omega))
              (ne_nil_of_length_pos (by simp only [ly, List.length_take, List.length_cons]; omega))
              (fun e he => hvx e (List.mem_of_mem_take he))
              (fun e he => hvy e (List.mem_of_mem_take he)) hL
            have heqR : rx = ry := ih rx.length
              (by subst hn; simp only [rx, List.length_drop, List.length_cons]; omega) rfl
              (ne_nil_of_length_pos (by simp only [rx, List.length_drop, List.length_cons]; omega))
              (ne_nil_of_length_pos (by simp only [ry, List.length_drop, List.length_cons]; omega))
              (fun e he => hvx e (List.mem_of_mem_drop he))
              (fun e he => hvy e (List.mem_of_mem_drop he)) hR
            calc x1 :: x2 :: xs''
                = lx ++ rx := (List.take_append_drop _ _).symm
              _ = ly ++ ry := by rw [heqL, heqR]
              _ = y1 :: y2 :: ys'' := List.take_append_drop _ _

end FormalCash.Spec
