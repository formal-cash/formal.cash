/-
  FormalCash/HashCall.lean

  Typed hash-domain abstraction for FormalCash (Zcash NU8 Bonsai CSV).
  Every distinct cryptographic domain has its own constructor and 1-byte domain
  separator tag (`0x01`..`0x07`). All security and DAG soundness proofs operate
  over `HashCall` rather than slicing raw byte arrays.
-/

namespace FormalCash

/-- Fixed-size 32-byte digest wrapper avoiding `ByteArray` deriving issues. -/
structure Hash32 where
  bytes : List UInt8
  deriving DecidableEq, Repr

namespace Hash32

/-- Canonical all-zero 32-byte digest. -/
def zero : Hash32 := ⟨List.replicate 32 0⟩

instance : Inhabited Hash32 := ⟨zero⟩

/-- Raw byte view of a `Hash32`. -/
def toBytes (h : Hash32) : List UInt8 := h.bytes

/-- Validity predicate: a `Hash32` holds exactly 32 bytes. -/
def isValid (h : Hash32) : Prop := h.bytes.length = 32

/-- Executable validity check for `Hash32`. -/
def isValidBool (h : Hash32) : Bool := h.bytes.length == 32

/-- Smart constructor checking the 32-byte length invariant. -/
def ofBytes? (bs : List UInt8) : Option Hash32 :=
  if bs.length == 32 then some ⟨bs⟩ else none

theorem isValid_iff_isValidBool (h : Hash32) :
    h.isValid ↔ h.isValidBool = true := by
  simp [isValid, isValidBool]

theorem zero_isValid : zero.isValid := by
  simp [zero, isValid]

theorem ofBytes?_some_isValid {bs : List UInt8} {h : Hash32}
    (heq : ofBytes? bs = some h) : h.isValid ∧ h.bytes = bs := by
  unfold ofBytes? at heq
  split at heq
  · rename_i hlen
    injection heq with h'
    subst h'
    simp [isValid] at hlen ⊢
    exact hlen
  · cases heq

theorem ext {a b : Hash32} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

end Hash32

/-! ### Canonical Little-Endian & Length-Prefixed Codecs -/

/-- Canonical 4-byte little-endian encoding of a `UInt32`. -/
def u32LeBytes (x : UInt32) : List UInt8 :=
  let n := x.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256) ]

/-- Canonical 8-byte little-endian encoding of a `UInt64`. -/
def u64LeBytes (x : UInt64) : List UInt8 :=
  let n := x.toNat
  [ UInt8.ofNat (n % 256)
  , UInt8.ofNat ((n / 256) % 256)
  , UInt8.ofNat ((n / 65536) % 256)
  , UInt8.ofNat ((n / 16777216) % 256)
  , UInt8.ofNat ((n / 4294967296) % 256)
  , UInt8.ofNat ((n / 1099511627776) % 256)
  , UInt8.ofNat ((n / 281474976710656) % 256)
  , UInt8.ofNat ((n / 72057594037927936) % 256) ]

/-- Canonical length-prefixed byte slice encoding (`u32 LE length || bytes`). -/
def encodeBytes (bs : List UInt8) : List UInt8 :=
  u32LeBytes (UInt32.ofNat bs.length) ++ bs

/-- Canonical length-prefixed list encoding (`u32 LE count || concat elems`). -/
def encodeList {α : Type} (enc : α → List UInt8) (xs : List α) : List UInt8 :=
  u32LeBytes (UInt32.ofNat xs.length) ++ xs.flatMap enc

theorem u32LeBytes_length (x : UInt32) : (u32LeBytes x).length = 4 := rfl

theorem u64LeBytes_length (x : UInt64) : (u64LeBytes x).length = 8 := rfl

private theorem list_append_eq_of_length_eq {α : Type} {a b c d : List α}
    (hlen : a.length = c.length) (heq : a ++ b = c ++ d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases ih hlen heq.2 with ⟨hxs, hbd⟩
      exact ⟨by rw [heq.1, hxs], hbd⟩

private theorem uint8_ofNat_eq_mod {a b : Nat}
    (h : UInt8.ofNat a = UInt8.ofNat b) : a % 256 = b % 256 := by
  have h1 := congrArg UInt8.toNat h
  simpa [UInt8.toNat_ofNat] using h1

theorem u32LeBytes_injective {a b : UInt32}
    (h : u32LeBytes a = u32LeBytes b) : a = b := by
  unfold u32LeBytes at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  have m0 := uint8_ofNat_eq_mod h0
  have m1 := uint8_ofNat_eq_mod h1
  have m2 := uint8_ofNat_eq_mod h2
  have m3 := uint8_ofNat_eq_mod h3
  have ha : a.toNat < 4294967296 := a.toNat_lt
  have hb : b.toNat < 4294967296 := b.toNat_lt
  have hnat : a.toNat = b.toNat := by omega
  exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

theorem u64LeBytes_injective {a b : UInt64}
    (h : u64LeBytes a = u64LeBytes b) : a = b := by
  unfold u64LeBytes at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have m0 := uint8_ofNat_eq_mod h0
  have m1 := uint8_ofNat_eq_mod h1
  have m2 := uint8_ofNat_eq_mod h2
  have m3 := uint8_ofNat_eq_mod h3
  have m4 := uint8_ofNat_eq_mod h4
  have m5 := uint8_ofNat_eq_mod h5
  have m6 := uint8_ofNat_eq_mod h6
  have m7 := uint8_ofNat_eq_mod h7
  have ha : a.toNat < 18446744073709551616 := a.toNat_lt
  have hb : b.toNat < 18446744073709551616 := b.toNat_lt
  have hnat : a.toNat = b.toNat := by omega
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)

theorem u32_ofNat_injective {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : UInt32.ofNat a = UInt32.ofNat b) : a = b := by
  have h1 := congrArg UInt32.toNat h
  simp only [UInt32.toNat, UInt32.ofNat, BitVec.toNat_ofNat] at h1
  omega

theorem encodeBytes_prefix_injective {bs1 bs2 r1 r2 : List UInt8}
    (h1 : bs1.length < 2 ^ 32) (h2 : bs2.length < 2 ^ 32)
    (heq : encodeBytes bs1 ++ r1 = encodeBytes bs2 ++ r2) :
    bs1 = bs2 ∧ r1 = r2 := by
  unfold encodeBytes at heq
  rw [List.append_assoc, List.append_assoc] at heq
  rcases list_append_eq_of_length_eq (by rw [u32LeBytes_length, u32LeBytes_length]) heq with
    ⟨hlenBytes, hrest⟩
  have hlenU32 := u32LeBytes_injective hlenBytes
  have hlen := u32_ofNat_injective h1 h2 hlenU32
  exact list_append_eq_of_length_eq hlen hrest

theorem encodeBytes_injective {bs1 bs2 : List UInt8}
    (h1 : bs1.length < 2 ^ 32) (h2 : bs2.length < 2 ^ 32)
    (heq : encodeBytes bs1 = encodeBytes bs2) : bs1 = bs2 := by
  have h := encodeBytes_prefix_injective h1 h2 (r1 := []) (r2 := []) (by simpa using heq)
  exact h.1

private theorem flatMap_prefix_injective {α : Type} {enc : α → List UInt8} {P : α → Prop}
    (hEnc : ∀ x y r1 r2, P x → P y → enc x ++ r1 = enc y ++ r2 → x = y ∧ r1 = r2)
    {xs ys : List α} {r1 r2 : List UInt8}
    (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, P x) (hy : ∀ y ∈ ys, P y)
    (heq : xs.flatMap enc ++ r1 = ys.flatMap enc ++ r2) :
    xs = ys ∧ r1 = r2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, heq⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.flatMap_cons, List.append_assoc] at heq
      rcases hEnc x y (xs.flatMap enc ++ r1) (ys.flatMap enc ++ r2)
        (hx x (List.mem_cons_self ..)) (hy y (List.mem_cons_self ..)) heq with ⟨hxy, htail⟩
      rcases ih hlen
        (fun z hz => hx z (List.mem_cons_of_mem x hz))
        (fun z hz => hy z (List.mem_cons_of_mem y hz)) htail with ⟨hxs, hr⟩
      exact ⟨by rw [hxy, hxs], hr⟩

theorem encodeList_prefix_injective {α : Type} {enc : α → List UInt8} {P : α → Prop}
    (hEnc : ∀ x y r1 r2, P x → P y → enc x ++ r1 = enc y ++ r2 → x = y ∧ r1 = r2)
    {xs ys : List α} {r1 r2 : List UInt8}
    (hlx : xs.length < 2 ^ 32) (hly : ys.length < 2 ^ 32)
    (hx : ∀ x ∈ xs, P x) (hy : ∀ y ∈ ys, P y)
    (heq : encodeList enc xs ++ r1 = encodeList enc ys ++ r2) :
    xs = ys ∧ r1 = r2 := by
  unfold encodeList at heq
  rw [List.append_assoc, List.append_assoc] at heq
  rcases list_append_eq_of_length_eq (by rw [u32LeBytes_length, u32LeBytes_length]) heq with
    ⟨hlenBytes, hrest⟩
  have hlenU32 := u32LeBytes_injective hlenBytes
  have hlen := u32_ofNat_injective hlx hly hlenU32
  exact flatMap_prefix_injective hEnc hlen hx hy hrest

private theorem hash32_prefix_injective {a b : Hash32} {r1 r2 : List UInt8}
    (ha : a.isValid) (hb : b.isValid)
    (heq : a.toBytes ++ r1 = b.toBytes ++ r2) : a = b ∧ r1 = r2 := by
  have hlen : a.toBytes.length = b.toBytes.length := by
    simp [Hash32.toBytes, Hash32.isValid] at ha hb ⊢
    omega
  rcases list_append_eq_of_length_eq hlen heq with ⟨hbEq, hr⟩
  exact ⟨Hash32.ext hbEq, hr⟩

/-! ### Typed `HashCall` Domains -/

/--
  Typed hash-domain inductive for FormalCash.
  Every distinct cryptographic hash domain has its own constructor and
  1-byte domain separator (`0x01`..`0x07`).
-/
inductive HashCall where
  /-- `0x01`: Note commitment binding asset, amount, blinded seal, auth/policy, and nonce. -/
  | note (assetId : Hash32) (amount : UInt64) (ownerSeal : Hash32)
         (authTag : UInt8) (policyPayload : List UInt8) (nonce : Hash32)
  /-- `0x02`: Blinded seal commitment over a Zcash NU8 outpoint, coin kind, and blinding factor. -/
  | «seal» (txid : Hash32) (vout : UInt32) (coinKindTag : UInt8) (blinding : Hash32)
  /-- `0x03`: Domain-separated opaque 32-byte `OP_RETURN` commitment. -/
  | opret (version : UInt32) (merkleRoot : Hash32)
  /-- `0x04`: Deterministic transition body digest (no free `txDigest` field). -/
  | body (genesisId : Hash32) (assetId : Hash32)
         (inputCommitments : List Hash32) (outputCommitments : List Hash32)
         (burnAmount : UInt64) (blockHeight : UInt64)
  /-- `0x05`: Sorted `assetId → txDigest` Merkle map leaf commitment. -/
  | merkleLeaf (assetId : Hash32) (txDigest : Hash32)
  /-- `0x06`: Binary Merkle map internal node commitment. -/
  | merkleNode (left : Hash32) (right : Hash32)
  /-- `0x07`: Rolling Mint-Authority Seal state commitment. -/
  | mintSeal (genesisId : Hash32) (assetId : Hash32)
             (cap : UInt64) (totalMinted : UInt64) (mintNonce : UInt64)
             (carrierSeal : Hash32)
  deriving DecidableEq, Repr, BEq

namespace HashCall

/-- Distinct 1-byte domain separator tag for each `HashCall` constructor. -/
def domainTag : HashCall → UInt8
  | .note ..       => 0x01
  | .«seal» ..     => 0x02
  | .opret ..      => 0x03
  | .body ..       => 0x04
  | .merkleLeaf .. => 0x05
  | .merkleNode .. => 0x06
  | .mintSeal ..   => 0x07

/-- Canonical byte encoder `HashCall → List UInt8`. -/
def encode : HashCall → List UInt8
  | .note assetId amount ownerSeal authTag policyPayload nonce =>
      0x01 :: (assetId.toBytes ++ u64LeBytes amount ++ ownerSeal.toBytes ++
        [authTag] ++ encodeBytes policyPayload ++ nonce.toBytes)
  | .«seal» txid vout coinKindTag blinding =>
      0x02 :: (txid.toBytes ++ u32LeBytes vout ++ [coinKindTag] ++ blinding.toBytes)
  | .opret version merkleRoot =>
      0x03 :: (u32LeBytes version ++ merkleRoot.toBytes)
  | .body genesisId assetId inputs outputs burnAmount blockHeight =>
      0x04 :: (genesisId.toBytes ++ assetId.toBytes ++
        encodeList Hash32.toBytes inputs ++ encodeList Hash32.toBytes outputs ++
        u64LeBytes burnAmount ++ u64LeBytes blockHeight)
  | .merkleLeaf assetId txDigest =>
      0x05 :: (assetId.toBytes ++ txDigest.toBytes)
  | .merkleNode left right =>
      0x06 :: (left.toBytes ++ right.toBytes)
  | .mintSeal genesisId assetId cap totalMinted mintNonce carrierSeal =>
      0x07 :: (genesisId.toBytes ++ assetId.toBytes ++
        u64LeBytes cap ++ u64LeBytes totalMinted ++ u64LeBytes mintNonce ++
        carrierSeal.toBytes)

/--
  Well-formedness predicate (`GoodHashCall` / `GoodSeed`) ensuring all embedded
  `Hash32` values are 32 bytes and variable-length fields fit within `UInt32`.
-/
def GoodHashCall : HashCall → Prop
  | .note assetId _ ownerSeal _ policyPayload nonce =>
      assetId.isValid ∧ ownerSeal.isValid ∧ policyPayload.length < 2 ^ 32 ∧ nonce.isValid
  | .«seal» txid _ _ blinding =>
      txid.isValid ∧ blinding.isValid
  | .opret _ merkleRoot =>
      merkleRoot.isValid
  | .body genesisId assetId inputs outputs _ _ =>
      genesisId.isValid ∧ assetId.isValid ∧
      inputs.length < 2 ^ 32 ∧ (∀ h ∈ inputs, h.isValid) ∧
      outputs.length < 2 ^ 32 ∧ (∀ h ∈ outputs, h.isValid)
  | .merkleLeaf assetId txDigest =>
      assetId.isValid ∧ txDigest.isValid
  | .merkleNode left right =>
      left.isValid ∧ right.isValid
  | .mintSeal genesisId assetId _ _ _ carrierSeal =>
      genesisId.isValid ∧ assetId.isValid ∧ carrierSeal.isValid

/-- Alias matching the `lean-crypto-verification` playbook naming. -/
abbrev GoodSeed := GoodHashCall

theorem encode_head? (c : HashCall) : (encode c).head? = some c.domainTag := by
  cases c <;> rfl

/-- Distinct `HashCall` domains never produce identical byte encodings. -/
theorem encode_domain_disjoint (c1 c2 : HashCall)
    (h : c1.domainTag ≠ c2.domainTag) : encode c1 ≠ encode c2 := by
  intro heq
  have hhead := congrArg List.head? heq
  rw [encode_head?, encode_head?] at hhead
  injection hhead with htag
  exact h htag

private theorem u64_prefix_injective {a b : UInt64} {r1 r2 : List UInt8}
    (heq : u64LeBytes a ++ r1 = u64LeBytes b ++ r2) : a = b ∧ r1 = r2 := by
  rcases list_append_eq_of_length_eq (by rw [u64LeBytes_length, u64LeBytes_length]) heq with
    ⟨hb, hr⟩
  exact ⟨u64LeBytes_injective hb, hr⟩

private theorem u32_prefix_injective {a b : UInt32} {r1 r2 : List UInt8}
    (heq : u32LeBytes a ++ r1 = u32LeBytes b ++ r2) : a = b ∧ r1 = r2 := by
  rcases list_append_eq_of_length_eq (by rw [u32LeBytes_length, u32LeBytes_length]) heq with
    ⟨hb, hr⟩
  exact ⟨u32LeBytes_injective hb, hr⟩

private theorem byte_prefix_injective {a b : UInt8} {r1 r2 : List UInt8}
    (heq : [a] ++ r1 = [b] ++ r2) : a = b ∧ r1 = r2 := by
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
  exact heq

/-- Canonical encoding is injective across all well-formed `HashCall` inputs. -/
theorem encode_injective (c1 c2 : HashCall)
    (hg1 : GoodHashCall c1) (hg2 : GoodHashCall c2)
    (heq : encode c1 = encode c2) : c1 = c2 := by
  cases c1 <;> cases c2
  -- Eliminate all cross-domain pairs via domain tags
  case note.«seal» | note.opret | note.body | note.merkleLeaf | note.merkleNode | note.mintSeal
     | «seal».note | «seal».opret | «seal».body | «seal».merkleLeaf | «seal».merkleNode | «seal».mintSeal
     | opret.note | opret.«seal» | opret.body | opret.merkleLeaf | opret.merkleNode | opret.mintSeal
     | body.note | body.«seal» | body.opret | body.merkleLeaf | body.merkleNode | body.mintSeal
     | merkleLeaf.note | merkleLeaf.«seal» | merkleLeaf.opret | merkleLeaf.body | merkleLeaf.merkleNode | merkleLeaf.mintSeal
     | merkleNode.note | merkleNode.«seal» | merkleNode.opret | merkleNode.body | merkleNode.merkleLeaf | merkleNode.mintSeal
     | mintSeal.note | mintSeal.«seal» | mintSeal.opret | mintSeal.body | mintSeal.merkleLeaf | mintSeal.merkleNode =>
    exact absurd heq (encode_domain_disjoint _ _ (by simp [domainTag]))
  case note.note a1 amt1 s1 t1 p1 n1 a2 amt2 s2 t2 p2 n2 =>
    rcases hg1 with ⟨ha1, hs1, hp1, hn1⟩
    rcases hg2 with ⟨ha2, hs2, hp2, hn2⟩
    simp only [encode, List.cons.injEq, true_and, List.append_assoc] at heq
    rcases hash32_prefix_injective ha1 ha2 heq with ⟨rfl, h1⟩
    rcases u64_prefix_injective h1 with ⟨rfl, h2⟩
    rcases hash32_prefix_injective hs1 hs2 h2 with ⟨rfl, h3⟩
    rcases byte_prefix_injective h3 with ⟨rfl, h4⟩
    rcases encodeBytes_prefix_injective hp1 hp2 h4 with ⟨rfl, h5⟩
    have hn : n1 = n2 := Hash32.ext h5
    subst hn; rfl
  case «seal».«seal» tx1 v1 ck1 b1 tx2 v2 ck2 b2 =>
    rcases hg1 with ⟨htx1, hb1⟩
    rcases hg2 with ⟨htx2, hb2⟩
    simp only [encode, List.cons.injEq, true_and, List.append_assoc] at heq
    rcases hash32_prefix_injective htx1 htx2 heq with ⟨rfl, h1⟩
    rcases u32_prefix_injective h1 with ⟨rfl, h2⟩
    rcases byte_prefix_injective h2 with ⟨rfl, h3⟩
    have hb : b1 = b2 := Hash32.ext h3
    subst hb; rfl
  case opret.opret v1 r1 v2 r2 =>
    simp only [encode, List.cons.injEq, true_and] at heq
    rcases u32_prefix_injective heq with ⟨rfl, h1⟩
    have hr : r1 = r2 := Hash32.ext h1
    subst hr; rfl
  case body.body g1 a1 in1 out1 b1 h1 g2 a2 in2 out2 b2 h2 =>
    rcases hg1 with ⟨hg1', ha1, hin1Len, hin1, hout1Len, hout1⟩
    rcases hg2 with ⟨hg2', ha2, hin2Len, hin2, hout2Len, hout2⟩
    simp only [encode, List.cons.injEq, true_and, List.append_assoc] at heq
    rcases hash32_prefix_injective hg1' hg2' heq with ⟨rfl, k1⟩
    rcases hash32_prefix_injective ha1 ha2 k1 with ⟨rfl, k2⟩
    rcases encodeList_prefix_injective (P := Hash32.isValid)
      (fun _ _ _ _ hx hy h => hash32_prefix_injective hx hy h)
      hin1Len hin2Len hin1 hin2 k2 with ⟨rfl, k3⟩
    rcases encodeList_prefix_injective (P := Hash32.isValid)
      (fun _ _ _ _ hx hy h => hash32_prefix_injective hx hy h)
      hout1Len hout2Len hout1 hout2 k3 with ⟨rfl, k4⟩
    rcases u64_prefix_injective k4 with ⟨rfl, k5⟩
    have hh : h1 = h2 := u64LeBytes_injective k5
    subst hh; rfl
  case merkleLeaf.merkleLeaf a1 d1 a2 d2 =>
    rcases hg1 with ⟨ha1, _⟩
    rcases hg2 with ⟨ha2, _⟩
    simp only [encode, List.cons.injEq, true_and] at heq
    rcases hash32_prefix_injective ha1 ha2 heq with ⟨rfl, h1⟩
    have hd : d1 = d2 := Hash32.ext h1
    subst hd; rfl
  case merkleNode.merkleNode l1 r1 l2 r2 =>
    rcases hg1 with ⟨hl1, _⟩
    rcases hg2 with ⟨hl2, _⟩
    simp only [encode, List.cons.injEq, true_and] at heq
    rcases hash32_prefix_injective hl1 hl2 heq with ⟨rfl, h1⟩
    have hr : r1 = r2 := Hash32.ext h1
    subst hr; rfl
  case mintSeal.mintSeal g1 a1 c1 m1 n1 s1 g2 a2 c2 m2 n2 s2 =>
    rcases hg1 with ⟨hg1', ha1, _⟩
    rcases hg2 with ⟨hg2', ha2, _⟩
    simp only [encode, List.cons.injEq, true_and, List.append_assoc] at heq
    rcases hash32_prefix_injective hg1' hg2' heq with ⟨rfl, k1⟩
    rcases hash32_prefix_injective ha1 ha2 k1 with ⟨rfl, k2⟩
    rcases u64_prefix_injective k2 with ⟨rfl, k3⟩
    rcases u64_prefix_injective k3 with ⟨rfl, k4⟩
    rcases u64_prefix_injective k4 with ⟨rfl, k5⟩
    have hs : s1 = s2 := Hash32.ext k5
    subst hs; rfl

end HashCall

end FormalCash
