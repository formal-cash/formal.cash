import FormalCash.PCD.Backend.FriClaimWire

namespace FormalCash.PCD.ClaimV2
open FriClaimWire

def unconditional : List UInt8 := [133,46,123,93,184,100,136,27,88,208,235,101,48,97,72,4,246,110,198,59,34,33,23,119,4,32,118,52,123,135,196,63]

/-- Reuse the field layout after the six tag and ruleset bytes.
    prefixRoot is the receipt lineage in V2. The old rank must be zero. -/
structure Claim where
  fields : NoteClaim
  policy : Hash32

structure Valid (q : Claim) : Prop where
  canonical : Canonical q.fields
  rank : q.fields.eventRank = 0
  slot : q.fields.outputIndex ≤ 1
  policy : q.policy.toBytes = unconditional

def tag : List UInt8 := [70, 67, 81, 50, 2, 0]

def encode (q : Claim) : List UInt8 :=
  tag ++ q.fields.encode.drop 6 ++ q.policy.toBytes

theorem claim_length {q : Claim} (h : Valid q) : (encode q).length = 210 := by
  rw [encode, List.length_append, List.length_append, List.length_drop,
    full_claim_length h.canonical, h.policy]
  decide

private theorem restore (n : NoteClaim) :
    [70, 67, 81, 49, 1, 0] ++ n.encode.drop 6 = n.encode := by
  simp only [NoteClaim.encode, List.append_assoc]
  rfl

theorem claim_injective {a b : Claim} (ha : Valid a) (hb : Valid b)
    (eq : encode a = encode b) : a = b := by
  rw [encode, encode, ha.policy, hb.policy] at eq
  have tailEq := (List.append_right_inj tag).mp ((List.append_left_inj unconditional).mp eq)
  have fields := canonical_claim_bytes_injective ha.canonical hb.canonical
    (by rw [← restore a.fields, ← restore b.fields, tailEq])
  have policy : a.policy = b.policy := Hash32.ext (ha.policy.trans hb.policy.symm)
  cases a
  cases b
  simp_all

private theorem unpack_length (words : List Nat) :
    (Fri.unpackWords words).length = 2 * words.length := by
  unfold Fri.unpackWords
  induction words with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have h : (Fri.unpackPair w).length = 2 := rfl
    omega

theorem words_length {q : Claim} {words : List Nat}
    (h : Valid q) (packed : Fri.packWords (encode q) = some words) :
    words.length = 105 := by
  have len := unpack_length words
  rw [Fri.unpack_pack_words packed, claim_length h] at len
  omega

theorem words_injective {a b : Claim} {words : List Nat}
    (ha : Valid a) (hb : Valid b)
    (l : Fri.packWords (encode a) = some words)
    (r : Fri.packWords (encode b) = some words) : a = b :=
  claim_injective ha hb ((Fri.unpack_pack_words l).symm.trans (Fri.unpack_pack_words r))

end FormalCash.PCD.ClaimV2
