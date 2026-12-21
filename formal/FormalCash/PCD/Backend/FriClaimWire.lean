import FormalCash.PCD.Backend.Fri

namespace FormalCash.PCD.FriClaimWire

open Fri

/-- The fixed widths checked by the full-claim wire decoder. The root bound
    rules out loss of information in its UInt64-to-UInt32 wire encoding. -/
structure Canonical (note : NoteClaim) : Prop where
  genesis : note.context.genesis.isValid
  asset : note.context.asset.isValid
  event : note.eventId.isValid
  commitment : note.commitment.isValid
  prefixSize : note.prefixRoot.size = 8
  prefixWords : ∀ word ∈ note.prefixRoot.toList, word.toNat < 2 ^ 32

private theorem flatWordsLength (words : List UInt64) :
    (words.flatMap fun word => u32LeBytes (UInt32.ofNat word.toNat)).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [List.flatMap_cons, List.length_append, u32LeBytes_length, ih, List.length_cons]
    omega

private theorem prefixLength {note : NoteClaim} (valid : Canonical note) :
    (digestBytes note.prefixRoot).length = 32 := by
  unfold digestBytes
  rw [flatWordsLength, Array.length_toList, valid.prefixSize]

theorem full_claim_length {note : NoteClaim} (valid : Canonical note) :
    note.encode.length = 178 := by
  simp only [NoteClaim.encode, List.length_append, List.length_cons, List.length_nil,
    Hash32.toBytes, u32LeBytes_length, prefixLength valid]
  have genesis := valid.genesis
  have asset := valid.asset
  have event := valid.event
  have commitment := valid.commitment
  change note.context.genesis.bytes.length = 32 at genesis
  change note.context.asset.bytes.length = 32 at asset
  change note.eventId.bytes.length = 32 at event
  change note.commitment.bytes.length = 32 at commitment
  rw [genesis, asset, event, commitment]
  decide

private theorem prefix_decode {left right : List UInt64}
    (lc : ∀ word ∈ left, word.toNat < 2 ^ 32)
    (rc : ∀ word ∈ right, word.toNat < 2 ^ 32)
    (eq : left.flatMap (fun word => u32LeBytes (UInt32.ofNat word.toNat)) =
      right.flatMap (fun word => u32LeBytes (UInt32.ofNat word.toNat))) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons word tail =>
      have len := congrArg List.length eq
      simp only [flatWordsLength, List.length_nil, List.length_cons] at len
      omega
  | cons word tail ih =>
    cases right with
    | nil =>
      have len := congrArg List.length eq
      simp only [flatWordsLength, List.length_nil, List.length_cons] at len
      omega
    | cons other rest =>
      simp only [List.flatMap_cons] at eq
      obtain ⟨head, followed⟩ := List.append_inj eq (by simp only [u32LeBytes_length])
      have integers := congrArg UInt32.toNat (u32LeBytes_injective head)
      have lh := lc word (by simp)
      have rh := rc other (by simp)
      simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt lh, Nat.mod_eq_of_lt rh] at integers
      rw [UInt64.toNat_inj.mp integers]
      exact congrArg (List.cons other) (ih
        (fun w member => lc w (List.mem_cons_of_mem _ member))
        (fun w member => rc w (List.mem_cons_of_mem _ member)) followed)

theorem digest_bytes_injective {left right : Digest}
    (lc : ∀ word ∈ left.toList, word.toNat < 2 ^ 32)
    (rc : ∀ word ∈ right.toList, word.toNat < 2 ^ 32)
    (eq : digestBytes left = digestBytes right) : left = right :=
  Array.toList_inj.mp (prefix_decode lc rc eq)

theorem digest_bytes_length (digest : Digest) :
    (digestBytes digest).length = 4 * digest.size := by
  rw [digestBytes, flatWordsLength, Array.length_toList]

private theorem rank_decode {left right : UInt16}
    (same : [UInt8.ofNat left.toNat, UInt8.ofNat (left.toNat / 256)] =
      [UInt8.ofNat right.toNat, UInt8.ofNat (right.toNat / 256)]) : left = right := by
  have h := List.cons.inj same
  have lo := congrArg UInt8.toNat h.1
  have hi := congrArg UInt8.toNat (List.cons.inj h.2).1
  have hl := left.toNat_lt
  have hr := right.toNat_lt
  simp only [UInt8.toNat_ofNat'] at lo hi
  apply UInt16.toNat_inj.mp
  omega

private theorem context_ext {a b : ClaimContext}
    (network : a.network = b.network) (genesis : a.genesis = b.genesis) (asset : a.asset = b.asset) :
    a = b := by
  cases a
  cases b
  simp_all

theorem canonical_claim_bytes_injective {left right : NoteClaim}
    (lc : Canonical left) (rc : Canonical right) (same : left.encode = right.encode) :
    left = right := by
  have hashLen {a b : Hash32} (ha : a.isValid) (hb : b.isValid) :
      a.toBytes.length = b.toBytes.length := ha.trans hb.symm
  simp only [NoteClaim.encode, List.append_assoc] at same
  have body := (List.append_right_inj ("FCQ1".toUTF8.data.toList)).mp same
  simp only [List.cons_append, List.nil_append] at body
  have flags := (List.cons.inj (List.cons.inj body).2).2
  obtain ⟨network, fields⟩ := List.cons.inj flags
  obtain ⟨genesis, fields⟩ := List.append_inj fields (hashLen lc.genesis rc.genesis)
  obtain ⟨asset, fields⟩ := List.append_inj fields (hashLen lc.asset rc.asset)
  obtain ⟨event, fields⟩ := List.append_inj fields (hashLen lc.event rc.event)
  obtain ⟨slot, fields⟩ := List.cons.inj fields
  obtain ⟨commitment, fields⟩ := List.append_inj fields (hashLen lc.commitment rc.commitment)
  obtain ⟨rootCode, fields⟩ :=
    List.append_inj fields ((prefixLength lc).trans (prefixLength rc).symm)
  obtain ⟨height, fields⟩ := List.append_inj fields (by simp only [u32LeBytes_length])
  obtain ⟨position, rank⟩ := List.append_inj fields (by simp only [u32LeBytes_length])
  have context := context_ext network (Hash32.ext genesis) (Hash32.ext asset)
  have samePrefix : left.prefixRoot = right.prefixRoot :=
    Array.toList_inj.mp (prefix_decode lc.prefixWords rc.prefixWords rootCode)
  have sameEvent := Hash32.ext event
  have sameCommitment := Hash32.ext commitment
  have sameHeight := u32LeBytes_injective height
  have samePosition := u32LeBytes_injective position
  have sameRank := rank_decode rank
  cases left
  cases right
  simp_all

/-- Equality of the concrete public statement words is equality of every
    canonical claim field, including the output slot and settlement prefix. -/
theorem canonical_claim_words_injective {left right : NoteClaim} {words : List Nat}
    (lc : Canonical left) (rc : Canonical right)
    (l : packWords left.encode = some words) (r : packWords right.encode = some words) :
    left = right :=
  canonical_claim_bytes_injective lc rc ((unpack_pack_words l).symm.trans (unpack_pack_words r))

end FormalCash.PCD.FriClaimWire
