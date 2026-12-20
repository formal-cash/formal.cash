import FormalCash.PCD.SettlementHash

namespace FormalCash.PCD

open FormalCash

structure ClaimContext where
  network : UInt8
  genesis : Hash32
  asset : Hash32
  deriving DecidableEq

structure NoteClaim where
  context : ClaimContext
  eventId : Hash32
  outputIndex : UInt8
  commitment : Hash32
  prefixRoot : Digest
  height : UInt32
  txPosition : UInt32
  eventRank : UInt16

def NoteClaim.encode (note : NoteClaim) : List UInt8 :=
  "FCQ1".toUTF8.data.toList ++ [1, 0, note.context.network] ++
    note.context.genesis.toBytes ++ note.context.asset.toBytes ++ note.eventId.toBytes ++
    [note.outputIndex] ++ note.commitment.toBytes ++ digestBytes note.prefixRoot ++
    u32LeBytes note.height ++ u32LeBytes note.txPosition ++
    [UInt8.ofNat note.eventRank.toNat, UInt8.ofNat (note.eventRank.toNat / 256)]

def outputLT (left right : NoteClaim) : Bool :=
  if left.eventId == right.eventId then left.outputIndex < right.outputIndex
  else left.eventId.toBytes.map UInt8.toNat < right.eventId.toBytes.map UInt8.toNat

structure PairClaim where
  left : NoteClaim
  right : NoteClaim

def PairClaim.mkOrdered (left right : NoteClaim) : Option PairClaim :=
  if left.context = right.context ∧ outputLT left right then some ⟨left, right⟩ else none

def PairClaim.encode (pair : PairClaim) : List UInt8 :=
  "FCP1".toUTF8.data.toList ++ pair.left.encode ++ pair.right.encode

def eventId (context : ClaimContext) (txid transition : Hash32) : Hash32 :=
  ⟨digestBytes (hashBytes 4 ([context.network] ++ context.genesis.toBytes ++
    context.asset.toBytes ++ txid.toBytes ++ transition.toBytes))⟩

end FormalCash.PCD
