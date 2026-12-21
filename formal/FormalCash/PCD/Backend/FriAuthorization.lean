import FormalCash.PCD.Backend.FriSettlementWitness

namespace FormalCash.PCD.FriAuthorization

open Qualification FriSettlementWitness FriLocalStep AuthenticatedReplay

/-- The bytes of the deployed one-asset monetary map and version-one anchor. -/
def monetaryHash (payload : List UInt8) : Hash32 :=
  ⟨digestBytes (hashBytes 12 payload)⟩

def assetLeaf (asset transition : Hash32) : Hash32 :=
  monetaryHash ([5] ++ asset.toBytes ++ transition.toBytes)

def assetAnchor (asset transition : Hash32) : Hash32 :=
  monetaryHash ([3] ++ u32LeBytes 1 ++ (assetLeaf asset transition).toBytes)

theorem asset_leaf_uses_typed_encoding (asset transition : Hash32) :
    assetLeaf asset transition = monetaryHash (HashCall.encode (.merkleLeaf asset transition)) := rfl

theorem asset_anchor_uses_typed_encoding (asset transition : Hash32) :
    assetAnchor asset transition = monetaryHash (HashCall.encode (.opret 1 (assetLeaf asset transition))) := rfl

/-- The checked equality at the end of the asset-map portion of the
    monetary circuit, expressed using the reconstructed digest bytes. -/
def AssetMapRow (fact : EventFactV1) (asset transition : Hash32) : Prop :=
  fact.anchor = assetAnchor asset transition

/-- The two typed hash calls used by the singleton map agree with the
    monetary Poseidon2 byte hash at their exact inputs. -/
structure HashMatches (hash : Model.HashOracle) (asset transition : Hash32) : Prop where
  leaf : hash.evalCall (.merkleLeaf asset transition) = assetLeaf asset transition
  anchor : hash.evalCall (.opret 1 (assetLeaf asset transition)) = assetAnchor asset transition

theorem projected_fact_binds_unique_output {network : UInt8} {block : BlockEffects}
    {position : Nat} {effects : TxEffects} {fact : EventFactV1}
    (projected : PCD.project network block position effects = some fact) :
    ∃ payload, effects.oprets = [payload] ∧ Hash32.ofBytes? payload = some fact.anchor := by
  unfold PCD.project at projected
  split at projected
  next payload selection =>
    simp only [Option.bind_eq_bind, Option.bind] at projected
    split at projected
    next => contradiction
    next anchor parsed =>
      dsimp at projected
      split at projected
      next first carrierLayout =>
        split at projected
        · contradiction
        · cases projected
          exact ⟨payload, selection, parsed⟩
      next first second carrierLayout =>
        split at projected
        · contradiction
        · split at projected
          · contradiction
          · cases projected
            exact ⟨payload, selection, parsed⟩
      next => contradiction
  next => contradiction

theorem indexed_fact_binds_confirmed_opret {chain : Model.CanonicalZcashChain}
    {tx : Spec.ZcashV7Tx} (confirmed : chain.confirmed tx)
    {network : UInt8} {block : BlockEffects} {position : Nat} {effects : TxEffects}
    {fact : EventFactV1}
    (projected : PCD.project network block position effects = some fact)
    (payloads : effects.oprets = Spec.opReturnPayloads tx.outputs) :
    tx.opret = some fact.anchor := by
  obtain ⟨payload, unique, parsed⟩ := projected_fact_binds_unique_output projected
  rw [chain.unique_opret tx confirmed, Spec.extractUniqueOpret, ← payloads, unique]
  exact parsed

def singleAssetWitness (tx : Spec.ZcashV7Tx) (asset transition : Hash32) : Model.WitnessAnchor :=
  ⟨tx, [⟨asset, transition⟩], 1⟩

theorem checked_asset_map_authorizes {hash : Model.HashOracle} {chain : Model.CanonicalZcashChain}
    {tx : Spec.ZcashV7Tx} {fact : EventFactV1} {asset transition : Hash32}
    (confirmed : chain.confirmed tx) (opret : tx.opret = some fact.anchor)
    (validAsset : asset.isValid) (validTransition : transition.isValid)
    (hashes : HashMatches hash asset transition) (checked : AssetMapRow fact asset transition) :
    (singleAssetWitness tx asset transition).anchors hash chain asset transition := by
  refine ⟨confirmed, rfl, by simp [singleAssetWitness], ?_, ?_⟩
  · intro entry member
    obtain rfl : entry = (⟨asset, transition⟩ : Spec.MerkleEntry) := by
      simpa [singleAssetWitness] using member
    exact ⟨validAsset, validTransition⟩
  · change tx.opret = some (hash.evalCall (.opret 1 (Spec.merkleMapRoot hash.evalCall [⟨asset, transition⟩])))
    rw [Spec.merkleMapRoot, hashes.leaf, hashes.anchor, opret, checked]

/-- Construct the authorization witness from the authenticated fact and
    the checked singleton map, then use the checked monetary rows. -/
theorem monetary_settlement_from_authorized_map {view : SettlementView} {event : Event}
    {history : List Event} {inputs outputs : List (List Nat)}
    (amounts : AmountRows event.action inputs outputs)
    (ledger : LedgerLinks history event inputs outputs)
    {a b : FactPaths} {count blockIndex eventIndex : Nat} {root : Digest}
    (bindings : ComparedOpenings a b count)
    (observed : Authenticates a count blockIndex eventIndex root)
    (canonical : Authenticates b count blockIndex eventIndex root)
    {tx : Spec.ZcashV7Tx} {transition : Hash32}
    (txAt : view.txAt event.ordinal = some tx)
    (indexed : view.factFor tx = some b.fact)
    (confirmed : view.chain.confirmed tx)
    {network : UInt8} {block : BlockEffects} {position : Nat} {effects : TxEffects}
    (projectedFact : PCD.project network block position effects = some b.fact)
    (payloads : effects.oprets = Spec.opReturnPayloads tx.outputs)
    (validAsset : view.asset.isValid) (validTransition : transition.isValid)
    (hashes : HashMatches view.hash view.asset transition)
    (mapRow : AssetMapRow a.fact view.asset transition)
    (projection : view.project a.fact transition = some event)
    {genesisAuthority : Spec.ZcashOutpoint}
    (slots : CarrierSlots view.carrierFor genesisAuthority a.fact event.action event.inputs) :
    CanonicalReplay.Local history event ∧ Settled view event ∧
      (event.action = .mint → Consumes b.fact genesisAuthority) := by
  have sameFact := authenticated_fact_matches_index bindings observed canonical
  have opret := indexed_fact_binds_confirmed_opret confirmed projectedFact payloads
  have authority := checked_asset_map_authorizes confirmed opret validAsset validTransition hashes
    (sameFact ▸ mapRow)
  exact monetary_settlement_from_checked_rows amounts ledger bindings observed canonical
    txAt indexed authority projection slots

end FormalCash.PCD.FriAuthorization
