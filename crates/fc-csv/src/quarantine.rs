//! ZIP 333 index-0 `(txid, vout)` outpoint quarantine and co-located multi-asset
//! blank-transition generator.

use std::collections::BTreeMap;

use fc_boundary::{
    CoinKind, Hash32, MerkleEntry, Seal, ZcashOutpoint, bytes_lt, eval_hash_call, u64_le,
};

use crate::{
    AuthProof, CryptoEnv, CsvError, Note, Policy, PolicyWitness, SpendAuth, SpendWitness,
    Transition, TransitionInput, validate_transition,
};

/// Active CSV asset note bound to a specific L1 PQ Bonsai outpoint `(txid, vout)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuarantinedAssetBinding {
    pub genesis_id: Hash32,
    pub asset_id: Hash32,
    pub note: Note,
    pub seal: Seal,
}

/// Wallet-side UTXO quarantine table keyed strictly by `(txid, vout)` (`ZcashOutpoint`),
/// preventing accidental asset burn under ZIP 333 index-0 Bonsai key reuse.
#[derive(Clone, Debug, Default)]
pub struct OutpointQuarantine {
    by_outpoint: BTreeMap<ZcashOutpoint, Vec<QuarantinedAssetBinding>>,
}

impl OutpointQuarantine {
    pub fn new() -> Self {
        Self {
            by_outpoint: BTreeMap::new(),
        }
    }

    /// Register a carrier binding on `binding.seal.outpoint`.
    /// Rejects non-PQ (`LegacyEcdsa`) seals and mismatched `owner_seal` commitments.
    pub fn quarantine_binding(
        &mut self,
        binding: QuarantinedAssetBinding,
        env: &CryptoEnv,
    ) -> Result<(), CsvError> {
        if !binding.seal.is_valid_pq() || binding.seal.coin_kind != CoinKind::PqBonsai {
            return Err(CsvError::LegacyEcdsaCarrier);
        }
        if binding.note.asset_id != binding.asset_id {
            return Err(CsvError::AssetIdMismatch);
        }
        let expected_seal = eval_hash_call(&binding.seal.to_hash_call(), env.hash_fn);
        if expected_seal != binding.note.owner_seal {
            return Err(CsvError::InvalidSealOpening);
        }
        let list = self.by_outpoint.entry(binding.seal.outpoint).or_default();
        if list.iter().any(|b| b.asset_id == binding.asset_id) {
            return Err(CsvError::DuplicateQuarantineAsset {
                outpoint: binding.seal.outpoint,
                asset_id: binding.asset_id,
            });
        }
        list.push(binding);
        Ok(())
    }

    /// Returns `true` if `outpoint` currently carries one or more quarantined CSV notes.
    pub fn is_quarantined(&self, outpoint: &ZcashOutpoint) -> bool {
        self.by_outpoint
            .get(outpoint)
            .map(|v| !v.is_empty())
            .unwrap_or(false)
    }

    /// Inspect all active CSV asset bindings on `outpoint`.
    pub fn bindings_for(&self, outpoint: &ZcashOutpoint) -> &[QuarantinedAssetBinding] {
        self.by_outpoint
            .get(outpoint)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Guard for ordinary ZEC coin selection: rejects spending any quarantined carrier UTXO
    /// without an asset-aware CSV witness transaction.
    pub fn validate_plain_zec_spend(&self, outpoint: &ZcashOutpoint) -> Result<(), CsvError> {
        self.authorize_carrier_spend(outpoint, &[])
    }

    /// Guard for L1 witness tx building: succeeds iff **every** asset bound to `outpoint`
    /// is included in `covered_assets` (either via an explicit transition or a blank transition).
    pub fn authorize_carrier_spend(
        &self,
        outpoint: &ZcashOutpoint,
        covered_assets: &[Hash32],
    ) -> Result<(), CsvError> {
        let Some(bindings) = self.by_outpoint.get(outpoint) else {
            return Ok(());
        };
        let mut missing = Vec::new();
        for b in bindings {
            if !covered_assets.contains(&b.asset_id) {
                missing.push(b.asset_id);
            }
        }
        if !missing.is_empty() {
            return Err(CsvError::QuarantinedOutpoint {
                outpoint: *outpoint,
                missing_assets: missing,
            });
        }
        Ok(())
    }

    /// Generate validated 1-in / 1-out blank (rollover) transitions for all co-located
    /// assets on `outpoint` that are NOT in `explicit_assets`, moving them intact onto
    /// `next_carrier_seal`.
    ///
    /// `sign_for_pubkey(pubkey, body_digest)` supplies off-chain signatures when a co-located
    /// note uses `SlhDsa`, `MlDsa`, or a signed `Policy` (`Vesting`). Standard `BonsaiCarrier`
    /// + `Unconditional` notes require no off-chain signature callback.
    pub fn generate_blank_transitions<F>(
        &self,
        outpoint: &ZcashOutpoint,
        explicit_assets: &[Hash32],
        next_carrier_seal: Seal,
        block_height: u64,
        nonce_tag: u64,
        env: &CryptoEnv,
        sign_for_pubkey: F,
    ) -> Result<Vec<(QuarantinedAssetBinding, Transition, Hash32)>, CsvError>
    where
        F: Fn(&Hash32, &Hash32) -> Option<Hash32>,
    {
        if !next_carrier_seal.is_valid_pq() {
            return Err(CsvError::LegacyEcdsaCarrier);
        }
        let Some(bindings) = self.by_outpoint.get(outpoint) else {
            return Ok(Vec::new());
        };

        let next_owner_seal = next_carrier_seal.blinded(env.hash_fn);
        let mut generated = Vec::new();

        for (idx, binding) in bindings.iter().enumerate() {
            if explicit_assets.contains(&binding.asset_id) {
                continue;
            }

            // Deterministic fresh nonce derived from old nonce, asset_id, next seal, and index.
            let mut nonce_pre = Vec::with_capacity(16 + 32 + 32 + 16);
            nonce_pre.extend_from_slice(b"fc-blank-nonce-1");
            nonce_pre.extend_from_slice(&binding.asset_id);
            nonce_pre.extend_from_slice(&binding.note.nonce);
            nonce_pre.extend_from_slice(&next_owner_seal);
            nonce_pre.extend_from_slice(&u64_le(nonce_tag));
            nonce_pre.extend_from_slice(&u64_le(idx as u64));
            let fresh_nonce = (env.hash_fn)(&nonce_pre);

            let rolled_note = Note {
                asset_id: binding.note.asset_id,
                amount: binding.note.amount,
                owner_seal: next_owner_seal,
                spend_auth: binding.note.spend_auth.clone(),
                policy: binding.note.policy.clone(),
                nonce: fresh_nonce,
            };

            // Build unsigned skeleton first to compute deterministic `body_digest`
            let dummy_witness = SpendWitness {
                seal_opening: binding.seal,
                auth_proof: AuthProof::PolicyOnly,
                policy_witness: PolicyWitness::None,
            };
            let mut tx = Transition {
                inputs: vec![TransitionInput {
                    note: binding.note.clone(),
                    witness: dummy_witness,
                }],
                outputs: vec![rolled_note.clone()],
                burn_amount: 0,
                block_height,
            };

            let digest = tx.body_digest(&binding.genesis_id, &binding.asset_id, env.hash_fn);

            let auth_proof = match &binding.note.spend_auth {
                SpendAuth::BonsaiCarrier => AuthProof::BonsaiCarrierWitness {
                    txid: binding.seal.outpoint.txid,
                    vout: binding.seal.outpoint.vout,
                },
                SpendAuth::SlhDsa(pk) => {
                    let sig = sign_for_pubkey(pk, &digest).ok_or(CsvError::InvalidSpendAuth)?;
                    AuthProof::SlhDsaSig(sig)
                }
                SpendAuth::MlDsa(pk) => {
                    let sig = sign_for_pubkey(pk, &digest).ok_or(CsvError::InvalidSpendAuth)?;
                    AuthProof::MlDsaSig(sig)
                }
                SpendAuth::Policy => AuthProof::PolicyOnly,
            };

            let policy_witness = match &binding.note.policy {
                Policy::Unconditional => PolicyWitness::None,
                Policy::Vesting { beneficiary, .. } => {
                    let sig =
                        sign_for_pubkey(beneficiary, &digest).ok_or(CsvError::InvalidPolicyWitness)?;
                    PolicyWitness::VestingClaim(sig)
                }
                Policy::Threshold { m, signers } => {
                    let needed = *m as usize;
                    let mut sigs = Vec::with_capacity(needed);
                    for signer in signers.iter().take(needed) {
                        let sig = sign_for_pubkey(signer, &digest)
                            .ok_or(CsvError::InvalidPolicyWitness)?;
                        sigs.push((*signer, sig));
                    }
                    PolicyWitness::ThresholdSigs(sigs)
                }
                Policy::Htlc {
                    refund,
                    timeout_height,
                    ..
                } => {
                    if block_height < *timeout_height {
                        return Err(CsvError::BlankTransitionUnsupportedPolicy);
                    }
                    let sig =
                        sign_for_pubkey(refund, &digest).ok_or(CsvError::InvalidPolicyWitness)?;
                    PolicyWitness::HtlcRefund(sig)
                }
            };

            tx.inputs[0].witness = SpendWitness {
                seal_opening: binding.seal,
                auth_proof,
                policy_witness,
            };

            let verified_digest =
                validate_transition(env, &binding.genesis_id, &binding.asset_id, &tx)?;

            let new_binding = QuarantinedAssetBinding {
                genesis_id: binding.genesis_id,
                asset_id: binding.asset_id,
                note: rolled_note,
                seal: next_carrier_seal,
            };
            generated.push((new_binding, tx, verified_digest));
        }

        Ok(generated)
    }

    /// Atomically authorize and commit a carrier UTXO spend, releasing `spent_outpoint`
    /// and registering any newly created / rolled-over carrier bindings.
    pub fn commit_carrier_spend(
        &mut self,
        spent_outpoint: &ZcashOutpoint,
        covered_assets: &[Hash32],
        new_bindings: Vec<QuarantinedAssetBinding>,
        env: &CryptoEnv,
    ) -> Result<(), CsvError> {
        self.authorize_carrier_spend(spent_outpoint, covered_assets)?;
        self.by_outpoint.remove(spent_outpoint);
        for b in new_bindings {
            self.quarantine_binding(b, env)?;
        }
        Ok(())
    }
}

/// Sort `(asset_id, tx_digest)` pairs into a canonical `MerkleEntry` vector,
/// rejecting duplicate `asset_id` entries.
pub fn build_sorted_merkle_entries(
    mut entries: Vec<MerkleEntry>,
) -> Result<Vec<MerkleEntry>, CsvError> {
    entries.sort_by(|a, b| {
        if a.asset_id == b.asset_id {
            core::cmp::Ordering::Equal
        } else if bytes_lt(&a.asset_id, &b.asset_id) {
            core::cmp::Ordering::Less
        } else {
            core::cmp::Ordering::Greater
        }
    });
    for w in entries.windows(2) {
        if w[0].asset_id == w[1].asset_id {
            return Err(CsvError::UnsortedOrDuplicateMerkleMap);
        }
    }
    Ok(entries)
}
