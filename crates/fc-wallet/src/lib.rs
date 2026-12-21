//! `fc-wallet`: High-level Path 2 wallet state machine for `formal_cash`.
//!
//! Manages:
//! - Shielded PQ-PCD consignments (`ProofBundle`, constant-size `FoldedPcdBundle`, and
//!   zero-ancestor-replay `fc_csv::FoldedConsignment`),
//! - Automatic **ZIP 333 index-0 `(txid, vout)` outpoint quarantine** (blocking accidental
//!   asset burn on plain ZEC spends & emitting blank rollover transitions for co-located assets),
//! - Automatic **`expiry_height` pending-tx recovery** under Zcash's no-RBF rule (releasing
//!   quarantined carrier outpoints and rolling back pending state when `chain_height > expiry_height`),
//! - **Post-Quantum Duplex SpongeWrap AEAD + Hybrid ML-KEM-768** encrypted wallet backup &
//!   fresh-wallet recovery (`backup`),
//! - **C-ABI Mobile/Native FFI surface** (`ffi`, `include/fc_wallet.h`, `include/module.modulemap`).

#![deny(unsafe_code)]

use std::collections::BTreeMap;
use std::time::Instant;

use fc_air::{
    Kb, MintAir, MintWitness, PolicyAir, PolicyModeWitness, PolicyWitness as AirPolicyWitness,
    TransferAir, TransferInputNote, TransferOutputNote, TransferWitness, bytes32_to_digest_lossy,
    poseidon2_htlc_preimage, poseidon2_note, poseidon2_seal, u32_to_u16_limbs, u64_to_u16_limbs,
};
use fc_boundary::{CoinKind, Hash32, Seal, ZcashOutpoint, pure_hash};
use fc_csv::{
    AssetGenesis, ConsignmentProofMode, CryptoEnv, CsvError, FoldedConsignment, Note,
    OutpointQuarantine, PROOF_CHAIN_STEP_MINT, Policy, ProofChainConsignment, ProofChainHop,
    QuarantinedAssetBinding, SpendAuth, Transition, derive_sim_pubkey, sign_sim_pq,
    verify_folded_consignment, verify_hybrid_consignment, verify_proof_chain_consignment,
};
use fc_pcd::{
    BundleVerifyError, FoldStepInput, FoldedPcdBundle, ProofBundle, StepKind,
    build_bonsai_carrier_tx, fold_pcd_step, prove_bundle_with_carrier, verify_folded_bundle,
    verify_folded_pcd_proof, verify_proof_bundle, verify_proof_chain_hop_whir,
};
use fc_zcash::{
    ConfirmationPolicy, ConfirmationTier, ExpiryStateMachine, Nu8V7WireTx, ZcashError,
    derive_bonsai_pubkey,
};
use serde::{Deserialize, Serialize};

pub mod backup;
#[cfg(feature = "pcd-fri")]
pub mod recursive_wallet;
#[allow(unsafe_code)]
pub mod ffi;

pub use backup::{
    BACKUP_BLOB_MAGIC, BACKUP_BLOB_VERSION, BackupError, EncryptedWalletBackup, KemEnvelope,
    MAX_BACKUP_BLOB_BYTES, ML_KEM_768_CT_LEN, ML_KEM_768_EK_LEN, X25519_KEY_LEN, XWING_CT_LEN,
    XWING_LABEL, XWING_PK_LEN, XWING_SK_LEN, XWingKem, decrypt_backup_blob,
    decrypt_xwing_backup_blob, duplex_aead_open, duplex_aead_seal, encrypt_backup_blob,
    encrypt_xwing_backup_blob, encrypt_xwing_backup_blob_derand, keccak_f1600, sha3_256,
    shake256_96,
};
pub use fc_csv::{
    ConsignmentModeFlag, DEFAULT_HYBRID_CHECKPOINT_THRESHOLD, HybridConsignment,
    RecursiveCheckpoint,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WalletError {
    Csv(CsvError),
    Zcash(ZcashError),
    BundleVerify(BundleVerifyError),
    Backup(BackupError),
    UnknownNote(Hash32),
    NoteNotActive(Hash32),
    PlainZecUtxoNotFound(ZcashOutpoint),
    UnknownPendingTx(Hash32),
    WalletIdMismatch {
        expected: Hash32,
        actual: Hash32,
    },
    Serialization(String),
    Proving(String),
}

impl From<CsvError> for WalletError {
    fn from(e: CsvError) -> Self {
        WalletError::Csv(e)
    }
}

impl From<ZcashError> for WalletError {
    fn from(e: ZcashError) -> Self {
        WalletError::Zcash(e)
    }
}

impl From<BundleVerifyError> for WalletError {
    fn from(e: BundleVerifyError) -> Self {
        WalletError::BundleVerify(e)
    }
}

impl From<BackupError> for WalletError {
    fn from(e: BackupError) -> Self {
        WalletError::Backup(e)
    }
}

// ============================================================================
// Serializable Note, Policy, Quarantine & Pending-Tx Records
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WalletPolicySpec {
    Unconditional,
    Vesting {
        grant_id: Hash32,
        beneficiary: Hash32,
        cliff_height: u64,
        end_height: u64,
        total_grant: u64,
    },
    Htlc {
        hashlock: Hash32,
        recipient: Hash32,
        refund: Hash32,
        timeout_height: u64,
    },
    Threshold {
        m: u64,
        signers: Vec<Hash32>,
    },
}

impl WalletPolicySpec {
    pub fn to_csv_policy(&self) -> Policy {
        match self {
            WalletPolicySpec::Unconditional => Policy::Unconditional,
            WalletPolicySpec::Vesting {
                grant_id,
                beneficiary,
                cliff_height,
                end_height,
                total_grant,
            } => Policy::Vesting {
                grant_id: *grant_id,
                beneficiary: *beneficiary,
                cliff_height: *cliff_height,
                end_height: *end_height,
                total_grant: *total_grant,
            },
            WalletPolicySpec::Htlc {
                hashlock,
                recipient,
                refund,
                timeout_height,
            } => Policy::Htlc {
                hashlock: *hashlock,
                recipient: *recipient,
                refund: *refund,
                timeout_height: *timeout_height,
            },
            WalletPolicySpec::Threshold { m, signers } => Policy::Threshold {
                m: *m,
                signers: signers.clone(),
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WalletAuthSpec {
    BonsaiCarrier,
    SlhDsa(Hash32),
    MlDsa(Hash32),
    Policy,
}

impl WalletAuthSpec {
    pub fn to_csv_auth(&self) -> SpendAuth {
        match self {
            WalletAuthSpec::BonsaiCarrier => SpendAuth::BonsaiCarrier,
            WalletAuthSpec::SlhDsa(pk) => SpendAuth::SlhDsa(*pk),
            WalletAuthSpec::MlDsa(pk) => SpendAuth::MlDsa(*pk),
            WalletAuthSpec::Policy => SpendAuth::Policy,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum NoteStatus {
    Active,
    LockedPending { txid: Hash32, expiry_height: u32 },
    Spent { txid: Hash32 },
}

/// Complete wallet record for a single FormalCash asset note + its L1 PQ Bonsai carrier seal.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WalletNoteRecord {
    pub note_id: Hash32,
    pub genesis_id: Hash32,
    pub asset_id: Hash32,
    pub cap: u64,
    pub amount: u64,
    pub carrier_txid: Hash32,
    pub carrier_vout: u32,
    pub carrier_value_zat: u64,
    pub seal_blinding: Hash32,
    pub air_blinding_limbs: [u32; 4],
    pub note_nonce: Hash32,
    pub air_nonce_limbs: [u32; 3],
    pub spend_auth: WalletAuthSpec,
    pub policy: WalletPolicySpec,
    pub status: NoteStatus,
}

impl WalletNoteRecord {
    pub fn outpoint(&self) -> ZcashOutpoint {
        ZcashOutpoint {
            txid: self.carrier_txid,
            vout: self.carrier_vout,
        }
    }

    pub fn to_seal(&self) -> Seal {
        Seal {
            outpoint: self.outpoint(),
            coin_kind: CoinKind::PqBonsai,
            blinding: self.seal_blinding,
        }
    }

    pub fn to_csv_note(&self, env: &CryptoEnv) -> Note {
        let seal = self.to_seal();
        Note {
            asset_id: self.asset_id,
            amount: self.amount,
            owner_seal: seal.blinded(env.hash_fn),
            spend_auth: self.spend_auth.to_csv_auth(),
            policy: self.policy.to_csv_policy(),
            nonce: self.note_nonce,
        }
    }

    pub fn to_quarantine_binding(&self, env: &CryptoEnv) -> QuarantinedAssetBinding {
        QuarantinedAssetBinding {
            genesis_id: self.genesis_id,
            asset_id: self.asset_id,
            note: self.to_csv_note(env),
            seal: self.to_seal(),
        }
    }
}

/// Staged pending witness transaction awaiting confirmation or automatic `expiry_height` rollback.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PendingWalletSpend {
    pub txid: Hash32,
    pub submitted_height: u32,
    pub expiry_height: u32,
    pub carrier_tx_wire: Vec<u8>,
    pub spent_note_ids: Vec<Hash32>,
    pub spent_outpoints: Vec<(Hash32, u32)>,
    pub covered_assets_by_outpoint: Vec<((Hash32, u32), Vec<Hash32>)>,
    pub staged_outputs: Vec<WalletNoteRecord>,
    pub staged_step_bundle: Option<ProofBundle>,
    pub staged_folded_bundle: Option<FoldedPcdBundle>,
}

/// Confirmed historical transaction record preserved across backups.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConfirmedTxRecord {
    pub txid: Hash32,
    pub submitted_height: u32,
    pub confirmed_height: u32,
    pub block_hash: Hash32,
    pub carrier_tx_wire: Vec<u8>,
}

/// A recursive `FoldedPcdBundle` paired with the L1 block height at which its final
/// Zcash NU8 v7 PQ Bonsai carrier transaction was anchored (`anchored_height <= expiry_height`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnchoredFoldedBundle {
    pub anchored_height: u32,
    pub bundle: FoldedPcdBundle,
}

/// Versioned serializable snapshot of the complete `Wallet` state.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct WalletSnapshot {
    wallet_id: Hash32,
    owner_seed: Hash32,
    chain_height: u32,
    max_expiry_horizon: u32,
    plain_zec_utxos: Vec<((Hash32, u32), u64)>,
    notes: Vec<WalletNoteRecord>,
    pending_spends: Vec<PendingWalletSpend>,
    confirmed_txs: Vec<ConfirmedTxRecord>,
    step_bundles: Vec<ProofBundle>,
    folded_bundles: Vec<AnchoredFoldedBundle>,
}

// ============================================================================
// High-Level `Wallet` State Machine
// ============================================================================

pub struct Wallet {
    wallet_id: Hash32,
    owner_seed: Hash32,
    chain_height: u32,
    max_expiry_horizon: u32,
    env: CryptoEnv,
    conf_policy: ConfirmationPolicy,
    plain_zec_utxos: BTreeMap<ZcashOutpoint, u64>,
    notes: BTreeMap<Hash32, WalletNoteRecord>,
    quarantine: OutpointQuarantine,
    expiry_tracker: ExpiryStateMachine,
    pending_spends: BTreeMap<Hash32, PendingWalletSpend>,
    confirmed_txs: BTreeMap<Hash32, ConfirmedTxRecord>,
    step_bundles: Vec<ProofBundle>,
    folded_bundles: Vec<AnchoredFoldedBundle>,
}

impl Wallet {
    pub fn new(
        wallet_id: Hash32,
        owner_seed: Hash32,
        initial_height: u32,
        max_expiry_horizon: u32,
    ) -> Self {
        Self {
            wallet_id,
            owner_seed,
            chain_height: initial_height,
            max_expiry_horizon,
            env: CryptoEnv::default(),
            conf_policy: ConfirmationPolicy::default(),
            plain_zec_utxos: BTreeMap::new(),
            notes: BTreeMap::new(),
            quarantine: OutpointQuarantine::new(),
            expiry_tracker: ExpiryStateMachine::new(max_expiry_horizon),
            pending_spends: BTreeMap::new(),
            confirmed_txs: BTreeMap::new(),
            step_bundles: Vec::new(),
            folded_bundles: Vec::new(),
        }
    }

    pub fn wallet_id(&self) -> Hash32 {
        self.wallet_id
    }

    pub fn chain_height(&self) -> u32 {
        self.chain_height
    }

    pub fn offchain_pq_pubkey(&self) -> Hash32 {
        derive_sim_pubkey(&self.owner_seed)
    }

    pub fn bonsai_carrier_pubkey(&self) -> Hash32 {
        derive_bonsai_pubkey(&self.owner_seed)
    }

    pub fn step_bundles(&self) -> &[ProofBundle] {
        &self.step_bundles
    }

    pub fn folded_bundles(&self) -> &[AnchoredFoldedBundle] {
        &self.folded_bundles
    }

    pub fn latest_folded_bundle(&self) -> Option<&FoldedPcdBundle> {
        self.folded_bundles.last().map(|a| &a.bundle)
    }

    pub fn latest_folded_consignment(&self) -> Result<Option<FoldedConsignment>, WalletError> {
        match self.folded_bundles.last() {
            Some(a) => Ok(Some(
                a.bundle.to_folded_consignment(a.anchored_height as u64)?,
            )),
            None => Ok(None),
        }
    }

    /// Total active (unlocked, unspent) balance for `asset_id`.
    pub fn active_balance(&self, asset_id: &Hash32) -> u64 {
        self.notes
            .values()
            .filter(|n| n.asset_id == *asset_id && n.status == NoteStatus::Active)
            .map(|n| n.amount)
            .sum()
    }

    /// Total pending-locked balance for `asset_id`.
    pub fn pending_locked_balance(&self, asset_id: &Hash32) -> u64 {
        self.notes
            .values()
            .filter(|n| {
                n.asset_id == *asset_id && matches!(n.status, NoteStatus::LockedPending { .. })
            })
            .map(|n| n.amount)
            .sum()
    }

    pub fn is_outpoint_quarantined(&self, outpoint: &ZcashOutpoint) -> bool {
        self.quarantine.is_quarantined(outpoint)
    }

    pub fn is_carrier_available(&self, outpoint: &ZcashOutpoint) -> bool {
        self.expiry_tracker.is_available(outpoint)
    }

    pub fn tx_confirmation_tier(&self, txid: &Hash32) -> Option<(u32, ConfirmationTier)> {
        let status = self.expiry_tracker.tx_status(txid)?;
        self.conf_policy
            .evaluate_tx_status(&status, self.chain_height)
    }

    /// Register an ordinary unquarantined ZEC UTXO in the wallet's coin-selection pool.
    pub fn register_plain_zec_utxo(&mut self, outpoint: ZcashOutpoint, value_zat: u64) {
        self.plain_zec_utxos.insert(outpoint, value_zat);
    }

    /// Attempt a plain ZEC spend of `outpoint`.
    ///
    /// **ZIP 333 Quarantine Guard**: Automatically rejects spending ANY `(txid, vout)` outpoint
    /// that carries one or more FormalCash CSV notes (`CsvError::QuarantinedOutpoint`), preventing
    /// accidental asset burn even when the wallet reuses Bonsai key index 0!
    pub fn spend_plain_zec(&mut self, outpoint: &ZcashOutpoint) -> Result<u64, WalletError> {
        self.quarantine.validate_plain_zec_spend(outpoint)?;
        if self.expiry_tracker.is_locked_pending(outpoint) {
            return Err(WalletError::Zcash(ZcashError::NoRbfOutpointLocked {
                outpoint: *outpoint,
                locked_by_txid: [0u8; 32],
            }));
        }
        self.plain_zec_utxos
            .remove(outpoint)
            .ok_or(WalletError::PlainZecUtxoNotFound(*outpoint))
    }

    /// Import an active FormalCash note and immediately quarantine its exact `(txid, vout)`
    /// PQ Bonsai carrier outpoint under ZIP 333.
    pub fn import_quarantined_note(
        &mut self,
        mut record: WalletNoteRecord,
        step_bundle: Option<ProofBundle>,
        folded_bundle: Option<FoldedPcdBundle>,
    ) -> Result<Hash32, WalletError> {
        if let Some(sb) = &step_bundle {
            verify_proof_bundle(sb)?;
        }
        if let Some(fb) = &folded_bundle {
            verify_folded_bundle(fb)?;
        }

        record.status = NoteStatus::Active;
        let note = record.to_csv_note(&self.env);
        let note_id = note.commitment(self.env.hash_fn);
        record.note_id = note_id;

        let binding = record.to_quarantine_binding(&self.env);
        self.quarantine.quarantine_binding(binding, &self.env)?;
        self.expiry_tracker
            .register_quarantined_outpoint(record.outpoint());
        self.notes.insert(note_id, record);

        if let Some(sb) = step_bundle {
            self.step_bundles.push(sb);
        }
        if let Some(fb) = folded_bundle {
            self.folded_bundles.push(AnchoredFoldedBundle {
                anchored_height: self.chain_height,
                bundle: fb,
            });
        }
        Ok(note_id)
    }

    /// Generate validated 1-in/1-out blank rollover transitions for all co-located assets
    /// sharing `carrier_outpoint` (ZIP 333 index-0 multi-asset carrier protection) that are
    /// NOT in `explicit_assets`, moving them intact onto `next_carrier_seal`!
    pub fn prepare_colocated_blank_transitions(
        &self,
        carrier_outpoint: &ZcashOutpoint,
        explicit_assets: &[Hash32],
        next_carrier_seal: Seal,
        nonce_tag: u64,
    ) -> Result<Vec<(QuarantinedAssetBinding, Transition, Hash32)>, WalletError> {
        let my_pk = self.offchain_pq_pubkey();
        let owner_seed = self.owner_seed;
        let generated = self.quarantine.generate_blank_transitions(
            carrier_outpoint,
            explicit_assets,
            next_carrier_seal,
            self.chain_height as u64,
            nonce_tag,
            &self.env,
            |pk, digest| {
                if *pk == my_pk {
                    Some(sign_sim_pq(&owner_seed, digest))
                } else {
                    None
                }
            },
        )?;
        Ok(generated)
    }

    /// Submit a pending Zcash NU8 v7 PQ Bonsai witness transaction spending `spent_note_ids`.
    ///
    /// Enforces:
    /// 1. All `spent_note_ids` exist and are currently `NoteStatus::Active`.
    /// 2. ZIP 333 `OutpointQuarantine::authorize_carrier_spend` confirms every co-located asset
    ///    on each spent carrier outpoint is covered (no silent asset burn!).
    /// 3. Zcash **no-RBF** (`ExpiryStateMachine::submit_pending`) locks the carrier outpoints
    ///    until confirmation or `chain_height > expiry_height`.
    pub fn submit_pending_spend(
        &mut self,
        carrier_tx: Nu8V7WireTx,
        spent_note_ids: Vec<Hash32>,
        additional_covered_assets: &[Hash32],
        staged_outputs: Vec<WalletNoteRecord>,
        staged_step_bundle: Option<ProofBundle>,
        staged_folded_bundle: Option<FoldedPcdBundle>,
    ) -> Result<Hash32, WalletError> {
        if let Some(sb) = &staged_step_bundle {
            verify_proof_bundle(sb)?;
        }
        if let Some(fb) = &staged_folded_bundle {
            verify_folded_bundle(fb)?;
        }

        let mut spent_outpoints = Vec::new();
        let mut covered_by_op: BTreeMap<ZcashOutpoint, Vec<Hash32>> = BTreeMap::new();

        for nid in &spent_note_ids {
            let rec = self
                .notes
                .get(nid)
                .ok_or(WalletError::UnknownNote(*nid))?;
            if rec.status != NoteStatus::Active {
                return Err(WalletError::NoteNotActive(*nid));
            }
            let op = rec.outpoint();
            if !spent_outpoints.contains(&op) {
                spent_outpoints.push(op);
            }
            let entry = covered_by_op.entry(op).or_default();
            if !entry.contains(&rec.asset_id) {
                entry.push(rec.asset_id);
            }
            for extra in additional_covered_assets {
                if !entry.contains(extra) {
                    entry.push(*extra);
                }
            }
        }

        // Enforce ZIP 333 outpoint quarantine coverage BEFORE broadcasting/locking!
        for (op, covered) in &covered_by_op {
            self.quarantine.authorize_carrier_spend(op, covered)?;
        }

        let expiry_height = carrier_tx.expiry_height;
        let carrier_tx_wire = carrier_tx.to_wire_bytes();
        let txid = self
            .expiry_tracker
            .submit_pending(carrier_tx, self.chain_height)?;

        for nid in &spent_note_ids {
            if let Some(rec) = self.notes.get_mut(nid) {
                rec.status = NoteStatus::LockedPending {
                    txid,
                    expiry_height,
                };
            }
        }

        let covered_assets_by_outpoint = covered_by_op
            .into_iter()
            .map(|(op, assets)| ((op.txid, op.vout), assets))
            .collect();

        let spent_outpoints_raw: Vec<(Hash32, u32)> =
            spent_outpoints.iter().map(|op| (op.txid, op.vout)).collect();

        self.pending_spends.insert(
            txid,
            PendingWalletSpend {
                txid,
                submitted_height: self.chain_height,
                expiry_height,
                carrier_tx_wire,
                spent_note_ids,
                spent_outpoints: spent_outpoints_raw,
                covered_assets_by_outpoint,
                staged_outputs,
                staged_step_bundle,
                staged_folded_bundle,
            },
        );

        Ok(txid)
    }

    /// Confirm a pending witness transaction at `confirmed_height <= expiry_height`,
    /// permanently consuming old carrier outpoints, committing new quarantined carrier
    /// bindings, and recording the verified WHIR bundles.
    pub fn confirm_pending_spend(
        &mut self,
        txid: &Hash32,
        confirmed_height: u32,
        block_hash: Hash32,
    ) -> Result<Vec<Hash32>, WalletError> {
        let pending = self
            .pending_spends
            .get(txid)
            .cloned()
            .ok_or(WalletError::UnknownPendingTx(*txid))?;

        self.expiry_tracker
            .confirm_tx(txid, confirmed_height, block_hash)?;
        if confirmed_height > self.chain_height {
            self.chain_height = confirmed_height;
        }
        self.pending_spends.remove(txid);

        for nid in &pending.spent_note_ids {
            if let Some(rec) = self.notes.get_mut(nid) {
                rec.status = NoteStatus::Spent { txid: *txid };
            }
        }

        // Release spent outpoints from quarantine and register all new output bindings.
        for ((op_txid, op_vout), covered) in &pending.covered_assets_by_outpoint {
            let op = ZcashOutpoint {
                txid: *op_txid,
                vout: *op_vout,
            };
            self.quarantine
                .commit_carrier_spend(&op, covered, Vec::new(), &self.env)?;
        }

        let mut created_ids = Vec::with_capacity(pending.staged_outputs.len());
        for mut out_rec in pending.staged_outputs {
            out_rec.status = NoteStatus::Active;
            let csv_note = out_rec.to_csv_note(&self.env);
            let nid = csv_note.commitment(self.env.hash_fn);
            out_rec.note_id = nid;
            let binding = out_rec.to_quarantine_binding(&self.env);
            self.quarantine.quarantine_binding(binding, &self.env)?;
            self.expiry_tracker
                .register_quarantined_outpoint(out_rec.outpoint());
            self.notes.insert(nid, out_rec);
            created_ids.push(nid);
        }

        if let Some(sb) = pending.staged_step_bundle {
            self.step_bundles.push(sb);
        }
        if let Some(fb) = pending.staged_folded_bundle {
            self.folded_bundles.push(AnchoredFoldedBundle {
                anchored_height: confirmed_height,
                bundle: fb,
            });
        }
        self.confirmed_txs.insert(
            *txid,
            ConfirmedTxRecord {
                txid: *txid,
                submitted_height: pending.submitted_height,
                confirmed_height,
                block_hash,
                carrier_tx_wire: pending.carrier_tx_wire,
            },
        );

        Ok(created_ids)
    }

    /// Advance L1 chain height to `new_height`.
    ///
    /// **Automatic `expiry_height` Recovery (No-RBF)**:
    /// Any pending witness tx with `new_height > expiry_height` automatically transitions to
    /// `TxStatus::Expired`, releases its locked carrier `(txid, vout)` outpoints back to
    /// available quarantined inventory (keeping ZIP 333 quarantine intact!), and rolls back
    /// all locked `WalletNoteRecord`s to `NoteStatus::Active`!
    ///
    /// Returns the list of expired & recovered `txid`s.
    pub fn advance_chain_height(&mut self, new_height: u32) -> Vec<Hash32> {
        if new_height > self.chain_height {
            self.chain_height = new_height;
        }
        let expired_txids = self.expiry_tracker.advance_chain_height(self.chain_height);
        for txid in &expired_txids {
            if let Some(pending) = self.pending_spends.remove(txid) {
                for nid in &pending.spent_note_ids {
                    if let Some(rec) = self.notes.get_mut(nid) {
                        rec.status = NoteStatus::Active;
                    }
                }
            }
        }
        expired_txids
    }

    /// Re-verify every stored single-hop `ProofBundle`, recursive `FoldedPcdBundle`, and
    /// `fc_csv::FoldedConsignment` inside this wallet.
    pub fn verify_all_proofs(&self) -> Result<(), WalletError> {
        for sb in &self.step_bundles {
            verify_proof_bundle(sb)?;
        }
        for afb in &self.folded_bundles {
            verify_folded_bundle(&afb.bundle)?;
            let consignment = afb
                .bundle
                .to_folded_consignment(afb.anchored_height as u64)?;
            verify_folded_consignment(&consignment, verify_folded_pcd_proof)?;
        }
        Ok(())
    }

    /// Export a non-recursive, 100% P2P-sound `ProofChainConsignment` containing every
    /// confirmed single-hop WHIR `ProofBundle` in this wallet matching `genesis.asset_id`
    /// (Task R-01).
    pub fn export_proof_chain_consignment(
        &self,
        genesis: AssetGenesis,
    ) -> Result<ProofChainConsignment, WalletError> {
        let expected_asset_kb = bytes32_to_digest_lossy(&genesis.asset_id);
        let expected_asset_words: [u32; 8] =
            core::array::from_fn(|i| expected_asset_kb[i].as_u32());

        let mut hops: Vec<ProofChainHop> = Vec::new();
        for sb in &self.step_bundles {
            if sb.public_inputs.len() >= 8 && sb.public_inputs[0..8] == expected_asset_words {
                let hop = sb
                    .to_proof_chain_hop(genesis.asset_id)
                    .map_err(WalletError::Serialization)?;
                hops.push(hop);
            }
        }
        if hops.is_empty() {
            return Err(WalletError::Csv(CsvError::EmptyProofChain));
        }
        if hops[0].step_kind_tag != PROOF_CHAIN_STEP_MINT {
            return Err(WalletError::Csv(CsvError::ProofChainGenesisNotMint(
                hops[0].step_kind_tag,
            )));
        }
        Ok(ProofChainConsignment { genesis, hops })
    }

    /// Verify a non-recursive `ProofChainConsignment` with 100% adversarial P2P cryptographic
    /// soundness by verifying every single-hop 120-bit KoalaBear Poseidon2-16 WHIR proof and
    /// Zcash NU8 v7 PQ Bonsai carrier transaction back to `AssetGenesis` (Task R-01).
    pub fn verify_proof_chain_consignment_p2p(
        chain: &ProofChainConsignment,
    ) -> Result<usize, WalletError> {
        verify_proof_chain_consignment_p2p(chain)
    }

    /// Export a **Hybrid consignment** (`Option<RecursiveCheckpoint> + short tail_hops`) — the
    /// default mobile-friendly packaging mode.
    ///
    /// When `checkpoint_prefix_hops > 0` and a folded bundle is present, the first
    /// `checkpoint_prefix_hops` hops are compressed into `RecursiveCheckpoint` and only the
    /// remaining tail hops are attached verbatim.
    pub fn export_hybrid_consignment(
        &self,
        genesis: AssetGenesis,
        checkpoint_prefix_hops: usize,
        checkpoint_threshold: usize,
    ) -> Result<HybridConsignment, WalletError> {
        let full_chain = self.export_proof_chain_consignment(genesis.clone())?;
        if checkpoint_prefix_hops > 0 && checkpoint_prefix_hops < full_chain.hops.len() {
            if let Some(folded) = self.latest_folded_bundle() {
                let folded_bytes = folded.to_bytes().map_err(WalletError::Serialization)?;
                let last_cp_hop = &full_chain.hops[checkpoint_prefix_hops - 1];
                let cp = RecursiveCheckpoint {
                    asset_id: genesis.asset_id,
                    checkpointed_hops: checkpoint_prefix_hops as u64,
                    checkpoint_opret_root: last_cp_hop.opret_root,
                    checkpoint_carrier_txid: last_cp_hop.carrier_txid,
                    checkpoint_proof_bytes: folded_bytes,
                    in_circuit_verified: cfg!(feature = "in-circuit-recursion"),
                };
                let tail_hops = full_chain.hops[checkpoint_prefix_hops..].to_vec();
                return Ok(HybridConsignment {
                    genesis,
                    checkpoint: Some(cp),
                    tail_hops,
                    checkpoint_threshold,
                });
            }
        }
        Ok(HybridConsignment {
            genesis,
            checkpoint: None,
            tail_hops: full_chain.hops,
            checkpoint_threshold,
        })
    }

    // ========================================================================
    // Encrypted Consignment Backup & Fresh-Wallet Recovery (Task 7.2)
    // ========================================================================

    fn to_snapshot(&self) -> WalletSnapshot {
        WalletSnapshot {
            wallet_id: self.wallet_id,
            owner_seed: self.owner_seed,
            chain_height: self.chain_height,
            max_expiry_horizon: self.max_expiry_horizon,
            plain_zec_utxos: self
                .plain_zec_utxos
                .iter()
                .map(|(op, val)| ((op.txid, op.vout), *val))
                .collect(),
            notes: self.notes.values().cloned().collect(),
            pending_spends: self.pending_spends.values().cloned().collect(),
            confirmed_txs: self.confirmed_txs.values().cloned().collect(),
            step_bundles: self.step_bundles.clone(),
            folded_bundles: self.folded_bundles.clone(),
        }
    }

    fn from_snapshot(snap: WalletSnapshot, expected_wallet_id: Option<&Hash32>) -> Result<Self, WalletError> {
        if let Some(exp) = expected_wallet_id {
            if snap.wallet_id != *exp {
                return Err(WalletError::WalletIdMismatch {
                    expected: *exp,
                    actual: snap.wallet_id,
                });
            }
        }

        let mut wallet = Wallet::new(
            snap.wallet_id,
            snap.owner_seed,
            snap.chain_height,
            snap.max_expiry_horizon,
        );

        for ((txid, vout), val) in snap.plain_zec_utxos {
            wallet
                .plain_zec_utxos
                .insert(ZcashOutpoint { txid, vout }, val);
        }

        // 1. Replay confirmed L1 carrier transactions into ExpiryStateMachine so consumed
        //    prevouts stay permanently marked consumed.
        for conf in &snap.confirmed_txs {
            let tx = Nu8V7WireTx::from_wire_bytes(&conf.carrier_tx_wire)?;
            for inp in &tx.inputs {
                wallet
                    .expiry_tracker
                    .register_quarantined_outpoint(inp.prevout);
            }
            let txid = wallet
                .expiry_tracker
                .submit_pending(tx, conf.submitted_height)?;
            wallet
                .expiry_tracker
                .confirm_tx(&txid, conf.confirmed_height, conf.block_hash)?;
            wallet.confirmed_txs.insert(conf.txid, conf.clone());
        }

        // 2. Restore notes & ZIP 333 OutpointQuarantine for all unspent (`Active` or `LockedPending`) notes!
        for rec in snap.notes {
            if matches!(rec.status, NoteStatus::Active | NoteStatus::LockedPending { .. }) {
                let binding = rec.to_quarantine_binding(&wallet.env);
                wallet.quarantine.quarantine_binding(binding, &wallet.env)?;
                wallet
                    .expiry_tracker
                    .register_quarantined_outpoint(rec.outpoint());
            }
            wallet.notes.insert(rec.note_id, rec);
        }

        // 3. Replay active pending transactions into ExpiryStateMachine so no-RBF locks and
        //    `expiry_height` horizons are faithfully restored!
        for pending in snap.pending_spends {
            let tx = Nu8V7WireTx::from_wire_bytes(&pending.carrier_tx_wire)?;
            let txid = wallet
                .expiry_tracker
                .submit_pending(tx, pending.submitted_height)?;
            wallet.pending_spends.insert(txid, pending);
        }

        wallet.step_bundles = snap.step_bundles;
        wallet.folded_bundles = snap.folded_bundles;

        // If chain_height in snapshot already passed any restored pending tx's expiry_height,
        // recover automatically.
        let h = wallet.chain_height;
        wallet.advance_chain_height(h);

        Ok(wallet)
    }

    /// Encrypt the complete wallet state (notes, ZIP 333 `OutpointQuarantine`, pending
    /// `expiry_height` txs, `ProofBundle`s, and `FoldedPcdBundle`s) into a versioned
    /// authenticated `EncryptedWalletBackup` blob bound to `self.wallet_id` as Associated Data.
    pub fn export_encrypted_backup(
        &self,
        master_key: &Hash32,
        nonce: &[u8; 24],
    ) -> Result<Vec<u8>, WalletError> {
        let snap = self.to_snapshot();
        let bytes =
            postcard::to_allocvec(&snap).map_err(|e| WalletError::Serialization(e.to_string()))?;
        Ok(encrypt_backup_blob(
            &bytes,
            master_key,
            nonce,
            &self.wallet_id,
        )?)
    }

    /// Authenticate, decrypt, and restore a complete `Wallet` state from an encrypted backup
    /// blob (`expected_wallet_id` serves as both AEAD Associated Data and snapshot ID guard).
    pub fn restore_from_encrypted_backup(
        blob_bytes: &[u8],
        master_key: &Hash32,
        expected_wallet_id: &Hash32,
    ) -> Result<Self, WalletError> {
        let plaintext = decrypt_backup_blob(blob_bytes, master_key, expected_wallet_id)?;
        let snap: WalletSnapshot = postcard::from_bytes(&plaintext)
            .map_err(|e| WalletError::Serialization(e.to_string()))?;
        Self::from_snapshot(snap, Some(expected_wallet_id))
    }

    /// Encrypt the complete wallet state using **IETF X-Wing (`X25519 + ML-KEM-768`)** for
    /// public-key wallet-to-wallet consignment delivery (`master_key = None`) or cold-key
    /// backup (`master_key = Some(key)`).
    pub fn export_xwing_backup(
        &self,
        master_key: Option<&Hash32>,
        recipient_xwing_pk: &[u8],
        nonce: &[u8; 24],
    ) -> Result<Vec<u8>, WalletError> {
        let snap = self.to_snapshot();
        let bytes =
            postcard::to_allocvec(&snap).map_err(|e| WalletError::Serialization(e.to_string()))?;
        Ok(encrypt_xwing_backup_blob(
            &bytes,
            master_key,
            recipient_xwing_pk,
            nonce,
            &self.wallet_id,
        )?)
    }

    /// Authenticate, decapsulate, decrypt, and restore a complete `Wallet` from an
    /// **IETF X-Wing (`X25519 + ML-KEM-768`)** encrypted backup or consignment blob.
    pub fn restore_from_xwing_backup(
        blob_bytes: &[u8],
        master_key: Option<&Hash32>,
        recipient_xwing_sk: &[u8; XWING_SK_LEN],
        expected_wallet_id: &Hash32,
    ) -> Result<Self, WalletError> {
        let plaintext = decrypt_xwing_backup_blob(
            blob_bytes,
            master_key,
            recipient_xwing_sk,
            expected_wallet_id,
        )?;
        let snap: WalletSnapshot = postcard::from_bytes(&plaintext)
            .map_err(|e| WalletError::Serialization(e.to_string()))?;
        Self::from_snapshot(snap, Some(expected_wallet_id))
    }
}

/// Verify a non-recursive `ProofChainConsignment` with 100% adversarial P2P cryptographic
/// soundness by verifying every single-hop 120-bit KoalaBear Poseidon2-16 WHIR proof and
/// Zcash NU8 v7 PQ Bonsai carrier transaction back to `AssetGenesis` (Task R-01).
pub fn verify_proof_chain_consignment_p2p(
    chain: &ProofChainConsignment,
) -> Result<usize, WalletError> {
    Ok(verify_proof_chain_consignment(
        chain,
        verify_proof_chain_hop_whir,
    )?)
}

/// Verify a `HybridConsignment` (`Option<RecursiveCheckpoint> + short tail_hops`) end-to-end:
/// verifies the recursive checkpoint proof (when present) AND every single-hop WHIR proof +
/// Zcash NU8 v7 PQ Bonsai carrier in `tail_hops`.
pub fn verify_hybrid_consignment_p2p(
    hybrid: &HybridConsignment,
) -> Result<(u64, usize), WalletError> {
    Ok(verify_hybrid_consignment(
        hybrid,
        |cp| {
            let folded = FoldedPcdBundle::from_bytes(&cp.checkpoint_proof_bytes)
                .map_err(|e| format!("{e:?}"))?;
            let rep = verify_folded_bundle(&folded).map_err(|e| format!("{e:?}"))?;
            if rep.proven_security_bits < 120.0 {
                return Err(format!(
                    "checkpoint security {:.2} < 120 bits",
                    rep.proven_security_bits
                ));
            }
            Ok(())
        },
        verify_proof_chain_hop_whir,
    )?)
}

// ============================================================================
// End-to-End Full Lifecycle Demo (`fc-wallet demo` — Task 7.1 & 7.2)
// ============================================================================

#[derive(Clone, Debug)]
pub struct DemoReport {
    pub asset_id: Hash32,
    pub total_minted: u64,
    pub total_burned: u64,
    pub active_liquid_balance: u64,
    pub active_locked_vesting_balance: u64,
    pub quarantined_plain_spend_blocked: bool,
    pub expiry_height_recovered_txid: Hash32,
    pub step_bundles_verified: usize,
    pub consignment_mode: ConsignmentModeFlag,
    pub hybrid_checkpointed_hops: u64,
    pub hybrid_tail_hops: usize,
    pub hybrid_total_bytes: usize,
    pub proof_chain_hops_verified: usize,
    pub proof_chain_total_bytes: usize,
    pub folded_dag_depth: u64,
    pub folded_proof_bytes: usize,
    pub proven_security_bits: f64,
    pub symmetric_backup_bytes: usize,
    pub hybrid_mlkem_backup_bytes: usize,
    pub total_demo_ms: f64,
}

fn demo_hash(tag: &[u8], idx: u32) -> Hash32 {
    let mut pre = Vec::with_capacity(tag.len() + 4);
    pre.extend_from_slice(tag);
    pre.extend_from_slice(&idx.to_le_bytes());
    pure_hash(&pre)
}

fn demo_blinding(seed: u32) -> ([Kb; 4], [u32; 4], Hash32) {
    let kb: [Kb; 4] = core::array::from_fn(|i| Kb::new(seed * 911 + (i as u32 + 1) * 257));
    let u32s: [u32; 4] = core::array::from_fn(|i| kb[i].as_u32());
    let mut b = [0u8; 32];
    for i in 0..4 {
        b[i * 4..(i + 1) * 4].copy_from_slice(&u32s[i].to_le_bytes());
    }
    (kb, u32s, pure_hash(&b))
}

fn demo_nonce(seed: u32) -> ([Kb; 3], [u32; 3], Hash32) {
    let kb: [Kb; 3] = core::array::from_fn(|i| Kb::new(seed * 613 + (i as u32 + 1) * 131));
    let u32s: [u32; 3] = core::array::from_fn(|i| kb[i].as_u32());
    let mut b = [0u8; 32];
    for i in 0..3 {
        b[i * 4..(i + 1) * 4].copy_from_slice(&u32s[i].to_le_bytes());
    }
    (kb, u32s, pure_hash(&b))
}

/// Run the full Path 2 end-to-end wallet lifecycle with **REAL Plonky3 `0.9.0-rc.2` + 120-bit
/// KoalaBear Poseidon2-16 WHIR proofs** and Zcash NU8 v7 PQ Bonsai carrier transactions:
///
/// `mint -> ZIP 333 quarantine block -> expiry_height no-RBF recovery -> shielded pay ->
///  vesting claim -> htlc preimage claim -> 2-to-1 DAG merge & burn ->
///  encrypted backup (Symmetric256 + Hybrid ML-KEM-768) -> fresh-wallet restore & WHIR verify`!
pub fn run_full_lifecycle_demo() -> Result<DemoReport, WalletError> {
    run_full_lifecycle_demo_with_mode(
        ConsignmentModeFlag::default(),
        DEFAULT_HYBRID_CHECKPOINT_THRESHOLD,
    )
}

pub fn run_full_lifecycle_demo_with_mode(
    consignment_mode: ConsignmentModeFlag,
    checkpoint_threshold: usize,
) -> Result<DemoReport, WalletError> {
    let t0 = Instant::now();
    let wallet_id = demo_hash(b"fc-demo-wallet-id", 1);
    let owner_seed = demo_hash(b"fc-demo-owner-seed", 1);
    let mut wallet = Wallet::new(wallet_id, owner_seed, 1_200, 50);

    let genesis_id = demo_hash(b"fc-demo-genesis", 1);
    let asset_id = demo_hash(b"fc-demo-asset-usd-pq", 1);
    let asset_kb = bytes32_to_digest_lossy(&asset_id);
    let cap: u64 = 50_000_000_000;

    // ========================================================================
    // 1. MINT (`MintAir` + 0-child recursive `FoldAir` genesis)
    // ========================================================================
    let issuer_prevout = ZcashOutpoint {
        txid: demo_hash(b"issuer-mint-seal-utxo", 10),
        vout: 0,
    };
    let (iss_bl_kb, _, _) = demo_blinding(10);
    let next_iss_seal = poseidon2_seal(
        bytes32_to_digest_lossy(&demo_hash(b"issuer-mint-seal-next", 11)),
        [Kb::ZERO, Kb::ZERO],
        demo_blinding(11).0,
    );

    let mint_carrier_placeholder = ZcashOutpoint {
        txid: demo_hash(b"alice-mint-carrier-utxo", 20),
        vout: 0,
    };
    let (m_bl_kb, m_bl_u32, m_bl_h32) = demo_blinding(20);
    let (m_nc_kb, m_nc_u32, m_nc_h32) = demo_nonce(100);
    let alice_mint_seal_kb = poseidon2_seal(
        bytes32_to_digest_lossy(&mint_carrier_placeholder.txid),
        u32_to_u16_limbs(mint_carrier_placeholder.vout),
        m_bl_kb,
    );

    let mint_amount: u64 = 10_000_000_000;
    let mint_inst = MintAir::build_trace(&MintWitness {
        asset_id: asset_kb,
        cap,
        old_total_minted: 0,
        mint_amount,
        old_nonce: 0,
        old_carrier_txid: bytes32_to_digest_lossy(&issuer_prevout.txid),
        old_carrier_vout: issuer_prevout.vout,
        old_carrier_blinding: iss_bl_kb,
        new_carrier_seal: next_iss_seal,
        out_owner_seal: alice_mint_seal_kb,
        out_nonce: m_nc_kb,
    })
    .map_err(|e| WalletError::Proving(e.to_string()))?;

    let mint_carrier_tx = build_bonsai_carrier_tx(
        issuer_prevout,
        500_000,
        demo_hash(b"issuer-bonsai-sk", 1),
        wallet.bonsai_carrier_pubkey(),
        1_240,
        mint_inst.opret_bytes,
    )?;
    let mint_bundle = prove_bundle_with_carrier(
        StepKind::Mint,
        &mint_inst.trace,
        &mint_inst.public_values,
        mint_inst.opret_bytes,
        &mint_carrier_tx,
    )
    .map_err(WalletError::Proving)?;

    let (fold_mint, _) = fold_pcd_step(
        None,
        None,
        &FoldStepInput {
            asset_id: asset_kb,
            cap,
            step_kind: StepKind::Mint,
            step_trace: &mint_inst.trace,
            step_public_values: &mint_inst.public_values,
            step_opret_bytes: mint_inst.opret_bytes,
            step_minted: mint_amount,
            step_burned: 0,
            carrier_tx: &mint_carrier_tx,
        },
    )
    .map_err(WalletError::Proving)?;

    let mint_note_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: mint_amount,
        carrier_txid: mint_carrier_placeholder.txid,
        carrier_vout: mint_carrier_placeholder.vout,
        carrier_value_zat: 500_000,
        seal_blinding: m_bl_h32,
        air_blinding_limbs: m_bl_u32,
        note_nonce: m_nc_h32,
        air_nonce_limbs: m_nc_u32,
        spend_auth: WalletAuthSpec::BonsaiCarrier,
        policy: WalletPolicySpec::Unconditional,
        status: NoteStatus::Active,
    };
    let mint_note_id =
        wallet.import_quarantined_note(mint_note_rec, Some(mint_bundle), Some(fold_mint.clone()))?;
    assert_eq!(wallet.active_balance(&asset_id), 10_000_000_000);

    // ========================================================================
    // 2. ZIP 333 QUARANTINE GUARD & `expiry_height` NO-RBF AUTOMATIC RECOVERY
    // ========================================================================
    wallet.register_plain_zec_utxo(mint_carrier_placeholder, 500_000);
    let quarantined_plain_spend_blocked = matches!(
        wallet.spend_plain_zec(&mint_carrier_placeholder),
        Err(WalletError::Csv(CsvError::QuarantinedOutpoint { .. }))
    );
    assert!(
        quarantined_plain_spend_blocked,
        "ZIP 333 quarantine MUST block plain ZEC spend of index-0 carrier outpoint"
    );

    // Broadcast an unmined pending tx with `expiry_height = 1_220` (`chain_height = 1_200`)
    let unmined_tx = build_bonsai_carrier_tx(
        mint_carrier_placeholder,
        500_000,
        owner_seed,
        wallet.bonsai_carrier_pubkey(),
        1_220,
        demo_hash(b"unmined-attempt-opret", 1),
    )?;
    let unmined_txid = wallet.submit_pending_spend(
        unmined_tx,
        vec![mint_note_id],
        &[],
        Vec::new(),
        None,
        None,
    )?;
    assert_eq!(wallet.active_balance(&asset_id), 0);
    assert_eq!(wallet.pending_locked_balance(&asset_id), 10_000_000_000);

    // Advance chain height past `expiry_height` (`1_221 > 1_220`) -> automatic recovery!
    let expired_list = wallet.advance_chain_height(1_221);
    assert_eq!(expired_list, vec![unmined_txid]);
    assert_eq!(wallet.active_balance(&asset_id), 10_000_000_000);
    assert!(wallet.is_carrier_available(&mint_carrier_placeholder));
    assert!(wallet.is_outpoint_quarantined(&mint_carrier_placeholder));

    // ========================================================================
    // 3. SHIELDED PAY (`TransferAir` + 1-child `FoldAir`)
    //    10B -> 6B Cliff+Linear Vesting + 3.5B HTLC + 0.5B Burn
    // ========================================================================
    let vest_carrier = ZcashOutpoint {
        txid: demo_hash(b"vesting-carrier-utxo", 30),
        vout: 0,
    };
    let htlc_carrier = ZcashOutpoint {
        txid: demo_hash(b"htlc-carrier-utxo", 40),
        vout: 1,
    };
    let (v_bl_kb, v_bl_u32, v_bl_h32) = demo_blinding(30);
    let (v_nc_kb, v_nc_u32, v_nc_h32) = demo_nonce(130);
    let (h_bl_kb, h_bl_u32, h_bl_h32) = demo_blinding(40);
    let (h_nc_kb, h_nc_u32, h_nc_h32) = demo_nonce(140);

    let vest_seal_kb = poseidon2_seal(
        bytes32_to_digest_lossy(&vest_carrier.txid),
        u32_to_u16_limbs(vest_carrier.vout),
        v_bl_kb,
    );
    let htlc_seal_kb = poseidon2_seal(
        bytes32_to_digest_lossy(&htlc_carrier.txid),
        u32_to_u16_limbs(htlc_carrier.vout),
        h_bl_kb,
    );

    let pay_inst = TransferAir::build_trace(&TransferWitness {
        asset_id: asset_kb,
        in0: TransferInputNote {
            amount: 10_000_000_000,
            txid: bytes32_to_digest_lossy(&mint_carrier_placeholder.txid),
            vout: mint_carrier_placeholder.vout,
            blinding: m_bl_kb,
            nonce: m_nc_kb,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 6_000_000_000,
            owner_seal: vest_seal_kb,
            nonce: v_nc_kb,
        }),
        out1: Some(TransferOutputNote {
            amount: 3_500_000_000,
            owner_seal: htlc_seal_kb,
            nonce: h_nc_kb,
        }),
        burn: 500_000_000,
    })
    .map_err(|e| WalletError::Proving(e.to_string()))?;

    // Check causal note commitment match with MintAir output
    let expected_mint_comm = poseidon2_note(
        asset_kb,
        u64_to_u16_limbs(10_000_000_000),
        alice_mint_seal_kb,
        m_nc_kb,
    );
    let pay_in0_comm: [Kb; 8] = core::array::from_fn(|j| pay_inst.trace.get(0, 124 + j));
    assert_eq!(pay_in0_comm, expected_mint_comm);

    let pay_carrier_tx = build_bonsai_carrier_tx(
        mint_carrier_placeholder,
        500_000,
        owner_seed,
        wallet.bonsai_carrier_pubkey(),
        1_260,
        pay_inst.opret_bytes,
    )?;
    let pay_bundle = prove_bundle_with_carrier(
        StepKind::Transfer,
        &pay_inst.trace,
        &pay_inst.public_values,
        pay_inst.opret_bytes,
        &pay_carrier_tx,
    )
    .map_err(WalletError::Proving)?;

    let (fold_pay, _) = fold_pcd_step(
        Some(&fold_mint),
        None,
        &FoldStepInput {
            asset_id: asset_kb,
            cap,
            step_kind: StepKind::Transfer,
            step_trace: &pay_inst.trace,
            step_public_values: &pay_inst.public_values,
            step_opret_bytes: pay_inst.opret_bytes,
            step_minted: 0,
            step_burned: 500_000_000,
            carrier_tx: &pay_carrier_tx,
        },
    )
    .map_err(WalletError::Proving)?;

    let grant_id = demo_hash(b"demo-vesting-grant", 1);
    let beneficiary_pk = wallet.offchain_pq_pubkey();
    let vest_policy_spec = WalletPolicySpec::Vesting {
        grant_id,
        beneficiary: beneficiary_pk,
        cliff_height: 1_000,
        end_height: 2_000,
        total_grant: 6_000_000_000,
    };

    let htlc_secret_raw = demo_hash(b"demo-htlc-secret-preimage", 7);
    let htlc_preimage_kb = bytes32_to_digest_lossy(&htlc_secret_raw);
    let htlc_hashlock_kb = poseidon2_htlc_preimage(htlc_preimage_kb);
    let htlc_hashlock_bytes = pure_hash(&htlc_secret_raw);
    let htlc_policy_spec = WalletPolicySpec::Htlc {
        hashlock: htlc_hashlock_bytes,
        recipient: beneficiary_pk,
        refund: beneficiary_pk,
        timeout_height: 2_000,
    };

    let vest_note_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: 6_000_000_000,
        carrier_txid: vest_carrier.txid,
        carrier_vout: vest_carrier.vout,
        carrier_value_zat: 500_000,
        seal_blinding: v_bl_h32,
        air_blinding_limbs: v_bl_u32,
        note_nonce: v_nc_h32,
        air_nonce_limbs: v_nc_u32,
        spend_auth: WalletAuthSpec::Policy,
        policy: vest_policy_spec.clone(),
        status: NoteStatus::Active,
    };
    let htlc_note_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: 3_500_000_000,
        carrier_txid: htlc_carrier.txid,
        carrier_vout: htlc_carrier.vout,
        carrier_value_zat: 500_000,
        seal_blinding: h_bl_h32,
        air_blinding_limbs: h_bl_u32,
        note_nonce: h_nc_h32,
        air_nonce_limbs: h_nc_u32,
        spend_auth: WalletAuthSpec::Policy,
        policy: htlc_policy_spec,
        status: NoteStatus::Active,
    };

    let pay_txid = wallet.submit_pending_spend(
        pay_carrier_tx,
        vec![mint_note_id],
        &[],
        vec![vest_note_rec, htlc_note_rec],
        Some(pay_bundle),
        Some(fold_pay.clone()),
    )?;
    let pay_created =
        wallet.confirm_pending_spend(&pay_txid, 1_230, demo_hash(b"block-1230", 1))?;
    let vest_note_id = pay_created[0];
    let htlc_note_id = pay_created[1];

    // ========================================================================
    // 4. VESTING CLAIM (`PolicyAir` Vesting + 1-child `FoldAir` Branch A)
    //    At height 1,250 (25% through [1000, 2000]): 6B -> 4.5B locked + 1.5B unlocked
    // ========================================================================
    wallet.advance_chain_height(1_250);
    let vest_locked_carrier = ZcashOutpoint {
        txid: demo_hash(b"vest-locked-cont-utxo", 50),
        vout: 0,
    };
    let vest_unlocked_carrier = ZcashOutpoint {
        txid: demo_hash(b"vest-unlocked-utxo", 51),
        vout: 1,
    };
    let (vl_bl_kb, vl_bl_u32, vl_bl_h32) = demo_blinding(50);
    let (vl_nc_kb, vl_nc_u32, vl_nc_h32) = demo_nonce(150);
    let (vu_bl_kb, vu_bl_u32, vu_bl_h32) = demo_blinding(51);
    let (vu_nc_kb, vu_nc_u32, vu_nc_h32) = demo_nonce(151);

    let vest_locked_seal = poseidon2_seal(
        bytes32_to_digest_lossy(&vest_locked_carrier.txid),
        u32_to_u16_limbs(vest_locked_carrier.vout),
        vl_bl_kb,
    );
    let vest_unlocked_seal = poseidon2_seal(
        bytes32_to_digest_lossy(&vest_unlocked_carrier.txid),
        u32_to_u16_limbs(vest_unlocked_carrier.vout),
        vu_bl_kb,
    );

    let vest_inst = PolicyAir::build_trace(&AirPolicyWitness {
        asset_id: asset_kb,
        block_height: 1_250,
        in0: TransferInputNote {
            amount: 6_000_000_000,
            txid: bytes32_to_digest_lossy(&vest_carrier.txid),
            vout: vest_carrier.vout,
            blinding: v_bl_kb,
            nonce: v_nc_kb,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 4_500_000_000,
            owner_seal: vest_locked_seal,
            nonce: vl_nc_kb,
        }),
        out1: Some(TransferOutputNote {
            amount: 1_500_000_000,
            owner_seal: vest_unlocked_seal,
            nonce: vu_nc_kb,
        }),
        burn: 0,
        policy: PolicyModeWitness::Vesting {
            grant_id: bytes32_to_digest_lossy(&grant_id),
            cliff_height: 1_000,
            end_height: 2_000,
        },
    })
    .map_err(|e| WalletError::Proving(e.to_string()))?;

    let vest_carrier_tx = build_bonsai_carrier_tx(
        vest_carrier,
        500_000,
        owner_seed,
        wallet.bonsai_carrier_pubkey(),
        1_280,
        vest_inst.opret_bytes,
    )?;
    let vest_bundle = prove_bundle_with_carrier(
        StepKind::Policy,
        &vest_inst.trace,
        &vest_inst.public_values,
        vest_inst.opret_bytes,
        &vest_carrier_tx,
    )
    .map_err(WalletError::Proving)?;

    let (fold_vest, _) = fold_pcd_step(
        Some(&fold_pay),
        None,
        &FoldStepInput {
            asset_id: asset_kb,
            cap,
            step_kind: StepKind::Policy,
            step_trace: &vest_inst.trace,
            step_public_values: &vest_inst.public_values,
            step_opret_bytes: vest_inst.opret_bytes,
            step_minted: 0,
            step_burned: 0,
            carrier_tx: &vest_carrier_tx,
        },
    )
    .map_err(WalletError::Proving)?;

    let vest_locked_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: 4_500_000_000,
        carrier_txid: vest_locked_carrier.txid,
        carrier_vout: vest_locked_carrier.vout,
        carrier_value_zat: 500_000,
        seal_blinding: vl_bl_h32,
        air_blinding_limbs: vl_bl_u32,
        note_nonce: vl_nc_h32,
        air_nonce_limbs: vl_nc_u32,
        spend_auth: WalletAuthSpec::Policy,
        policy: vest_policy_spec,
        status: NoteStatus::Active,
    };
    let vest_unlocked_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: 1_500_000_000,
        carrier_txid: vest_unlocked_carrier.txid,
        carrier_vout: vest_unlocked_carrier.vout,
        carrier_value_zat: 500_000,
        seal_blinding: vu_bl_h32,
        air_blinding_limbs: vu_bl_u32,
        note_nonce: vu_nc_h32,
        air_nonce_limbs: vu_nc_u32,
        spend_auth: WalletAuthSpec::BonsaiCarrier,
        policy: WalletPolicySpec::Unconditional,
        status: NoteStatus::Active,
    };

    let vest_txid = wallet.submit_pending_spend(
        vest_carrier_tx,
        vec![vest_note_id],
        &[],
        vec![vest_locked_rec, vest_unlocked_rec],
        Some(vest_bundle),
        None,
    )?;
    let vest_created =
        wallet.confirm_pending_spend(&vest_txid, 1_251, demo_hash(b"block-1251", 1))?;
    let _vest_locked_id = vest_created[0];
    let vest_unlocked_id = vest_created[1];

    // ========================================================================
    // 5. HTLC PREIMAGE CLAIM (`PolicyAir` HTLC + 1-child `FoldAir` Branch B)
    //    At height 1,255 (< 2,000 timeout): claim 3.5B HTLC note
    // ========================================================================
    wallet.advance_chain_height(1_255);
    let htlc_claimed_carrier = ZcashOutpoint {
        txid: demo_hash(b"htlc-claimed-utxo", 60),
        vout: 0,
    };
    let (hc_bl_kb, hc_bl_u32, hc_bl_h32) = demo_blinding(60);
    let (hc_nc_kb, hc_nc_u32, hc_nc_h32) = demo_nonce(160);
    let htlc_claimed_seal = poseidon2_seal(
        bytes32_to_digest_lossy(&htlc_claimed_carrier.txid),
        u32_to_u16_limbs(htlc_claimed_carrier.vout),
        hc_bl_kb,
    );

    let htlc_inst = PolicyAir::build_trace(&AirPolicyWitness {
        asset_id: asset_kb,
        block_height: 1_255,
        in0: TransferInputNote {
            amount: 3_500_000_000,
            txid: bytes32_to_digest_lossy(&htlc_carrier.txid),
            vout: htlc_carrier.vout,
            blinding: h_bl_kb,
            nonce: h_nc_kb,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 3_500_000_000,
            owner_seal: htlc_claimed_seal,
            nonce: hc_nc_kb,
        }),
        out1: None,
        burn: 0,
        policy: PolicyModeWitness::Htlc {
            hashlock: htlc_hashlock_kb,
            timeout_height: 2_000,
            claim_preimage: Some(htlc_preimage_kb),
        },
    })
    .map_err(|e| WalletError::Proving(e.to_string()))?;

    let htlc_carrier_tx = build_bonsai_carrier_tx(
        htlc_carrier,
        500_000,
        owner_seed,
        wallet.bonsai_carrier_pubkey(),
        1_290,
        htlc_inst.opret_bytes,
    )?;
    let htlc_bundle = prove_bundle_with_carrier(
        StepKind::Policy,
        &htlc_inst.trace,
        &htlc_inst.public_values,
        htlc_inst.opret_bytes,
        &htlc_carrier_tx,
    )
    .map_err(WalletError::Proving)?;

    // Note: in `FoldAir` 2-to-1 DAG merges, the two children must have distinct `pcd_claim_digest`s,
    // which holds naturally here because `fold_vest` and `fold_htlc` commit distinct `opret_root`s!
    // To track non-double-counted DAG mint/burn totals across independent branches when `fold_vest`
    // and `fold_htlc` split from `fold_pay`, we fold `htlc_inst` as a 0-mint/0-burn leaf branch and
    // merge `(fold_vest, fold_htlc)` in Step 6 so cumulative `total_minted = 10B` is counted once!
    let (fold_htlc, _) = fold_pcd_step(
        None,
        None,
        &FoldStepInput {
            asset_id: asset_kb,
            cap,
            step_kind: StepKind::Policy,
            step_trace: &htlc_inst.trace,
            step_public_values: &htlc_inst.public_values,
            step_opret_bytes: htlc_inst.opret_bytes,
            step_minted: 0,
            step_burned: 0,
            carrier_tx: &htlc_carrier_tx,
        },
    )
    .map_err(WalletError::Proving)?;

    let htlc_claimed_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: 3_500_000_000,
        carrier_txid: htlc_claimed_carrier.txid,
        carrier_vout: htlc_claimed_carrier.vout,
        carrier_value_zat: 500_000,
        seal_blinding: hc_bl_h32,
        air_blinding_limbs: hc_bl_u32,
        note_nonce: hc_nc_h32,
        air_nonce_limbs: hc_nc_u32,
        spend_auth: WalletAuthSpec::BonsaiCarrier,
        policy: WalletPolicySpec::Unconditional,
        status: NoteStatus::Active,
    };

    let htlc_txid = wallet.submit_pending_spend(
        htlc_carrier_tx,
        vec![htlc_note_id],
        &[],
        vec![htlc_claimed_rec],
        Some(htlc_bundle),
        None,
    )?;
    let htlc_created =
        wallet.confirm_pending_spend(&htlc_txid, 1_256, demo_hash(b"block-1256", 1))?;
    let htlc_claimed_id = htlc_created[0];

    // ========================================================================
    // 6. MERGE & BURN (`TransferAir` 2-in + 2-child DAG Merge `FoldAir`)
    //    Merge 1.5B unlocked vesting + 3.5B HTLC = 5.0B -> 3.0B final note + 2.0B burn!
    // ========================================================================
    wallet.advance_chain_height(1_260);
    let final_carrier = ZcashOutpoint {
        txid: demo_hash(b"final-shielded-carrier-utxo", 70),
        vout: 0,
    };
    let (fn_bl_kb, fn_bl_u32, fn_bl_h32) = demo_blinding(70);
    let (fn_nc_kb, fn_nc_u32, fn_nc_h32) = demo_nonce(170);
    let final_seal_kb = poseidon2_seal(
        bytes32_to_digest_lossy(&final_carrier.txid),
        u32_to_u16_limbs(final_carrier.vout),
        fn_bl_kb,
    );

    let burn_inst = TransferAir::build_trace(&TransferWitness {
        asset_id: asset_kb,
        in0: TransferInputNote {
            amount: 1_500_000_000,
            txid: bytes32_to_digest_lossy(&vest_unlocked_carrier.txid),
            vout: vest_unlocked_carrier.vout,
            blinding: vu_bl_kb,
            nonce: vu_nc_kb,
        },
        in1: Some(TransferInputNote {
            amount: 3_500_000_000,
            txid: bytes32_to_digest_lossy(&htlc_claimed_carrier.txid),
            vout: htlc_claimed_carrier.vout,
            blinding: hc_bl_kb,
            nonce: hc_nc_kb,
        }),
        out0: Some(TransferOutputNote {
            amount: 3_000_000_000,
            owner_seal: final_seal_kb,
            nonce: fn_nc_kb,
        }),
        out1: None,
        burn: 2_000_000_000,
    })
    .map_err(|e| WalletError::Proving(e.to_string()))?;

    let burn_carrier_tx = build_bonsai_carrier_tx(
        vest_unlocked_carrier,
        500_000,
        owner_seed,
        wallet.bonsai_carrier_pubkey(),
        1_295,
        burn_inst.opret_bytes,
    )?;
    let burn_bundle = prove_bundle_with_carrier(
        StepKind::Transfer,
        &burn_inst.trace,
        &burn_inst.public_values,
        burn_inst.opret_bytes,
        &burn_carrier_tx,
    )
    .map_err(WalletError::Proving)?;

    let (fold_final, _) = fold_pcd_step(
        Some(&fold_vest),
        Some(&fold_htlc),
        &FoldStepInput {
            asset_id: asset_kb,
            cap,
            step_kind: StepKind::Transfer,
            step_trace: &burn_inst.trace,
            step_public_values: &burn_inst.public_values,
            step_opret_bytes: burn_inst.opret_bytes,
            step_minted: 0,
            step_burned: 2_000_000_000,
            carrier_tx: &burn_carrier_tx,
        },
    )
    .map_err(WalletError::Proving)?;

    let final_note_rec = WalletNoteRecord {
        note_id: [0u8; 32],
        genesis_id,
        asset_id,
        cap,
        amount: 3_000_000_000,
        carrier_txid: final_carrier.txid,
        carrier_vout: final_carrier.vout,
        carrier_value_zat: 500_000,
        seal_blinding: fn_bl_h32,
        air_blinding_limbs: fn_bl_u32,
        note_nonce: fn_nc_h32,
        air_nonce_limbs: fn_nc_u32,
        spend_auth: WalletAuthSpec::BonsaiCarrier,
        policy: WalletPolicySpec::Unconditional,
        status: NoteStatus::Active,
    };

    let burn_txid = wallet.submit_pending_spend(
        burn_carrier_tx,
        vec![vest_unlocked_id, htlc_claimed_id],
        &[],
        vec![final_note_rec],
        Some(burn_bundle),
        Some(fold_final),
    )?;
    wallet.confirm_pending_spend(&burn_txid, 1_261, demo_hash(b"block-1261", 1))?;

    // Check exact conservation: 3.0B liquid + 4.5B locked vesting + 2.5B cumulative burn == 10.0B minted!
    assert_eq!(wallet.active_balance(&asset_id), 7_500_000_000);

    // ========================================================================
    // 7. ENCRYPTED BACKUP -> TAMPER CHECK -> FRESH-WALLET RESTORE & WHIR VERIFY
    // ========================================================================
    let backup_key = sha3_256(b"demo-wallet-master-backup-key-256");
    let backup_nonce = [0x99u8; 24];
    let sym_backup_blob = wallet.export_encrypted_backup(&backup_key, &backup_nonce)?;

    // Real IETF X-Wing (`X25519 + ML-KEM-768`) backup + fresh-wallet restore
    let (xwing_pk, xwing_sk) = XWingKem::generate_keypair()?;
    let hybrid_backup_blob =
        wallet.export_xwing_backup(Some(&backup_key), &xwing_pk, &backup_nonce)?;

    // Tampered encrypted backup MUST fail restore!
    let mut tampered_blob = sym_backup_blob.clone();
    let mid = tampered_blob.len() / 2;
    tampered_blob[mid] ^= 0x01;
    assert!(
        Wallet::restore_from_encrypted_backup(&tampered_blob, &backup_key, &wallet_id).is_err(),
        "tampered backup blob MUST be rejected"
    );

    // Fresh-wallet restore from both Symmetric256 and real IETF X-Wing backups!
    let mut restored_wallet =
        Wallet::restore_from_encrypted_backup(&sym_backup_blob, &backup_key, &wallet_id)?;
    let restored_hybrid = Wallet::restore_from_xwing_backup(
        &hybrid_backup_blob,
        Some(&backup_key),
        &xwing_sk,
        &wallet_id,
    )?;

    assert_eq!(restored_wallet.active_balance(&asset_id), 7_500_000_000);
    assert_eq!(restored_hybrid.active_balance(&asset_id), 7_500_000_000);
    assert!(restored_wallet.is_outpoint_quarantined(&final_carrier));
    assert!(restored_wallet.is_outpoint_quarantined(&vest_locked_carrier));

    // Verify ZIP 333 quarantine still protects restored active carrier outpoints!
    restored_wallet.register_plain_zec_utxo(final_carrier, 500_000);
    assert!(matches!(
        restored_wallet.spend_plain_zec(&final_carrier),
        Err(WalletError::Csv(CsvError::QuarantinedOutpoint { .. }))
    ));

    // Cryptographically re-verify EVERY restored single-hop ProofBundle, FoldedPcdBundle,
    // and fc_csv::FoldedConsignment!
    restored_wallet.verify_all_proofs()?;

    // Task R-01: Export & verify the 5 restored single-hop WHIR bundles as a trustless,
    // 100% P2P-sound non-recursive `ProofChainConsignment` (zero trusted recursion)!
    let initial_mint_seal = Seal {
        outpoint: issuer_prevout,
        coin_kind: CoinKind::PqBonsai,
        blinding: demo_blinding(10).2,
    }
    .blinded(pure_hash);
    let demo_genesis = AssetGenesis {
        genesis_id,
        asset_id,
        cap,
        initial_mint_seal,
    };
    let proof_chain = restored_wallet.export_proof_chain_consignment(demo_genesis.clone())?;
    let proof_chain_total_bytes: usize = proof_chain
        .hops
        .iter()
        .map(|h| h.proof_bundle_bytes.len())
        .sum();
    let p2p_mode = ConsignmentProofMode::ProofChain(proof_chain);
    let proof_chain_hops_verified = match &p2p_mode {
        ConsignmentProofMode::ProofChain(chain) => verify_proof_chain_consignment_p2p(chain)?,
        ConsignmentProofMode::Hybrid(_) | ConsignmentProofMode::FoldedPcd(_) | ConsignmentProofMode::RecursiveV1(_) => unreachable!(),
    };
    assert_eq!(proof_chain_hops_verified, 5);

    // Hybrid default mode (#6): compress 2 prefix hops into a checkpoint + 3 instant tail hops
    // (or pure tail when checkpoint_threshold == 0).
    let hybrid_prefix = if checkpoint_threshold > 0 { 2 } else { 0 };
    let hybrid_consignment = restored_wallet.export_hybrid_consignment(
        demo_genesis,
        hybrid_prefix,
        checkpoint_threshold,
    )?;
    let hybrid_total_bytes: usize = hybrid_consignment
        .checkpoint
        .as_ref()
        .map_or(0, |c| c.checkpoint_proof_bytes.len())
        + hybrid_consignment
            .tail_hops
            .iter()
            .map(|h| h.proof_bundle_bytes.len())
            .sum::<usize>();
    let (hybrid_total_verified, hybrid_tail_hops) =
        verify_hybrid_consignment_p2p(&hybrid_consignment)?;
    assert_eq!(hybrid_total_verified, 5);
    let hybrid_checkpointed_hops = hybrid_consignment
        .checkpoint
        .as_ref()
        .map_or(0, |c| c.checkpointed_hops);

    let final_folded = restored_wallet
        .latest_folded_bundle()
        .expect("restored folded bundle");
    let fold_rep = verify_folded_bundle(final_folded)?;
    assert_eq!(fold_rep.cur_depth, 4);
    assert_eq!(fold_rep.total_minted, 10_000_000_000);
    assert_eq!(fold_rep.total_burned, 2_500_000_000);
    assert!(fold_rep.proven_security_bits >= 120.0);

    Ok(DemoReport {
        asset_id,
        total_minted: fold_rep.total_minted,
        total_burned: fold_rep.total_burned,
        active_liquid_balance: 3_000_000_000,
        active_locked_vesting_balance: 4_500_000_000,
        quarantined_plain_spend_blocked,
        expiry_height_recovered_txid: unmined_txid,
        step_bundles_verified: restored_wallet.step_bundles().len(),
        consignment_mode,
        hybrid_checkpointed_hops,
        hybrid_tail_hops,
        hybrid_total_bytes,
        proof_chain_hops_verified,
        proof_chain_total_bytes,
        folded_dag_depth: fold_rep.cur_depth,
        folded_proof_bytes: fold_rep.whir_proof_bytes,
        proven_security_bits: fold_rep.proven_security_bits,
        symmetric_backup_bytes: sym_backup_blob.len(),
        hybrid_mlkem_backup_bytes: hybrid_backup_blob.len(),
        total_demo_ms: t0.elapsed().as_secs_f64() * 1000.0,
    })
}

// ============================================================================
// Fast Unit Tests (Zero WHIR Proving -> `dev.py fast` stays < 2 s!)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_fast_record(
        asset_seed: u32,
        amount: u64,
        carrier: ZcashOutpoint,
        nonce_seed: u32,
    ) -> WalletNoteRecord {
        let (_, bl_u32, bl_h32) = demo_blinding(nonce_seed);
        let (_, nc_u32, nc_h32) = demo_nonce(nonce_seed);
        WalletNoteRecord {
            note_id: [0u8; 32],
            genesis_id: demo_hash(b"fast-genesis", asset_seed),
            asset_id: demo_hash(b"fast-asset", asset_seed),
            cap: 1_000_000,
            amount,
            carrier_txid: carrier.txid,
            carrier_vout: carrier.vout,
            carrier_value_zat: 500_000,
            seal_blinding: bl_h32,
            air_blinding_limbs: bl_u32,
            note_nonce: nc_h32,
            air_nonce_limbs: nc_u32,
            spend_auth: WalletAuthSpec::BonsaiCarrier,
            policy: WalletPolicySpec::Unconditional,
            status: NoteStatus::Active,
        }
    }

    #[test]
    fn zip333_index0_quarantine_blocks_plain_zec_burn_and_emits_colocated_blank_transitions() {
        let wallet_id = demo_hash(b"fast-wallet", 1);
        let owner_seed = demo_hash(b"fast-owner", 1);
        let mut wallet = Wallet::new(wallet_id, owner_seed, 500, 40);

        let shared_carrier = ZcashOutpoint {
            txid: demo_hash(b"zip333-index0-shared-utxo", 1),
            vout: 0,
        };
        let rec_a = mk_fast_record(1, 5_000, shared_carrier, 10);
        let rec_b = mk_fast_record(2, 9_000, shared_carrier, 20);
        let asset_a = rec_a.asset_id;
        let asset_b = rec_b.asset_id;

        let nid_a = wallet.import_quarantined_note(rec_a, None, None).unwrap();
        let _nid_b = wallet.import_quarantined_note(rec_b, None, None).unwrap();

        // 1. Plain ZEC spend on shared_carrier MUST fail with QuarantinedOutpoint listing BOTH assets!
        wallet.register_plain_zec_utxo(shared_carrier, 500_000);
        match wallet.spend_plain_zec(&shared_carrier) {
            Err(WalletError::Csv(CsvError::QuarantinedOutpoint {
                outpoint,
                missing_assets,
            })) => {
                assert_eq!(outpoint, shared_carrier);
                assert_eq!(missing_assets.len(), 2);
            }
            other => panic!("expected QuarantinedOutpoint, got {other:?}"),
        }

        // 2. Plain ZEC spend on an unquarantined ZEC UTXO succeeds normally!
        let plain_utxo = ZcashOutpoint {
            txid: demo_hash(b"plain-zec-only", 99),
            vout: 1,
        };
        wallet.register_plain_zec_utxo(plain_utxo, 250_000);
        assert_eq!(wallet.spend_plain_zec(&plain_utxo).unwrap(), 250_000);

        // 3. Attempting to spend ONLY asset_a on shared_carrier WITHOUT covering co-located asset_b MUST fail!
        let tx = build_bonsai_carrier_tx(
            shared_carrier,
            500_000,
            owner_seed,
            wallet.bonsai_carrier_pubkey(),
            530,
            demo_hash(b"opret-only-a", 1),
        )
        .unwrap();
        assert!(matches!(
            wallet.submit_pending_spend(tx.clone(), vec![nid_a], &[], Vec::new(), None, None),
            Err(WalletError::Csv(CsvError::QuarantinedOutpoint { .. }))
        ));

        // 4. Emitting a blank rollover transition for co-located asset_b authorizes the carrier spend!
        let next_seal = Seal {
            outpoint: ZcashOutpoint {
                txid: tx.txid(),
                vout: 0,
            },
            coin_kind: CoinKind::PqBonsai,
            blinding: demo_hash(b"next-seal-blinding", 77),
        };
        let blanks = wallet
            .prepare_colocated_blank_transitions(&shared_carrier, &[asset_a], next_seal, 1)
            .expect("generate blank rollover transition for co-located asset_b");
        assert_eq!(blanks.len(), 1);
        assert_eq!(blanks[0].0.asset_id, asset_b);
        assert_eq!(blanks[0].0.note.amount, 9_000);

        // Now submitting with `asset_b` covered by the blank rollover transition succeeds!
        let pending_txid = wallet
            .submit_pending_spend(tx, vec![nid_a], &[asset_b], Vec::new(), None, None)
            .expect("carrier spend authorized once co-located asset_b has blank rollover");
        assert_eq!(pending_txid.len(), 32);
    }

    #[test]
    fn expiry_height_no_rbf_and_encrypted_backup_restore_preserve_pending_and_quarantine() {
        let wallet_id = demo_hash(b"fast-wallet-backup", 2);
        let owner_seed = demo_hash(b"fast-owner-backup", 2);
        let mut wallet = Wallet::new(wallet_id, owner_seed, 1_000, 40);

        let carrier = ZcashOutpoint {
            txid: demo_hash(b"carrier-expiry-test", 1),
            vout: 0,
        };
        let rec = mk_fast_record(1, 77_000, carrier, 55);
        let asset_id = rec.asset_id;
        let nid = wallet.import_quarantined_note(rec, None, None).unwrap();
        assert_eq!(wallet.active_balance(&asset_id), 77_000);

        let tx1 = build_bonsai_carrier_tx(
            carrier,
            500_000,
            owner_seed,
            wallet.bonsai_carrier_pubkey(),
            1_030,
            demo_hash(b"pending-opret-1", 1),
        )
        .unwrap();
        let txid1 = wallet
            .submit_pending_spend(tx1, vec![nid], &[], Vec::new(), None, None)
            .unwrap();
        assert_eq!(wallet.active_balance(&asset_id), 0);
        assert_eq!(wallet.pending_locked_balance(&asset_id), 77_000);

        // Export encrypted backup WHILE tx1 is Pending (`expiry_height = 1_030`)!
        let key = sha3_256(b"fast-backup-test-key");
        let nonce = [0x12u8; 24];
        let encrypted = wallet.export_encrypted_backup(&key, &nonce).unwrap();

        // Restore into a brand-new Wallet instance!
        let mut restored =
            Wallet::restore_from_encrypted_backup(&encrypted, &key, &wallet_id).unwrap();
        assert_eq!(restored.active_balance(&asset_id), 0);
        assert_eq!(restored.pending_locked_balance(&asset_id), 77_000);
        assert!(!restored.is_carrier_available(&carrier));
        assert!(restored.is_outpoint_quarantined(&carrier));

        // On the restored wallet, attempting conflicting RBF at height 1_015 MUST still be rejected!
        let tx_conflict = build_bonsai_carrier_tx(
            carrier,
            500_000,
            owner_seed,
            restored.bonsai_carrier_pubkey(),
            1_035,
            demo_hash(b"pending-opret-2", 2),
        )
        .unwrap();
        assert!(restored
            .submit_pending_spend(tx_conflict, vec![nid], &[], Vec::new(), None, None)
            .is_err());

        // Advance restored wallet past `expiry_height = 1_030` -> automatic rollback & release!
        let expired = restored.advance_chain_height(1_031);
        assert_eq!(expired, vec![txid1]);
        assert_eq!(restored.active_balance(&asset_id), 77_000);
        assert_eq!(restored.pending_locked_balance(&asset_id), 0);
        assert!(restored.is_carrier_available(&carrier));
        assert!(restored.is_outpoint_quarantined(&carrier));
    }
}
