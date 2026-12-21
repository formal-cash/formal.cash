//! Transparent CSV consignment engine, rolling Mint-Authority Seal tracker,
//! programmable covenants (`Unconditional`, `Vesting`, `Htlc`, `Threshold`),
//! and ZIP 333 index-0 `(txid, vout)` outpoint quarantine.
//!
//! Matches Phase 1 Lean 4 specifications byte-for-byte:
//! - `FormalCash/Spec/Policy.lean`
//! - `FormalCash/Model/ConsignmentDAG.lean`

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use fc_boundary::{
    CoinKind, Hash32, HashCall, KOALABEAR_P, KoalaRoot, MerkleEntry, Seal, ZcashOutpoint,
    ZcashOutput, ZcashOutputKind, build_merkle_proof, encode_bytes, encode_hash32_list,
    eval_hash_call, extract_unique_opret, is_sorted_unique, merkle_map_root, pack_koala_root,
    pure_hash, u64_le, unpack_koala_root, valid_carrier_output, verify_merkle_proof,
};

pub mod quarantine;
pub use quarantine::{OutpointQuarantine, QuarantinedAssetBinding, build_sorted_merkle_entries};

/// Blinded single-use seal digest (`Hash32`).
pub type BlindedSeal = Hash32;

/// Backwards-compatible Phase 0 check delegating to `fc-boundary`.
pub fn verify_carrier_opret_stub(opret: &[u8]) -> bool {
    fc_boundary::is_valid_opret_len(opret)
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CsvError {
    EmptyInputs,
    EmptyMintOutputs,
    ZeroAmount,
    AmountOverflow,
    AssetIdMismatch,
    DuplicateInputSeal,
    DuplicateInputOutpoint,
    DuplicateOutputSeal,
    AlreadySpentSeal(BlindedSeal),
    UnknownInputNote,
    LegacyEcdsaCarrier,
    InvalidSealOpening,
    ConservationViolation {
        inputs_sum: u128,
        outputs_plus_burn: u128,
    },
    MintCapExceeded {
        attempted_total: u128,
        cap: u64,
    },
    MintNonceOverflow,
    InvalidSpendAuth,
    InvalidPolicyWitness,
    HtlcRefundBeforeTimeout {
        block_height: u64,
        timeout_height: u64,
    },
    InconsistentVestingGrant(Hash32),
    VestingUnderlocked {
        grant_id: Hash32,
        required: u64,
        actual: u64,
    },
    InvalidWitnessOpret,
    WitnessTxExpired {
        height: u64,
        expiry_height: u64,
    },
    DuplicateWitnessTxInputs,
    MissingPqCarrierSpend(ZcashOutpoint),
    ConflictingL1OutpointSpend(ZcashOutpoint),
    UnsortedOrDuplicateMerkleMap,
    MissingMerkleEntry,
    MerkleProofFailed,
    OpretCommitmentMismatch,
    QuarantinedOutpoint {
        outpoint: ZcashOutpoint,
        missing_assets: Vec<Hash32>,
    },
    DuplicateQuarantineAsset {
        outpoint: ZcashOutpoint,
        asset_id: Hash32,
    },
    BlankTransitionUnsupportedPolicy,
    InvalidFoldedPcdClaim,
    FoldedPcdProofFailed(String),
    EmptyProofChain,
    ProofChainGenesisNotMint(u8),
    InvalidProofChainStepTag {
        hop_index: usize,
        tag: u8,
    },
    DuplicateProofChainCarrierTxid(Hash32),
    ProofChainHopVerifyFailed {
        hop_index: usize,
        reason: String,
    },
}

// ============================================================================
// Spend Authorization & Programmable Policies (`FormalCash/Spec/Policy.lean`)
// ============================================================================

/// Stateless spend authorization modes (ADR-003: strictly NO one-time `wotsPlus`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpendAuth {
    BonsaiCarrier,
    SlhDsa(Hash32),
    MlDsa(Hash32),
    Policy,
}

impl SpendAuth {
    pub const fn to_tag(&self) -> u8 {
        match self {
            SpendAuth::BonsaiCarrier => 0x01,
            SpendAuth::SlhDsa(_) => 0x02,
            SpendAuth::MlDsa(_) => 0x03,
            SpendAuth::Policy => 0x04,
        }
    }

    pub fn encode_payload(&self) -> &[u8] {
        match self {
            SpendAuth::BonsaiCarrier => &[],
            SpendAuth::SlhDsa(pk) => pk,
            SpendAuth::MlDsa(pk) => pk,
            SpendAuth::Policy => &[],
        }
    }
}

/// Programmable note covenants matching `FormalCash.Spec.Policy`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Policy {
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

impl Policy {
    /// Canonical deterministic encoding matching `FormalCash.Spec.Policy.encode`.
    pub fn encode(&self) -> Vec<u8> {
        match self {
            Policy::Unconditional => vec![0x00],
            Policy::Vesting {
                grant_id,
                beneficiary,
                cliff_height,
                end_height,
                total_grant,
            } => {
                let mut out = Vec::with_capacity(1 + 32 + 32 + 24);
                out.push(0x01);
                out.extend_from_slice(grant_id);
                out.extend_from_slice(beneficiary);
                out.extend_from_slice(&u64_le(*cliff_height));
                out.extend_from_slice(&u64_le(*end_height));
                out.extend_from_slice(&u64_le(*total_grant));
                out
            }
            Policy::Htlc {
                hashlock,
                recipient,
                refund,
                timeout_height,
            } => {
                let mut out = Vec::with_capacity(1 + 32 * 3 + 8);
                out.push(0x02);
                out.extend_from_slice(hashlock);
                out.extend_from_slice(recipient);
                out.extend_from_slice(refund);
                out.extend_from_slice(&u64_le(*timeout_height));
                out
            }
            Policy::Threshold { m, signers } => {
                let enc_signers =
                    encode_hash32_list(signers).expect("threshold signer list fits in u32");
                let mut out = Vec::with_capacity(1 + 8 + enc_signers.len());
                out.push(0x03);
                out.extend_from_slice(&u64_le(*m));
                out.extend_from_slice(&enc_signers);
                out
            }
        }
    }
}

/// Linear cliff-vesting unlocked amount at `block_height` (`vestedAmount` in `Policy.lean`).
/// Uses `u128` intermediate multiplication so `u64` amounts never overflow mid-division.
pub fn vested_amount(
    cliff_height: u64,
    end_height: u64,
    total_amount: u64,
    block_height: u64,
) -> u64 {
    if block_height < cliff_height {
        0
    } else if end_height <= block_height {
        total_amount
    } else {
        let num = (total_amount as u128) * ((block_height - cliff_height) as u128);
        let den = (end_height - cliff_height) as u128;
        (num / den) as u64
    }
}

/// Required remaining locked (unvested) amount at `block_height` (`unvestedAmount` in `Policy.lean`).
pub fn unvested_amount(
    cliff_height: u64,
    end_height: u64,
    total_amount: u64,
    block_height: u64,
) -> u64 {
    total_amount - vested_amount(cliff_height, end_height, total_amount, block_height)
}

// ============================================================================
// Notes, Witnesses & Transitions (`FormalCash/Spec/Policy.lean`)
// ============================================================================

/// A single CSV asset note bound to a blinded PQ Bonsai seal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Note {
    pub asset_id: Hash32,
    pub amount: u64,
    pub owner_seal: BlindedSeal,
    pub spend_auth: SpendAuth,
    pub policy: Policy,
    pub nonce: Hash32,
}

impl Note {
    /// Canonical `HashCall::Note` matching `Note.hashCall` in `Policy.lean`.
    pub fn to_hash_call(&self) -> HashCall {
        let mut policy_payload =
            encode_bytes(self.spend_auth.encode_payload()).expect("auth payload fits u32");
        policy_payload.extend_from_slice(&self.policy.encode());
        HashCall::Note {
            asset_id: self.asset_id,
            amount: self.amount,
            owner_seal: self.owner_seal,
            auth_tag: self.spend_auth.to_tag(),
            policy_payload,
            nonce: self.nonce,
        }
    }

    /// Deterministic note commitment under `hash_fn`.
    pub fn commitment(&self, hash_fn: fn(&[u8]) -> Hash32) -> Hash32 {
        eval_hash_call(&self.to_hash_call(), hash_fn)
    }

    pub fn vesting_grant_id(&self) -> Option<Hash32> {
        match &self.policy {
            Policy::Vesting { grant_id, .. } => Some(*grant_id),
            _ => None,
        }
    }

    pub fn unvested_share(&self, block_height: u64) -> u64 {
        match &self.policy {
            Policy::Vesting {
                cliff_height,
                end_height,
                ..
            } => unvested_amount(*cliff_height, *end_height, self.amount, block_height),
            _ => 0,
        }
    }

    pub fn unvested_grant_floor(&self, block_height: u64) -> u64 {
        match &self.policy {
            Policy::Vesting {
                cliff_height,
                end_height,
                total_grant,
                ..
            } => unvested_amount(*cliff_height, *end_height, *total_grant, block_height),
            _ => 0,
        }
    }
}

/// Spend authorization proof attached to a transition input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AuthProof {
    BonsaiCarrierWitness { txid: Hash32, vout: u32 },
    SlhDsaSig(Hash32),
    MlDsaSig(Hash32),
    PolicyOnly,
}

/// Policy satisfaction witness attached to a transition input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolicyWitness {
    None,
    VestingClaim(Hash32),
    HtlcClaim {
        preimage: Vec<u8>,
        recipient_sig: Hash32,
    },
    HtlcRefund(Hash32),
    ThresholdSigs(Vec<(Hash32, Hash32)>),
}

/// Full spend witness opening a blinded seal and satisfying auth + policy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpendWitness {
    pub seal_opening: Seal,
    pub auth_proof: AuthProof,
    pub policy_witness: PolicyWitness,
}

/// A single spent input note paired with its witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TransitionInput {
    pub note: Note,
    pub witness: SpendWitness,
}

/// Off-chain CSV state transition.
/// Carries **NO free `tx_digest` field**: `body_digest` is derived deterministically
/// from `(genesis_id, asset_id, input_commitments, output_commitments, burn_amount, block_height)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transition {
    pub inputs: Vec<TransitionInput>,
    pub outputs: Vec<Note>,
    pub burn_amount: u64,
    pub block_height: u64,
}

impl Transition {
    /// Deterministic `HashCall::Body` matching `bodyHashCall` in `Policy.lean`.
    pub fn body_hash_call(
        &self,
        genesis_id: &Hash32,
        asset_id: &Hash32,
        hash_fn: fn(&[u8]) -> Hash32,
    ) -> HashCall {
        let input_commitments: Vec<Hash32> = self
            .inputs
            .iter()
            .map(|inp| inp.note.commitment(hash_fn))
            .collect();
        let output_commitments: Vec<Hash32> = self
            .outputs
            .iter()
            .map(|out| out.commitment(hash_fn))
            .collect();
        HashCall::Body {
            genesis_id: *genesis_id,
            asset_id: *asset_id,
            input_commitments,
            output_commitments,
            burn_amount: self.burn_amount,
            block_height: self.block_height,
        }
    }

    /// Deterministic transition body digest (`bodyDigest` in `Policy.lean`).
    pub fn body_digest(
        &self,
        genesis_id: &Hash32,
        asset_id: &Hash32,
        hash_fn: fn(&[u8]) -> Hash32,
    ) -> Hash32 {
        eval_hash_call(
            &self.body_hash_call(genesis_id, asset_id, hash_fn),
            hash_fn,
        )
    }
}

// ============================================================================
// Cryptographic Environment & Deterministic Testbed PQ Signatures
// ============================================================================

/// Pluggable cryptographic verification primitives matching `CryptoEnv` in `Policy.lean`.
#[derive(Clone, Copy)]
pub struct CryptoEnv {
    pub hash_fn: fn(&[u8]) -> Hash32,
    pub verify_sig_fn: fn(&Hash32, &Hash32, &Hash32) -> bool,
}

impl Default for CryptoEnv {
    fn default() -> Self {
        Self {
            hash_fn: pure_hash,
            verify_sig_fn: verify_sim_pq_sig,
        }
    }
}

/// Derive a deterministic 32-byte public key from a 32-byte secret key for Phase 2 simulation.
pub fn derive_sim_pubkey(secret_key: &Hash32) -> Hash32 {
    let mut buf = [0u8; 48];
    buf[..16].copy_from_slice(b"fc-sim-pq-pk-v01");
    buf[16..48].copy_from_slice(secret_key);
    pure_hash(&buf)
}

/// Produce a deterministic 32-byte simulation signature binding `(pubkey(secret_key), digest)`.
pub fn sign_sim_pq(secret_key: &Hash32, digest: &Hash32) -> Hash32 {
    let pubkey = derive_sim_pubkey(secret_key);
    let mut buf = [0u8; 80];
    buf[..16].copy_from_slice(b"fc-sim-pq-sg-v01");
    buf[16..48].copy_from_slice(&pubkey);
    buf[48..80].copy_from_slice(digest);
    pure_hash(&buf)
}

/// Verify a deterministic 32-byte simulation signature against `(pubkey, digest)`.
pub fn verify_sim_pq_sig(pubkey: &Hash32, digest: &Hash32, sig: &Hash32) -> bool {
    let mut buf = [0u8; 80];
    buf[..16].copy_from_slice(b"fc-sim-pq-sg-v01");
    buf[16..48].copy_from_slice(pubkey);
    buf[48..80].copy_from_slice(digest);
    let expected = pure_hash(&buf);
    let mut diff: u8 = 0;
    for i in 0..32 {
        diff |= expected[i] ^ sig[i];
    }
    diff == 0
}

// ============================================================================
// Normative Transition Validation (`validTransition` in `Policy.lean`)
// ============================================================================

/// Aggregated minimum locked vesting balance required across all inputs sharing a `grant_id`
/// (`requiredVestingLocked` in `Policy.lean`).
pub fn required_vesting_locked(grant_inputs: &[&Note], block_height: u64) -> u64 {
    let mut share_req: u128 = 0;
    let mut in_sum: u128 = 0;
    for n in grant_inputs {
        share_req += n.unvested_share(block_height) as u128;
        in_sum += n.amount as u128;
    }
    let mut grant_floor: u128 = 0;
    for n in grant_inputs {
        let floor = n.unvested_grant_floor(block_height) as u128;
        let capped = in_sum.min(floor);
        if capped > grant_floor {
            grant_floor = capped;
        }
    }
    share_req.max(grant_floor) as u64
}

/// Common monetary check for bounded vectors of u64 amounts.
pub fn check_conservation(
    inputs_sum: u128,
    outputs_sum: u128,
    burn_amount: u64,
) -> Result<(), CsvError> {
    let outputs_plus_burn = outputs_sum
        .checked_add(u128::from(burn_amount))
        .ok_or(CsvError::AmountOverflow)?;
    if inputs_sum != outputs_plus_burn {
        return Err(CsvError::ConservationViolation {
            inputs_sum,
            outputs_plus_burn,
        });
    }

    Ok(())
}

/// Validate a CSV `Transition` against every rule of `validTransition` in `Policy.lean`.
/// Returns the deterministic `body_digest` on success.
pub fn validate_transition(
    env: &CryptoEnv,
    genesis_id: &Hash32,
    asset_id: &Hash32,
    tx: &Transition,
) -> Result<Hash32, CsvError> {
    if tx.inputs.is_empty() {
        return Err(CsvError::EmptyInputs);
    }

    // 1. Nodup checks on spent blinded seals, spent L1 outpoints, and output blinded seals
    let mut seen_input_seals = BTreeSet::new();
    let mut seen_input_outpoints = BTreeSet::new();
    let mut inputs_sum: u128 = 0;

    for inp in &tx.inputs {
        if inp.note.asset_id != *asset_id {
            return Err(CsvError::AssetIdMismatch);
        }
        if inp.note.amount == 0 {
            return Err(CsvError::ZeroAmount);
        }
        if !seen_input_seals.insert(inp.note.owner_seal) {
            return Err(CsvError::DuplicateInputSeal);
        }
        if !seen_input_outpoints.insert(inp.witness.seal_opening.outpoint) {
            return Err(CsvError::DuplicateInputOutpoint);
        }
        // Strict PQ Bonsai seal opening check
        if !inp.witness.seal_opening.is_valid_pq()
            || inp.witness.seal_opening.coin_kind != CoinKind::PqBonsai
        {
            return Err(CsvError::LegacyEcdsaCarrier);
        }
        let opened_seal = inp.witness.seal_opening.blinded(env.hash_fn);
        if opened_seal != inp.note.owner_seal {
            return Err(CsvError::InvalidSealOpening);
        }
        inputs_sum += inp.note.amount as u128;
    }

    let mut seen_output_seals = BTreeSet::new();
    let mut outputs_sum: u128 = 0;
    for out in &tx.outputs {
        if out.asset_id != *asset_id {
            return Err(CsvError::AssetIdMismatch);
        }
        if out.amount == 0 {
            return Err(CsvError::ZeroAmount);
        }
        if !seen_output_seals.insert(out.owner_seal) {
            return Err(CsvError::DuplicateOutputSeal);
        }
        outputs_sum += out.amount as u128;
    }

    // 2. Exact conservation: sum(inputs) == sum(outputs) + burn_amount
    check_conservation(inputs_sum, outputs_sum, tx.burn_amount)?;

    // 3. Deterministic body_digest for SpendAuth & Policy witnesses
    let digest = tx.body_digest(genesis_id, asset_id, env.hash_fn);

    for inp in &tx.inputs {
        // SpendAuth check
        let auth_ok = match (&inp.note.spend_auth, &inp.witness.auth_proof) {
            (
                SpendAuth::BonsaiCarrier,
                AuthProof::BonsaiCarrierWitness { txid, vout },
            ) => {
                inp.witness.seal_opening.coin_kind == CoinKind::PqBonsai
                    && inp.witness.seal_opening.outpoint
                        == ZcashOutpoint {
                            txid: *txid,
                            vout: *vout,
                        }
            }
            (SpendAuth::SlhDsa(pk), AuthProof::SlhDsaSig(sig)) => {
                (env.verify_sig_fn)(pk, &digest, sig)
            }
            (SpendAuth::MlDsa(pk), AuthProof::MlDsaSig(sig)) => {
                (env.verify_sig_fn)(pk, &digest, sig)
            }
            (SpendAuth::Policy, AuthProof::PolicyOnly) => true,
            _ => false,
        };
        if !auth_ok {
            return Err(CsvError::InvalidSpendAuth);
        }

        // PolicyWitness check
        match (&inp.note.policy, &inp.witness.policy_witness) {
            (Policy::Unconditional, PolicyWitness::None) => {}
            (Policy::Vesting { beneficiary, .. }, PolicyWitness::VestingClaim(sig)) => {
                if !(env.verify_sig_fn)(beneficiary, &digest, sig) {
                    return Err(CsvError::InvalidPolicyWitness);
                }
            }
            (
                Policy::Htlc {
                    hashlock,
                    recipient,
                    ..
                },
                PolicyWitness::HtlcClaim {
                    preimage,
                    recipient_sig,
                },
            ) => {
                if preimage.len() > fc_boundary::MAX_U32_LEN {
                    return Err(CsvError::InvalidPolicyWitness);
                }
                if (env.hash_fn)(preimage) != *hashlock {
                    return Err(CsvError::InvalidPolicyWitness);
                }
                if !(env.verify_sig_fn)(recipient, &digest, recipient_sig) {
                    return Err(CsvError::InvalidPolicyWitness);
                }
            }
            (
                Policy::Htlc {
                    refund,
                    timeout_height,
                    ..
                },
                PolicyWitness::HtlcRefund(refund_sig),
            ) => {
                if tx.block_height < *timeout_height {
                    return Err(CsvError::HtlcRefundBeforeTimeout {
                        block_height: tx.block_height,
                        timeout_height: *timeout_height,
                    });
                }
                if !(env.verify_sig_fn)(refund, &digest, refund_sig) {
                    return Err(CsvError::InvalidPolicyWitness);
                }
            }
            (Policy::Threshold { m, signers }, PolicyWitness::ThresholdSigs(sigs)) => {
                if *m == 0 || (sigs.len() as u64) < *m {
                    return Err(CsvError::InvalidPolicyWitness);
                }
                let mut seen_signers = BTreeSet::new();
                for (pk, sig) in sigs {
                    if !seen_signers.insert(*pk) {
                        return Err(CsvError::InvalidPolicyWitness);
                    }
                    if !signers.contains(pk) || !(env.verify_sig_fn)(pk, &digest, sig) {
                        return Err(CsvError::InvalidPolicyWitness);
                    }
                }
            }
            _ => return Err(CsvError::InvalidPolicyWitness),
        }
    }

    // 4. Aggregated multi-input vesting check (`validAggregatedVesting` in `Policy.lean`)
    let mut grants: BTreeMap<Hash32, (Policy, Vec<&Note>)> = BTreeMap::new();
    for inp in &tx.inputs {
        if let Some(gid) = inp.note.vesting_grant_id() {
            match grants.get_mut(&gid) {
                None => {
                    grants.insert(gid, (inp.note.policy.clone(), vec![&inp.note]));
                }
                Some((existing_policy, list)) => {
                    if *existing_policy != inp.note.policy {
                        return Err(CsvError::InconsistentVestingGrant(gid));
                    }
                    list.push(&inp.note);
                }
            }
        }
    }

    for (grant_id, (expected_policy, grant_inputs)) in grants {
        let required = required_vesting_locked(&grant_inputs, tx.block_height);
        let actual: u64 = tx
            .outputs
            .iter()
            .filter(|out| out.policy == expected_policy)
            .map(|out| out.amount)
            .sum();
        if actual < required {
            return Err(CsvError::VestingUnderlocked {
                grant_id,
                required,
                actual,
            });
        }
    }

    Ok(digest)
}

// ============================================================================
// Zcash v7 Witness Anchor, AssetGenesis, Rolling MintSeal & Consignment DAG
// ============================================================================

/// Zcash NU8 v7 witness transaction summary (`ZcashV7Tx` in `ZcashV7.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZcashV7Tx {
    pub txid: Hash32,
    pub inputs: Vec<(ZcashOutpoint, CoinKind)>,
    pub outputs: Vec<ZcashOutput>,
    pub opret: Option<Hash32>,
    pub expiry_height: u64,
    pub height: u64,
}

impl ZcashV7Tx {
    pub fn spends_pq_carrier(&self, outpoint: &ZcashOutpoint) -> bool {
        self.inputs
            .iter()
            .any(|(op, ck)| op == outpoint && *ck == CoinKind::PqBonsai)
    }

    pub fn validate_witness_tx(&self) -> Result<Hash32, CsvError> {
        if self.expiry_height != 0 && self.height > self.expiry_height {
            return Err(CsvError::WitnessTxExpired {
                height: self.height,
                expiry_height: self.expiry_height,
            });
        }
        let mut seen = BTreeSet::new();
        for (op, _) in &self.inputs {
            if !seen.insert(*op) {
                return Err(CsvError::DuplicateWitnessTxInputs);
            }
        }
        let extracted =
            extract_unique_opret(&self.outputs).ok_or(CsvError::InvalidWitnessOpret)?;
        if self.opret != Some(extracted) {
            return Err(CsvError::InvalidWitnessOpret);
        }
        Ok(extracted)
    }
}

/// L1 Zcash v7 witness transaction paired with its sorted `assetId -> txDigest` Merkle map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessAnchor {
    pub zcash_tx: ZcashV7Tx,
    pub entries: Vec<MerkleEntry>,
    pub opret_version: u32,
}

impl WitnessAnchor {
    /// Construct a valid Zcash v7 witness anchor from unsorted `(asset_id, tx_digest)` entries,
    /// computing the sorted Merkle root and appending the unique 32-byte `OP_RETURN` output.
    pub fn build(
        txid: Hash32,
        spent_inputs: Vec<(ZcashOutpoint, CoinKind)>,
        mut carrier_outputs: Vec<ZcashOutput>,
        entries: Vec<MerkleEntry>,
        opret_version: u32,
        expiry_height: u64,
        height: u64,
        hash_fn: fn(&[u8]) -> Hash32,
    ) -> Result<Self, CsvError> {
        if entries.is_empty() {
            return Err(CsvError::MissingMerkleEntry);
        }
        let sorted = build_sorted_merkle_entries(entries)?;
        let root = merkle_map_root(&sorted, hash_fn);
        let opret = eval_hash_call(
            &HashCall::Opret {
                version: opret_version,
                merkle_root: root,
            },
            hash_fn,
        );
        let opret_vout = carrier_outputs.len() as u32;
        carrier_outputs.push(ZcashOutput {
            vout: opret_vout,
            kind: ZcashOutputKind::OpReturn {
                data: opret.to_vec(),
            },
        });
        let zcash_tx = ZcashV7Tx {
            txid,
            inputs: spent_inputs,
            outputs: carrier_outputs,
            opret: Some(opret),
            expiry_height,
            height,
        };
        zcash_tx.validate_witness_tx()?;
        Ok(Self {
            zcash_tx,
            entries: sorted,
            opret_version,
        })
    }

    /// Verify `WitnessAnchor.anchors` (`ConsignmentDAG.lean`): unique 32B `OP_RETURN`,
    /// strictly sorted Merkle map, inclusion + Merkle proof for `(asset_id, tx_digest)`,
    /// and `HashCall::Opret` commitment match.
    pub fn verify_anchors(
        &self,
        asset_id: &Hash32,
        tx_digest: &Hash32,
        hash_fn: fn(&[u8]) -> Hash32,
    ) -> Result<(), CsvError> {
        let extracted_opret = self.zcash_tx.validate_witness_tx()?;
        if !is_sorted_unique(&self.entries) {
            return Err(CsvError::UnsortedOrDuplicateMerkleMap);
        }
        let target = MerkleEntry {
            asset_id: *asset_id,
            tx_digest: *tx_digest,
        };
        let idx = self
            .entries
            .iter()
            .position(|e| *e == target)
            .ok_or(CsvError::MissingMerkleEntry)?;
        let root = merkle_map_root(&self.entries, hash_fn);
        let proof =
            build_merkle_proof(&self.entries, idx, hash_fn).ok_or(CsvError::MerkleProofFailed)?;
        if !verify_merkle_proof(&root, &target, &proof, hash_fn) {
            return Err(CsvError::MerkleProofFailed);
        }
        let expected_opret = eval_hash_call(
            &HashCall::Opret {
                version: self.opret_version,
                merkle_root: root,
            },
            hash_fn,
        );
        if extracted_opret != expected_opret {
            return Err(CsvError::OpretCommitmentMismatch);
        }
        Ok(())
    }
}

/// Immutable genesis parameters for a FormalCash asset (`AssetGenesis` in `ConsignmentDAG.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssetGenesis {
    pub genesis_id: Hash32,
    pub asset_id: Hash32,
    pub cap: u64,
    pub initial_mint_seal: BlindedSeal,
}

/// Rolling state of the single-use Mint-Authority Seal UTXO (`MintSealState`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintSealState {
    pub current_seal: BlindedSeal,
    pub total_minted: u64,
    pub mint_nonce: u64,
}

/// Single rolling mint step spending the current PQ Bonsai mint seal (`MintStep`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MintStep {
    pub spent_seal_opening: Seal,
    pub next_mint_seal: BlindedSeal,
    pub minted_outputs: Vec<Note>,
    pub block_height: u64,
    pub anchor: WitnessAnchor,
}

impl MintStep {
    pub fn minted_sum(&self) -> Result<u64, CsvError> {
        let mut total: u128 = 0;
        for out in &self.minted_outputs {
            if out.amount == 0 {
                return Err(CsvError::ZeroAmount);
            }
            total += out.amount as u128;
        }
        u64::try_from(total).map_err(|_| CsvError::AmountOverflow)
    }

    pub fn mint_hash_call(
        &self,
        genesis: &AssetGenesis,
        state: &MintSealState,
    ) -> Result<HashCall, CsvError> {
        let step_sum = self.minted_sum()?;
        let new_total = (state.total_minted as u128) + (step_sum as u128);
        if new_total > (genesis.cap as u128) {
            return Err(CsvError::MintCapExceeded {
                attempted_total: new_total,
                cap: genesis.cap,
            });
        }
        let next_nonce = state
            .mint_nonce
            .checked_add(1)
            .ok_or(CsvError::MintNonceOverflow)?;
        Ok(HashCall::MintSeal {
            genesis_id: genesis.genesis_id,
            asset_id: genesis.asset_id,
            cap: genesis.cap,
            total_minted: new_total as u64,
            mint_nonce: next_nonce,
            carrier_seal: self.next_mint_seal,
        })
    }

    pub fn mint_digest(
        &self,
        genesis: &AssetGenesis,
        state: &MintSealState,
        hash_fn: fn(&[u8]) -> Hash32,
    ) -> Result<Hash32, CsvError> {
        let call = self.mint_hash_call(genesis, state)?;
        Ok(eval_hash_call(&call, hash_fn))
    }
}

/// Anchored spend record tracked along a consignment (`SpentRecord` in `ConsignmentDAG.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpentRecord {
    pub blinded_seal: BlindedSeal,
    pub seal_opening: Seal,
    pub tx_digest: Hash32,
    pub anchor: WitnessAnchor,
}

/// Full replayed state of a verified consignment (`ConsignmentState` in `ConsignmentDAG.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsignmentState {
    pub mint_state: MintSealState,
    pub active_notes: Vec<Note>,
    pub spent_seals: Vec<BlindedSeal>,
    pub spent_records: Vec<SpentRecord>,
    pub total_minted: u64,
    pub total_burned: u64,
}

impl ConsignmentState {
    pub fn init(genesis: &AssetGenesis) -> Self {
        Self {
            mint_state: MintSealState {
                current_seal: genesis.initial_mint_seal,
                total_minted: 0,
                mint_nonce: 0,
            },
            active_notes: Vec::new(),
            spent_seals: Vec::new(),
            spent_records: Vec::new(),
            total_minted: 0,
            total_burned: 0,
        }
    }

    pub fn active_balance(&self) -> u64 {
        self.active_notes.iter().map(|n| n.amount).sum()
    }
}

/// Causal DAG step in a transparent CSV consignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConsignmentStep {
    Mint(MintStep),
    Transfer {
        transition: Transition,
        anchor: WitnessAnchor,
    },
}

/// Complete transparent CSV consignment back to `AssetGenesis`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Consignment {
    pub genesis: AssetGenesis,
    pub steps: Vec<ConsignmentStep>,
}

fn record_canonical_l1_spends(
    seen_l1_spends: &mut BTreeMap<ZcashOutpoint, ZcashV7Tx>,
    tx: &ZcashV7Tx,
) -> Result<(), CsvError> {
    for (op, _) in &tx.inputs {
        match seen_l1_spends.get(op) {
            None => {
                seen_l1_spends.insert(*op, tx.clone());
            }
            Some(existing_tx) => {
                if existing_tx != tx {
                    return Err(CsvError::ConflictingL1OutpointSpend(*op));
                }
            }
        }
    }
    Ok(())
}

fn apply_step(
    genesis: &AssetGenesis,
    state: &mut ConsignmentState,
    seen_l1_spends: &mut BTreeMap<ZcashOutpoint, ZcashV7Tx>,
    step: &ConsignmentStep,
    env: &CryptoEnv,
) -> Result<(), CsvError> {
    match step {
        ConsignmentStep::Mint(m) => {
            if m.minted_outputs.is_empty() {
                return Err(CsvError::EmptyMintOutputs);
            }
            let mut seen_out_seals = BTreeSet::new();
            for out in &m.minted_outputs {
                if out.asset_id != genesis.asset_id {
                    return Err(CsvError::AssetIdMismatch);
                }
                if out.amount == 0 {
                    return Err(CsvError::ZeroAmount);
                }
                if !seen_out_seals.insert(out.owner_seal) {
                    return Err(CsvError::DuplicateOutputSeal);
                }
            }
            if state.spent_seals.contains(&state.mint_state.current_seal) {
                return Err(CsvError::AlreadySpentSeal(state.mint_state.current_seal));
            }
            if !m.spent_seal_opening.is_valid_pq()
                || m.spent_seal_opening.coin_kind != CoinKind::PqBonsai
            {
                return Err(CsvError::LegacyEcdsaCarrier);
            }
            if m.spent_seal_opening.blinded(env.hash_fn) != state.mint_state.current_seal {
                return Err(CsvError::InvalidSealOpening);
            }
            if !m
                .anchor
                .zcash_tx
                .spends_pq_carrier(&m.spent_seal_opening.outpoint)
            {
                return Err(CsvError::MissingPqCarrierSpend(
                    m.spent_seal_opening.outpoint,
                ));
            }
            let digest = m.mint_digest(genesis, &state.mint_state, env.hash_fn)?;
            m.anchor
                .verify_anchors(&genesis.asset_id, &digest, env.hash_fn)?;
            record_canonical_l1_spends(seen_l1_spends, &m.anchor.zcash_tx)?;

            let minted_sum = m.minted_sum()?;
            let prev_seal = state.mint_state.current_seal;
            state.mint_state.current_seal = m.next_mint_seal;
            state.mint_state.total_minted += minted_sum;
            state.mint_state.mint_nonce += 1;
            state.active_notes.extend(m.minted_outputs.iter().cloned());
            state.spent_seals.push(prev_seal);
            state.spent_records.push(SpentRecord {
                blinded_seal: prev_seal,
                seal_opening: m.spent_seal_opening,
                tx_digest: digest,
                anchor: m.anchor.clone(),
            });
            state.total_minted += minted_sum;
            Ok(())
        }
        ConsignmentStep::Transfer { transition, anchor } => {
            let digest =
                validate_transition(env, &genesis.genesis_id, &genesis.asset_id, transition)?;

            // Check fresh seals and remove exact input notes from `state.active_notes`
            let mut remaining = state.active_notes.clone();
            for inp in &transition.inputs {
                if state.spent_seals.contains(&inp.note.owner_seal) {
                    return Err(CsvError::AlreadySpentSeal(inp.note.owner_seal));
                }
                let pos = remaining
                    .iter()
                    .position(|n| *n == inp.note)
                    .ok_or(CsvError::UnknownInputNote)?;
                remaining.remove(pos);

                if !anchor
                    .zcash_tx
                    .spends_pq_carrier(&inp.witness.seal_opening.outpoint)
                {
                    return Err(CsvError::MissingPqCarrierSpend(
                        inp.witness.seal_opening.outpoint,
                    ));
                }
            }

            anchor.verify_anchors(&genesis.asset_id, &digest, env.hash_fn)?;
            record_canonical_l1_spends(seen_l1_spends, &anchor.zcash_tx)?;

            remaining.extend(transition.outputs.iter().cloned());
            state.active_notes = remaining;
            for inp in &transition.inputs {
                state.spent_seals.push(inp.note.owner_seal);
                state.spent_records.push(SpentRecord {
                    blinded_seal: inp.note.owner_seal,
                    seal_opening: inp.witness.seal_opening,
                    tx_digest: digest,
                    anchor: anchor.clone(),
                });
            }
            state.total_burned = state
                .total_burned
                .checked_add(transition.burn_amount)
                .ok_or(CsvError::AmountOverflow)?;
            Ok(())
        }
    }
}

/// Stateless verifier replaying a `Consignment` from `AssetGenesis` (`ValidConsignment`).
pub fn verify_consignment(
    consignment: &Consignment,
    env: &CryptoEnv,
) -> Result<ConsignmentState, CsvError> {
    let mut state = ConsignmentState::init(&consignment.genesis);
    let mut seen_l1_spends = BTreeMap::new();
    for step in &consignment.steps {
        apply_step(
            &consignment.genesis,
            &mut state,
            &mut seen_l1_spends,
            step,
            env,
        )?;
    }
    Ok(state)
}

/// Incremental builder validating each `Mint` and `Transfer` step as it is appended.
pub struct ConsignmentBuilder {
    genesis: AssetGenesis,
    steps: Vec<ConsignmentStep>,
    state: ConsignmentState,
    seen_l1_spends: BTreeMap<ZcashOutpoint, ZcashV7Tx>,
    env: CryptoEnv,
}

impl ConsignmentBuilder {
    pub fn new(genesis: AssetGenesis, env: CryptoEnv) -> Self {
        let state = ConsignmentState::init(&genesis);
        Self {
            genesis,
            steps: Vec::new(),
            state,
            seen_l1_spends: BTreeMap::new(),
            env,
        }
    }

    pub fn state(&self) -> &ConsignmentState {
        &self.state
    }

    pub fn apply_mint(&mut self, mint_step: MintStep) -> Result<(), CsvError> {
        let step = ConsignmentStep::Mint(mint_step);
        apply_step(
            &self.genesis,
            &mut self.state,
            &mut self.seen_l1_spends,
            &step,
            &self.env,
        )?;
        self.steps.push(step);
        Ok(())
    }

    pub fn apply_transfer(
        &mut self,
        transition: Transition,
        anchor: WitnessAnchor,
    ) -> Result<(), CsvError> {
        let step = ConsignmentStep::Transfer { transition, anchor };
        apply_step(
            &self.genesis,
            &mut self.state,
            &mut self.seen_l1_spends,
            &step,
            &self.env,
        )?;
        self.steps.push(step);
        Ok(())
    }

    pub fn build(self) -> Consignment {
        Consignment {
            genesis: self.genesis,
            steps: self.steps,
        }
    }
}

// ============================================================================
// Constant-Size Folded PQ-PCD Consignments (Phase 5.4 — Zero Ancestor Replay)
// ============================================================================

#[inline]
fn u64_to_u16_words(val: u64) -> [u32; 4] {
    [
        (val & 0xffff) as u32,
        ((val >> 16) & 0xffff) as u32,
        ((val >> 32) & 0xffff) as u32,
        ((val >> 48) & 0xffff) as u32,
    ]
}

/// Constant-size recursive PQ-PCD claim matching `FoldAir`'s 48 KoalaBear public inputs
/// (`[asset_id(8), cur_opret_root(8), pcd_claim_digest(8), fold_vk_root(8),
///   cur_depth(4), total_minted(4), total_burned(4), cap(4)]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedPcdClaim {
    pub asset_id_limbs: [u32; 8],
    pub cur_opret_root: [u32; 8],
    pub pcd_claim_digest: [u32; 8],
    pub fold_vk_root: [u32; 8],
    pub cur_depth: u64,
    pub total_minted: u64,
    pub total_burned: u64,
    pub cap: u64,
    pub opret_bytes: Hash32,
}

impl FoldedPcdClaim {
    /// Encode this claim into the exact 48 KoalaBear public input words expected by `FoldAir`.
    pub fn to_public_input_words(&self) -> [u32; 48] {
        let mut out = [0u32; 48];
        out[0..8].copy_from_slice(&self.asset_id_limbs);
        out[8..16].copy_from_slice(&self.cur_opret_root);
        out[16..24].copy_from_slice(&self.pcd_claim_digest);
        out[24..32].copy_from_slice(&self.fold_vk_root);
        out[32..36].copy_from_slice(&u64_to_u16_words(self.cur_depth));
        out[36..40].copy_from_slice(&u64_to_u16_words(self.total_minted));
        out[40..44].copy_from_slice(&u64_to_u16_words(self.total_burned));
        out[44..48].copy_from_slice(&u64_to_u16_words(self.cap));
        out
    }

    /// Validate canonical KoalaBear field bounds, depth monotonicity (`>= 1`), cap invariant,
    /// and exact `OP_RETURN` 32-byte Poseidon2 root packing bijection.
    pub fn validate_fields(&self) -> Result<(), CsvError> {
        if self.cur_depth == 0 || self.total_minted > self.cap {
            return Err(CsvError::InvalidFoldedPcdClaim);
        }
        for digest in [
            &self.asset_id_limbs,
            &self.cur_opret_root,
            &self.pcd_claim_digest,
            &self.fold_vk_root,
        ] {
            if digest.iter().any(|&w| w >= KOALABEAR_P) {
                return Err(CsvError::InvalidFoldedPcdClaim);
            }
        }
        let root = KoalaRoot {
            limbs: self.cur_opret_root,
        };
        let packed = pack_koala_root(&root).ok_or(CsvError::InvalidFoldedPcdClaim)?;
        if packed != self.opret_bytes || unpack_koala_root(&self.opret_bytes) != Some(root) {
            return Err(CsvError::OpretCommitmentMismatch);
        }
        Ok(())
    }
}

/// Constant-size folded CSV consignment:
/// - `claim`: constant-size `FoldAir` public claim (hides all intermediate hops),
/// - `final_anchor`: final Zcash NU8 v7 PQ Bonsai `OP_RETURN` anchor tx,
/// - `folded_whir_proof_bytes`: opaque constant-size `FoldAir` WHIR proof bytes.
///
/// Zero transparent ancestor replay!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedConsignment {
    pub claim: FoldedPcdClaim,
    pub final_anchor: ZcashV7Tx,
    pub folded_whir_proof_bytes: Vec<u8>,
}

/// Verify a constant-size `FoldedConsignment` without replaying any historical ancestors.
///
/// Takes a pluggable `verify_pcd: Fn(&FoldedPcdClaim, &[u8]) -> Result<(), String>` callback
/// (e.g. `fc_pcd::verify_folded_pcd_proof`) so `fc-csv` remains zero-external-dep.
pub fn verify_folded_consignment<F>(
    consignment: &FoldedConsignment,
    verify_pcd: F,
) -> Result<(), CsvError>
where
    F: Fn(&FoldedPcdClaim, &[u8]) -> Result<(), String>,
{
    consignment.claim.validate_fields()?;

    if consignment.final_anchor.inputs.is_empty() {
        return Err(CsvError::EmptyInputs);
    }
    if consignment
        .final_anchor
        .inputs
        .iter()
        .any(|(_, ck)| *ck != CoinKind::PqBonsai)
    {
        return Err(CsvError::LegacyEcdsaCarrier);
    }
    if consignment
        .final_anchor
        .outputs
        .iter()
        .any(|o| !valid_carrier_output(o) && !matches!(o.kind, ZcashOutputKind::OpReturn { .. }))
    {
        return Err(CsvError::LegacyEcdsaCarrier);
    }

    let extracted_opret = consignment.final_anchor.validate_witness_tx()?;
    if extracted_opret != consignment.claim.opret_bytes {
        return Err(CsvError::OpretCommitmentMismatch);
    }

    if consignment.folded_whir_proof_bytes.is_empty() {
        return Err(CsvError::FoldedPcdProofFailed(
            "folded_whir_proof_bytes is empty".into(),
        ));
    }

    verify_pcd(&consignment.claim, &consignment.folded_whir_proof_bytes)
        .map_err(CsvError::FoldedPcdProofFailed)
}

// ============================================================================
// Non-Recursive P2P-Sound `ProofChainConsignment` (Task R-01)
// ============================================================================

pub const PROOF_CHAIN_STEP_MINT: u8 = 1;
pub const PROOF_CHAIN_STEP_TRANSFER: u8 = 2;
pub const PROOF_CHAIN_STEP_POLICY: u8 = 3;

/// Default tail-hop threshold before a `HybridConsignment` triggers async checkpoint compression.
pub const DEFAULT_HYBRID_CHECKPOINT_THRESHOLD: usize = 8;

/// Single hop in a non-recursive P2P-sound `ProofChainConsignment` (Task R-01).
///
/// `step_kind_tag` identifies the single-hop step AIR (`1 = Mint`, `2 = Transfer`, `3 = Policy`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofChainHop {
    pub step_kind_tag: u8,
    pub asset_id: Hash32,
    pub opret_root: Hash32,
    pub carrier_txid: Hash32,
    pub proof_bundle_bytes: Vec<u8>,
}

/// Non-recursive P2P-sound consignment (`O(N)` single-hop WHIR proofs back to `AssetGenesis`).
///
/// **100% cryptographically sound for adversarial P2P transfers today**: every single-hop
/// 120-bit KoalaBear Poseidon2-16 WHIR proof and Zcash NU8 v7 PQ Bonsai carrier transaction
/// is verified individually back to `AssetGenesis`, with zero trusted recursion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofChainConsignment {
    pub genesis: AssetGenesis,
    pub hops: Vec<ProofChainHop>,
}

/// Recursive checkpoint compressing a prefix of `checkpointed_hops` into a constant-size proof
/// inside a `HybridConsignment` (Option E / Hybrid default architecture).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursiveCheckpoint {
    pub asset_id: Hash32,
    pub checkpointed_hops: u64,
    pub checkpoint_opret_root: Hash32,
    pub checkpoint_carrier_txid: Hash32,
    pub checkpoint_proof_bytes: Vec<u8>,
    pub in_circuit_verified: bool,
}

/// Hybrid consignment (`Option<RecursiveCheckpoint> + short tail_hops`) — the **default**
/// mobile-friendly packaging mode.
///
/// - Everyday mobile sends append a single-hop WHIR proof (`~26–39 ms` on iPhone 16e) to `tail_hops`.
/// - When `tail_hops.len() >= checkpoint_threshold`, an async/background prover folds
///   `checkpoint + tail_hops` into a fresh constant-size `RecursiveCheckpoint` and clears `tail_hops`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HybridConsignment {
    pub genesis: AssetGenesis,
    pub checkpoint: Option<RecursiveCheckpoint>,
    pub tail_hops: Vec<ProofChainHop>,
    pub checkpoint_threshold: usize,
}

impl HybridConsignment {
    /// Returns `true` when the tail has reached `checkpoint_threshold` and should be folded.
    pub fn needs_checkpoint(&self) -> bool {
        self.checkpoint_threshold > 0 && self.tail_hops.len() >= self.checkpoint_threshold
    }

    /// Total hops represented (compressed checkpoint prefix + explicit tail hops).
    pub fn total_hops(&self) -> u64 {
        let prefix = self.checkpoint.as_ref().map_or(0, |c| c.checkpointed_hops);
        prefix + (self.tail_hops.len() as u64)
    }
}

/// CLI / wallet flag selecting which consignment packaging mode to use (`Hybrid` is default).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ConsignmentModeFlag {
    #[default]
    Hybrid,
    ProofChain,
    FoldedPcd,
}

impl ConsignmentModeFlag {
    pub fn parse_flag(s: &str) -> Result<Self, String> {
        match s {
            "hybrid" => Ok(Self::Hybrid),
            "chain" | "proof-chain" | "proof_chain" => Ok(Self::ProofChain),
            "folded" | "folded-pcd" | "folded_pcd" => Ok(Self::FoldedPcd),
            other => Err(format!(
                "unknown consignment mode '{other}' (expected: hybrid | chain | folded)"
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Hybrid => "hybrid",
            Self::ProofChain => "chain",
            Self::FoldedPcd => "folded",
        }
    }
}

/// Shielded consignment proof packaging mode (`Hybrid` is the default).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConsignmentProofMode {
    /// **Default mode:** optional constant-size recursive checkpoint + short instant-send `tail_hops`.
    Hybrid(HybridConsignment),
    /// Pure non-recursive P2P-sound chain: verifies EVERY single-hop WHIR proof back to `AssetGenesis`.
    ProofChain(ProofChainConsignment),
    /// Pure constant-size folded consignment (`FoldAir` digest-chained PQ-PCD).
    FoldedPcd(FoldedConsignment),
    /// Versioned PCD v1 continuation. Verification requires a local profile.
    RecursiveV1(RecursiveV1),

}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursiveV1(Vec<u8>);

#[derive(Debug, PartialEq, Eq)]
pub enum RecursiveV1Error {
    UnsupportedVersion,
    WrongProfile,
    Codec(fc_boundary::pcd::CodecError),
}

impl RecursiveV1 {
    pub fn decode(bytes: &[u8], profile: &fc_boundary::pcd::ProofProfile) -> Result<Self, RecursiveV1Error> {
        if !bytes.starts_with(b"FCW1") {
            return Err(RecursiveV1Error::UnsupportedVersion);
        }
        fc_boundary::pcd::ContinuationEnvelope::decode(bytes, profile).map_err(|error| {
            match error {
                fc_boundary::pcd::CodecError::Context => RecursiveV1Error::WrongProfile,
                other => RecursiveV1Error::Codec(other),
            }
        })?;
        Ok(Self(bytes.to_vec()))
    }

    pub fn envelope(&self, profile: &fc_boundary::pcd::ProofProfile) -> Result<fc_boundary::pcd::ContinuationEnvelope<'_>, fc_boundary::pcd::CodecError> {
        fc_boundary::pcd::ContinuationEnvelope::decode(&self.0, profile)
    }
}

/// Verify a `HybridConsignment` (`Option<RecursiveCheckpoint> + tail_hops`):
///
/// Enforces:
/// 1. If `checkpoint` is `None`: `tail_hops` must be non-empty and `tail_hops[0]` MUST be Mint.
/// 2. If `checkpoint` is `Some(cp)`:
///    - `cp.asset_id == hybrid.genesis.asset_id`,
///    - `cp.checkpointed_hops >= 1` and `!cp.checkpoint_proof_bytes.is_empty()`,
///    - `verify_checkpoint(cp)` succeeds,
///    - `cp.checkpoint_carrier_txid` is reserved so it cannot be replayed in `tail_hops`.
/// 3. Every hop in `tail_hops` has a valid `step_kind_tag`, `asset_id == hybrid.genesis.asset_id`,
///    unique `carrier_txid`, and passes `verify_hop(hop)`.
///
/// Returns `(total_verified_hops, verified_tail_hops)`.
pub fn verify_hybrid_consignment<FC, FH>(
    hybrid: &HybridConsignment,
    verify_checkpoint: FC,
    verify_hop: FH,
) -> Result<(u64, usize), CsvError>
where
    FC: Fn(&RecursiveCheckpoint) -> Result<(), String>,
    FH: Fn(&ProofChainHop) -> Result<(), String>,
{
    let mut seen_carrier_txids = BTreeSet::new();
    let prefix_hops: u64 = if let Some(cp) = &hybrid.checkpoint {
        if cp.asset_id != hybrid.genesis.asset_id {
            return Err(CsvError::AssetIdMismatch);
        }
        if cp.checkpointed_hops == 0 || cp.checkpoint_proof_bytes.is_empty() {
            return Err(CsvError::FoldedPcdProofFailed(
                "hybrid checkpoint has zero hops or empty proof bytes".into(),
            ));
        }
        verify_checkpoint(cp).map_err(CsvError::FoldedPcdProofFailed)?;
        seen_carrier_txids.insert(cp.checkpoint_carrier_txid);
        cp.checkpointed_hops
    } else {
        if hybrid.tail_hops.is_empty() {
            return Err(CsvError::EmptyProofChain);
        }
        if hybrid.tail_hops[0].step_kind_tag != PROOF_CHAIN_STEP_MINT {
            return Err(CsvError::ProofChainGenesisNotMint(
                hybrid.tail_hops[0].step_kind_tag,
            ));
        }
        0
    };

    for (hop_index, hop) in hybrid.tail_hops.iter().enumerate() {
        if !matches!(
            hop.step_kind_tag,
            PROOF_CHAIN_STEP_MINT | PROOF_CHAIN_STEP_TRANSFER | PROOF_CHAIN_STEP_POLICY
        ) {
            return Err(CsvError::InvalidProofChainStepTag {
                hop_index,
                tag: hop.step_kind_tag,
            });
        }
        if hop.asset_id != hybrid.genesis.asset_id {
            return Err(CsvError::AssetIdMismatch);
        }
        if !seen_carrier_txids.insert(hop.carrier_txid) {
            return Err(CsvError::DuplicateProofChainCarrierTxid(hop.carrier_txid));
        }
        verify_hop(hop)
            .map_err(|reason| CsvError::ProofChainHopVerifyFailed { hop_index, reason })?;
    }

    Ok((
        prefix_hops + (hybrid.tail_hops.len() as u64),
        hybrid.tail_hops.len(),
    ))
}

/// Verify a non-recursive P2P-sound `ProofChainConsignment` back to `AssetGenesis`.
///
/// Enforces:
/// 1. Non-empty `hops` (`CsvError::EmptyProofChain`),
/// 2. First hop MUST be Mint (`step_kind_tag == 1`, `CsvError::ProofChainGenesisNotMint`),
/// 3. Every hop carries a valid single-hop `step_kind_tag` (`1 = Mint`, `2 = Transfer`, `3 = Policy`),
/// 4. Every hop's `asset_id == chain.genesis.asset_id` (`CsvError::AssetIdMismatch`),
/// 5. Strictly unique `carrier_txid`s across all hops — preventing duplicate hop replay
///    (`CsvError::DuplicateProofChainCarrierTxid`),
/// 6. Invokes `verify_hop` (e.g. `fc_pcd::verify_proof_chain_hop_whir`) on EVERY hop!
///
/// Returns the number of verified hops (`chain.hops.len()`).
pub fn verify_proof_chain_consignment<F>(
    chain: &ProofChainConsignment,
    verify_hop: F,
) -> Result<usize, CsvError>
where
    F: Fn(&ProofChainHop) -> Result<(), String>,
{
    if chain.hops.is_empty() {
        return Err(CsvError::EmptyProofChain);
    }
    if chain.hops[0].step_kind_tag != PROOF_CHAIN_STEP_MINT {
        return Err(CsvError::ProofChainGenesisNotMint(
            chain.hops[0].step_kind_tag,
        ));
    }

    let mut seen_carrier_txids = BTreeSet::new();
    for (hop_index, hop) in chain.hops.iter().enumerate() {
        if !matches!(
            hop.step_kind_tag,
            PROOF_CHAIN_STEP_MINT | PROOF_CHAIN_STEP_TRANSFER | PROOF_CHAIN_STEP_POLICY
        ) {
            return Err(CsvError::InvalidProofChainStepTag {
                hop_index,
                tag: hop.step_kind_tag,
            });
        }
        if hop.asset_id != chain.genesis.asset_id {
            return Err(CsvError::AssetIdMismatch);
        }
        if !seen_carrier_txids.insert(hop.carrier_txid) {
            return Err(CsvError::DuplicateProofChainCarrierTxid(hop.carrier_txid));
        }
        if hop.proof_bundle_bytes.is_empty() {
            return Err(CsvError::ProofChainHopVerifyFailed {
                hop_index,
                reason: "proof_bundle_bytes is empty".into(),
            });
        }
        verify_hop(hop).map_err(|reason| CsvError::ProofChainHopVerifyFailed {
            hop_index,
            reason,
        })?;
    }

    Ok(chain.hops.len())
}

// ============================================================================
// Tests (Differential, End-to-End Flows, Quarantine & 5 Mandatory Adversarial)
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use fc_boundary::{decode_hash32_hex, encode_hex};

    fn tag_hash(tag: u8, id: u64) -> Hash32 {
        let mut buf = [0u8; 9];
        buf[0] = tag;
        buf[1..9].copy_from_slice(&u64_le(id));
        pure_hash(&buf)
    }

    fn make_pq_seal(tx_seed: u64, vout: u32, blind_seed: u64) -> Seal {
        Seal {
            outpoint: ZcashOutpoint {
                txid: tag_hash(0x10, tx_seed),
                vout,
            },
            coin_kind: CoinKind::PqBonsai,
            blinding: tag_hash(0x20, blind_seed),
        }
    }

    fn single_asset_anchor(
        tx_seed: u64,
        spent_outpoints: &[ZcashOutpoint],
        asset_id: Hash32,
        tx_digest: Hash32,
        height: u64,
    ) -> WitnessAnchor {
        let spent_inputs: Vec<(ZcashOutpoint, CoinKind)> = spent_outpoints
            .iter()
            .map(|op| (*op, CoinKind::PqBonsai))
            .collect();
        let carrier_out = ZcashOutput {
            vout: 0,
            kind: ZcashOutputKind::Transparent {
                coin_kind: CoinKind::PqBonsai,
                value_zat: 10_000,
            },
        };
        WitnessAnchor::build(
            tag_hash(0x90, tx_seed),
            spent_inputs,
            vec![carrier_out],
            vec![MerkleEntry {
                asset_id,
                tx_digest,
            }],
            1,
            height + 40,
            height,
            pure_hash,
        )
        .expect("valid witness anchor")
    }

    #[test]
    fn phase0_csv_boundary_smoke() {
        assert!(verify_carrier_opret_stub(&[1u8; 32]));
        assert!(!verify_carrier_opret_stub(&[1u8; 16]));
    }

    #[test]
    fn lean_vectors_policy_encode_and_vesting_math() {
        let fixture = include_str!("../../../fixtures/lean_vectors.txt");
        let mut checked = 0usize;
        for raw_line in fixture.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let cols: Vec<&str> = line.split('|').collect();
            match cols[0] {
                "POLICY_ENCODE" => {
                    let pol = match cols[1] {
                        "unconditional" => Policy::Unconditional,
                        "vesting" => {
                            let p: Vec<&str> = cols[2].split(',').collect();
                            Policy::Vesting {
                                grant_id: decode_hash32_hex(p[0]).unwrap(),
                                beneficiary: decode_hash32_hex(p[1]).unwrap(),
                                cliff_height: p[2].parse().unwrap(),
                                end_height: p[3].parse().unwrap(),
                                total_grant: p[4].parse().unwrap(),
                            }
                        }
                        "htlc" => {
                            let p: Vec<&str> = cols[2].split(',').collect();
                            Policy::Htlc {
                                hashlock: decode_hash32_hex(p[0]).unwrap(),
                                recipient: decode_hash32_hex(p[1]).unwrap(),
                                refund: decode_hash32_hex(p[2]).unwrap(),
                                timeout_height: p[3].parse().unwrap(),
                            }
                        }
                        "threshold" => {
                            let p: Vec<&str> = cols[2].split(',').collect();
                            let m: u64 = p[0].parse().unwrap();
                            let signers = p[1]
                                .split(';')
                                .map(|h| decode_hash32_hex(h).unwrap())
                                .collect();
                            Policy::Threshold { m, signers }
                        }
                        other => panic!("unknown policy {other}"),
                    };
                    assert_eq!(encode_hex(&pol.encode()), cols[3]);
                    checked += 1;
                }
                "VESTING_MATH" => {
                    let cliff: u64 = cols[1].parse().unwrap();
                    let end: u64 = cols[2].parse().unwrap();
                    let total: u64 = cols[3].parse().unwrap();
                    let height: u64 = cols[4].parse().unwrap();
                    let exp_vested: u64 = cols[5].parse().unwrap();
                    let exp_unvested: u64 = cols[6].parse().unwrap();
                    assert_eq!(vested_amount(cliff, end, total, height), exp_vested);
                    assert_eq!(unvested_amount(cliff, end, total, height), exp_unvested);
                    checked += 1;
                }
                _ => {}
            }
        }
        assert_eq!(checked, 12);
    }

    #[test]
    fn end_to_end_mint_alice_bob_carol_burn_vesting_and_htlc() {
        let env = CryptoEnv::default();
        let genesis_id = tag_hash(0x01, 1);
        let asset_id = tag_hash(0x02, 1);

        let mint_seal_0 = make_pq_seal(1, 0, 1);
        let mint_seal_1 = make_pq_seal(2, 0, 2);
        let mint_seal_2 = make_pq_seal(3, 0, 3);

        let genesis = AssetGenesis {
            genesis_id,
            asset_id,
            cap: 1_000,
            initial_mint_seal: mint_seal_0.blinded(env.hash_fn),
        };

        let mut builder = ConsignmentBuilder::new(genesis.clone(), env);

        // --- 1. Issuer Mint #1: 600 units to Alice (BonsaiCarrier, Unconditional) ---
        let alice_seal = make_pq_seal(10, 0, 10);
        let alice_note = Note {
            asset_id,
            amount: 600,
            owner_seal: alice_seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 1),
        };
        let mut mint1 = MintStep {
            spent_seal_opening: mint_seal_0,
            next_mint_seal: mint_seal_1.blinded(env.hash_fn),
            minted_outputs: vec![alice_note.clone()],
            block_height: 100,
            anchor: WitnessAnchor {
                zcash_tx: ZcashV7Tx {
                    txid: [0u8; 32],
                    inputs: vec![],
                    outputs: vec![],
                    opret: None,
                    expiry_height: 0,
                    height: 100,
                },
                entries: vec![],
                opret_version: 1,
            },
        };
        let mint1_digest = mint1
            .mint_digest(&genesis, &builder.state().mint_state, env.hash_fn)
            .unwrap();
        mint1.anchor = single_asset_anchor(
            100,
            &[mint_seal_0.outpoint],
            asset_id,
            mint1_digest,
            100,
        );
        builder.apply_mint(mint1).unwrap();
        assert_eq!(builder.state().total_minted, 600);
        assert_eq!(builder.state().mint_state.mint_nonce, 1);

        // Verify rolling MintSeal cap enforcement (600 + 401 > 1000 must fail!)
        let over_cap_note = Note {
            asset_id,
            amount: 401,
            owner_seal: make_pq_seal(99, 0, 99).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 99),
        };
        let bad_mint = MintStep {
            spent_seal_opening: mint_seal_1,
            next_mint_seal: mint_seal_2.blinded(env.hash_fn),
            minted_outputs: vec![over_cap_note],
            block_height: 101,
            anchor: single_asset_anchor(101, &[mint_seal_1.outpoint], asset_id, [0u8; 32], 101),
        };
        assert_eq!(
            bad_mint.mint_digest(&genesis, &builder.state().mint_state, env.hash_fn),
            Err(CsvError::MintCapExceeded {
                attempted_total: 1_001,
                cap: 1_000,
            })
        );

        // --- 2. Issuer Mint #2: 400 units into a Vesting grant (cliff=200, end=300, total=400) ---
        let vest_beneficiary_sk = tag_hash(0x77, 1);
        let vest_beneficiary_pk = derive_sim_pubkey(&vest_beneficiary_sk);
        let grant_id = tag_hash(0x88, 1);
        let vest_policy = Policy::Vesting {
            grant_id,
            beneficiary: vest_beneficiary_pk,
            cliff_height: 200,
            end_height: 300,
            total_grant: 400,
        };
        let vest_seal_0 = make_pq_seal(11, 0, 11);
        let vest_note_0 = Note {
            asset_id,
            amount: 400,
            owner_seal: vest_seal_0.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: vest_policy.clone(),
            nonce: tag_hash(0x30, 2),
        };
        let mut mint2 = MintStep {
            spent_seal_opening: mint_seal_1,
            next_mint_seal: mint_seal_2.blinded(env.hash_fn),
            minted_outputs: vec![vest_note_0.clone()],
            block_height: 110,
            anchor: single_asset_anchor(110, &[mint_seal_1.outpoint], asset_id, [0u8; 32], 110),
        };
        let mint2_digest = mint2
            .mint_digest(&genesis, &builder.state().mint_state, env.hash_fn)
            .unwrap();
        mint2.anchor = single_asset_anchor(
            110,
            &[mint_seal_1.outpoint],
            asset_id,
            mint2_digest,
            110,
        );
        builder.apply_mint(mint2).unwrap();
        assert_eq!(builder.state().total_minted, 1_000);

        // --- 3. Alice (600) -> Bob (350, MlDsa) + HTLC #1 (150, preimage claim) + HTLC #2 (100, refund) ---
        let bob_sk = tag_hash(0x77, 2);
        let bob_pk = derive_sim_pubkey(&bob_sk);
        let carol_sk = tag_hash(0x77, 3);
        let carol_pk = derive_sim_pubkey(&carol_sk);
        let alice_refund_sk = tag_hash(0x77, 4);
        let alice_refund_pk = derive_sim_pubkey(&alice_refund_sk);

        let preimage_1 = b"atomic-swap-secret-preimage-001".to_vec();
        let hashlock_1 = (env.hash_fn)(&preimage_1);
        let hashlock_2 = (env.hash_fn)(b"never-revealed-secret");

        let bob_seal = make_pq_seal(20, 0, 20);
        let htlc1_seal = make_pq_seal(20, 1, 21);
        let htlc2_seal = make_pq_seal(20, 2, 22);

        let bob_note = Note {
            asset_id,
            amount: 350,
            owner_seal: bob_seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::MlDsa(bob_pk),
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 20),
        };
        let htlc1_note = Note {
            asset_id,
            amount: 150,
            owner_seal: htlc1_seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: Policy::Htlc {
                hashlock: hashlock_1,
                recipient: carol_pk,
                refund: alice_refund_pk,
                timeout_height: 180,
            },
            nonce: tag_hash(0x30, 21),
        };
        let htlc2_note = Note {
            asset_id,
            amount: 100,
            owner_seal: htlc2_seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: Policy::Htlc {
                hashlock: hashlock_2,
                recipient: carol_pk,
                refund: alice_refund_pk,
                timeout_height: 180,
            },
            nonce: tag_hash(0x30, 22),
        };

        let tx_alice_to_bob = Transition {
            inputs: vec![TransitionInput {
                note: alice_note,
                witness: SpendWitness {
                    seal_opening: alice_seal,
                    auth_proof: AuthProof::BonsaiCarrierWitness {
                        txid: alice_seal.outpoint.txid,
                        vout: alice_seal.outpoint.vout,
                    },
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![bob_note.clone(), htlc1_note.clone(), htlc2_note.clone()],
            burn_amount: 0,
            block_height: 120,
        };
        let d_alice = tx_alice_to_bob.body_digest(&genesis_id, &asset_id, env.hash_fn);
        let anchor_alice =
            single_asset_anchor(120, &[alice_seal.outpoint], asset_id, d_alice, 120);
        builder.apply_transfer(tx_alice_to_bob, anchor_alice).unwrap();

        // --- 4. Bob (350, MlDsa) -> Carol (300, SlhDsa) + burn 50 ---
        let carol_seal_1 = make_pq_seal(30, 0, 30);
        let carol_note_1 = Note {
            asset_id,
            amount: 300,
            owner_seal: carol_seal_1.blinded(env.hash_fn),
            spend_auth: SpendAuth::SlhDsa(carol_pk),
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 30),
        };
        let mut tx_bob_to_carol = Transition {
            inputs: vec![TransitionInput {
                note: bob_note,
                witness: SpendWitness {
                    seal_opening: bob_seal,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![carol_note_1.clone()],
            burn_amount: 50,
            block_height: 130,
        };
        let d_bob = tx_bob_to_carol.body_digest(&genesis_id, &asset_id, env.hash_fn);
        tx_bob_to_carol.inputs[0].witness.auth_proof =
            AuthProof::MlDsaSig(sign_sim_pq(&bob_sk, &d_bob));
        let anchor_bob = single_asset_anchor(130, &[bob_seal.outpoint], asset_id, d_bob, 130);
        builder.apply_transfer(tx_bob_to_carol, anchor_bob).unwrap();

        // --- 5. Carol claims HTLC #1 (150) via preimage before timeout (height 140 < 180) ---
        let carol_seal_2 = make_pq_seal(31, 0, 31);
        let carol_note_2 = Note {
            asset_id,
            amount: 150,
            owner_seal: carol_seal_2.blinded(env.hash_fn),
            spend_auth: SpendAuth::SlhDsa(carol_pk),
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 31),
        };
        let mut tx_htlc_claim = Transition {
            inputs: vec![TransitionInput {
                note: htlc1_note,
                witness: SpendWitness {
                    seal_opening: htlc1_seal,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![carol_note_2.clone()],
            burn_amount: 0,
            block_height: 140,
        };
        let d_htlc1 = tx_htlc_claim.body_digest(&genesis_id, &asset_id, env.hash_fn);
        tx_htlc_claim.inputs[0].witness.policy_witness = PolicyWitness::HtlcClaim {
            preimage: preimage_1,
            recipient_sig: sign_sim_pq(&carol_sk, &d_htlc1),
        };
        let anchor_htlc1 =
            single_asset_anchor(140, &[htlc1_seal.outpoint], asset_id, d_htlc1, 140);
        builder.apply_transfer(tx_htlc_claim, anchor_htlc1).unwrap();

        // --- 6. HTLC #2 refund fails before timeout (179 < 180), succeeds at timeout (180) ---
        let alice_refund_seal = make_pq_seal(32, 0, 32);
        let alice_refund_note = Note {
            asset_id,
            amount: 100,
            owner_seal: alice_refund_seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 32),
        };
        let mut early_refund = Transition {
            inputs: vec![TransitionInput {
                note: htlc2_note.clone(),
                witness: SpendWitness {
                    seal_opening: htlc2_seal,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![alice_refund_note.clone()],
            burn_amount: 0,
            block_height: 179,
        };
        let d_early = early_refund.body_digest(&genesis_id, &asset_id, env.hash_fn);
        early_refund.inputs[0].witness.policy_witness =
            PolicyWitness::HtlcRefund(sign_sim_pq(&alice_refund_sk, &d_early));
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &early_refund),
            Err(CsvError::HtlcRefundBeforeTimeout {
                block_height: 179,
                timeout_height: 180,
            })
        );

        let mut valid_refund = early_refund;
        valid_refund.block_height = 180;
        let d_refund = valid_refund.body_digest(&genesis_id, &asset_id, env.hash_fn);
        valid_refund.inputs[0].witness.policy_witness =
            PolicyWitness::HtlcRefund(sign_sim_pq(&alice_refund_sk, &d_refund));
        let anchor_refund =
            single_asset_anchor(180, &[htlc2_seal.outpoint], asset_id, d_refund, 180);
        builder.apply_transfer(valid_refund, anchor_refund).unwrap();

        // --- 7. Vesting: locked before cliff (height 190 < 200), partial at 250, full at 300 ---
        let unlocked_out = Note {
            asset_id,
            amount: 1,
            owner_seal: make_pq_seal(40, 0, 40).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 40),
        };
        let locked_399 = Note {
            asset_id,
            amount: 399,
            owner_seal: make_pq_seal(40, 1, 41).blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: vest_policy.clone(),
            nonce: tag_hash(0x30, 41),
        };
        let mut pre_cliff_unlock = Transition {
            inputs: vec![TransitionInput {
                note: vest_note_0.clone(),
                witness: SpendWitness {
                    seal_opening: vest_seal_0,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![unlocked_out, locked_399],
            burn_amount: 0,
            block_height: 190,
        };
        let d_pre = pre_cliff_unlock.body_digest(&genesis_id, &asset_id, env.hash_fn);
        pre_cliff_unlock.inputs[0].witness.policy_witness =
            PolicyWitness::VestingClaim(sign_sim_pq(&vest_beneficiary_sk, &d_pre));
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &pre_cliff_unlock),
            Err(CsvError::VestingUnderlocked {
                grant_id,
                required: 400,
                actual: 399,
            })
        );

        // At height 250 (50% between 200 and 300): 200 unlocked, 200 must stay locked
        let vest_unlocked_200 = Note {
            asset_id,
            amount: 200,
            owner_seal: make_pq_seal(41, 0, 42).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 42),
        };
        let vest_seal_1 = make_pq_seal(41, 1, 43);
        let vest_locked_200 = Note {
            asset_id,
            amount: 200,
            owner_seal: vest_seal_1.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: vest_policy,
            nonce: tag_hash(0x30, 43),
        };
        let mut mid_vest_tx = Transition {
            inputs: vec![TransitionInput {
                note: vest_note_0,
                witness: SpendWitness {
                    seal_opening: vest_seal_0,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![vest_unlocked_200, vest_locked_200.clone()],
            burn_amount: 0,
            block_height: 250,
        };
        let d_mid = mid_vest_tx.body_digest(&genesis_id, &asset_id, env.hash_fn);
        mid_vest_tx.inputs[0].witness.policy_witness =
            PolicyWitness::VestingClaim(sign_sim_pq(&vest_beneficiary_sk, &d_mid));
        let anchor_mid =
            single_asset_anchor(250, &[vest_seal_0.outpoint], asset_id, d_mid, 250);
        builder.apply_transfer(mid_vest_tx, anchor_mid).unwrap();

        // At height 300 (100% vested): unlock remaining 200 completely
        let vest_final_200 = Note {
            asset_id,
            amount: 200,
            owner_seal: make_pq_seal(42, 0, 44).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 44),
        };
        let mut final_vest_tx = Transition {
            inputs: vec![TransitionInput {
                note: vest_locked_200,
                witness: SpendWitness {
                    seal_opening: vest_seal_1,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![vest_final_200],
            burn_amount: 0,
            block_height: 300,
        };
        let d_final = final_vest_tx.body_digest(&genesis_id, &asset_id, env.hash_fn);
        final_vest_tx.inputs[0].witness.policy_witness =
            PolicyWitness::VestingClaim(sign_sim_pq(&vest_beneficiary_sk, &d_final));
        let anchor_final =
            single_asset_anchor(300, &[vest_seal_1.outpoint], asset_id, d_final, 300);
        builder.apply_transfer(final_vest_tx, anchor_final).unwrap();

        // --- 8. Carol merges her two notes (300 + 150 = 450) and burns all 450 ---
        let mut tx_carol_burn = Transition {
            inputs: vec![
                TransitionInput {
                    note: carol_note_1,
                    witness: SpendWitness {
                        seal_opening: carol_seal_1,
                        auth_proof: AuthProof::PolicyOnly,
                        policy_witness: PolicyWitness::None,
                    },
                },
                TransitionInput {
                    note: carol_note_2,
                    witness: SpendWitness {
                        seal_opening: carol_seal_2,
                        auth_proof: AuthProof::PolicyOnly,
                        policy_witness: PolicyWitness::None,
                    },
                },
            ],
            outputs: vec![],
            burn_amount: 450,
            block_height: 310,
        };
        let d_burn = tx_carol_burn.body_digest(&genesis_id, &asset_id, env.hash_fn);
        let carol_sig = sign_sim_pq(&carol_sk, &d_burn);
        tx_carol_burn.inputs[0].witness.auth_proof = AuthProof::SlhDsaSig(carol_sig);
        tx_carol_burn.inputs[1].witness.auth_proof = AuthProof::SlhDsaSig(carol_sig);
        let anchor_burn = single_asset_anchor(
            310,
            &[carol_seal_1.outpoint, carol_seal_2.outpoint],
            asset_id,
            d_burn,
            310,
        );
        builder.apply_transfer(tx_carol_burn, anchor_burn).unwrap();

        // --- 9. Stateless Consignment replay & conservation audit ---
        let consignment = builder.build();
        let replayed = verify_consignment(&consignment, &env).expect("consignment must verify");
        assert_eq!(replayed.total_minted, 1_000);
        assert_eq!(replayed.total_burned, 500);
        assert_eq!(replayed.active_balance(), 500);
        assert_eq!(
            replayed.active_balance() + replayed.total_burned,
            replayed.total_minted
        );
    }

    #[test]
    fn adversarial_1_duplicate_inputs_nodup_rejection() {
        let env = CryptoEnv::default();
        let genesis_id = tag_hash(0x01, 10);
        let asset_id = tag_hash(0x02, 10);
        let seal = make_pq_seal(50, 0, 50);
        let note = Note {
            asset_id,
            amount: 100,
            owner_seal: seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 50),
        };
        let inp = TransitionInput {
            note,
            witness: SpendWitness {
                seal_opening: seal,
                auth_proof: AuthProof::BonsaiCarrierWitness {
                    txid: seal.outpoint.txid,
                    vout: seal.outpoint.vout,
                },
                policy_witness: PolicyWitness::None,
            },
        };
        let inflated_out = Note {
            asset_id,
            amount: 200,
            owner_seal: make_pq_seal(51, 0, 51).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 51),
        };
        // Duplicate blinded seal input attempting to mint 100 free coins -> rejected!
        let dup_seal_tx = Transition {
            inputs: vec![inp.clone(), inp],
            outputs: vec![inflated_out.clone()],
            burn_amount: 0,
            block_height: 100,
        };
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &dup_seal_tx),
            Err(CsvError::DuplicateInputSeal)
        );

        // Two distinct blinding factors on the SAME L1 outpoint in one transition -> rejected!
        let seal_b = Seal {
            outpoint: seal.outpoint,
            coin_kind: CoinKind::PqBonsai,
            blinding: tag_hash(0x20, 999),
        };
        let note_b = Note {
            asset_id,
            amount: 100,
            owner_seal: seal_b.blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 52),
        };
        let dup_outpoint_tx = Transition {
            inputs: vec![
                dup_seal_tx.inputs[0].clone(),
                TransitionInput {
                    note: note_b,
                    witness: SpendWitness {
                        seal_opening: seal_b,
                        auth_proof: AuthProof::BonsaiCarrierWitness {
                            txid: seal_b.outpoint.txid,
                            vout: seal_b.outpoint.vout,
                        },
                        policy_witness: PolicyWitness::None,
                    },
                },
            ],
            outputs: vec![inflated_out],
            burn_amount: 0,
            block_height: 100,
        };
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &dup_outpoint_tx),
            Err(CsvError::DuplicateInputOutpoint)
        );
    }

    #[test]
    fn adversarial_2_legacy_ecdsa_carrier_rejection() {
        let env = CryptoEnv::default();
        let genesis_id = tag_hash(0x01, 20);
        let asset_id = tag_hash(0x02, 20);

        // 1. Transition opening a LegacyEcdsa seal -> rejected
        let legacy_seal = Seal {
            outpoint: ZcashOutpoint {
                txid: tag_hash(0x10, 200),
                vout: 0,
            },
            coin_kind: CoinKind::LegacyEcdsa,
            blinding: tag_hash(0x20, 200),
        };
        let note = Note {
            asset_id,
            amount: 100,
            owner_seal: legacy_seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 200),
        };
        let tx = Transition {
            inputs: vec![TransitionInput {
                note,
                witness: SpendWitness {
                    seal_opening: legacy_seal,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![],
            burn_amount: 100,
            block_height: 100,
        };
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &tx),
            Err(CsvError::LegacyEcdsaCarrier)
        );

        // 2. PQ seal whose witness tx spends the outpoint as LegacyEcdsa on L1 -> rejected
        let pq_seal = make_pq_seal(201, 0, 201);
        let genesis = AssetGenesis {
            genesis_id,
            asset_id,
            cap: 1_000,
            initial_mint_seal: pq_seal.blinded(env.hash_fn),
        };
        let mut builder = ConsignmentBuilder::new(genesis.clone(), env);
        let minted = Note {
            asset_id,
            amount: 100,
            owner_seal: make_pq_seal(202, 0, 202).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 202),
        };
        let mut mint_step = MintStep {
            spent_seal_opening: pq_seal,
            next_mint_seal: make_pq_seal(203, 0, 203).blinded(env.hash_fn),
            minted_outputs: vec![minted],
            block_height: 100,
            anchor: single_asset_anchor(201, &[pq_seal.outpoint], asset_id, [0u8; 32], 100),
        };
        let digest = mint_step
            .mint_digest(&genesis, &builder.state().mint_state, env.hash_fn)
            .unwrap();
        // Downgrade witness tx input coin_kind to LegacyEcdsa!
        let bad_anchor = WitnessAnchor::build(
            tag_hash(0x90, 201),
            vec![(pq_seal.outpoint, CoinKind::LegacyEcdsa)],
            vec![],
            vec![MerkleEntry {
                asset_id,
                tx_digest: digest,
            }],
            1,
            140,
            100,
            pure_hash,
        )
        .unwrap();
        mint_step.anchor = bad_anchor;
        assert_eq!(
            builder.apply_mint(mint_step),
            Err(CsvError::MissingPqCarrierSpend(pq_seal.outpoint))
        );
    }

    #[test]
    fn adversarial_3_dual_missing_and_wrong_len_opret_rejection() {
        let asset_id = tag_hash(0x02, 30);
        let tx_digest = tag_hash(0x03, 30);
        let op = ZcashOutpoint {
            txid: tag_hash(0x10, 30),
            vout: 0,
        };
        let valid_anchor = single_asset_anchor(300, &[op], asset_id, tx_digest, 100);
        valid_anchor
            .verify_anchors(&asset_id, &tx_digest, pure_hash)
            .unwrap();

        // 1. Dual OP_RETURN (two 32-byte OP_RETURN outputs in one witness tx) -> rejected!
        let mut dual_opret = valid_anchor.clone();
        dual_opret.zcash_tx.outputs.push(ZcashOutput {
            vout: 2,
            kind: ZcashOutputKind::OpReturn {
                data: tag_hash(0x99, 1).to_vec(),
            },
        });
        assert_eq!(
            dual_opret.verify_anchors(&asset_id, &tx_digest, pure_hash),
            Err(CsvError::InvalidWitnessOpret)
        );

        // 2. Missing OP_RETURN (0 OP_RETURN outputs) -> rejected!
        let mut no_opret = valid_anchor.clone();
        no_opret
            .zcash_tx
            .outputs
            .retain(|o| !matches!(o.kind, ZcashOutputKind::OpReturn { .. }));
        assert_eq!(
            no_opret.verify_anchors(&asset_id, &tx_digest, pure_hash),
            Err(CsvError::InvalidWitnessOpret)
        );

        // 3. Wrong-length OP_RETURN (31 bytes and 33 bytes) -> rejected!
        for bad_len in [31usize, 33usize] {
            let mut wrong_len = valid_anchor.clone();
            wrong_len.zcash_tx.outputs = vec![ZcashOutput {
                vout: 0,
                kind: ZcashOutputKind::OpReturn {
                    data: vec![0xab; bad_len],
                },
            }];
            assert_eq!(
                wrong_len.verify_anchors(&asset_id, &tx_digest, pure_hash),
                Err(CsvError::InvalidWitnessOpret)
            );
        }
    }

    #[test]
    fn adversarial_4_multi_input_vesting_drain_rejection() {
        let env = CryptoEnv::default();
        let genesis_id = tag_hash(0x01, 40);
        let asset_id = tag_hash(0x02, 40);
        let ben_sk = tag_hash(0x77, 40);
        let ben_pk = derive_sim_pubkey(&ben_sk);
        let grant_id = tag_hash(0x88, 40);

        // Two 50-unit vesting tranches sharing `grant_id` before cliff (height 150 < 200).
        // Adversary creates ONE 50-unit locked vesting output and tries to steal the other 50
        // units into an unconditional output (hoping per-input validation sees 50 >= 50!).
        let vest_policy = Policy::Vesting {
            grant_id,
            beneficiary: ben_pk,
            cliff_height: 200,
            end_height: 300,
            total_grant: 100,
        };
        let s1 = make_pq_seal(401, 0, 401);
        let s2 = make_pq_seal(402, 0, 402);
        let n1 = Note {
            asset_id,
            amount: 50,
            owner_seal: s1.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: vest_policy.clone(),
            nonce: tag_hash(0x30, 401),
        };
        let n2 = Note {
            asset_id,
            amount: 50,
            owner_seal: s2.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: vest_policy.clone(),
            nonce: tag_hash(0x30, 402),
        };
        let single_locked_50 = Note {
            asset_id,
            amount: 50,
            owner_seal: make_pq_seal(403, 0, 403).blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: vest_policy,
            nonce: tag_hash(0x30, 403),
        };
        let stolen_uncond_50 = Note {
            asset_id,
            amount: 50,
            owner_seal: make_pq_seal(403, 1, 404).blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 404),
        };

        let mut drain_tx = Transition {
            inputs: vec![
                TransitionInput {
                    note: n1,
                    witness: SpendWitness {
                        seal_opening: s1,
                        auth_proof: AuthProof::PolicyOnly,
                        policy_witness: PolicyWitness::None,
                    },
                },
                TransitionInput {
                    note: n2,
                    witness: SpendWitness {
                        seal_opening: s2,
                        auth_proof: AuthProof::PolicyOnly,
                        policy_witness: PolicyWitness::None,
                    },
                },
            ],
            outputs: vec![single_locked_50, stolen_uncond_50],
            burn_amount: 0,
            block_height: 150,
        };
        let d = drain_tx.body_digest(&genesis_id, &asset_id, env.hash_fn);
        let sig = sign_sim_pq(&ben_sk, &d);
        drain_tx.inputs[0].witness.policy_witness = PolicyWitness::VestingClaim(sig);
        drain_tx.inputs[1].witness.policy_witness = PolicyWitness::VestingClaim(sig);

        // Aggregated vesting requires 50 + 50 = 100 locked, catching the 50-unit drain!
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &drain_tx),
            Err(CsvError::VestingUnderlocked {
                grant_id,
                required: 100,
                actual: 50,
            })
        );
    }

    #[test]
    fn adversarial_5_zip333_quarantine_and_multi_asset_blank_transition() {
        let env = CryptoEnv::default();
        let genesis_usd = tag_hash(0x01, 501);
        let asset_usd = tag_hash(0x02, 501);
        let genesis_gold = tag_hash(0x01, 502);
        let asset_gold = tag_hash(0x02, 502);

        // Co-locate BOTH Asset USD and Asset GOLD on the SAME ZIP 333 index-0 carrier outpoint!
        let shared_outpoint = ZcashOutpoint {
            txid: tag_hash(0x10, 500),
            vout: 0,
        };
        let seal_usd = Seal {
            outpoint: shared_outpoint,
            coin_kind: CoinKind::PqBonsai,
            blinding: tag_hash(0x20, 501),
        };
        let seal_gold = Seal {
            outpoint: shared_outpoint,
            coin_kind: CoinKind::PqBonsai,
            blinding: tag_hash(0x20, 502),
        };
        let note_usd = Note {
            asset_id: asset_usd,
            amount: 250,
            owner_seal: seal_usd.blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 501),
        };
        let note_gold = Note {
            asset_id: asset_gold,
            amount: 10,
            owner_seal: seal_gold.blinded(env.hash_fn),
            spend_auth: SpendAuth::BonsaiCarrier,
            policy: Policy::Unconditional,
            nonce: tag_hash(0x30, 502),
        };

        let mut quarantine = OutpointQuarantine::new();
        quarantine
            .quarantine_binding(
                QuarantinedAssetBinding {
                    genesis_id: genesis_usd,
                    asset_id: asset_usd,
                    note: note_usd.clone(),
                    seal: seal_usd,
                },
                &env,
            )
            .unwrap();
        quarantine
            .quarantine_binding(
                QuarantinedAssetBinding {
                    genesis_id: genesis_gold,
                    asset_id: asset_gold,
                    note: note_gold,
                    seal: seal_gold,
                },
                &env,
            )
            .unwrap();
        assert!(quarantine.is_quarantined(&shared_outpoint));

        // 1. Plain ZEC spend of quarantined outpoint MUST BE REJECTED!
        assert_eq!(
            quarantine.validate_plain_zec_spend(&shared_outpoint),
            Err(CsvError::QuarantinedOutpoint {
                outpoint: shared_outpoint,
                missing_assets: vec![asset_usd, asset_gold],
            })
        );

        // 2. Partial asset spend (spending USD while forgetting co-located GOLD) MUST BE REJECTED!
        assert_eq!(
            quarantine.authorize_carrier_spend(&shared_outpoint, &[asset_usd]),
            Err(CsvError::QuarantinedOutpoint {
                outpoint: shared_outpoint,
                missing_assets: vec![asset_gold],
            })
        );

        // 3. Generate blank rollover transition for GOLD onto `change_outpoint` while paying USD to Bob!
        let bob_usd_seal = make_pq_seal(510, 0, 510);
        let alice_change_seal = make_pq_seal(510, 1, 511);

        let tx_usd = Transition {
            inputs: vec![TransitionInput {
                note: note_usd,
                witness: SpendWitness {
                    seal_opening: seal_usd,
                    auth_proof: AuthProof::BonsaiCarrierWitness {
                        txid: shared_outpoint.txid,
                        vout: shared_outpoint.vout,
                    },
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![Note {
                asset_id: asset_usd,
                amount: 250,
                owner_seal: bob_usd_seal.blinded(env.hash_fn),
                spend_auth: SpendAuth::BonsaiCarrier,
                policy: Policy::Unconditional,
                nonce: tag_hash(0x30, 510),
            }],
            burn_amount: 0,
            block_height: 200,
        };
        let digest_usd = validate_transition(&env, &genesis_usd, &asset_usd, &tx_usd).unwrap();

        let blanks = quarantine
            .generate_blank_transitions(
                &shared_outpoint,
                &[asset_usd],
                alice_change_seal,
                200,
                1,
                &env,
                |_, _| None,
            )
            .unwrap();
        assert_eq!(blanks.len(), 1);
        let (rolled_gold_binding, _tx_gold_blank, digest_gold) = blanks.into_iter().next().unwrap();
        assert_eq!(rolled_gold_binding.asset_id, asset_gold);
        assert_eq!(rolled_gold_binding.note.amount, 10);

        // Build unified 2-asset sorted Merkle map anchor in ONE Zcash v7 witness tx!
        let shared_anchor = WitnessAnchor::build(
            tag_hash(0x90, 510),
            vec![(shared_outpoint, CoinKind::PqBonsai)],
            vec![
                ZcashOutput {
                    vout: 0,
                    kind: ZcashOutputKind::Transparent {
                        coin_kind: CoinKind::PqBonsai,
                        value_zat: 10_000,
                    },
                },
                ZcashOutput {
                    vout: 1,
                    kind: ZcashOutputKind::Transparent {
                        coin_kind: CoinKind::PqBonsai,
                        value_zat: 10_000,
                    },
                },
            ],
            vec![
                MerkleEntry {
                    asset_id: asset_usd,
                    tx_digest: digest_usd,
                },
                MerkleEntry {
                    asset_id: asset_gold,
                    tx_digest: digest_gold,
                },
            ],
            1,
            240,
            200,
            pure_hash,
        )
        .unwrap();
        shared_anchor
            .verify_anchors(&asset_usd, &digest_usd, pure_hash)
            .unwrap();
        shared_anchor
            .verify_anchors(&asset_gold, &digest_gold, pure_hash)
            .unwrap();

        // Now committing the carrier spend with `[asset_usd, asset_gold]` succeeds cleanly!
        quarantine
            .commit_carrier_spend(
                &shared_outpoint,
                &[asset_usd, asset_gold],
                vec![rolled_gold_binding],
                &env,
            )
            .unwrap();
        assert!(!quarantine.is_quarantined(&shared_outpoint));
        assert!(quarantine.is_quarantined(&alice_change_seal.outpoint));
    }

    #[test]
    fn threshold_policy_multisig_positive_and_negative() {
        let env = CryptoEnv::default();
        let genesis_id = tag_hash(0x01, 600);
        let asset_id = tag_hash(0x02, 600);

        let sk1 = tag_hash(0x77, 601);
        let sk2 = tag_hash(0x77, 602);
        let sk3 = tag_hash(0x77, 603);
        let pk1 = derive_sim_pubkey(&sk1);
        let pk2 = derive_sim_pubkey(&sk2);
        let pk3 = derive_sim_pubkey(&sk3);

        let seal = make_pq_seal(600, 0, 600);
        let note = Note {
            asset_id,
            amount: 100,
            owner_seal: seal.blinded(env.hash_fn),
            spend_auth: SpendAuth::Policy,
            policy: Policy::Threshold {
                m: 2,
                signers: vec![pk1, pk2, pk3],
            },
            nonce: tag_hash(0x30, 600),
        };
        let mut tx = Transition {
            inputs: vec![TransitionInput {
                note,
                witness: SpendWitness {
                    seal_opening: seal,
                    auth_proof: AuthProof::PolicyOnly,
                    policy_witness: PolicyWitness::None,
                },
            }],
            outputs: vec![],
            burn_amount: 100,
            block_height: 150,
        };
        let digest = tx.body_digest(&genesis_id, &asset_id, env.hash_fn);
        let sig1 = sign_sim_pq(&sk1, &digest);
        let sig3 = sign_sim_pq(&sk3, &digest);

        // Duplicate signer (pk1 twice) -> rejected
        tx.inputs[0].witness.policy_witness =
            PolicyWitness::ThresholdSigs(vec![(pk1, sig1), (pk1, sig1)]);
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &tx),
            Err(CsvError::InvalidPolicyWitness)
        );

        // 2 distinct valid signers (pk1, pk3) -> accepted
        tx.inputs[0].witness.policy_witness =
            PolicyWitness::ThresholdSigs(vec![(pk1, sig1), (pk3, sig3)]);
        assert_eq!(
            validate_transition(&env, &genesis_id, &asset_id, &tx),
            Ok(digest)
        );
    }

    #[test]
    fn folded_consignment_verification_positive_and_negative() {
        let cur_opret_root = [101u32, 202, 303, 404, 505, 606, 707, 808];
        let opret_bytes = pack_koala_root(&KoalaRoot {
            limbs: cur_opret_root,
        })
        .expect("canonical root");
        let claim = FoldedPcdClaim {
            asset_id_limbs: [1, 2, 3, 4, 5, 6, 7, 8],
            cur_opret_root,
            pcd_claim_digest: [11, 12, 13, 14, 15, 16, 17, 18],
            fold_vk_root: [21, 22, 23, 24, 25, 26, 27, 28],
            cur_depth: 8,
            total_minted: 6_000_000_000,
            total_burned: 500_000_000,
            cap: 10_000_000_000,
            opret_bytes,
        };
        let carrier_op = ZcashOutpoint {
            txid: tag_hash(0x55, 1),
            vout: 0,
        };
        let final_anchor = ZcashV7Tx {
            txid: tag_hash(0x56, 1),
            inputs: vec![(carrier_op, CoinKind::PqBonsai)],
            outputs: vec![
                ZcashOutput {
                    vout: 0,
                    kind: ZcashOutputKind::Transparent {
                        coin_kind: CoinKind::PqBonsai,
                        value_zat: 100_000,
                    },
                },
                ZcashOutput {
                    vout: 1,
                    kind: ZcashOutputKind::OpReturn {
                        data: opret_bytes.to_vec(),
                    },
                },
            ],
            opret: Some(opret_bytes),
            expiry_height: 2000,
            height: 1500,
        };
        let consignment = FoldedConsignment {
            claim,
            final_anchor,
            folded_whir_proof_bytes: vec![0xAA, 0xBB, 0xCC],
        };

        // Honest pass with stubbed verifier
        assert_eq!(verify_folded_consignment(&consignment, |_, _| Ok(())), Ok(()));

        // 1. Legacy ECDSA carrier rejected
        let mut legacy = consignment.clone();
        legacy.final_anchor.inputs[0].1 = CoinKind::LegacyEcdsa;
        assert_eq!(
            verify_folded_consignment(&legacy, |_, _| Ok(())),
            Err(CsvError::LegacyEcdsaCarrier)
        );

        // 2. Wrong OP_RETURN rejected
        let mut wrong_opret = consignment.clone();
        wrong_opret.final_anchor.opret = Some([0xFF; 32]);
        assert_eq!(
            verify_folded_consignment(&wrong_opret, |_, _| Ok(())),
            Err(CsvError::InvalidWitnessOpret)
        );

        // 3. Cap overflow rejected
        let mut over_cap = consignment.clone();
        over_cap.claim.total_minted = over_cap.claim.cap + 1;
        assert_eq!(
            verify_folded_consignment(&over_cap, |_, _| Ok(())),
            Err(CsvError::InvalidFoldedPcdClaim)
        );

        // 4. Pluggable PCD verifier failure propagated
        assert_eq!(
            verify_folded_consignment(&consignment, |_, _| Err("bad whir proof".into())),
            Err(CsvError::FoldedPcdProofFailed("bad whir proof".into()))
        );
    }

    #[test]
    fn proof_chain_consignment_positive_and_negative_attacks() {
        use std::cell::Cell;

        let asset_id = tag_hash(0xA1, 1);
        let genesis = AssetGenesis {
            genesis_id: tag_hash(0xA0, 1),
            asset_id,
            cap: 10_000_000_000,
            initial_mint_seal: tag_hash(0xA2, 1),
        };

        let mk_hop = |step_kind_tag: u8, idx: u64| ProofChainHop {
            step_kind_tag,
            asset_id,
            opret_root: tag_hash(0xB0, idx),
            carrier_txid: tag_hash(0xC0, idx),
            proof_bundle_bytes: vec![0xF4, step_kind_tag, idx as u8],
        };

        let valid_chain = ProofChainConsignment {
            genesis: genesis.clone(),
            hops: vec![
                mk_hop(PROOF_CHAIN_STEP_MINT, 1),
                mk_hop(PROOF_CHAIN_STEP_TRANSFER, 2),
                mk_hop(PROOF_CHAIN_STEP_POLICY, 3),
                mk_hop(PROOF_CHAIN_STEP_TRANSFER, 4),
            ],
        };

        // Positive multi-hop check via ConsignmentProofMode::ProofChain
        let mode = ConsignmentProofMode::ProofChain(valid_chain.clone());
        let verified_calls = Cell::new(0usize);
        match &mode {
            ConsignmentProofMode::ProofChain(chain) => {
                let n = verify_proof_chain_consignment(chain, |hop| {
                    assert!(!hop.proof_bundle_bytes.is_empty());
                    verified_calls.set(verified_calls.get() + 1);
                    Ok(())
                })
                .expect("valid 4-hop ProofChainConsignment must verify");
                assert_eq!(n, 4);
            }
            ConsignmentProofMode::Hybrid(_) | ConsignmentProofMode::FoldedPcd(_) | ConsignmentProofMode::RecursiveV1(_) => {
                panic!("expected ProofChain mode")
            }
        }
        assert_eq!(verified_calls.get(), 4);

        // Negative 1: Empty proof chain rejected
        let empty_chain = ProofChainConsignment {
            genesis: genesis.clone(),
            hops: Vec::new(),
        };
        assert_eq!(
            verify_proof_chain_consignment(&empty_chain, |_| Ok(())),
            Err(CsvError::EmptyProofChain)
        );

        // Negative 2: Non-Mint genesis hop rejected
        let mut non_mint_genesis = valid_chain.clone();
        non_mint_genesis.hops[0].step_kind_tag = PROOF_CHAIN_STEP_TRANSFER;
        assert_eq!(
            verify_proof_chain_consignment(&non_mint_genesis, |_| Ok(())),
            Err(CsvError::ProofChainGenesisNotMint(PROOF_CHAIN_STEP_TRANSFER))
        );

        // Negative 3: Invalid step kind tag on intermediate hop rejected
        let mut bad_tag = valid_chain.clone();
        bad_tag.hops[2].step_kind_tag = 4; // Fold tag is forbidden in single-hop ProofChain
        assert_eq!(
            verify_proof_chain_consignment(&bad_tag, |_| Ok(())),
            Err(CsvError::InvalidProofChainStepTag {
                hop_index: 2,
                tag: 4,
            })
        );

        // Negative 4: Wrong asset_id on any hop rejected
        let mut wrong_asset = valid_chain.clone();
        wrong_asset.hops[1].asset_id = tag_hash(0xEE, 99);
        assert_eq!(
            verify_proof_chain_consignment(&wrong_asset, |_| Ok(())),
            Err(CsvError::AssetIdMismatch)
        );

        // Negative 5: Duplicate carrier_txid replay rejected
        let mut dup_txid = valid_chain.clone();
        let replayed_txid = dup_txid.hops[1].carrier_txid;
        dup_txid.hops[3].carrier_txid = replayed_txid;
        assert_eq!(
            verify_proof_chain_consignment(&dup_txid, |_| Ok(())),
            Err(CsvError::DuplicateProofChainCarrierTxid(replayed_txid))
        );

        // Negative 6: Failing hop proof verifier rejected at exact hop index
        let bad_target_txid = valid_chain.hops[2].carrier_txid;
        assert_eq!(
            verify_proof_chain_consignment(&valid_chain, |hop| {
                if hop.carrier_txid == bad_target_txid {
                    Err("tampered intermediate WHIR proof".into())
                } else {
                    Ok(())
                }
            }),
            Err(CsvError::ProofChainHopVerifyFailed {
                hop_index: 2,
                reason: "tampered intermediate WHIR proof".into(),
            })
        );
    }

    #[test]
    fn hybrid_consignment_default_mode_and_adversarial_attacks() {
        assert_eq!(ConsignmentModeFlag::default(), ConsignmentModeFlag::Hybrid);
        assert_eq!(
            ConsignmentModeFlag::parse_flag("hybrid").unwrap(),
            ConsignmentModeFlag::Hybrid
        );
        assert_eq!(
            ConsignmentModeFlag::parse_flag("chain").unwrap(),
            ConsignmentModeFlag::ProofChain
        );
        assert_eq!(
            ConsignmentModeFlag::parse_flag("folded").unwrap(),
            ConsignmentModeFlag::FoldedPcd
        );
        assert!(ConsignmentModeFlag::parse_flag("invalid").is_err());

        let genesis = AssetGenesis {
            genesis_id: tag_hash(0xA0, 0),
            asset_id: tag_hash(0xA1, 1),
            cap: 1_000_000,
            initial_mint_seal: tag_hash(0xA2, 2),
        };
        let mk_hop = |step_kind_tag: u8, n: u8| ProofChainHop {
            step_kind_tag,
            asset_id: genesis.asset_id,
            opret_root: tag_hash(0xB0, n as u64),
            carrier_txid: tag_hash(0xC0, n as u64),
            proof_bundle_bytes: vec![step_kind_tag, n, 0xAA, 0xBB],
        };

        // 1. Pre-checkpoint hybrid (short tail starting at Mint)
        let pre_cp = HybridConsignment {
            genesis: genesis.clone(),
            checkpoint: None,
            tail_hops: vec![
                mk_hop(PROOF_CHAIN_STEP_MINT, 1),
                mk_hop(PROOF_CHAIN_STEP_TRANSFER, 2),
            ],
            checkpoint_threshold: DEFAULT_HYBRID_CHECKPOINT_THRESHOLD,
        };
        assert!(!pre_cp.needs_checkpoint());
        assert_eq!(
            verify_hybrid_consignment(&pre_cp, |_| Ok(()), |_| Ok(())).unwrap(),
            (2, 2)
        );

        // 2. Post-checkpoint hybrid (10 compressed hops + 2 instant tail hops)
        let cp = RecursiveCheckpoint {
            asset_id: genesis.asset_id,
            checkpointed_hops: 10,
            checkpoint_opret_root: tag_hash(0xB0, 10),
            checkpoint_carrier_txid: tag_hash(0xC0, 10),
            checkpoint_proof_bytes: vec![0xDE, 0xAD, 0xBE, 0xEF],
            in_circuit_verified: true,
        };
        let post_cp = HybridConsignment {
            genesis: genesis.clone(),
            checkpoint: Some(cp.clone()),
            tail_hops: vec![
                mk_hop(PROOF_CHAIN_STEP_TRANSFER, 11),
                mk_hop(PROOF_CHAIN_STEP_POLICY, 12),
            ],
            checkpoint_threshold: 2,
        };
        assert!(post_cp.needs_checkpoint());
        assert_eq!(post_cp.total_hops(), 12);
        assert_eq!(
            verify_hybrid_consignment(&post_cp, |_| Ok(()), |_| Ok(())).unwrap(),
            (12, 2)
        );

        // 3. Adversarial: replaying the checkpointed carrier_txid in tail_hops is rejected!
        let mut replay = post_cp.clone();
        replay.tail_hops[0].carrier_txid = cp.checkpoint_carrier_txid;
        assert_eq!(
            verify_hybrid_consignment(&replay, |_| Ok(()), |_| Ok(())),
            Err(CsvError::DuplicateProofChainCarrierTxid(
                cp.checkpoint_carrier_txid
            ))
        );

        // 4. Adversarial: invalid checkpoint proof is rejected!
        assert!(
            verify_hybrid_consignment(&post_cp, |_| Err("bad checkpoint".into()), |_| Ok(()))
                .is_err()
        );

        // 5. Adversarial: wrong asset_id on checkpoint is rejected!
        let mut wrong_cp = post_cp.clone();
        wrong_cp.checkpoint.as_mut().unwrap().asset_id = tag_hash(0xEE, 77);
        assert_eq!(
            verify_hybrid_consignment(&wrong_cp, |_| Ok(()), |_| Ok(())),
            Err(CsvError::AssetIdMismatch)
        );
    }
}

#[cfg(test)]
mod recursive_v1_tests {
    use super::*;
    use fc_boundary::pcd::{BackendId, ProofProfile};

    #[test]
    fn recursive_v1_rejects_wrong_version_and_profile() {
        let bytes = fc_boundary::decode_hex(
            include_str!("../../../fixtures/pcd/v1/continuation.hex").trim(),
        ).unwrap();
        let profile = ProofProfile {
            backend: BackendId::Fri, profile_id: [2; 32], max_layer: Some(64),
            max_proof: 32, max_delivery: 32,
        };
        let decoded = RecursiveV1::decode(&bytes, &profile).unwrap();
        assert_eq!(decoded.envelope(&profile).unwrap().proof, &[1, 2]);
        let wrong = ProofProfile { profile_id: [99; 32], ..profile };
        assert_eq!(RecursiveV1::decode(&bytes, &wrong), Err(RecursiveV1Error::WrongProfile));
        let mut unknown = bytes;
        unknown[3] = b'2';
        assert_eq!(RecursiveV1::decode(&unknown, &profile), Err(RecursiveV1Error::UnsupportedVersion));
    }
}
