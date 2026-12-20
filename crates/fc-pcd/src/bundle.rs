//! Portable `ProofBundle` wire format, Zcash NU8 v7 PQ Bonsai + opaque 32-byte
//! `OP_RETURN` binding (`fc_boundary::pack_koala_root` / `extract_unique_opret`),
//! end-to-end shielded `mint -> transfer -> burn` (+ `PolicyAir`) builders, and
//! deterministic adversarial tampering helpers.

#[cfg(not(target_arch = "wasm32"))]
struct PerfTimer(std::time::Instant);

#[cfg(target_arch = "wasm32")]
struct PerfTimer;

impl PerfTimer {
    #[inline]
    fn start() -> Self {
        #[cfg(not(target_arch = "wasm32"))]
        {
            Self(std::time::Instant::now())
        }
        #[cfg(target_arch = "wasm32")]
        {
            Self
        }
    }

    #[inline]
    fn elapsed_ms(&self) -> f64 {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.0.elapsed().as_secs_f64() * 1000.0
        }
        #[cfg(target_arch = "wasm32")]
        {
            0.0
        }
    }
}

use fc_air::{
    FOLD_PUB_ASSET_ID, FOLD_PUB_CAP, FOLD_PUB_CUR_DEPTH, FOLD_PUB_FOLD_VK_ROOT,
    FOLD_PUB_OPRET_ROOT, FOLD_PUB_PCD_CLAIM_DIGEST, FOLD_PUB_TOTAL_BURNED,
    FOLD_PUB_TOTAL_MINTED, FoldAir, FoldChildWitness, FoldStepWitness, FoldWitness, Kb, MintAir,
    MintInstance, MintWitness, PolicyAir, PolicyInstance, PolicyModeWitness, PolicyWitness,
    STEP_TAG_MINT, STEP_TAG_POLICY, STEP_TAG_TRANSFER, TraceMatrix, TransferAir,
    TransferInputNote, TransferInstance, TransferOutputNote, TransferWitness,
    bytes32_to_digest_lossy, poseidon2_htlc_preimage, poseidon2_note, poseidon2_seal,
    u16_limbs_to_u64, u32_to_u16_limbs, u64_to_u16_limbs,
};
use fc_boundary::{
    CoinKind, Hash32, KOALABEAR_P, KoalaRoot, ZcashOutpoint, extract_unique_opret, pack_koala_root,
    pure_hash, unpack_koala_root, valid_carrier_output,
};
use fc_csv::{
    FoldedConsignment, FoldedPcdClaim, PROOF_CHAIN_STEP_MINT, PROOF_CHAIN_STEP_POLICY,
    PROOF_CHAIN_STEP_TRANSFER, ProofChainHop, ZcashV7Tx,
};
use fc_zcash::{
    FINAL_SEQUENCE, NU8_CONSENSUS_BRANCH_ID, Nu8InputAuth, Nu8TxIn, Nu8TxOut, Nu8V7TxBuilder,
    Nu8V7WireTx, ZcashError, derive_bonsai_pubkey,
};
use p3_batch_stark::{BatchProof, StarkGenericConfig};
use serde::{Deserialize, Serialize};

use crate::air_adapter::{
    FcStarkConfig, StepKind, compute_whir_transcript_digest,
    compute_whir_transcript_digest_from_bytes, fold_vk_root, fold_vk_root_words, prepared_circuit,
    prove_step_whir, step_vk_digest, verify_step_whir,
};

pub const PROOF_BUNDLE_MAGIC: [u8; 4] = *b"FCP4";
pub const PROOF_BUNDLE_VERSION: u16 = 1;
pub const MAX_PROOF_BUNDLE_BYTES: usize = 8 * 1024 * 1024;

/// Byte offset of the 8-limb Poseidon2 `opret_root` inside `public_inputs` across
/// `MintAir`, `TransferAir`, and `PolicyAir`.
pub const PUB_OPRET_ROOT_OFFSET: usize = 8;

/// Self-contained serialized proof bundle binding:
/// - `step_kind` (`MintAir` / `TransferAir` / `PolicyAir`),
/// - canonical KoalaBear `public_inputs`,
/// - packed 32-byte Poseidon2 `OP_RETURN` commitment (`opret_bytes`),
/// - compact 120-bit KoalaBear Poseidon2-16 WHIR `BatchProof` bytes (`whir_proof_bytes`),
/// - signed Zcash NU8 v7 PQ Bonsai carrier wire transaction (`carrier_tx_wire`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofBundle {
    pub magic: [u8; 4],
    pub version: u16,
    pub step_kind: StepKind,
    pub public_inputs: Vec<u32>,
    pub opret_bytes: Hash32,
    pub whir_proof_bytes: Vec<u8>,
    pub carrier_tx_wire: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BundleVerifyError {
    SizeLimitExceeded(usize),
    DecodeFailed(String),
    BadMagic([u8; 4]),
    UnsupportedVersion(u16),
    PublicInputLenMismatch {
        kind: StepKind,
        expected: usize,
        actual: usize,
    },
    NonCanonicalPublicInput {
        index: usize,
        value: u32,
    },
    OpretPackMismatch,
    CarrierZcashError(ZcashError),
    LegacyEcdsaCarrierForbidden,
    CarrierOpretMismatch {
        expected: Hash32,
        carrier_opret: Hash32,
    },
    WhirProofDecodeFailed(String),
    WhirVerifyFailed(String),
}

#[derive(Clone, Debug)]
pub struct BundleVerifyReport {
    pub step_kind: StepKind,
    pub opret_bytes: Hash32,
    pub carrier_txid: Hash32,
    pub whir_proof_bytes: usize,
    pub bundle_bytes: usize,
    pub proven_security_bits: f64,
    pub verify_ms: f64,
}

impl ProofBundle {
    /// Serialize `ProofBundle` into canonical compact bytes via `postcard`.
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let bytes =
            postcard::to_allocvec(self).map_err(|e| format!("ProofBundle encode failed: {e}"))?;
        if bytes.len() > MAX_PROOF_BUNDLE_BYTES {
            return Err(format!(
                "ProofBundle size {} exceeds MAX_PROOF_BUNDLE_BYTES",
                bytes.len()
            ));
        }
        Ok(bytes)
    }

    /// Deserialize `ProofBundle` from bytes with strict size, magic, and trailing-byte checks.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BundleVerifyError> {
        if bytes.len() > MAX_PROOF_BUNDLE_BYTES {
            return Err(BundleVerifyError::SizeLimitExceeded(bytes.len()));
        }
        let bundle: Self = postcard::from_bytes(bytes)
            .map_err(|e| BundleVerifyError::DecodeFailed(e.to_string()))?;
        if bundle.magic != PROOF_BUNDLE_MAGIC {
            return Err(BundleVerifyError::BadMagic(bundle.magic));
        }
        if bundle.version != PROOF_BUNDLE_VERSION {
            return Err(BundleVerifyError::UnsupportedVersion(bundle.version));
        }
        Ok(bundle)
    }

    /// Extract the 8-limb KoalaBear `opret_root` from `public_inputs[8..16]`.
    pub fn public_opret_root(&self) -> Option<KoalaRoot> {
        if self.public_inputs.len() < PUB_OPRET_ROOT_OFFSET + 8 {
            return None;
        }
        let mut limbs = [0u32; 8];
        limbs.copy_from_slice(&self.public_inputs[PUB_OPRET_ROOT_OFFSET..PUB_OPRET_ROOT_OFFSET + 8]);
        let root = KoalaRoot { limbs };
        if root.is_canonical() {
            Some(root)
        } else {
            None
        }
    }

    /// Package this single-hop `ProofBundle` into an `fc_csv::ProofChainHop` bound to `asset_id`
    /// (`1 = Mint`, `2 = Transfer`, `3 = Policy`).
    pub fn to_proof_chain_hop(&self, asset_id: Hash32) -> Result<ProofChainHop, String> {
        let step_kind_tag = match self.step_kind {
            StepKind::Mint => PROOF_CHAIN_STEP_MINT,
            StepKind::Transfer => PROOF_CHAIN_STEP_TRANSFER,
            StepKind::Policy => PROOF_CHAIN_STEP_POLICY,
            StepKind::Fold => {
                return Err("StepKind::Fold cannot be packaged as a single-hop ProofChainHop".into());
            }
        };
        let expected_asset = kb8_to_words(&bytes32_to_digest_lossy(&asset_id));
        if self.public_inputs.len() < 8 || self.public_inputs[0..8] != expected_asset {
            return Err("ProofBundle public_inputs[0..8] does not match asset_id".into());
        }
        let carrier_tx = Nu8V7WireTx::from_wire_bytes(&self.carrier_tx_wire)
            .map_err(|e| format!("ProofBundle carrier_tx_wire decode failed: {e:?}"))?;
        let proof_bundle_bytes = self.to_bytes()?;
        Ok(ProofChainHop {
            step_kind_tag,
            asset_id,
            opret_root: self.opret_bytes,
            carrier_txid: carrier_tx.txid(),
            proof_bundle_bytes,
        })
    }
}

/// Build and sign a Zcash NU8 v7 PQ Bonsai carrier transaction committing `opret_bytes`
/// in its unique 32-byte `OP_RETURN` output (zero SHA-256 in AIR).
pub fn build_bonsai_carrier_tx(
    prevout: ZcashOutpoint,
    input_value_zat: u64,
    secret_seed: Hash32,
    next_carrier_pk_hash: Hash32,
    expiry_height: u32,
    opret_bytes: Hash32,
) -> Result<Nu8V7WireTx, ZcashError> {
    // Standard 1 Bonsai in + 1 Bonsai carrier out + 1 32B OP_RETURN = 21 logical actions = 105,000 zat fee.
    let fee_allowance_zat: u64 = 105_000;
    let carrier_out_zat = input_value_zat.saturating_sub(fee_allowance_zat);
    let (tx, _fee) = Nu8V7TxBuilder::new(expiry_height)
        .add_bonsai_input(prevout, input_value_zat, secret_seed)
        .add_bonsai_carrier_output(carrier_out_zat, next_carrier_pk_hash)
        .add_opaque_opret(opret_bytes)
        .build_and_sign()?;
    Ok(tx)
}

/// Prove any `(StepKind, TraceMatrix, public_values, opret_bytes)` and attach a signed
/// Zcash NU8 v7 PQ Bonsai carrier transaction committing `opret_bytes`.
pub fn prove_bundle_with_carrier(
    step_kind: StepKind,
    trace: &TraceMatrix,
    public_values: &[Kb],
    opret_bytes: Hash32,
    carrier_tx: &Nu8V7WireTx,
) -> Result<ProofBundle, String> {
    if public_values.len() != step_kind.num_public_values() {
        return Err("public_values length mismatch".into());
    }
    let mut root_limbs = [0u32; 8];
    for i in 0..8 {
        root_limbs[i] = public_values[PUB_OPRET_ROOT_OFFSET + i].as_u32();
    }
    let packed = pack_koala_root(&KoalaRoot { limbs: root_limbs })
        .ok_or("non-canonical opret_root in public_values")?;
    if packed != opret_bytes {
        return Err("opret_bytes does not match pack_koala_root(public_values[8..16])".into());
    }

    let proof = prove_step_whir(step_kind, trace, public_values)?;
    let whir_proof_bytes =
        postcard::to_allocvec(&proof).map_err(|e| format!("encode WHIR proof failed: {e}"))?;

    Ok(ProofBundle {
        magic: PROOF_BUNDLE_MAGIC,
        version: PROOF_BUNDLE_VERSION,
        step_kind,
        public_inputs: public_values.iter().map(|v| v.as_u32()).collect(),
        opret_bytes,
        whir_proof_bytes,
        carrier_tx_wire: carrier_tx.to_wire_bytes(),
    })
}

/// Verify a `ProofBundle` end-to-end:
/// 1. Header magic, version, and exact `step_kind` public input arity + canonical `< KOALABEAR_P` elements.
/// 2. Bijection between `public_inputs[8..16]` and `bundle.opret_bytes` via `fc_boundary::pack_koala_root`
///    and `fc_boundary::unpack_koala_root`.
/// 3. Zcash NU8 v7 wire parse, strict `CoinKind::PqBonsai` input & carrier output enforcement
///    (rejecting any `CoinKind::LegacyEcdsa` input or output), Bonsai 15,600B PQ signature check,
///    and `fc_boundary::extract_unique_opret(&outputs) == Some(bundle.opret_bytes)`.
/// 4. Full Plonky3 `p3_batch_stark` + 120-bit KoalaBear Poseidon2-16 DEEP-WHIR verification!
pub fn verify_proof_bundle(bundle: &ProofBundle) -> Result<BundleVerifyReport, BundleVerifyError> {
    let t0 = PerfTimer::start();
    if bundle.magic != PROOF_BUNDLE_MAGIC {
        return Err(BundleVerifyError::BadMagic(bundle.magic));
    }
    if bundle.version != PROOF_BUNDLE_VERSION {
        return Err(BundleVerifyError::UnsupportedVersion(bundle.version));
    }
    let expected_pvs = bundle.step_kind.num_public_values();
    if bundle.public_inputs.len() != expected_pvs {
        return Err(BundleVerifyError::PublicInputLenMismatch {
            kind: bundle.step_kind,
            expected: expected_pvs,
            actual: bundle.public_inputs.len(),
        });
    }

    let mut pvs_kb = Vec::with_capacity(expected_pvs);
    for (idx, &raw) in bundle.public_inputs.iter().enumerate() {
        if raw >= KOALABEAR_P {
            return Err(BundleVerifyError::NonCanonicalPublicInput { index: idx, value: raw });
        }
        pvs_kb.push(Kb::from_canonical_u32(raw));
    }

    // Bind `public_inputs[8..16]` <-> `bundle.opret_bytes` via `fc_boundary`.
    let root = bundle
        .public_opret_root()
        .ok_or(BundleVerifyError::OpretPackMismatch)?;
    let packed = pack_koala_root(&root).ok_or(BundleVerifyError::OpretPackMismatch)?;
    if packed != bundle.opret_bytes {
        return Err(BundleVerifyError::OpretPackMismatch);
    }
    if unpack_koala_root(&bundle.opret_bytes) != Some(root) {
        return Err(BundleVerifyError::OpretPackMismatch);
    }

    // Parse & verify Zcash NU8 v7 PQ Bonsai carrier transaction.
    let carrier_tx = Nu8V7WireTx::from_wire_bytes(&bundle.carrier_tx_wire)
        .map_err(BundleVerifyError::CarrierZcashError)?;

    // Reject ANY LegacyEcdsa input or LegacyP2pkh output on a Path 2 PQ Bonsai carrier tx!
    if carrier_tx
        .inputs
        .iter()
        .any(|inp| inp.auth.coin_kind() == CoinKind::LegacyEcdsa)
    {
        return Err(BundleVerifyError::LegacyEcdsaCarrierForbidden);
    }
    let b_outs = carrier_tx.boundary_outputs();
    if b_outs
        .iter()
        .any(|o| !valid_carrier_output(o) && !matches!(o.kind, fc_boundary::ZcashOutputKind::OpReturn { .. }))
    {
        return Err(BundleVerifyError::LegacyEcdsaCarrierForbidden);
    }
    let extracted_opret =
        extract_unique_opret(&b_outs).ok_or(BundleVerifyError::CarrierZcashError(
            ZcashError::InvalidUniqueOpret,
        ))?;
    let validated_opret = carrier_tx
        .validate_csv_witness_tx()
        .map_err(BundleVerifyError::CarrierZcashError)?;
    if extracted_opret != bundle.opret_bytes || validated_opret != bundle.opret_bytes {
        return Err(BundleVerifyError::CarrierOpretMismatch {
            expected: bundle.opret_bytes,
            carrier_opret: extracted_opret,
        });
    }

    // Decode & verify the 120-bit KoalaBear Poseidon2-16 WHIR proof.
    let whir_proof: BatchProof<FcStarkConfig> = postcard::from_bytes(&bundle.whir_proof_bytes)
        .map_err(|e| BundleVerifyError::WhirProofDecodeFailed(e.to_string()))?;
    verify_step_whir(bundle.step_kind, &whir_proof, &pvs_kb)
        .map_err(BundleVerifyError::WhirVerifyFailed)?;

    let verify_ms = t0.elapsed_ms();
    let key = prepared_circuit(bundle.step_kind);
    let max_cols = bundle.step_kind.main_width() + 200;
    let proven_security_bits = key
        .config
        .pcs()
        .params
        .proven_security_bits(bundle.step_kind.log_height(), max_cols);

    Ok(BundleVerifyReport {
        step_kind: bundle.step_kind,
        opret_bytes: bundle.opret_bytes,
        carrier_txid: carrier_tx.txid(),
        whir_proof_bytes: bundle.whir_proof_bytes.len(),
        bundle_bytes: bundle.carrier_tx_wire.len() + bundle.whir_proof_bytes.len() + 64,
        proven_security_bits,
        verify_ms,
    })
}

/// Verify ONLY the Plonky3 + Poseidon2-16 WHIR STARK proof inside `bundle` (isolated from
/// Zcash v7 carrier parsing, used by `fc-pcd bench` to measure pure WHIR verify time in ms).
pub fn verify_whir_only(bundle: &ProofBundle) -> Result<f64, BundleVerifyError> {
    // Ensure circuit VK is already initialized before timing pure WHIR verification.
    let _ = prepared_circuit(bundle.step_kind);
    let pvs_kb: Vec<Kb> = bundle
        .public_inputs
        .iter()
        .map(|&v| Kb::from_canonical_u32(v))
        .collect();
    let whir_proof: BatchProof<FcStarkConfig> = postcard::from_bytes(&bundle.whir_proof_bytes)
        .map_err(|e| BundleVerifyError::WhirProofDecodeFailed(e.to_string()))?;
    let t0 = PerfTimer::start();
    verify_step_whir(bundle.step_kind, &whir_proof, &pvs_kb)
        .map_err(BundleVerifyError::WhirVerifyFailed)?;
    Ok(t0.elapsed_ms())
}

// ============================================================================
// Deterministic Sample Witnesses & Causal End-to-End Shielded Flow Builders
// ============================================================================

fn mk_hash32(tag: &[u8], idx: u32) -> Hash32 {
    let mut buf = Vec::with_capacity(tag.len() + 4);
    buf.extend_from_slice(tag);
    buf.extend_from_slice(&idx.to_le_bytes());
    pure_hash(&buf)
}

fn mk_blinding(seed: u32) -> [Kb; 4] {
    core::array::from_fn(|i| Kb::new(seed * 733 + (i as u32 + 1) * 199))
}

fn mk_nonce(seed: u32) -> [Kb; 3] {
    core::array::from_fn(|i| Kb::new(seed * 521 + (i as u32 + 1) * 97))
}

/// Complete single-hop shielded `mint -> transfer -> burn` (+ `PolicyAir` vesting & HTLC)
/// fixture set with causally matching note commitments and Zcash NU8 v7 PQ Bonsai carriers.
pub struct ShieldedFlowFixtures {
    pub mint_witness: MintWitness,
    pub mint_inst: MintInstance,
    pub mint_carrier: Nu8V7WireTx,

    pub transfer_witness: TransferWitness,
    pub transfer_inst: TransferInstance,
    pub transfer_carrier: Nu8V7WireTx,

    pub burn_witness: TransferWitness,
    pub burn_inst: TransferInstance,
    pub burn_carrier: Nu8V7WireTx,

    pub vesting_witness: PolicyWitness,
    pub vesting_inst: PolicyInstance,
    pub vesting_carrier: Nu8V7WireTx,

    pub htlc_witness: PolicyWitness,
    pub htlc_inst: PolicyInstance,
    pub htlc_carrier: Nu8V7WireTx,
}

pub fn build_shielded_flow_fixtures() -> ShieldedFlowFixtures {
    let asset_id = bytes32_to_digest_lossy(&mk_hash32(b"fc-pcd-asset-v1", 1));

    // Pre-existing Zcash NU8 PQ Bonsai carrier UTXOs held by Issuer, Alice, Bob, Carol, Vesting, HTLC:
    let issuer_utxo = ZcashOutpoint {
        txid: mk_hash32(b"zcash-issuer-mint-utxo", 10),
        vout: 0,
    };
    let alice_utxo = ZcashOutpoint {
        txid: mk_hash32(b"zcash-alice-carrier-utxo", 20),
        vout: 0,
    };
    let bob_utxo = ZcashOutpoint {
        txid: mk_hash32(b"zcash-bob-carrier-utxo", 30),
        vout: 0,
    };
    let carol_utxo = ZcashOutpoint {
        txid: mk_hash32(b"zcash-carol-carrier-utxo", 40),
        vout: 1,
    };

    let issuer_blinding = mk_blinding(10);
    let alice_blinding = mk_blinding(20);
    let bob_blinding = mk_blinding(30);
    let carol_blinding = mk_blinding(40);

    let alice_txid_kb = bytes32_to_digest_lossy(&alice_utxo.txid);
    let alice_seal = poseidon2_seal(alice_txid_kb, u32_to_u16_limbs(alice_utxo.vout), alice_blinding);
    let bob_seal = poseidon2_seal(
        bytes32_to_digest_lossy(&bob_utxo.txid),
        u32_to_u16_limbs(bob_utxo.vout),
        bob_blinding,
    );
    let carol_txid_kb = bytes32_to_digest_lossy(&carol_utxo.txid);
    let carol_seal = poseidon2_seal(carol_txid_kb, u32_to_u16_limbs(carol_utxo.vout), carol_blinding);

    // 1. Mint: Issuer mints 6_000_000_000 (> P!) to Alice (`alice_seal`, `alice_nonce`).
    let alice_nonce = mk_nonce(101);
    let next_issuer_seal = poseidon2_seal(
        bytes32_to_digest_lossy(&mk_hash32(b"zcash-issuer-next-utxo", 11)),
        [Kb::ZERO, Kb::ZERO],
        mk_blinding(11),
    );
    let mint_witness = MintWitness {
        asset_id,
        cap: 10_000_000_000,
        old_total_minted: 2_000_000_000,
        mint_amount: 6_000_000_000,
        old_nonce: 3,
        old_carrier_txid: bytes32_to_digest_lossy(&issuer_utxo.txid),
        old_carrier_vout: issuer_utxo.vout,
        old_carrier_blinding: issuer_blinding,
        new_carrier_seal: next_issuer_seal,
        out_owner_seal: alice_seal,
        out_nonce: alice_nonce,
    };
    let mint_inst = MintAir::build_trace(&mint_witness).expect("honest MintAir trace");
    let mint_carrier = build_bonsai_carrier_tx(
        issuer_utxo,
        500_000,
        mk_hash32(b"issuer-bonsai-sk", 1),
        derive_bonsai_pubkey(&mk_hash32(b"issuer-bonsai-sk-next", 2)),
        2_500_100,
        mint_inst.opret_bytes,
    )
    .expect("honest Mint Zcash NU8 v7 PQ Bonsai carrier tx");

    // Verify causal note commitment continuity between MintAir output and TransferAir input 0!
    let minted_note_comm = poseidon2_note(
        asset_id,
        u64_to_u16_limbs(6_000_000_000),
        alice_seal,
        alice_nonce,
    );

    // 2. Transfer: Alice spends her 6B minted note -> 4B to Bob + 1.5B to Carol + 0.5B burn.
    let carol_nonce = mk_nonce(202);
    let transfer_witness = TransferWitness {
        asset_id,
        in0: TransferInputNote {
            amount: 6_000_000_000,
            txid: alice_txid_kb,
            vout: alice_utxo.vout,
            blinding: alice_blinding,
            nonce: alice_nonce,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 4_000_000_000,
            owner_seal: bob_seal,
            nonce: mk_nonce(201),
        }),
        out1: Some(TransferOutputNote {
            amount: 1_500_000_000,
            owner_seal: carol_seal,
            nonce: carol_nonce,
        }),
        burn: 500_000_000,
    };
    let transfer_inst =
        TransferAir::build_trace(&transfer_witness).expect("honest TransferAir trace");
    let transfer_in0_comm: [Kb; 8] = core::array::from_fn(|j| transfer_inst.trace.get(0, 124 + j));
    let transfer_out1_comm: [Kb; 8] = core::array::from_fn(|j| transfer_inst.trace.get(0, 148 + j));
    assert_eq!(transfer_in0_comm, minted_note_comm);
    let transfer_carrier = build_bonsai_carrier_tx(
        alice_utxo,
        500_000,
        mk_hash32(b"alice-bonsai-sk", 1),
        derive_bonsai_pubkey(&mk_hash32(b"alice-bonsai-sk-next", 2)),
        2_500_110,
        transfer_inst.opret_bytes,
    )
    .expect("honest Transfer Zcash NU8 v7 PQ Bonsai carrier tx");

    // 3. Burn: Carol burns her entire 1.5B note (`1-in, 0-out, full burn`).
    let burn_witness = TransferWitness {
        asset_id,
        in0: TransferInputNote {
            amount: 1_500_000_000,
            txid: carol_txid_kb,
            vout: carol_utxo.vout,
            blinding: carol_blinding,
            nonce: carol_nonce,
        },
        in1: None,
        out0: None,
        out1: None,
        burn: 1_500_000_000,
    };
    let burn_inst = TransferAir::build_trace(&burn_witness).expect("honest Burn trace");
    let burn_in0_comm: [Kb; 8] = core::array::from_fn(|j| burn_inst.trace.get(0, 124 + j));
    assert_eq!(burn_in0_comm, transfer_out1_comm);
    let burn_carrier = build_bonsai_carrier_tx(
        carol_utxo,
        500_000,
        mk_hash32(b"carol-bonsai-sk", 1),
        derive_bonsai_pubkey(&mk_hash32(b"carol-bonsai-sk-next", 2)),
        2_500_120,
        burn_inst.opret_bytes,
    )
    .expect("honest Burn Zcash NU8 v7 PQ Bonsai carrier tx");

    // 4. Policy (Cliff + Linear Vesting at height 1250: 25% unlocked, 75% locked continuation).
    let vest_utxo = ZcashOutpoint {
        txid: mk_hash32(b"zcash-vesting-utxo", 50),
        vout: 0,
    };
    let vesting_witness = PolicyWitness {
        asset_id,
        block_height: 1250,
        in0: TransferInputNote {
            amount: 6_000_000_000,
            txid: bytes32_to_digest_lossy(&vest_utxo.txid),
            vout: vest_utxo.vout,
            blinding: mk_blinding(50),
            nonce: mk_nonce(50),
        },
        in1: Some(TransferInputNote {
            amount: 4_000_000_000,
            txid: bytes32_to_digest_lossy(&mk_hash32(b"zcash-vesting-utxo2", 51)),
            vout: 1,
            blinding: mk_blinding(51),
            nonce: mk_nonce(51),
        }),
        out0: Some(TransferOutputNote {
            amount: 7_500_000_000,
            owner_seal: poseidon2_seal(
                bytes32_to_digest_lossy(&mk_hash32(b"zcash-vesting-cont", 52)),
                [Kb::ZERO, Kb::ZERO],
                mk_blinding(52),
            ),
            nonce: mk_nonce(52),
        }),
        out1: Some(TransferOutputNote {
            amount: 2_500_000_000,
            owner_seal: bob_seal,
            nonce: mk_nonce(53),
        }),
        burn: 0,
        policy: PolicyModeWitness::Vesting {
            grant_id: bytes32_to_digest_lossy(&mk_hash32(b"vesting-grant-1", 70)),
            cliff_height: 1000,
            end_height: 2000,
        },
    };
    let vesting_inst = PolicyAir::build_trace(&vesting_witness).expect("honest Vesting PolicyAir");
    let vesting_carrier = build_bonsai_carrier_tx(
        vest_utxo,
        500_000,
        mk_hash32(b"vesting-bonsai-sk", 1),
        derive_bonsai_pubkey(&mk_hash32(b"vesting-bonsai-sk-next", 2)),
        2_500_130,
        vesting_inst.opret_bytes,
    )
    .expect("honest Vesting Zcash NU8 v7 PQ Bonsai carrier tx");

    // 5. Policy (HTLC preimage claim before timeout).
    let htlc_utxo = ZcashOutpoint {
        txid: mk_hash32(b"zcash-htlc-utxo", 60),
        vout: 0,
    };
    let preimage = bytes32_to_digest_lossy(&mk_hash32(b"htlc-secret-preimage", 90));
    let hashlock = poseidon2_htlc_preimage(preimage);
    let htlc_witness = PolicyWitness {
        asset_id,
        block_height: 500,
        in0: TransferInputNote {
            amount: 3_500_000_000,
            txid: bytes32_to_digest_lossy(&htlc_utxo.txid),
            vout: htlc_utxo.vout,
            blinding: mk_blinding(60),
            nonce: mk_nonce(60),
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 3_500_000_000,
            owner_seal: bob_seal,
            nonce: mk_nonce(61),
        }),
        out1: None,
        burn: 0,
        policy: PolicyModeWitness::Htlc {
            hashlock,
            timeout_height: 1000,
            claim_preimage: Some(preimage),
        },
    };
    let htlc_inst = PolicyAir::build_trace(&htlc_witness).expect("honest HTLC PolicyAir");
    let htlc_carrier = build_bonsai_carrier_tx(
        htlc_utxo,
        500_000,
        mk_hash32(b"htlc-bonsai-sk", 1),
        derive_bonsai_pubkey(&mk_hash32(b"htlc-bonsai-sk-next", 2)),
        2_500_140,
        htlc_inst.opret_bytes,
    )
    .expect("honest HTLC Zcash NU8 v7 PQ Bonsai carrier tx");

    ShieldedFlowFixtures {
        mint_witness,
        mint_inst,
        mint_carrier,
        transfer_witness,
        transfer_inst,
        transfer_carrier,
        burn_witness,
        burn_inst,
        burn_carrier,
        vesting_witness,
        vesting_inst,
        vesting_carrier,
        htlc_witness,
        htlc_inst,
        htlc_carrier,
    }
}

/// Prove one of the canonical sample bundles (`mint`, `transfer`, `burn`, `policy-vesting`, `policy-htlc`).
pub fn prove_sample_bundle(label: &str) -> Result<ProofBundle, String> {
    let f = build_shielded_flow_fixtures();
    match label {
        "mint" => prove_bundle_with_carrier(
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            f.mint_inst.opret_bytes,
            &f.mint_carrier,
        ),
        "transfer" => prove_bundle_with_carrier(
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
            f.transfer_inst.opret_bytes,
            &f.transfer_carrier,
        ),
        "burn" => prove_bundle_with_carrier(
            StepKind::Transfer,
            &f.burn_inst.trace,
            &f.burn_inst.public_values,
            f.burn_inst.opret_bytes,
            &f.burn_carrier,
        ),
        "policy" | "policy-vesting" => prove_bundle_with_carrier(
            StepKind::Policy,
            &f.vesting_inst.trace,
            &f.vesting_inst.public_values,
            f.vesting_inst.opret_bytes,
            &f.vesting_carrier,
        ),
        "policy-htlc" => prove_bundle_with_carrier(
            StepKind::Policy,
            &f.htlc_inst.trace,
            &f.htlc_inst.public_values,
            f.htlc_inst.opret_bytes,
            &f.htlc_carrier,
        ),
        other => Err(format!(
            "unknown sample kind '{other}' (expected mint|transfer|burn|policy|policy-vesting|policy-htlc)"
        )),
    }
}

// ============================================================================
// Adversarial Tampering Constructors (Task 4.3 — All 5 Must Fail Verification!)
// ============================================================================

/// Tamper 1: Flip a single bit inside the serialized WHIR proof bytes.
pub fn tamper_corrupt_whir_proof_bit(bundle: &ProofBundle) -> ProofBundle {
    let mut bad = bundle.clone();
    let mid = bad.whir_proof_bytes.len() / 2;
    bad.whir_proof_bytes[mid] ^= 0x01;
    bad
}

/// Tamper 2: Swap/alter a public input (`asset_id[0]` or `burn_limbs[0]`).
pub fn tamper_swap_public_input(bundle: &ProofBundle) -> ProofBundle {
    let mut bad = bundle.clone();
    // Alter public_inputs[32] (burn_limbs[0] on Transfer/Policy, cap_limbs[0] on Mint)
    bad.public_inputs[32] = (bad.public_inputs[32] + 1) % 65_536;
    bad
}

/// Tamper 3: Valid Zcash NU8 v7 PQ Bonsai carrier tx, but committing the WRONG 32-byte `OP_RETURN` root!
pub fn tamper_wrong_carrier_opret(bundle: &ProofBundle) -> ProofBundle {
    let mut bad = bundle.clone();
    let mut wrong_opret = bad.opret_bytes;
    wrong_opret[0] ^= 0x01;
    // Ensure wrong_opret is still a valid signed PQ Bonsai v7 tx so ONLY the OP_RETURN binding fails!
    let prevout = ZcashOutpoint {
        txid: mk_hash32(b"tamper-wrong-opret-utxo", 99),
        vout: 0,
    };
    let wrong_tx = build_bonsai_carrier_tx(
        prevout,
        500_000,
        mk_hash32(b"tamper-sk", 99),
        derive_bonsai_pubkey(&mk_hash32(b"tamper-sk-next", 100)),
        2_500_999,
        wrong_opret,
    )
    .expect("build wrong-opret v7 carrier tx");
    bad.carrier_tx_wire = wrong_tx.to_wire_bytes();
    bad
}

/// Tamper 4: Attach a Legacy ECDSA (`CoinKind::LegacyEcdsa`) carrier tx committing the exact
/// right 32-byte `OP_RETURN` root to an otherwise 100% valid proof!
pub fn tamper_legacy_ecdsa_carrier(bundle: &ProofBundle) -> ProofBundle {
    let mut bad = bundle.clone();
    let legacy_tx = Nu8V7WireTx {
        consensus_branch_id: NU8_CONSENSUS_BRANCH_ID,
        lock_time: 0,
        expiry_height: 2_500_500,
        inputs: vec![Nu8TxIn {
            prevout: ZcashOutpoint {
                txid: mk_hash32(b"legacy-ecdsa-prevout", 77),
                vout: 0,
            },
            sequence: FINAL_SEQUENCE,
            auth: Nu8InputAuth::LegacyEcdsa {
                script_sig: vec![0x30, 0x45, 0x02, 0x21, 0x01],
            },
        }],
        outputs: vec![
            Nu8TxOut::LegacyP2pkh {
                value_zat: 490_000,
                pkh: [0x11u8; 20],
            },
            Nu8TxOut::OpReturn {
                data: bundle.opret_bytes.to_vec(),
            },
        ],
    };
    bad.carrier_tx_wire = legacy_tx.to_wire_bytes();
    bad
}

/// Tamper 5: Wrong step AIR kind tag (e.g. presenting a `TransferAir` 36-public-input proof
/// as a `MintAir` 36-public-input proof — same public input arity, same `opret_bytes`!).
pub fn tamper_wrong_step_kind(bundle: &ProofBundle) -> ProofBundle {
    let mut bad = bundle.clone();
    bad.step_kind = match bundle.step_kind {
        StepKind::Transfer => StepKind::Mint,
        StepKind::Mint => StepKind::Transfer,
        StepKind::Policy => StepKind::Transfer,
        StepKind::Fold => StepKind::Transfer,
    };
    bad
}

// ============================================================================
// Constant-Size Recursive `FoldedPcdBundle` & DAG Folding Engine (Phase 5.3)
// ============================================================================

pub const FOLDED_BUNDLE_MAGIC: [u8; 4] = *b"FCFD";
pub const FOLDED_BUNDLE_VERSION: u16 = 1;

/// Constant-size recursive PQ-PCD proof bundle (`StepKind::Fold`).
///
/// All intermediate child WHIR proofs and base step proofs are verified during folding and
/// **discarded**, leaving ONLY:
/// - the 48-word `FoldAir` public claim (`[asset_id, cur_opret_root, pcd_claim_digest,
///   fold_vk_root, cur_depth, total_minted, total_burned, cap]`),
/// - the packed 32-byte Poseidon2 `OP_RETURN` root (`opret_bytes`),
/// - one constant-size 120-bit KoalaBear Poseidon2-16 `FoldAir` WHIR proof, and
/// - the final Zcash NU8 v7 PQ Bonsai carrier transaction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FoldedPcdBundle {
    pub magic: [u8; 4],
    pub version: u16,
    pub public_inputs: Vec<u32>,
    pub opret_bytes: Hash32,
    pub fold_whir_proof_bytes: Vec<u8>,
    pub carrier_tx_wire: Vec<u8>,
}

/// Verification report for `FoldedPcdBundle`.
#[derive(Clone, Debug)]
pub struct FoldedBundleVerifyReport {
    pub cur_depth: u64,
    pub total_minted: u64,
    pub total_burned: u64,
    pub cap: u64,
    pub pcd_claim_digest: [u32; 8],
    pub opret_bytes: Hash32,
    pub carrier_txid: Hash32,
    pub whir_proof_bytes: usize,
    pub bundle_bytes: usize,
    pub proven_security_bits: f64,
    pub verify_ms: f64,
}

fn words_to_u64(words: &[u32]) -> u64 {
    let limbs: [Kb; 4] = core::array::from_fn(|k| Kb::from_canonical_u32(words[k]));
    u16_limbs_to_u64(&limbs).expect("validated u16 limbs")
}

fn words_to_kb8(words: &[u32]) -> [Kb; 8] {
    core::array::from_fn(|i| Kb::from_canonical_u32(words[i]))
}

fn kb8_to_words(d: &[Kb; 8]) -> [u32; 8] {
    core::array::from_fn(|i| d[i].as_u32())
}

impl FoldedPcdBundle {
    pub fn to_bytes(&self) -> Result<Vec<u8>, String> {
        let bytes = postcard::to_allocvec(self)
            .map_err(|e| format!("FoldedPcdBundle encode failed: {e}"))?;
        if bytes.len() > MAX_PROOF_BUNDLE_BYTES {
            return Err(format!(
                "FoldedPcdBundle size {} exceeds MAX_PROOF_BUNDLE_BYTES",
                bytes.len()
            ));
        }
        Ok(bytes)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BundleVerifyError> {
        if bytes.len() > MAX_PROOF_BUNDLE_BYTES {
            return Err(BundleVerifyError::SizeLimitExceeded(bytes.len()));
        }
        let bundle: Self = postcard::from_bytes(bytes)
            .map_err(|e| BundleVerifyError::DecodeFailed(e.to_string()))?;
        if bundle.magic != FOLDED_BUNDLE_MAGIC {
            return Err(BundleVerifyError::BadMagic(bundle.magic));
        }
        if bundle.version != FOLDED_BUNDLE_VERSION {
            return Err(BundleVerifyError::UnsupportedVersion(bundle.version));
        }
        Ok(bundle)
    }

    /// Extract the constant-size `fc_csv::FoldedPcdClaim` from `self.public_inputs`.
    pub fn to_claim(&self) -> Result<FoldedPcdClaim, BundleVerifyError> {
        let expected_pvs = StepKind::Fold.num_public_values();
        if self.public_inputs.len() != expected_pvs {
            return Err(BundleVerifyError::PublicInputLenMismatch {
                kind: StepKind::Fold,
                expected: expected_pvs,
                actual: self.public_inputs.len(),
            });
        }
        for (idx, &raw) in self.public_inputs.iter().enumerate() {
            if raw >= KOALABEAR_P {
                return Err(BundleVerifyError::NonCanonicalPublicInput { index: idx, value: raw });
            }
        }
        for idx in FOLD_PUB_CUR_DEPTH..expected_pvs {
            if self.public_inputs[idx] >= 65_536 {
                return Err(BundleVerifyError::NonCanonicalPublicInput {
                    index: idx,
                    value: self.public_inputs[idx],
                });
            }
        }

        let mut asset_id_limbs = [0u32; 8];
        let mut cur_opret_root = [0u32; 8];
        let mut pcd_claim_digest = [0u32; 8];
        let mut fold_vk_root_arr = [0u32; 8];
        asset_id_limbs.copy_from_slice(&self.public_inputs[FOLD_PUB_ASSET_ID..FOLD_PUB_ASSET_ID + 8]);
        cur_opret_root
            .copy_from_slice(&self.public_inputs[FOLD_PUB_OPRET_ROOT..FOLD_PUB_OPRET_ROOT + 8]);
        pcd_claim_digest.copy_from_slice(
            &self.public_inputs[FOLD_PUB_PCD_CLAIM_DIGEST..FOLD_PUB_PCD_CLAIM_DIGEST + 8],
        );
        fold_vk_root_arr
            .copy_from_slice(&self.public_inputs[FOLD_PUB_FOLD_VK_ROOT..FOLD_PUB_FOLD_VK_ROOT + 8]);

        Ok(FoldedPcdClaim {
            asset_id_limbs,
            cur_opret_root,
            pcd_claim_digest,
            fold_vk_root: fold_vk_root_arr,
            cur_depth: words_to_u64(&self.public_inputs[FOLD_PUB_CUR_DEPTH..FOLD_PUB_CUR_DEPTH + 4]),
            total_minted: words_to_u64(
                &self.public_inputs[FOLD_PUB_TOTAL_MINTED..FOLD_PUB_TOTAL_MINTED + 4],
            ),
            total_burned: words_to_u64(
                &self.public_inputs[FOLD_PUB_TOTAL_BURNED..FOLD_PUB_TOTAL_BURNED + 4],
            ),
            cap: words_to_u64(&self.public_inputs[FOLD_PUB_CAP..FOLD_PUB_CAP + 4]),
            opret_bytes: self.opret_bytes,
        })
    }

    /// Convert this constant-size `FoldedPcdBundle` into an `fc_csv::FoldedConsignment`
    /// anchored at `block_height` (zero transparent ancestor replay!).
    pub fn to_folded_consignment(&self, block_height: u64) -> Result<FoldedConsignment, BundleVerifyError> {
        let claim = self.to_claim()?;
        let carrier_tx = Nu8V7WireTx::from_wire_bytes(&self.carrier_tx_wire)
            .map_err(BundleVerifyError::CarrierZcashError)?;
        let inputs = carrier_tx
            .inputs
            .iter()
            .map(|inp| (inp.prevout, inp.auth.coin_kind()))
            .collect();
        let outputs = carrier_tx.boundary_outputs();
        let opret = extract_unique_opret(&outputs);
        let final_anchor = ZcashV7Tx {
            txid: carrier_tx.txid(),
            inputs,
            outputs,
            opret,
            expiry_height: carrier_tx.expiry_height as u64,
            height: block_height,
        };
        Ok(FoldedConsignment {
            claim,
            final_anchor,
            folded_whir_proof_bytes: self.fold_whir_proof_bytes.clone(),
        })
    }
}

/// Input describing the current base step (`MintAir`, `TransferAir`, or `PolicyAir`) to fold.
pub struct FoldStepInput<'a> {
    pub asset_id: [Kb; 8],
    pub cap: u64,
    pub step_kind: StepKind,
    pub step_trace: &'a TraceMatrix,
    pub step_public_values: &'a [Kb],
    pub step_opret_bytes: Hash32,
    pub step_minted: u64,
    pub step_burned: u64,
    pub carrier_tx: &'a Nu8V7WireTx,
}

/// Timing breakdown for a single recursive fold step.
#[derive(Clone, Debug)]
pub struct FoldStepTiming {
    pub total_ms: f64,
    pub step_prove_ms: f64,
    pub fold_prove_ms: f64,
}

fn validate_and_extract_child(
    child: &FoldedPcdBundle,
    expected_asset: [Kb; 8],
    expected_cap: u64,
    expected_fold_vk: [u32; 8],
) -> Result<FoldChildWitness, String> {
    let claim = child
        .to_claim()
        .map_err(|e| format!("child FoldedPcdBundle invalid header/claim: {e:?}"))?;
    claim
        .validate_fields()
        .map_err(|e| format!("child FoldedPcdClaim invalid fields: {e:?}"))?;
    if claim.asset_id_limbs != kb8_to_words(&expected_asset) {
        return Err("child asset_id mismatch".into());
    }
    if claim.cap != expected_cap {
        return Err("child cap mismatch".into());
    }
    if claim.fold_vk_root != expected_fold_vk {
        return Err("child fold_vk_root mismatch".into());
    }

    // Verify child's real FoldAir WHIR proof before folding!
    verify_folded_whir_only(child)
        .map_err(|e| format!("child FoldAir WHIR verification failed: {e:?}"))?;

    let pvs_kb: Vec<Kb> = child
        .public_inputs
        .iter()
        .map(|&v| Kb::from_canonical_u32(v))
        .collect();
    let transcript_digest =
        compute_whir_transcript_digest_from_bytes(&child.fold_whir_proof_bytes, &pvs_kb);

    Ok(FoldChildWitness {
        vk_digest: words_to_kb8(&claim.fold_vk_root),
        claim_digest: words_to_kb8(&claim.pcd_claim_digest),
        transcript_digest,
        depth: claim.cur_depth,
        total_minted: claim.total_minted,
        total_burned: claim.total_burned,
    })
}

/// Execute one recursive PQ-PCD DAG folding step:
/// 1. Verify any active child `FoldedPcdBundle`s (real `FoldAir` WHIR proofs) and compute their
///    real WHIR transcript digests from their serialized proofs & public inputs.
/// 2. Prove & verify the current base step (`MintAir`, `TransferAir`, or `PolicyAir`) with
///    Plonky3 + 120-bit KoalaBear Poseidon2-16 WHIR and compute its real transcript digest.
/// 3. Build `FoldAir` witness & prove `FoldAir` with Plonky3 + WHIR.
/// 4. Discard all child/step proofs and return ONLY the constant-size `FoldedPcdBundle`!
pub fn fold_pcd_step(
    child0: Option<&FoldedPcdBundle>,
    child1: Option<&FoldedPcdBundle>,
    step: &FoldStepInput<'_>,
) -> Result<(FoldedPcdBundle, FoldStepTiming), String> {
    let t_total = PerfTimer::start();
    if child0.is_none() && child1.is_some() {
        return Err("canonical child ordering violated: child1 without child0".into());
    }
    if step.step_kind == StepKind::Fold {
        return Err("FoldStepInput::step_kind must be a base step (Mint|Transfer|Policy)".into());
    }
    if step.step_public_values.len() != step.step_kind.num_public_values() {
        return Err("step_public_values length mismatch".into());
    }
    let step_tag = match step.step_kind {
        StepKind::Transfer => STEP_TAG_TRANSFER,
        StepKind::Mint => STEP_TAG_MINT,
        StepKind::Policy => STEP_TAG_POLICY,
        StepKind::Fold => unreachable!(),
    };

    let fold_vk = fold_vk_root();
    let fold_vk_words = kb8_to_words(&fold_vk);

    let c0_witness = match child0 {
        Some(c0) => Some(validate_and_extract_child(
            c0,
            step.asset_id,
            step.cap,
            fold_vk_words,
        )?),
        None => None,
    };
    let c1_witness = match child1 {
        Some(c1) => Some(validate_and_extract_child(
            c1,
            step.asset_id,
            step.cap,
            fold_vk_words,
        )?),
        None => None,
    };

    // Prove & verify the current base step AIR with real 120-bit KoalaBear Poseidon2-16 WHIR.
    let t_step = PerfTimer::start();
    let step_proof = prove_step_whir(step.step_kind, step.step_trace, step.step_public_values)?;
    verify_step_whir(step.step_kind, &step_proof, step.step_public_values)?;
    let step_prove_ms = t_step.elapsed_ms();

    let step_transcript_digest =
        compute_whir_transcript_digest(&step_proof, step.step_public_values)?;
    drop(step_proof); // Intermediate step proof verified & discarded!

    let step_opret_root: [Kb; 8] =
        core::array::from_fn(|j| step.step_public_values[PUB_OPRET_ROOT_OFFSET + j]);
    let packed_opret = pack_koala_root(&KoalaRoot {
        limbs: kb8_to_words(&step_opret_root),
    })
    .ok_or("non-canonical step_opret_root")?;
    if packed_opret != step.step_opret_bytes {
        return Err("step_opret_bytes mismatch with step_public_values[8..16]".into());
    }

    let fold_witness = FoldWitness {
        asset_id: step.asset_id,
        fold_vk_root: fold_vk,
        cap: step.cap,
        child0: c0_witness,
        child1: c1_witness,
        step: FoldStepWitness {
            step_kind: step_tag,
            step_vk_digest: step_vk_digest(step.step_kind),
            step_opret_root,
            step_transcript_digest,
            step_minted: step.step_minted,
            step_burned: step.step_burned,
        },
    };
    let fold_inst = FoldAir::build_trace(&fold_witness).map_err(|e| e.to_string())?;

    let t_fold = PerfTimer::start();
    let fold_proof = prove_step_whir(StepKind::Fold, &fold_inst.trace, &fold_inst.public_values)?;
    let fold_whir_proof_bytes = postcard::to_allocvec(&fold_proof)
        .map_err(|e| format!("encode FoldAir WHIR proof failed: {e}"))?;
    let fold_prove_ms = t_fold.elapsed_ms();

    let bundle = FoldedPcdBundle {
        magic: FOLDED_BUNDLE_MAGIC,
        version: FOLDED_BUNDLE_VERSION,
        public_inputs: fold_inst
            .public_values
            .iter()
            .map(|v| v.as_u32())
            .collect(),
        opret_bytes: fold_inst.opret_bytes,
        fold_whir_proof_bytes,
        carrier_tx_wire: step.carrier_tx.to_wire_bytes(),
    };

    Ok((
        bundle,
        FoldStepTiming {
            total_ms: t_total.elapsed_ms(),
            step_prove_ms,
            fold_prove_ms,
        },
    ))
}

/// Verify a `FoldedPcdBundle` end-to-end (48-word claim bounds, canonical `fold_vk_root`,
/// `OP_RETURN` bijection, Zcash NU8 v7 PQ Bonsai carrier tx, and `FoldAir` WHIR proof).
pub fn verify_folded_bundle(
    bundle: &FoldedPcdBundle,
) -> Result<FoldedBundleVerifyReport, BundleVerifyError> {
    let t0 = PerfTimer::start();
    if bundle.magic != FOLDED_BUNDLE_MAGIC {
        return Err(BundleVerifyError::BadMagic(bundle.magic));
    }
    if bundle.version != FOLDED_BUNDLE_VERSION {
        return Err(BundleVerifyError::UnsupportedVersion(bundle.version));
    }

    let claim = bundle.to_claim()?;
    if claim.cur_depth == 0 || claim.total_minted > claim.cap {
        return Err(BundleVerifyError::WhirVerifyFailed(
            "invalid FoldAir depth or cap invariant".into(),
        ));
    }
    if claim.fold_vk_root != fold_vk_root_words() {
        return Err(BundleVerifyError::WhirVerifyFailed(
            "fold_vk_root mismatch against canonical FoldAir VK".into(),
        ));
    }

    let root = KoalaRoot {
        limbs: claim.cur_opret_root,
    };
    let packed = pack_koala_root(&root).ok_or(BundleVerifyError::OpretPackMismatch)?;
    if packed != bundle.opret_bytes || unpack_koala_root(&bundle.opret_bytes) != Some(root) {
        return Err(BundleVerifyError::OpretPackMismatch);
    }

    // Parse & verify Zcash NU8 v7 PQ Bonsai carrier tx.
    let carrier_tx = Nu8V7WireTx::from_wire_bytes(&bundle.carrier_tx_wire)
        .map_err(BundleVerifyError::CarrierZcashError)?;
    if carrier_tx
        .inputs
        .iter()
        .any(|inp| inp.auth.coin_kind() == CoinKind::LegacyEcdsa)
    {
        return Err(BundleVerifyError::LegacyEcdsaCarrierForbidden);
    }
    let b_outs = carrier_tx.boundary_outputs();
    if b_outs.iter().any(|o| {
        !valid_carrier_output(o) && !matches!(o.kind, fc_boundary::ZcashOutputKind::OpReturn { .. })
    }) {
        return Err(BundleVerifyError::LegacyEcdsaCarrierForbidden);
    }
    let extracted_opret = extract_unique_opret(&b_outs)
        .ok_or(BundleVerifyError::CarrierZcashError(ZcashError::InvalidUniqueOpret))?;
    let validated_opret = carrier_tx
        .validate_csv_witness_tx()
        .map_err(BundleVerifyError::CarrierZcashError)?;
    if extracted_opret != bundle.opret_bytes || validated_opret != bundle.opret_bytes {
        return Err(BundleVerifyError::CarrierOpretMismatch {
            expected: bundle.opret_bytes,
            carrier_opret: extracted_opret,
        });
    }

    // Verify 120-bit KoalaBear Poseidon2-16 FoldAir WHIR proof.
    let pvs_kb: Vec<Kb> = bundle
        .public_inputs
        .iter()
        .map(|&v| Kb::from_canonical_u32(v))
        .collect();
    let whir_proof: BatchProof<FcStarkConfig> = postcard::from_bytes(&bundle.fold_whir_proof_bytes)
        .map_err(|e| BundleVerifyError::WhirProofDecodeFailed(e.to_string()))?;
    verify_step_whir(StepKind::Fold, &whir_proof, &pvs_kb)
        .map_err(BundleVerifyError::WhirVerifyFailed)?;

    let verify_ms = t0.elapsed_ms();
    let key = prepared_circuit(StepKind::Fold);
    let max_cols = StepKind::Fold.main_width() + 200;
    let proven_security_bits = key
        .config
        .pcs()
        .params
        .proven_security_bits(StepKind::Fold.log_height(), max_cols);
    let bundle_bytes = bundle.to_bytes().map(|b| b.len()).unwrap_or(0);

    Ok(FoldedBundleVerifyReport {
        cur_depth: claim.cur_depth,
        total_minted: claim.total_minted,
        total_burned: claim.total_burned,
        cap: claim.cap,
        pcd_claim_digest: claim.pcd_claim_digest,
        opret_bytes: bundle.opret_bytes,
        carrier_txid: carrier_tx.txid(),
        whir_proof_bytes: bundle.fold_whir_proof_bytes.len(),
        bundle_bytes,
        proven_security_bits,
        verify_ms,
    })
}

/// Verify ONLY the Plonky3 + Poseidon2-16 `FoldAir` WHIR proof inside `bundle` (pure WHIR ms).
pub fn verify_folded_whir_only(bundle: &FoldedPcdBundle) -> Result<f64, BundleVerifyError> {
    let _ = prepared_circuit(StepKind::Fold);
    let claim = bundle.to_claim()?;
    if claim.fold_vk_root != fold_vk_root_words() {
        return Err(BundleVerifyError::WhirVerifyFailed(
            "fold_vk_root mismatch".into(),
        ));
    }
    let pvs_kb: Vec<Kb> = bundle
        .public_inputs
        .iter()
        .map(|&v| Kb::from_canonical_u32(v))
        .collect();
    let whir_proof: BatchProof<FcStarkConfig> = postcard::from_bytes(&bundle.fold_whir_proof_bytes)
        .map_err(|e| BundleVerifyError::WhirProofDecodeFailed(e.to_string()))?;
    let t0 = PerfTimer::start();
    verify_step_whir(StepKind::Fold, &whir_proof, &pvs_kb)
        .map_err(BundleVerifyError::WhirVerifyFailed)?;
    Ok(t0.elapsed_ms())
}

/// Pluggable verifier entrypoint passed to `fc_csv::verify_folded_consignment` (Task 5.4).
pub fn verify_folded_pcd_proof(
    claim: &FoldedPcdClaim,
    proof_bytes: &[u8],
) -> Result<(), String> {
    claim
        .validate_fields()
        .map_err(|e| format!("FoldedPcdClaim invalid: {e:?}"))?;
    if claim.fold_vk_root != fold_vk_root_words() {
        return Err("fold_vk_root mismatch against canonical FoldAir VK".into());
    }
    let words = claim.to_public_input_words();
    let pvs_kb: Vec<Kb> = words.iter().map(|&w| Kb::from_canonical_u32(w)).collect();
    let whir_proof: BatchProof<FcStarkConfig> = postcard::from_bytes(proof_bytes)
        .map_err(|e| format!("decode FoldAir WHIR proof failed: {e}"))?;
    verify_step_whir(StepKind::Fold, &whir_proof, &pvs_kb)
}

/// Pluggable hop verifier passed to `fc_csv::verify_proof_chain_consignment` (Task R-01).
///
/// Deserializes `ProofBundle::from_bytes(&hop.proof_bundle_bytes)`, runs full
/// `verify_proof_bundle` (120-bit KoalaBear Poseidon2-16 WHIR + Zcash NU8 v7 PQ Bonsai carrier +
/// 32-byte `OP_RETURN` bijection), and enforces exact binding of:
/// - `bundle.step_kind` <-> `hop.step_kind_tag` (`1 = Mint`, `2 = Transfer`, `3 = Policy`),
/// - `bundle.public_inputs[0..8]` <-> `bytes32_to_digest_lossy(&hop.asset_id)`,
/// - `bundle.opret_bytes == hop.opret_root`, and
/// - Zcash NU8 v7 carrier `txid == hop.carrier_txid`.
pub fn verify_proof_chain_hop_whir(hop: &ProofChainHop) -> Result<(), String> {
    let expected_kind = match hop.step_kind_tag {
        PROOF_CHAIN_STEP_MINT => StepKind::Mint,
        PROOF_CHAIN_STEP_TRANSFER => StepKind::Transfer,
        PROOF_CHAIN_STEP_POLICY => StepKind::Policy,
        other => {
            return Err(format!(
                "invalid ProofChainHop step_kind_tag {other} (expected 1=Mint, 2=Transfer, 3=Policy)"
            ));
        }
    };

    let bundle = ProofBundle::from_bytes(&hop.proof_bundle_bytes)
        .map_err(|e| format!("ProofBundle::from_bytes failed: {e:?}"))?;

    if bundle.step_kind != expected_kind {
        return Err(format!(
            "ProofChainHop step_kind mismatch: hop tag={} ({expected_kind:?}), bundle={:?}",
            hop.step_kind_tag, bundle.step_kind
        ));
    }

    let expected_asset = kb8_to_words(&bytes32_to_digest_lossy(&hop.asset_id));
    if bundle.public_inputs.len() < 8 || bundle.public_inputs[0..8] != expected_asset {
        return Err("ProofBundle public_inputs[0..8] asset_id mismatch with ProofChainHop".into());
    }

    if bundle.opret_bytes != hop.opret_root {
        return Err("ProofBundle opret_bytes mismatch with ProofChainHop::opret_root".into());
    }

    let rep = verify_proof_bundle(&bundle)
        .map_err(|e| format!("verify_proof_bundle failed: {e:?}"))?;

    if rep.opret_bytes != hop.opret_root {
        return Err("verified opret_bytes mismatch with ProofChainHop::opret_root".into());
    }
    if rep.carrier_txid != hop.carrier_txid {
        return Err("verified carrier_txid mismatch with ProofChainHop::carrier_txid".into());
    }

    Ok(())
}

// ============================================================================
// Adversarial Tampering Constructors for `FoldedPcdBundle` (Task 5.3)
// ============================================================================

/// Flip a single bit inside `fold_whir_proof_bytes`.
pub fn tamper_folded_corrupt_proof(bundle: &FoldedPcdBundle) -> FoldedPcdBundle {
    let mut bad = bundle.clone();
    let mid = bad.fold_whir_proof_bytes.len() / 2;
    bad.fold_whir_proof_bytes[mid] ^= 0x01;
    bad
}

/// Swap/alter `pcd_claim_digest` (`public_inputs[16..24]`).
pub fn tamper_folded_swap_claim_digest(bundle: &FoldedPcdBundle) -> FoldedPcdBundle {
    let mut bad = bundle.clone();
    bad.public_inputs[FOLD_PUB_PCD_CLAIM_DIGEST] =
        (bad.public_inputs[FOLD_PUB_PCD_CLAIM_DIGEST] + 1) % KOALABEAR_P;
    bad
}

/// Swap `cur_opret_root` (`public_inputs[8..16]`) AND re-pack `opret_bytes` + signed PQ Bonsai
/// carrier tx so the Zcash carrier layer matches while `FoldAir` WHIR cryptographically rejects!
pub fn tamper_folded_swap_opret_root(bundle: &FoldedPcdBundle) -> FoldedPcdBundle {
    let mut bad = bundle.clone();
    bad.public_inputs[FOLD_PUB_OPRET_ROOT] =
        (bad.public_inputs[FOLD_PUB_OPRET_ROOT] + 1) % KOALABEAR_P;
    let mut limbs = [0u32; 8];
    limbs.copy_from_slice(&bad.public_inputs[FOLD_PUB_OPRET_ROOT..FOLD_PUB_OPRET_ROOT + 8]);
    let new_opret = pack_koala_root(&KoalaRoot { limbs }).expect("canonical tampered opret");
    bad.opret_bytes = new_opret;
    let prevout = ZcashOutpoint {
        txid: mk_hash32(b"tamper-folded-opret-utxo", 777),
        vout: 0,
    };
    let tx = build_bonsai_carrier_tx(
        prevout,
        500_000,
        mk_hash32(b"tamper-folded-sk", 777),
        derive_bonsai_pubkey(&mk_hash32(b"tamper-folded-sk-next", 778)),
        2_600_000,
        new_opret,
    )
    .expect("build tampered carrier tx");
    bad.carrier_tx_wire = tx.to_wire_bytes();
    bad
}

/// Attach a Legacy ECDSA carrier to an otherwise valid `FoldedPcdBundle`.
pub fn tamper_folded_legacy_ecdsa_carrier(bundle: &FoldedPcdBundle) -> FoldedPcdBundle {
    let mut bad = bundle.clone();
    let legacy_tx = Nu8V7WireTx {
        consensus_branch_id: NU8_CONSENSUS_BRANCH_ID,
        lock_time: 0,
        expiry_height: 2_600_500,
        inputs: vec![Nu8TxIn {
            prevout: ZcashOutpoint {
                txid: mk_hash32(b"legacy-ecdsa-fold", 88),
                vout: 0,
            },
            sequence: FINAL_SEQUENCE,
            auth: Nu8InputAuth::LegacyEcdsa {
                script_sig: vec![0x30, 0x45, 0x02, 0x21, 0x01],
            },
        }],
        outputs: vec![
            Nu8TxOut::LegacyP2pkh {
                value_zat: 490_000,
                pkh: [0x22u8; 20],
            },
            Nu8TxOut::OpReturn {
                data: bundle.opret_bytes.to_vec(),
            },
        ],
    };
    bad.carrier_tx_wire = legacy_tx.to_wire_bytes();
    bad
}

// ============================================================================
// Recursive Linear Chain & 8-Hop Merged DAG Builders (Task 5.3 Benchmarks)
// ============================================================================

/// Summary metrics for recursive DAG folding benchmarks.
#[derive(Clone, Debug)]
pub struct DagFoldBenchStats {
    pub label: String,
    pub total_hops: usize,
    pub cur_depth: u64,
    pub total_minted: u64,
    pub total_burned: u64,
    pub total_prove_ms: f64,
    pub avg_hop_prove_ms: f64,
    pub final_fold_prove_ms: f64,
    pub whir_proof_bytes: usize,
    pub bundle_bytes: usize,
    pub whir_verify_ms: f64,
    pub full_verify_ms: f64,
    pub proven_security_bits: f64,
}

fn make_chain_utxo_and_seal(tag: &[u8], idx: u32) -> (ZcashOutpoint, [Kb; 4], [Kb; 8]) {
    let utxo = ZcashOutpoint {
        txid: mk_hash32(tag, idx),
        vout: idx % 4,
    };
    let blinding = mk_blinding(1000 + idx);
    let seal = poseidon2_seal(
        bytes32_to_digest_lossy(&utxo.txid),
        u32_to_u16_limbs(utxo.vout),
        blinding,
    );
    (utxo, blinding, seal)
}

/// Build and fold a real causal linear chain of `hops` steps (`hops >= 1`):
/// - Hop 0: `MintAir` -> `FoldAir` (0-child genesis)
/// - Hops `1..hops`: `TransferAir` spending prior note -> `FoldAir` (1-child linear hop)
/// Discards all intermediate proofs so the output `FoldedPcdBundle` is constant-size!
pub fn build_and_prove_linear_chain(
    hops: usize,
) -> Result<(FoldedPcdBundle, DagFoldBenchStats), String> {
    if hops == 0 {
        return Err("linear chain requires hops >= 1".into());
    }
    // Pre-initialize all circuit keys before timing proof generation.
    let _ = prepared_circuit(StepKind::Mint);
    let _ = prepared_circuit(StepKind::Transfer);
    let _ = prepared_circuit(StepKind::Fold);

    let asset_id = bytes32_to_digest_lossy(&mk_hash32(b"fc-fold-linear-asset", 1));
    let cap: u64 = 100_000_000_000;
    let t_all = PerfTimer::start();

    // Hop 0: MintAir genesis
    let (issuer_utxo, issuer_blinding, _) = make_chain_utxo_and_seal(b"lin-issuer", 0);
    let (mut cur_utxo, mut cur_blinding, cur_seal) =
        make_chain_utxo_and_seal(b"lin-hop", 1);
    let mut cur_nonce = mk_nonce(1);
    let mut cur_amount: u64 = 50_000_000_000;
    let next_issuer_seal = make_chain_utxo_and_seal(b"lin-issuer-next", 1).2;

    let mint_w = MintWitness {
        asset_id,
        cap,
        old_total_minted: 0,
        mint_amount: cur_amount,
        old_nonce: 0,
        old_carrier_txid: bytes32_to_digest_lossy(&issuer_utxo.txid),
        old_carrier_vout: issuer_utxo.vout,
        old_carrier_blinding: issuer_blinding,
        new_carrier_seal: next_issuer_seal,
        out_owner_seal: cur_seal,
        out_nonce: cur_nonce,
    };
    let mint_inst = MintAir::build_trace(&mint_w).map_err(|e| e.to_string())?;
    let mint_carrier = build_bonsai_carrier_tx(
        issuer_utxo,
        500_000,
        mk_hash32(b"lin-carrier-sk", 0),
        derive_bonsai_pubkey(&mk_hash32(b"lin-carrier-pk", 0)),
        2_700_000,
        mint_inst.opret_bytes,
    )
    .map_err(|e| format!("carrier build: {e:?}"))?;

    let (mut cur_bundle, mut last_timing) = fold_pcd_step(
        None,
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Mint,
            step_trace: &mint_inst.trace,
            step_public_values: &mint_inst.public_values,
            step_opret_bytes: mint_inst.opret_bytes,
            step_minted: cur_amount,
            step_burned: 0,
            carrier_tx: &mint_carrier,
        },
    )?;

    // Hops 1..hops: causal 1-in/1-out (+ burn) TransferAir linear chain
    for hop in 1..hops {
        let burn_amt = 100_000_000u64;
        let next_amount = cur_amount - burn_amt;
        let (next_utxo, next_blinding, next_seal) =
            make_chain_utxo_and_seal(b"lin-hop", (hop + 1) as u32);
        let next_nonce = mk_nonce(1 + hop as u32);

        let tw = TransferWitness {
            asset_id,
            in0: TransferInputNote {
                amount: cur_amount,
                txid: bytes32_to_digest_lossy(&cur_utxo.txid),
                vout: cur_utxo.vout,
                blinding: cur_blinding,
                nonce: cur_nonce,
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: next_amount,
                owner_seal: next_seal,
                nonce: next_nonce,
            }),
            out1: None,
            burn: burn_amt,
        };
        let t_inst = TransferAir::build_trace(&tw).map_err(|e| e.to_string())?;
        let carrier = build_bonsai_carrier_tx(
            cur_utxo,
            500_000,
            mk_hash32(b"lin-carrier-sk", hop as u32),
            derive_bonsai_pubkey(&mk_hash32(b"lin-carrier-pk", hop as u32)),
            2_700_000 + hop as u32,
            t_inst.opret_bytes,
        )
        .map_err(|e| format!("carrier build: {e:?}"))?;

        let (next_bundle, timing) = fold_pcd_step(
            Some(&cur_bundle),
            None,
            &FoldStepInput {
                asset_id,
                cap,
                step_kind: StepKind::Transfer,
                step_trace: &t_inst.trace,
                step_public_values: &t_inst.public_values,
                step_opret_bytes: t_inst.opret_bytes,
                step_minted: 0,
                step_burned: burn_amt,
                carrier_tx: &carrier,
            },
        )?;
        // Explicitly drop old bundle so only the latest constant-size FoldedPcdBundle remains!
        cur_bundle = next_bundle;
        last_timing = timing;
        cur_utxo = next_utxo;
        cur_blinding = next_blinding;
        cur_nonce = next_nonce;
        cur_amount = next_amount;
    }

    let total_prove_ms = t_all.elapsed_ms();

    // Warmup + average pure WHIR verify & full verify across 5 runs.
    let _ = verify_folded_whir_only(&cur_bundle).map_err(|e| format!("{e:?}"))?;
    let mut sum_whir_v = 0.0;
    let mut sum_full_v = 0.0;
    let mut sec_bits = 0.0;
    let mut rep_depth = 0;
    let mut rep_minted = 0;
    let mut rep_burned = 0;
    let mut bundle_bytes = 0;
    for _ in 0..5 {
        sum_whir_v += verify_folded_whir_only(&cur_bundle).map_err(|e| format!("{e:?}"))?;
        let rep = verify_folded_bundle(&cur_bundle).map_err(|e| format!("{e:?}"))?;
        sum_full_v += rep.verify_ms;
        sec_bits = rep.proven_security_bits;
        rep_depth = rep.cur_depth;
        rep_minted = rep.total_minted;
        rep_burned = rep.total_burned;
        bundle_bytes = rep.bundle_bytes;
    }

    let stats = DagFoldBenchStats {
        label: format!("Linear {hops}-hop"),
        total_hops: hops,
        cur_depth: rep_depth,
        total_minted: rep_minted,
        total_burned: rep_burned,
        total_prove_ms,
        avg_hop_prove_ms: total_prove_ms / (hops as f64),
        final_fold_prove_ms: last_timing.fold_prove_ms,
        whir_proof_bytes: cur_bundle.fold_whir_proof_bytes.len(),
        bundle_bytes,
        whir_verify_ms: sum_whir_v / 5.0,
        full_verify_ms: sum_full_v / 5.0,
        proven_security_bits: sec_bits,
    };
    Ok((cur_bundle, stats))
}

/// Build and fold an **8-hop merged binary DAG** (8 real steps across 3 branches + 2 binary
/// 2-to-1 merges, using `MintAir`, `TransferAir`, and `PolicyAir`):
/// - Branch A: Mint A0 (0-child, depth 1) -> Transfer A1 (1-child, depth 2)
/// - Branch B: Mint B0 (0-child, depth 1) -> Policy Vesting B1 (1-child, depth 2)
/// - Merge 1:  Transfer M1 spending A1 + B1 (2-child merge, depth 3)
/// - Branch C: Mint C0 (0-child, depth 1) -> Policy HTLC C1 (1-child, depth 2)
/// - Merge 2:  Transfer M2 spending M1 + C1 + burn (2-child merge, depth 4, 8 total hops!)
pub fn build_and_prove_merged_dag_8hop() -> Result<(FoldedPcdBundle, DagFoldBenchStats), String> {
    let _ = prepared_circuit(StepKind::Mint);
    let _ = prepared_circuit(StepKind::Transfer);
    let _ = prepared_circuit(StepKind::Policy);
    let _ = prepared_circuit(StepKind::Fold);

    let asset_id = bytes32_to_digest_lossy(&mk_hash32(b"fc-fold-dag8-asset", 1));
    let cap: u64 = 50_000_000_000;
    let t_all = PerfTimer::start();

    let mk_carrier = |idx: u32, utxo: ZcashOutpoint, opret: Hash32| -> Result<Nu8V7WireTx, String> {
        build_bonsai_carrier_tx(
            utxo,
            500_000,
            mk_hash32(b"dag8-carrier-sk", idx),
            derive_bonsai_pubkey(&mk_hash32(b"dag8-carrier-pk", idx)),
            2_800_000 + idx,
            opret,
        )
        .map_err(|e| format!("dag8 carrier: {e:?}"))
    };

    // --- Step 1 (Branch A, hop 1): Mint A0 (6B) -> 0-child fold (depth=1) ---
    let (iss_a, iss_a_bl, _) = make_chain_utxo_and_seal(b"dag8-iss-a", 1);
    let (a0_utxo, a0_bl, a0_seal) = make_chain_utxo_and_seal(b"dag8-a0", 2);
    let a0_nonce = mk_nonce(10);
    let a0_inst = MintAir::build_trace(&MintWitness {
        asset_id,
        cap,
        old_total_minted: 0,
        mint_amount: 6_000_000_000,
        old_nonce: 0,
        old_carrier_txid: bytes32_to_digest_lossy(&iss_a.txid),
        old_carrier_vout: iss_a.vout,
        old_carrier_blinding: iss_a_bl,
        new_carrier_seal: make_chain_utxo_and_seal(b"dag8-iss-a-next", 3).2,
        out_owner_seal: a0_seal,
        out_nonce: a0_nonce,
    })
    .map_err(|e| e.to_string())?;
    let (f_a0, _) = fold_pcd_step(
        None,
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Mint,
            step_trace: &a0_inst.trace,
            step_public_values: &a0_inst.public_values,
            step_opret_bytes: a0_inst.opret_bytes,
            step_minted: 6_000_000_000,
            step_burned: 0,
            carrier_tx: &mk_carrier(1, iss_a, a0_inst.opret_bytes)?,
        },
    )?;

    // --- Step 2 (Branch A, hop 2): Transfer A1 (6B -> 5.5B + 0.5B burn) -> 1-child fold (depth=2) ---
    let (a1_utxo, a1_bl, a1_seal) = make_chain_utxo_and_seal(b"dag8-a1", 4);
    let a1_nonce = mk_nonce(11);
    let a1_inst = TransferAir::build_trace(&TransferWitness {
        asset_id,
        in0: TransferInputNote {
            amount: 6_000_000_000,
            txid: bytes32_to_digest_lossy(&a0_utxo.txid),
            vout: a0_utxo.vout,
            blinding: a0_bl,
            nonce: a0_nonce,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 5_500_000_000,
            owner_seal: a1_seal,
            nonce: a1_nonce,
        }),
        out1: None,
        burn: 500_000_000,
    })
    .map_err(|e| e.to_string())?;
    let (f_a1, _) = fold_pcd_step(
        Some(&f_a0),
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Transfer,
            step_trace: &a1_inst.trace,
            step_public_values: &a1_inst.public_values,
            step_opret_bytes: a1_inst.opret_bytes,
            step_minted: 0,
            step_burned: 500_000_000,
            carrier_tx: &mk_carrier(2, a0_utxo, a1_inst.opret_bytes)?,
        },
    )?;
    drop(f_a0);

    // --- Step 3 (Branch B, hop 3): Mint B0 (8B) -> 0-child fold (depth=1) ---
    let (iss_b, iss_b_bl, _) = make_chain_utxo_and_seal(b"dag8-iss-b", 5);
    let (b0_utxo, b0_bl, b0_seal) = make_chain_utxo_and_seal(b"dag8-b0", 6);
    let b0_nonce = mk_nonce(20);
    let b0_inst = MintAir::build_trace(&MintWitness {
        asset_id,
        cap,
        old_total_minted: 6_000_000_000,
        mint_amount: 8_000_000_000,
        old_nonce: 1,
        old_carrier_txid: bytes32_to_digest_lossy(&iss_b.txid),
        old_carrier_vout: iss_b.vout,
        old_carrier_blinding: iss_b_bl,
        new_carrier_seal: make_chain_utxo_and_seal(b"dag8-iss-b-next", 7).2,
        out_owner_seal: b0_seal,
        out_nonce: b0_nonce,
    })
    .map_err(|e| e.to_string())?;
    let (f_b0, _) = fold_pcd_step(
        None,
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Mint,
            step_trace: &b0_inst.trace,
            step_public_values: &b0_inst.public_values,
            step_opret_bytes: b0_inst.opret_bytes,
            step_minted: 8_000_000_000,
            step_burned: 0,
            carrier_tx: &mk_carrier(3, iss_b, b0_inst.opret_bytes)?,
        },
    )?;

    // --- Step 4 (Branch B, hop 4): Policy Vesting B1 (8B -> 6B locked + 2B unlocked) -> 1-child fold (depth=2) ---
    let (b1_utxo, b1_bl, b1_seal) = make_chain_utxo_and_seal(b"dag8-b1", 8);
    let b1_nonce = mk_nonce(21);
    let b1_inst = PolicyAir::build_trace(&PolicyWitness {
        asset_id,
        block_height: 1250,
        in0: TransferInputNote {
            amount: 8_000_000_000,
            txid: bytes32_to_digest_lossy(&b0_utxo.txid),
            vout: b0_utxo.vout,
            blinding: b0_bl,
            nonce: b0_nonce,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 6_000_000_000,
            owner_seal: make_chain_utxo_and_seal(b"dag8-b1-locked", 9).2,
            nonce: mk_nonce(22),
        }),
        out1: Some(TransferOutputNote {
            amount: 2_000_000_000,
            owner_seal: b1_seal,
            nonce: b1_nonce,
        }),
        burn: 0,
        policy: PolicyModeWitness::Vesting {
            grant_id: bytes32_to_digest_lossy(&mk_hash32(b"dag8-vesting-grant", 1)),
            cliff_height: 1000,
            end_height: 2000,
        },
    })
    .map_err(|e| e.to_string())?;
    let (f_b1, _) = fold_pcd_step(
        Some(&f_b0),
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Policy,
            step_trace: &b1_inst.trace,
            step_public_values: &b1_inst.public_values,
            step_opret_bytes: b1_inst.opret_bytes,
            step_minted: 0,
            step_burned: 0,
            carrier_tx: &mk_carrier(4, b0_utxo, b1_inst.opret_bytes)?,
        },
    )?;
    drop(f_b0);

    // --- Step 5 (Merge 1, hop 5): 2-in Transfer M1 (5.5B + 2B -> 7B + 0.5B burn) -> 2-child fold (f_a1, f_b1) (depth=3) ---
    let (m1_utxo, m1_bl, m1_seal) = make_chain_utxo_and_seal(b"dag8-m1", 10);
    let m1_nonce = mk_nonce(30);
    let m1_inst = TransferAir::build_trace(&TransferWitness {
        asset_id,
        in0: TransferInputNote {
            amount: 5_500_000_000,
            txid: bytes32_to_digest_lossy(&a1_utxo.txid),
            vout: a1_utxo.vout,
            blinding: a1_bl,
            nonce: a1_nonce,
        },
        in1: Some(TransferInputNote {
            amount: 2_000_000_000,
            txid: bytes32_to_digest_lossy(&b1_utxo.txid),
            vout: b1_utxo.vout,
            blinding: b1_bl,
            nonce: b1_nonce,
        }),
        out0: Some(TransferOutputNote {
            amount: 7_000_000_000,
            owner_seal: m1_seal,
            nonce: m1_nonce,
        }),
        out1: None,
        burn: 500_000_000,
    })
    .map_err(|e| e.to_string())?;
    let (f_m1, _) = fold_pcd_step(
        Some(&f_a1),
        Some(&f_b1),
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Transfer,
            step_trace: &m1_inst.trace,
            step_public_values: &m1_inst.public_values,
            step_opret_bytes: m1_inst.opret_bytes,
            step_minted: 0,
            step_burned: 500_000_000,
            carrier_tx: &mk_carrier(5, a1_utxo, m1_inst.opret_bytes)?,
        },
    )?;
    drop(f_a1);
    drop(f_b1);

    // --- Step 6 (Branch C, hop 6): Mint C0 (4B) -> 0-child fold (depth=1) ---
    let (iss_c, iss_c_bl, _) = make_chain_utxo_and_seal(b"dag8-iss-c", 11);
    let (c0_utxo, c0_bl, c0_seal) = make_chain_utxo_and_seal(b"dag8-c0", 12);
    let c0_nonce = mk_nonce(40);
    let c0_inst = MintAir::build_trace(&MintWitness {
        asset_id,
        cap,
        old_total_minted: 14_000_000_000,
        mint_amount: 4_000_000_000,
        old_nonce: 2,
        old_carrier_txid: bytes32_to_digest_lossy(&iss_c.txid),
        old_carrier_vout: iss_c.vout,
        old_carrier_blinding: iss_c_bl,
        new_carrier_seal: make_chain_utxo_and_seal(b"dag8-iss-c-next", 13).2,
        out_owner_seal: c0_seal,
        out_nonce: c0_nonce,
    })
    .map_err(|e| e.to_string())?;
    let (f_c0, _) = fold_pcd_step(
        None,
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Mint,
            step_trace: &c0_inst.trace,
            step_public_values: &c0_inst.public_values,
            step_opret_bytes: c0_inst.opret_bytes,
            step_minted: 4_000_000_000,
            step_burned: 0,
            carrier_tx: &mk_carrier(6, iss_c, c0_inst.opret_bytes)?,
        },
    )?;

    // --- Step 7 (Branch C, hop 7): Policy HTLC C1 (4B claim) -> 1-child fold (depth=2) ---
    let (c1_utxo, c1_bl, c1_seal) = make_chain_utxo_and_seal(b"dag8-c1", 14);
    let c1_nonce = mk_nonce(41);
    let preimage = bytes32_to_digest_lossy(&mk_hash32(b"dag8-htlc-preimage", 1));
    let hashlock = poseidon2_htlc_preimage(preimage);
    let c1_inst = PolicyAir::build_trace(&PolicyWitness {
        asset_id,
        block_height: 500,
        in0: TransferInputNote {
            amount: 4_000_000_000,
            txid: bytes32_to_digest_lossy(&c0_utxo.txid),
            vout: c0_utxo.vout,
            blinding: c0_bl,
            nonce: c0_nonce,
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: 4_000_000_000,
            owner_seal: c1_seal,
            nonce: c1_nonce,
        }),
        out1: None,
        burn: 0,
        policy: PolicyModeWitness::Htlc {
            hashlock,
            timeout_height: 1000,
            claim_preimage: Some(preimage),
        },
    })
    .map_err(|e| e.to_string())?;
    let (f_c1, _) = fold_pcd_step(
        Some(&f_c0),
        None,
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Policy,
            step_trace: &c1_inst.trace,
            step_public_values: &c1_inst.public_values,
            step_opret_bytes: c1_inst.opret_bytes,
            step_minted: 0,
            step_burned: 0,
            carrier_tx: &mk_carrier(7, c0_utxo, c1_inst.opret_bytes)?,
        },
    )?;
    drop(f_c0);

    // --- Step 8 (Final Merge 2, hop 8): 2-in Transfer M2 (7B + 4B -> 10B + 1B burn) -> 2-child fold (f_m1, f_c1) (depth=4) ---
    let final_seal = make_chain_utxo_and_seal(b"dag8-final", 15).2;
    let m2_inst = TransferAir::build_trace(&TransferWitness {
        asset_id,
        in0: TransferInputNote {
            amount: 7_000_000_000,
            txid: bytes32_to_digest_lossy(&m1_utxo.txid),
            vout: m1_utxo.vout,
            blinding: m1_bl,
            nonce: m1_nonce,
        },
        in1: Some(TransferInputNote {
            amount: 4_000_000_000,
            txid: bytes32_to_digest_lossy(&c1_utxo.txid),
            vout: c1_utxo.vout,
            blinding: c1_bl,
            nonce: c1_nonce,
        }),
        out0: Some(TransferOutputNote {
            amount: 10_000_000_000,
            owner_seal: final_seal,
            nonce: mk_nonce(50),
        }),
        out1: None,
        burn: 1_000_000_000,
    })
    .map_err(|e| e.to_string())?;
    let (final_bundle, final_timing) = fold_pcd_step(
        Some(&f_m1),
        Some(&f_c1),
        &FoldStepInput {
            asset_id,
            cap,
            step_kind: StepKind::Transfer,
            step_trace: &m2_inst.trace,
            step_public_values: &m2_inst.public_values,
            step_opret_bytes: m2_inst.opret_bytes,
            step_minted: 0,
            step_burned: 1_000_000_000,
            carrier_tx: &mk_carrier(8, m1_utxo, m2_inst.opret_bytes)?,
        },
    )?;
    drop(f_m1);
    drop(f_c1);

    let total_prove_ms = t_all.elapsed_ms();

    let _ = verify_folded_whir_only(&final_bundle).map_err(|e| format!("{e:?}"))?;
    let mut sum_whir_v = 0.0;
    let mut sum_full_v = 0.0;
    let mut sec_bits = 0.0;
    let mut rep_depth = 0;
    let mut rep_minted = 0;
    let mut rep_burned = 0;
    let mut bundle_bytes = 0;
    for _ in 0..5 {
        sum_whir_v += verify_folded_whir_only(&final_bundle).map_err(|e| format!("{e:?}"))?;
        let rep = verify_folded_bundle(&final_bundle).map_err(|e| format!("{e:?}"))?;
        sum_full_v += rep.verify_ms;
        sec_bits = rep.proven_security_bits;
        rep_depth = rep.cur_depth;
        rep_minted = rep.total_minted;
        rep_burned = rep.total_burned;
        bundle_bytes = rep.bundle_bytes;
    }

    let stats = DagFoldBenchStats {
        label: "Merged 8-hop DAG (2-to-1)".into(),
        total_hops: 8,
        cur_depth: rep_depth,
        total_minted: rep_minted,
        total_burned: rep_burned,
        total_prove_ms,
        avg_hop_prove_ms: total_prove_ms / 8.0,
        final_fold_prove_ms: final_timing.fold_prove_ms,
        whir_proof_bytes: final_bundle.fold_whir_proof_bytes.len(),
        bundle_bytes,
        whir_verify_ms: sum_whir_v / 5.0,
        full_verify_ms: sum_full_v / 5.0,
        proven_security_bits: sec_bits,
    };
    Ok((final_bundle, stats))
}
