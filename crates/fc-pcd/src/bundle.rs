//! Portable `ProofBundle` wire format, Zcash NU8 v7 PQ Bonsai + opaque 32-byte
//! `OP_RETURN` binding (`fc_boundary::pack_koala_root` / `extract_unique_opret`),
//! end-to-end shielded `mint -> transfer -> burn` (+ `PolicyAir`) builders, and
//! deterministic adversarial tampering helpers.

use std::time::Instant;

use fc_air::{
    Kb, MintAir, MintInstance, MintWitness, PolicyAir, PolicyInstance, PolicyModeWitness,
    PolicyWitness, TraceMatrix, TransferAir, TransferInputNote, TransferInstance,
    TransferOutputNote, TransferWitness, bytes32_to_digest_lossy, poseidon2_htlc_preimage,
    poseidon2_note, poseidon2_seal, u32_to_u16_limbs, u64_to_u16_limbs,
};
use fc_boundary::{
    CoinKind, Hash32, KOALABEAR_P, KoalaRoot, ZcashOutpoint, extract_unique_opret, pack_koala_root,
    pure_hash, unpack_koala_root, valid_carrier_output,
};
use fc_zcash::{
    FINAL_SEQUENCE, NU8_CONSENSUS_BRANCH_ID, Nu8InputAuth, Nu8TxIn, Nu8TxOut, Nu8V7TxBuilder,
    Nu8V7WireTx, ZcashError, derive_bonsai_pubkey,
};
use p3_batch_stark::{BatchProof, StarkGenericConfig};
use serde::{Deserialize, Serialize};

use crate::air_adapter::{
    FcStarkConfig, StepKind, prepared_circuit, prove_step_whir, verify_step_whir,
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
    let t0 = Instant::now();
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

    let verify_ms = t0.elapsed().as_secs_f64() * 1000.0;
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
    let t0 = Instant::now();
    verify_step_whir(bundle.step_kind, &whir_proof, &pvs_kb)
        .map_err(BundleVerifyError::WhirVerifyFailed)?;
    Ok(t0.elapsed().as_secs_f64() * 1000.0)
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
    };
    bad
}
