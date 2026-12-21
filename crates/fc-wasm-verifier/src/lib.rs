//! Standalone `wasm32-unknown-unknown` (and C-ABI) verifier for `formal_cash` Path 2:
//! verifies 120-bit Post-Quantum KoalaBear Poseidon2-16 WHIR proofs (`ProofBundle` and
//! recursive constant-size `FoldedPcdBundle`) and Zcash NU8 v7 PQ Bonsai `OP_RETURN` bindings
//! in browser / light-client WebAssembly environments (`rayon` disabled).

use core::ptr::NonNull;
use std::cell::RefCell;

use fc_air::{
    Kb, MintAir, MintWitness, PolicyAir, PolicyModeWitness, PolicyWitness, TransferAir,
    TransferInputNote, TransferOutputNote, TransferWitness, bytes32_to_digest_lossy,
    poseidon2_htlc_preimage, poseidon2_seal, u32_to_u16_limbs,
};
use fc_boundary::{
    CoinKind, Hash32, ZcashOutpoint, ZcashOutputKind, extract_unique_opret, pack_koala_root,
    pure_hash, unpack_koala_root, valid_carrier_output,
};
use fc_pcd::{
    BundleVerifyError, BundleVerifyReport, FoldedBundleVerifyReport, FoldedPcdBundle, ProofBundle,
    StepKind, prove_bundle_with_carrier, verify_folded_bundle, verify_proof_bundle,
};
use fc_zcash::{
    Nu8V7TxBuilder, Nu8V7WireTx, derive_bonsai_pubkey,
};

/// Return code: cryptographic proof + Zcash NU8 v7 PQ Bonsai carrier verified (>= 120-bit PQ).
pub const FC_WASM_VERIFY_OK: i32 = 1;
/// Return code: proof, public claim, or Zcash carrier failed verification.
pub const FC_WASM_VERIFY_INVALID: i32 = 0;
/// Return code: null pointer or malformed FFI buffer argument.
pub const FC_WASM_ERR_BAD_ARG: i32 = -1;

/// The WASM build lacks the native FRI registry, local chain and receiver
/// opening. Callers must require FC_WASM_VERIFY_OK for credit.
pub const FC_WASM_VERIFY_INCOMPLETE: i32 = -2;

/// Explicit FCW2 capability check. This entry point never dereferences the
/// packet or upgrades a partial check to payment acceptance.
#[no_mangle]
pub extern "C" fn fc_wasm_verify_native_v2(ptr: *const u8, len: usize) -> i32 {
    if ptr.is_null() || len == 0 {
        FC_WASM_ERR_BAD_ARG
    } else {
        FC_WASM_VERIFY_INCOMPLETE
    }
}

/// Safe Rust verifier for serialized single-hop `ProofBundle` bytes.
pub fn verify_bundle_bytes(bundle_bytes: &[u8]) -> Result<BundleVerifyReport, BundleVerifyError> {
    let bundle = ProofBundle::from_bytes(bundle_bytes)?;
    let report = verify_proof_bundle(&bundle)?;
    if report.proven_security_bits < 120.0 {
        return Err(BundleVerifyError::WhirVerifyFailed(
            "proven security below 120-bit PQ threshold".into(),
        ));
    }
    Ok(report)
}

/// Safe Rust verifier for serialized constant-size recursive `FoldedPcdBundle` bytes.
pub fn verify_folded_bundle_bytes(
    bundle_bytes: &[u8],
) -> Result<FoldedBundleVerifyReport, BundleVerifyError> {
    let bundle = FoldedPcdBundle::from_bytes(bundle_bytes)?;
    let report = verify_folded_bundle(&bundle)?;
    if report.proven_security_bits < 120.0 {
        return Err(BundleVerifyError::WhirVerifyFailed(
            "proven security below 120-bit PQ threshold".into(),
        ));
    }
    Ok(report)
}

/// Safe Rust verifier checking that `carrier_tx_wire` is a valid Zcash NU8 v7 PQ Bonsai
/// witness transaction (strictly zero `LegacyEcdsa` inputs/outputs, valid 15,600B Bonsai
/// signatures, canonical 8x31-bit KoalaBear Poseidon2 `OP_RETURN` bijection) committing
/// `expected_opret`.
pub fn verify_carrier_opret_bytes(carrier_tx_wire: &[u8], expected_opret: &[u8]) -> bool {
    if expected_opret.len() != 32 {
        return false;
    }
    let mut expected: Hash32 = [0u8; 32];
    expected.copy_from_slice(expected_opret);

    let Some(koala_root) = unpack_koala_root(&expected) else {
        return false;
    };
    if pack_koala_root(&koala_root) != Some(expected) {
        return false;
    }

    let Ok(tx) = Nu8V7WireTx::from_wire_bytes(carrier_tx_wire) else {
        return false;
    };
    if tx
        .inputs
        .iter()
        .any(|inp| inp.auth.coin_kind() == CoinKind::LegacyEcdsa)
    {
        return false;
    }
    let b_outs = tx.boundary_outputs();
    if b_outs.iter().any(|o| {
        !valid_carrier_output(o) && !matches!(o.kind, ZcashOutputKind::OpReturn { .. })
    }) {
        return false;
    }
    let Some(extracted) = extract_unique_opret(&b_outs) else {
        return false;
    };
    let Ok(validated) = tx.validate_csv_witness_tx() else {
        return false;
    };
    extracted == expected && validated == expected
}

// ============================================================================
// WebAssembly / C-ABI Exported Entrypoints
// ============================================================================

/// Allocate an exact-sized zeroed buffer of `len` bytes in WASM linear memory.
/// Caller must release non-zero buffers with `fc_wasm_free(ptr, len)`.
#[no_mangle]
pub extern "C" fn fc_wasm_alloc(len: usize) -> *mut u8 {
    if len == 0 {
        return NonNull::<u8>::dangling().as_ptr();
    }
    let boxed: Box<[u8]> = vec![0u8; len].into_boxed_slice();
    Box::into_raw(boxed) as *mut u8
}

/// Free a buffer previously allocated by `fc_wasm_alloc(len)`.
///
/// # Safety
/// If `len > 0` and `!ptr.is_null()`, `(ptr, len)` must have been allocated by `fc_wasm_alloc(len)`
/// and not yet freed.
#[no_mangle]
pub unsafe extern "C" fn fc_wasm_free(ptr: *mut u8, len: usize) {
    if ptr.is_null() || len == 0 {
        return;
    }
    let slice_ptr = core::ptr::slice_from_raw_parts_mut(ptr, len);
    drop(unsafe { Box::from_raw(slice_ptr) });
}

/// Verify a serialized `ProofBundle` (`MintAir`, `TransferAir`, or `PolicyAir` 120-bit WHIR
/// proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
///
/// Returns `1` (`FC_WASM_VERIFY_OK`), `0` (`FC_WASM_VERIFY_INVALID`), or `-1` (`FC_WASM_ERR_BAD_ARG`).
///
/// # Safety
/// If `len > 0`, `ptr` must point to `len` initialized readable bytes.
#[no_mangle]
pub unsafe extern "C" fn fc_wasm_verify_bundle(ptr: *const u8, len: usize) -> i32 {
    if len == 0 || ptr.is_null() {
        return if ptr.is_null() {
            FC_WASM_ERR_BAD_ARG
        } else {
            FC_WASM_VERIFY_INVALID
        };
    }
    let bytes = unsafe { core::slice::from_raw_parts(ptr, len) };
    match verify_bundle_bytes(bytes) {
        Ok(_) => FC_WASM_VERIFY_OK,
        Err(_) => FC_WASM_VERIFY_INVALID,
    }
}

/// Verify a serialized constant-size recursive `FoldedPcdBundle` (`FoldAir` 120-bit WHIR proof
/// + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
///
/// Returns `1` (`FC_WASM_VERIFY_OK`), `0` (`FC_WASM_VERIFY_INVALID`), or `-1` (`FC_WASM_ERR_BAD_ARG`).
///
/// # Safety
/// If `len > 0`, `ptr` must point to `len` initialized readable bytes.
#[no_mangle]
pub unsafe extern "C" fn fc_wasm_verify_folded_bundle(ptr: *const u8, len: usize) -> i32 {
    if len == 0 || ptr.is_null() {
        return if ptr.is_null() {
            FC_WASM_ERR_BAD_ARG
        } else {
            FC_WASM_VERIFY_INVALID
        };
    }
    let bytes = unsafe { core::slice::from_raw_parts(ptr, len) };
    match verify_folded_bundle_bytes(bytes) {
        Ok(_) => FC_WASM_VERIFY_OK,
        Err(_) => FC_WASM_VERIFY_INVALID,
    }
}

/// Verify a serialized Zcash NU8 v7 PQ Bonsai witness transaction against an expected 32-byte
/// packed KoalaBear Poseidon2 `OP_RETURN` root.
///
/// Returns `1` (`FC_WASM_VERIFY_OK`), `0` (`FC_WASM_VERIFY_INVALID`), or `-1` (`FC_WASM_ERR_BAD_ARG`).
///
/// # Safety
/// `tx_ptr` must point to `tx_len` readable bytes and `opret_ptr` to `opret_len` readable bytes
/// whenever non-null and non-empty.
#[no_mangle]
pub unsafe extern "C" fn fc_wasm_verify_opret(
    tx_ptr: *const u8,
    tx_len: usize,
    opret_ptr: *const u8,
    opret_len: usize,
) -> i32 {
    if tx_ptr.is_null() || opret_ptr.is_null() {
        return FC_WASM_ERR_BAD_ARG;
    }
    if tx_len == 0 || opret_len != 32 {
        return FC_WASM_VERIFY_INVALID;
    }
    let tx_bytes = unsafe { core::slice::from_raw_parts(tx_ptr, tx_len) };
    let opret_bytes = unsafe { core::slice::from_raw_parts(opret_ptr, opret_len) };
    if verify_carrier_opret_bytes(tx_bytes, opret_bytes) {
        FC_WASM_VERIFY_OK
    } else {
        FC_WASM_VERIFY_INVALID
    }
}

// ============================================================================
// WebAssembly Live Proving Entrypoints (120-bit KoalaBear Poseidon2-16 WHIR)
// ============================================================================

thread_local! {
    static LAST_PROVED_BUNDLE: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
    static LAST_PROVED_OPRET: RefCell<[u8; 32]> = const { RefCell::new([0u8; 32]) };
}

fn demo_hash32(domain: &[u8], tag: u64, sub: u64) -> Hash32 {
    let mut buf = Vec::with_capacity(domain.len() + 16);
    buf.extend_from_slice(domain);
    buf.extend_from_slice(&tag.to_le_bytes());
    buf.extend_from_slice(&sub.to_le_bytes());
    pure_hash(&buf)
}

fn demo_kb8(domain: &[u8], tag: u64, sub: u64) -> [Kb; 8] {
    bytes32_to_digest_lossy(&demo_hash32(domain, tag, sub))
}

fn demo_kb4(domain: &[u8], tag: u64, sub: u64) -> [Kb; 4] {
    let d = demo_kb8(domain, tag, sub);
    [d[0], d[1], d[2], d[3]]
}

fn demo_kb3(domain: &[u8], tag: u64, sub: u64) -> [Kb; 3] {
    let d = demo_kb8(domain, tag, sub);
    [d[0], d[1], d[2]]
}

fn build_demo_bonsai_carrier(
    prevout: ZcashOutpoint,
    seed: u64,
    expiry_height: u32,
    opret_bytes: Hash32,
) -> Result<Nu8V7WireTx, String> {
    let sk = demo_hash32(b"fc-demo-bonsai-sk", seed, 1);
    let next_pk = derive_bonsai_pubkey(&demo_hash32(b"fc-demo-bonsai-sk", seed, 2));
    Nu8V7TxBuilder::new(expiry_height)
        .add_bonsai_input(prevout, 500_000, sk)
        .add_bonsai_carrier_output(395_000, next_pk)
        .add_opaque_opret(opret_bytes)
        .build_and_sign()
        .map(|(tx, _)| tx)
        .map_err(|e| format!("{e:?}"))
}

fn store_proved_bundle(bundle: &ProofBundle) -> i32 {
    let Ok(bytes) = bundle.to_bytes() else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let len = bytes.len() as i32;
    LAST_PROVED_BUNDLE.with(|slot| *slot.borrow_mut() = bytes);
    LAST_PROVED_OPRET.with(|slot| *slot.borrow_mut() = bundle.opret_bytes);
    len
}

/// Pointer to the most recently proved `ProofBundle` bytes in WASM linear memory.
#[no_mangle]
pub extern "C" fn fc_wasm_last_proved_ptr() -> *const u8 {
    LAST_PROVED_BUNDLE.with(|slot| slot.borrow().as_ptr())
}

/// Pointer to the 32-byte packed Poseidon2 `OP_RETURN` root of the most recently proved bundle.
#[no_mangle]
pub extern "C" fn fc_wasm_last_proved_opret_ptr() -> *const u8 {
    LAST_PROVED_OPRET.with(|slot| slot.borrow().as_ptr())
}

/// Prove a real 120-bit WHIR `MintAir` `ProofBundle` for custom `(asset_tag, cap, old_total,
/// mint_amount, nonce, recipient_tag)` parameters. Returns serialized bundle byte length (> 0)
/// on success, or `-1` on invalid witness / cap overflow.
#[no_mangle]
pub extern "C" fn fc_wasm_prove_mint(
    asset_tag: u32,
    cap: u64,
    old_total: u64,
    mint_amount: u64,
    nonce: u64,
    recipient_tag: u32,
) -> i32 {
    let asset_id = demo_kb8(b"fc-demo-asset", asset_tag as u64, 0);
    let issuer_utxo = ZcashOutpoint {
        txid: demo_hash32(b"fc-demo-issuer-utxo", asset_tag as u64, nonce),
        vout: 0,
    };
    let issuer_blinding = demo_kb4(b"fc-demo-issuer-blind", asset_tag as u64, nonce);
    let next_issuer_seal = poseidon2_seal(
        demo_kb8(b"fc-demo-issuer-next", asset_tag as u64, nonce + 1),
        [Kb::ZERO, Kb::ZERO],
        demo_kb4(b"fc-demo-issuer-blind", asset_tag as u64, nonce + 1),
    );
    let recip_seal = poseidon2_seal(
        demo_kb8(b"fc-demo-recip-utxo", recipient_tag as u64, nonce),
        [Kb::ZERO, Kb::ZERO],
        demo_kb4(b"fc-demo-recip-blind", recipient_tag as u64, nonce),
    );
    let out_nonce = demo_kb3(b"fc-demo-note-nonce", asset_tag as u64, nonce);

    let witness = MintWitness {
        asset_id,
        cap,
        old_total_minted: old_total,
        mint_amount,
        old_nonce: nonce,
        old_carrier_txid: bytes32_to_digest_lossy(&issuer_utxo.txid),
        old_carrier_vout: issuer_utxo.vout,
        old_carrier_blinding: issuer_blinding,
        new_carrier_seal: next_issuer_seal,
        out_owner_seal: recip_seal,
        out_nonce,
    };
    let Ok(inst) = MintAir::build_trace(&witness) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let Ok(carrier) = build_demo_bonsai_carrier(
        issuer_utxo,
        nonce.wrapping_mul(31).wrapping_add(asset_tag as u64),
        4_800_000 + (nonce as u32),
        inst.opret_bytes,
    ) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let Ok(bundle) = prove_bundle_with_carrier(
        StepKind::Mint,
        &inst.trace,
        &inst.public_values,
        inst.opret_bytes,
        &carrier,
    ) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    store_proved_bundle(&bundle)
}

/// Prove a real 120-bit WHIR `TransferAir` `ProofBundle` for custom `(asset_tag, in_amount,
/// out_amount, change_amount, nonce, sender_tag, recipient_tag)`. Returns bundle byte length (> 0)
/// on success, or `-1` on conservation violation.
#[no_mangle]
pub extern "C" fn fc_wasm_prove_transfer(
    asset_tag: u32,
    in_amount: u64,
    out_amount: u64,
    change_amount: u64,
    nonce: u64,
    sender_tag: u32,
    recipient_tag: u32,
) -> i32 {
    let asset_id = demo_kb8(b"fc-demo-asset", asset_tag as u64, 0);
    let in_utxo = ZcashOutpoint {
        txid: demo_hash32(b"fc-demo-spend-utxo", sender_tag as u64, nonce),
        vout: 0,
    };
    let out0_seal = poseidon2_seal(
        demo_kb8(b"fc-demo-out0-utxo", recipient_tag as u64, nonce),
        [Kb::ZERO, Kb::ZERO],
        demo_kb4(b"fc-demo-out0-blind", recipient_tag as u64, nonce),
    );
    let out1 = if change_amount > 0 {
        let change_seal = poseidon2_seal(
            demo_kb8(b"fc-demo-change-utxo", sender_tag as u64, nonce + 1),
            [Kb::ONE, Kb::ZERO],
            demo_kb4(b"fc-demo-change-blind", sender_tag as u64, nonce + 1),
        );
        Some(TransferOutputNote {
            amount: change_amount,
            owner_seal: change_seal,
            nonce: demo_kb3(b"fc-demo-change-nonce", asset_tag as u64, nonce),
        })
    } else {
        None
    };

    let witness = TransferWitness {
        asset_id,
        in0: TransferInputNote {
            amount: in_amount,
            txid: bytes32_to_digest_lossy(&in_utxo.txid),
            vout: in_utxo.vout,
            blinding: demo_kb4(b"fc-demo-spend-blind", sender_tag as u64, nonce),
            nonce: demo_kb3(b"fc-demo-spend-nonce", asset_tag as u64, nonce),
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount: out_amount,
            owner_seal: out0_seal,
            nonce: demo_kb3(b"fc-demo-out0-nonce", asset_tag as u64, nonce),
        }),
        out1,
        burn: 0,
    };
    let Ok(inst) = TransferAir::build_trace(&witness) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let Ok(carrier) = build_demo_bonsai_carrier(
        in_utxo,
        nonce.wrapping_mul(37).wrapping_add(sender_tag as u64),
        4_800_000 + (nonce as u32),
        inst.opret_bytes,
    ) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let Ok(bundle) = prove_bundle_with_carrier(
        StepKind::Transfer,
        &inst.trace,
        &inst.public_values,
        inst.opret_bytes,
        &carrier,
    ) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    store_proved_bundle(&bundle)
}

/// Prove a real 120-bit WHIR `PolicyAir` `ProofBundle` (`mode = 0` for Linear Vesting lock,
/// `mode = 1` for Poseidon2 HTLC). Returns serialized bundle byte length (> 0) on success.
#[no_mangle]
pub extern "C" fn fc_wasm_prove_policy(
    asset_tag: u32,
    mode: u32,
    amount: u64,
    block_height: u64,
    cliff_or_timeout: u64,
    nonce: u64,
    recipient_tag: u32,
) -> i32 {
    let asset_id = demo_kb8(b"fc-demo-asset", asset_tag as u64, 0);
    let in_utxo = ZcashOutpoint {
        txid: demo_hash32(b"fc-demo-policy-utxo", recipient_tag as u64, nonce),
        vout: 0,
    };
    let out_seal = poseidon2_seal(
        demo_kb8(b"fc-demo-policy-out", recipient_tag as u64, nonce),
        u32_to_u16_limbs(0),
        demo_kb4(b"fc-demo-policy-blind", recipient_tag as u64, nonce),
    );
    let policy = if mode == 0 {
        PolicyModeWitness::Vesting {
            grant_id: demo_kb8(b"fc-demo-grant", asset_tag as u64, nonce),
            cliff_height: cliff_or_timeout,
            end_height: cliff_or_timeout.saturating_add(100),
        }
    } else {
        let preimage = demo_kb8(b"fc-demo-htlc-preimage", recipient_tag as u64, nonce);
        let hashlock = poseidon2_htlc_preimage(preimage);
        PolicyModeWitness::Htlc {
            hashlock,
            timeout_height: cliff_or_timeout,
            claim_preimage: Some(preimage),
        }
    };

    let witness = PolicyWitness {
        asset_id,
        block_height,
        in0: TransferInputNote {
            amount,
            txid: bytes32_to_digest_lossy(&in_utxo.txid),
            vout: in_utxo.vout,
            blinding: demo_kb4(b"fc-demo-policy-in-blind", asset_tag as u64, nonce),
            nonce: demo_kb3(b"fc-demo-policy-in-nonce", asset_tag as u64, nonce),
        },
        in1: None,
        out0: Some(TransferOutputNote {
            amount,
            owner_seal: out_seal,
            nonce: demo_kb3(b"fc-demo-policy-out-nonce", asset_tag as u64, nonce),
        }),
        out1: None,
        burn: 0,
        policy,
    };
    let Ok(inst) = PolicyAir::build_trace(&witness) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let Ok(carrier) = build_demo_bonsai_carrier(
        in_utxo,
        nonce.wrapping_mul(41).wrapping_add(recipient_tag as u64),
        4_800_000 + (nonce as u32),
        inst.opret_bytes,
    ) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    let Ok(bundle) = prove_bundle_with_carrier(
        StepKind::Policy,
        &inst.trace,
        &inst.public_values,
        inst.opret_bytes,
        &carrier,
    ) else {
        return FC_WASM_ERR_BAD_ARG;
    };
    store_proved_bundle(&bundle)
}

#[cfg(test)]
mod tests {
    #[test]
    fn native_requires_external_evidence() {
        assert_eq!(
            super::fc_wasm_verify_native_v2(b"FCW2".as_ptr(), 4),
            super::FC_WASM_VERIFY_INCOMPLETE
        );
        assert_eq!(
            super::fc_wasm_verify_native_v2(core::ptr::null(), 0),
            super::FC_WASM_ERR_BAD_ARG
        );
    }

    use super::*;
    use fc_pcd::{
        build_and_prove_merged_dag_8hop, prove_sample_bundle, tamper_corrupt_whir_proof_bit,
        tamper_folded_corrupt_proof, tamper_folded_legacy_ecdsa_carrier,
        tamper_folded_swap_claim_digest, tamper_legacy_ecdsa_carrier, tamper_wrong_carrier_opret,
    };

    /// Helper that copies `data` into WASM-allocated linear memory via `fc_wasm_alloc`,
    /// runs `f(ptr, len)`, and frees via `fc_wasm_free`.
    fn with_wasm_buf<R>(data: &[u8], f: impl FnOnce(*const u8, usize) -> R) -> R {
        let ptr = fc_wasm_alloc(data.len());
        assert!(!ptr.is_null());
        unsafe {
            if !data.is_empty() {
                core::ptr::copy_nonoverlapping(data.as_ptr(), ptr, data.len());
            }
            let res = f(ptr as *const u8, data.len());
            fc_wasm_free(ptr, data.len());
            res
        }
    }

    #[test]
    fn wasm_abi_verifies_single_hop_and_8hop_folded_bundles_and_rejects_tampers() {
        // Null pointer guards
        unsafe {
            assert_eq!(
                fc_wasm_verify_bundle(core::ptr::null(), 16),
                FC_WASM_ERR_BAD_ARG
            );
            assert_eq!(
                fc_wasm_verify_folded_bundle(core::ptr::null(), 16),
                FC_WASM_ERR_BAD_ARG
            );
            assert_eq!(
                fc_wasm_verify_opret(core::ptr::null(), 16, core::ptr::null(), 32),
                FC_WASM_ERR_BAD_ARG
            );
        }

        // 1. Single-hop TransferAir ProofBundle + OP_RETURN check
        let transfer = prove_sample_bundle("transfer").expect("prove transfer bundle");
        let transfer_bytes = transfer.to_bytes().unwrap();
        let rc = with_wasm_buf(&transfer_bytes, |p, n| unsafe {
            fc_wasm_verify_bundle(p, n)
        });
        assert_eq!(rc, FC_WASM_VERIFY_OK);

        let opret_rc = with_wasm_buf(&transfer.carrier_tx_wire, |tx_p, tx_n| {
            with_wasm_buf(&transfer.opret_bytes, |op_p, op_n| unsafe {
                fc_wasm_verify_opret(tx_p, tx_n, op_p, op_n)
            })
        });
        assert_eq!(opret_rc, FC_WASM_VERIFY_OK);

        // Tampered single-hop bundles MUST return FC_WASM_VERIFY_INVALID (0)
        for bad in [
            tamper_corrupt_whir_proof_bit(&transfer),
            tamper_wrong_carrier_opret(&transfer),
            tamper_legacy_ecdsa_carrier(&transfer),
        ] {
            let bad_bytes = bad.to_bytes().unwrap();
            let bad_rc = with_wasm_buf(&bad_bytes, |p, n| unsafe {
                fc_wasm_verify_bundle(p, n)
            });
            assert_eq!(bad_rc, FC_WASM_VERIFY_INVALID);
        }

        // Wrong OP_RETURN passed to fc_wasm_verify_opret MUST return 0
        let mut wrong_opret = transfer.opret_bytes;
        wrong_opret[0] ^= 0x01;
        let wrong_opret_rc = with_wasm_buf(&transfer.carrier_tx_wire, |tx_p, tx_n| {
            with_wasm_buf(&wrong_opret, |op_p, op_n| unsafe {
                fc_wasm_verify_opret(tx_p, tx_n, op_p, op_n)
            })
        });
        assert_eq!(wrong_opret_rc, FC_WASM_VERIFY_INVALID);

        // 2. Constant-size 8-hop merged DAG FoldedPcdBundle
        let (dag8, stats) = build_and_prove_merged_dag_8hop().expect("8-hop merged DAG");
        assert_eq!(stats.total_hops, 8);
        let dag8_bytes = dag8.to_bytes().unwrap();
        let dag_rc = with_wasm_buf(&dag8_bytes, |p, n| unsafe {
            fc_wasm_verify_folded_bundle(p, n)
        });
        assert_eq!(dag_rc, FC_WASM_VERIFY_OK);

        // Tampered 8-hop folded bundles MUST return FC_WASM_VERIFY_INVALID (0)
        for bad_fold in [
            tamper_folded_corrupt_proof(&dag8),
            tamper_folded_swap_claim_digest(&dag8),
            tamper_folded_legacy_ecdsa_carrier(&dag8),
        ] {
            let bad_bytes = bad_fold.to_bytes().unwrap();
            let bad_rc = with_wasm_buf(&bad_bytes, |p, n| unsafe {
                fc_wasm_verify_folded_bundle(p, n)
            });
            assert_eq!(bad_rc, FC_WASM_VERIFY_INVALID);
        }
    }
}
