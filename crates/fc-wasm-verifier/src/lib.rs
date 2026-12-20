//! Standalone `wasm32-unknown-unknown` (and C-ABI) verifier for `formal_cash` Path 2:
//! verifies 120-bit Post-Quantum KoalaBear Poseidon2-16 WHIR proofs (`ProofBundle` and
//! recursive constant-size `FoldedPcdBundle`) and Zcash NU8 v7 PQ Bonsai `OP_RETURN` bindings
//! in browser / light-client WebAssembly environments (`rayon` disabled).

use core::ptr::NonNull;

use fc_boundary::{
    CoinKind, Hash32, ZcashOutputKind, extract_unique_opret, pack_koala_root, unpack_koala_root,
    valid_carrier_output,
};
use fc_pcd::{
    BundleVerifyError, BundleVerifyReport, FoldedBundleVerifyReport, FoldedPcdBundle, ProofBundle,
    verify_folded_bundle, verify_proof_bundle,
};
use fc_zcash::Nu8V7WireTx;

/// Return code: cryptographic proof + Zcash NU8 v7 PQ Bonsai carrier verified (>= 120-bit PQ).
pub const FC_WASM_VERIFY_OK: i32 = 1;
/// Return code: proof, public claim, or Zcash carrier failed verification.
pub const FC_WASM_VERIFY_INVALID: i32 = 0;
/// Return code: null pointer or malformed FFI buffer argument.
pub const FC_WASM_ERR_BAD_ARG: i32 = -1;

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

#[cfg(test)]
mod tests {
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
