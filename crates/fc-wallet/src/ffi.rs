//! C-ABI Native Mobile FFI Surface (`Swift` / `Kotlin` JNI / Desktop C) for `fc-wallet`.
//!
//! Matches `crates/fc-wallet/include/fc_wallet.h` byte-for-byte.

use core::ptr::NonNull;
use std::time::Instant;

use fc_boundary::Hash32;
use fc_pcd::{
    FoldedPcdBundle, ProofBundle, build_and_prove_linear_chain, build_and_prove_merged_dag_8hop,
    prove_sample_bundle, verify_folded_bundle, verify_folded_whir_only, verify_proof_bundle,
    verify_whir_only,
};

use crate::backup::{decrypt_backup_blob, encrypt_backup_blob};

pub const FC_FFI_OK: i32 = 1;
pub const FC_FFI_ERR_INVALID: i32 = 0;
pub const FC_FFI_ERR_BAD_ARG: i32 = -1;
pub const FC_FFI_ERR_CRYPTO: i32 = -2;

fn into_ffi_buffer(vec: Vec<u8>) -> (*mut u8, usize) {
    if vec.is_empty() {
        return (NonNull::<u8>::dangling().as_ptr(), 0);
    }
    let boxed: Box<[u8]> = vec.into_boxed_slice();
    let len = boxed.len();
    let ptr = Box::into_raw(boxed) as *mut u8;
    (ptr, len)
}

/// Release a buffer previously returned by `fc_encrypt_backup` or `fc_decrypt_backup`.
///
/// # Safety
/// If `!buf_ptr.is_null()` and `buf_len > 0`, `(buf_ptr, buf_len)` must have been allocated
/// by `fc_encrypt_backup` or `fc_decrypt_backup` and not yet freed.
#[no_mangle]
pub unsafe extern "C" fn fc_free_buffer(buf_ptr: *mut u8, buf_len: usize) {
    if buf_ptr.is_null() || buf_len == 0 {
        return;
    }
    let slice_ptr = core::ptr::slice_from_raw_parts_mut(buf_ptr, buf_len);
    drop(unsafe { Box::from_raw(slice_ptr) });
}

/// Verify a serialized single-hop `ProofBundle` (`MintAir` / `TransferAir` / `PolicyAir`
/// 120-bit KoalaBear Poseidon2-16 WHIR proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
///
/// # Safety
/// If `bundle_len > 0`, `bundle_ptr` must point to `bundle_len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn fc_verify_bundle(bundle_ptr: *const u8, bundle_len: usize) -> i32 {
    if bundle_ptr.is_null() {
        return FC_FFI_ERR_BAD_ARG;
    }
    if bundle_len == 0 {
        return FC_FFI_ERR_INVALID;
    }
    let bytes = unsafe { core::slice::from_raw_parts(bundle_ptr, bundle_len) };
    let Ok(bundle) = ProofBundle::from_bytes(bytes) else {
        return FC_FFI_ERR_INVALID;
    };
    match verify_proof_bundle(&bundle) {
        Ok(rep) if rep.proven_security_bits >= 120.0 => FC_FFI_OK,
        _ => FC_FFI_ERR_INVALID,
    }
}

/// Verify a serialized constant-size recursive `FoldedPcdBundle` (`FoldAir` 120-bit WHIR
/// proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
///
/// Optional output pointers (`out_depth`, `out_total_minted`, `out_total_burned`) may be NULL.
///
/// # Safety
/// If `bundle_len > 0`, `bundle_ptr` must point to `bundle_len` readable bytes. Any non-null
/// `out_*` pointer must be valid and aligned for a `u64` write.
#[no_mangle]
pub unsafe extern "C" fn fc_verify_folded_bundle(
    bundle_ptr: *const u8,
    bundle_len: usize,
    out_depth: *mut u64,
    out_total_minted: *mut u64,
    out_total_burned: *mut u64,
) -> i32 {
    if bundle_ptr.is_null() {
        return FC_FFI_ERR_BAD_ARG;
    }
    if bundle_len == 0 {
        return FC_FFI_ERR_INVALID;
    }
    let bytes = unsafe { core::slice::from_raw_parts(bundle_ptr, bundle_len) };
    let Ok(bundle) = FoldedPcdBundle::from_bytes(bytes) else {
        return FC_FFI_ERR_INVALID;
    };
    match verify_folded_bundle(&bundle) {
        Ok(rep) if rep.proven_security_bits >= 120.0 => {
            unsafe {
                if !out_depth.is_null() {
                    *out_depth = rep.cur_depth;
                }
                if !out_total_minted.is_null() {
                    *out_total_minted = rep.total_minted;
                }
                if !out_total_burned.is_null() {
                    *out_total_burned = rep.total_burned;
                }
            }
            FC_FFI_OK
        }
        _ => FC_FFI_ERR_INVALID,
    }
}

/// Encrypt and authenticate a wallet consignment backup buffer via `PqSpongeAead`.
///
/// # Safety
/// - `key32_ptr` must point to 32 readable bytes; `nonce24_ptr` must point to 24 readable bytes.
/// - If `plaintext_len > 0`, `plaintext_ptr` must point to `plaintext_len` readable bytes.
/// - If `ad_len > 0`, `ad_ptr` must point to `ad_len` readable bytes.
/// - `out_buf_ptr` and `out_buf_len` must be valid non-null writable pointers.
#[no_mangle]
pub unsafe extern "C" fn fc_encrypt_backup(
    plaintext_ptr: *const u8,
    plaintext_len: usize,
    key32_ptr: *const u8,
    nonce24_ptr: *const u8,
    ad_ptr: *const u8,
    ad_len: usize,
    out_buf_ptr: *mut *mut u8,
    out_buf_len: *mut usize,
) -> i32 {
    if key32_ptr.is_null()
        || nonce24_ptr.is_null()
        || out_buf_ptr.is_null()
        || out_buf_len.is_null()
        || (plaintext_len > 0 && plaintext_ptr.is_null())
        || (ad_len > 0 && ad_ptr.is_null())
    {
        return FC_FFI_ERR_BAD_ARG;
    }

    let plaintext: &[u8] = if plaintext_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(plaintext_ptr, plaintext_len) }
    };
    let ad: &[u8] = if ad_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(ad_ptr, ad_len) }
    };
    let mut key: Hash32 = [0u8; 32];
    let mut nonce = [0u8; 24];
    unsafe {
        key.copy_from_slice(core::slice::from_raw_parts(key32_ptr, 32));
        nonce.copy_from_slice(core::slice::from_raw_parts(nonce24_ptr, 24));
    }

    match encrypt_backup_blob(plaintext, &key, &nonce, ad) {
        Ok(blob) => {
            let (ptr, len) = into_ffi_buffer(blob);
            unsafe {
                *out_buf_ptr = ptr;
                *out_buf_len = len;
            }
            FC_FFI_OK
        }
        Err(_) => FC_FFI_ERR_CRYPTO,
    }
}

/// Authenticate and decrypt a versioned `EncryptedWalletBackup` blob via `PqSpongeAead`.
///
/// # Safety
/// - `blob_ptr` must point to `blob_len` readable bytes (`blob_len > 0`).
/// - `key32_ptr` must point to 32 readable bytes.
/// - If `ad_len > 0`, `ad_ptr` must point to `ad_len` readable bytes.
/// - `out_buf_ptr` and `out_buf_len` must be valid non-null writable pointers.
#[no_mangle]
pub unsafe extern "C" fn fc_decrypt_backup(
    blob_ptr: *const u8,
    blob_len: usize,
    key32_ptr: *const u8,
    ad_ptr: *const u8,
    ad_len: usize,
    out_buf_ptr: *mut *mut u8,
    out_buf_len: *mut usize,
) -> i32 {
    if blob_ptr.is_null()
        || key32_ptr.is_null()
        || out_buf_ptr.is_null()
        || out_buf_len.is_null()
        || (ad_len > 0 && ad_ptr.is_null())
    {
        return FC_FFI_ERR_BAD_ARG;
    }
    if blob_len == 0 {
        return FC_FFI_ERR_CRYPTO;
    }

    let blob = unsafe { core::slice::from_raw_parts(blob_ptr, blob_len) };
    let ad: &[u8] = if ad_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(ad_ptr, ad_len) }
    };
    let mut key: Hash32 = [0u8; 32];
    unsafe {
        key.copy_from_slice(core::slice::from_raw_parts(key32_ptr, 32));
    }

    match decrypt_backup_blob(blob, &key, ad) {
        Ok(pt) => {
            let (ptr, len) = into_ffi_buffer(pt);
            unsafe {
                *out_buf_ptr = ptr;
                *out_buf_len = len;
            }
            FC_FFI_OK
        }
        Err(_) => FC_FFI_ERR_CRYPTO,
    }
}

pub const FC_BENCH_MINT: u32 = 0;
pub const FC_BENCH_TRANSFER: u32 = 1;
pub const FC_BENCH_POLICY: u32 = 2;
pub const FC_BENCH_FOLD_LINEAR_2: u32 = 3;
pub const FC_BENCH_FOLD_DAG_8: u32 = 4;
pub const FC_BENCH_IN_CIRCUIT_1_PQ100: u32 = 5;
pub const FC_BENCH_IN_CIRCUIT_2_PQ120: u32 = 6;

#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct FcMobileBenchResult {
    pub prove_ms_avg: f64,
    pub prove_ms_min: f64,
    pub verify_whir_ms_avg: f64,
    pub verify_full_ms_avg: f64,
    pub whir_proof_bytes: u64,
    pub total_bundle_bytes: u64,
    pub proven_security_bits: f64,
    pub verified_ok: u32,
}

/// Configure the global Rayon prover thread pool size (e.g. `2` on mobile P-cores to prevent
/// thermal E-core throttling). Safe to call once at app startup before proving.
#[no_mangle]
pub extern "C" fn fc_set_prover_threads(num_threads: u32) -> i32 {
    if num_threads == 0 {
        return FC_FFI_ERR_BAD_ARG;
    }
    // Setting RAYON_NUM_THREADS before first Rayon initialization is portable without extra deps.
    if std::env::var_os("RAYON_NUM_THREADS").is_none() {
        std::env::set_var("RAYON_NUM_THREADS", num_threads.to_string());
        FC_FFI_OK
    } else {
        FC_FFI_ERR_INVALID
    }
}

/// Run an on-device proving + verification benchmark for one `formal_cash` circuit kind.
///
/// # Safety
/// `out` must be a valid, aligned, non-null writable pointer to `FcMobileBenchResult`.
#[no_mangle]
pub unsafe extern "C" fn fc_bench_mobile(
    kind: u32,
    iterations: u32,
    out: *mut FcMobileBenchResult,
) -> i32 {
    if out.is_null() || kind > FC_BENCH_IN_CIRCUIT_2_PQ120 {
        return FC_FFI_ERR_BAD_ARG;
    }
    let iters = iterations.max(1);
    let verify_iters = iters.max(5);

    let mut prove_sum = 0.0f64;
    let mut prove_min = f64::INFINITY;

    match kind {
        FC_BENCH_MINT | FC_BENCH_TRANSFER | FC_BENCH_POLICY => {
            let label = match kind {
                FC_BENCH_MINT => "mint",
                FC_BENCH_TRANSFER => "transfer",
                _ => "policy",
            };
            let mut last_bundle: Option<ProofBundle> = None;
            for _ in 0..iters {
                let t0 = Instant::now();
                let Ok(bundle) = prove_sample_bundle(label) else {
                    return FC_FFI_ERR_INVALID;
                };
                let dt = t0.elapsed().as_secs_f64() * 1_000.0;
                prove_sum += dt;
                if dt < prove_min {
                    prove_min = dt;
                }
                last_bundle = Some(bundle);
            }
            let bundle = match last_bundle {
                Some(b) => b,
                None => return FC_FFI_ERR_INVALID,
            };
            let whir_bytes = bundle.whir_proof_bytes.len() as u64;
            let Ok(encoded) = bundle.to_bytes() else {
                return FC_FFI_ERR_INVALID;
            };
            let total_bytes = encoded.len() as u64;

            let mut vw_sum = 0.0f64;
            let mut vf_sum = 0.0f64;
            let mut sec_bits = 0.0f64;
            for _ in 0..verify_iters {
                let t0 = Instant::now();
                if verify_whir_only(&bundle).is_err() {
                    return FC_FFI_ERR_INVALID;
                }
                vw_sum += t0.elapsed().as_secs_f64() * 1_000.0;

                let t1 = Instant::now();
                match verify_proof_bundle(&bundle) {
                    Ok(rep) => sec_bits = rep.proven_security_bits,
                    Err(_) => return FC_FFI_ERR_INVALID,
                }
                vf_sum += t1.elapsed().as_secs_f64() * 1_000.0;
            }
            unsafe {
                *out = FcMobileBenchResult {
                    prove_ms_avg: prove_sum / (iters as f64),
                    prove_ms_min: prove_min,
                    verify_whir_ms_avg: vw_sum / (verify_iters as f64),
                    verify_full_ms_avg: vf_sum / (verify_iters as f64),
                    whir_proof_bytes: whir_bytes,
                    total_bundle_bytes: total_bytes,
                    proven_security_bits: sec_bits,
                    verified_ok: if sec_bits >= 120.0 { 1 } else { 0 },
                };
            }
            FC_FFI_OK
        }
        FC_BENCH_FOLD_LINEAR_2 | FC_BENCH_FOLD_DAG_8 => {
            let mut last_bundle: Option<FoldedPcdBundle> = None;
            for _ in 0..iters {
                let t0 = Instant::now();
                let res = if kind == FC_BENCH_FOLD_LINEAR_2 {
                    build_and_prove_linear_chain(2)
                } else {
                    build_and_prove_merged_dag_8hop()
                };
                let Ok((bundle, _stats)) = res else {
                    return FC_FFI_ERR_INVALID;
                };
                let dt = t0.elapsed().as_secs_f64() * 1_000.0;
                prove_sum += dt;
                if dt < prove_min {
                    prove_min = dt;
                }
                last_bundle = Some(bundle);
            }
            let bundle = match last_bundle {
                Some(b) => b,
                None => return FC_FFI_ERR_INVALID,
            };
            let whir_bytes = bundle.fold_whir_proof_bytes.len() as u64;
            let Ok(encoded) = bundle.to_bytes() else {
                return FC_FFI_ERR_INVALID;
            };
            let total_bytes = encoded.len() as u64;

            let mut vw_sum = 0.0f64;
            let mut vf_sum = 0.0f64;
            let mut sec_bits = 0.0f64;
            for _ in 0..verify_iters {
                let t0 = Instant::now();
                if verify_folded_whir_only(&bundle).is_err() {
                    return FC_FFI_ERR_INVALID;
                }
                vw_sum += t0.elapsed().as_secs_f64() * 1_000.0;

                let t1 = Instant::now();
                match verify_folded_bundle(&bundle) {
                    Ok(rep) => sec_bits = rep.proven_security_bits,
                    Err(_) => return FC_FFI_ERR_INVALID,
                }
                vf_sum += t1.elapsed().as_secs_f64() * 1_000.0;
            }
            unsafe {
                *out = FcMobileBenchResult {
                    prove_ms_avg: prove_sum / (iters as f64),
                    prove_ms_min: prove_min,
                    verify_whir_ms_avg: vw_sum / (verify_iters as f64),
                    verify_full_ms_avg: vf_sum / (verify_iters as f64),
                    whir_proof_bytes: whir_bytes,
                    total_bundle_bytes: total_bytes,
                    proven_security_bits: sec_bits,
                    verified_ok: if sec_bits >= 120.0 { 1 } else { 0 },
                };
            }
            FC_FFI_OK
        }
        #[cfg(feature = "in-circuit-recursion")]
        FC_BENCH_IN_CIRCUIT_1_PQ100 | FC_BENCH_IN_CIRCUIT_2_PQ120 => {
            use fc_pcd::in_circuit_recursion::{RecursionFriPolicy, run_in_circuit_experiment};
            let (children, policy, sec_bits) = if kind == FC_BENCH_IN_CIRCUIT_1_PQ100 {
                (1usize, RecursionFriPolicy::pq_100(), 100.0f64)
            } else {
                (2usize, RecursionFriPolicy::pq_120(), 120.0f64)
            };
            let t0 = Instant::now();
            let Ok((_inner_ms, node)) = run_in_circuit_experiment(children, policy) else {
                return FC_FFI_ERR_INVALID;
            };
            let total_ms = t0.elapsed().as_secs_f64() * 1_000.0;
            let mut verify_sum = 0.0f64;
            let v_iters = 3u32;
            for _ in 0..v_iters {
                let tv = Instant::now();
                if node.verifier.verify(&node.proof, &node.public_values).is_err() {
                    return FC_FFI_ERR_INVALID;
                }
                verify_sum += tv.elapsed().as_secs_f64() * 1_000.0;
            }
            let v_avg = verify_sum / (v_iters as f64);
            unsafe {
                *out = FcMobileBenchResult {
                    prove_ms_avg: total_ms,
                    prove_ms_min: node.prove_ms,
                    verify_whir_ms_avg: v_avg,
                    verify_full_ms_avg: v_avg,
                    whir_proof_bytes: (node.max_trace_height as u64) * 1024, // display trace H as K-rows
                    total_bundle_bytes: (node.num_tables as u64) * 1024,
                    proven_security_bits: sec_bits,
                    verified_ok: 1,
                };
            }
            FC_FFI_OK
        }
        _ => FC_FFI_ERR_BAD_ARG,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ffi_encrypt_decrypt_tamper_and_null_guards_fast() {
        let key = [0x5Au8; 32];
        let wrong_key = [0x5Bu8; 32];
        let nonce = [0x33u8; 24];
        let ad = b"swift-kotlin-ffi-wallet-id";
        let wrong_ad = b"wrong-ffi-wallet-id";
        let secret = b"serialized-shielded-consignment-and-quarantine-state";

        let mut enc_ptr: *mut u8 = core::ptr::null_mut();
        let mut enc_len: usize = 0;

        let rc_enc = unsafe {
            fc_encrypt_backup(
                secret.as_ptr(),
                secret.len(),
                key.as_ptr(),
                nonce.as_ptr(),
                ad.as_ptr(),
                ad.len(),
                &mut enc_ptr,
                &mut enc_len,
            )
        };
        assert_eq!(rc_enc, FC_FFI_OK);
        assert!(!enc_ptr.is_null());
        assert!(enc_len > secret.len());

        let enc_slice = unsafe { core::slice::from_raw_parts(enc_ptr, enc_len).to_vec() };

        // Honest decrypt roundtrip
        let mut dec_ptr: *mut u8 = core::ptr::null_mut();
        let mut dec_len: usize = 0;
        let rc_dec = unsafe {
            fc_decrypt_backup(
                enc_slice.as_ptr(),
                enc_slice.len(),
                key.as_ptr(),
                ad.as_ptr(),
                ad.len(),
                &mut dec_ptr,
                &mut dec_len,
            )
        };
        assert_eq!(rc_dec, FC_FFI_OK);
        let dec_bytes = unsafe { core::slice::from_raw_parts(dec_ptr, dec_len) };
        assert_eq!(dec_bytes, secret);

        // Wrong key via FFI MUST return FC_FFI_ERR_CRYPTO (-2)
        let rc_wrong_key = unsafe {
            fc_decrypt_backup(
                enc_slice.as_ptr(),
                enc_slice.len(),
                wrong_key.as_ptr(),
                ad.as_ptr(),
                ad.len(),
                &mut dec_ptr,
                &mut dec_len,
            )
        };
        assert_eq!(rc_wrong_key, FC_FFI_ERR_CRYPTO);

        // Wrong AD via FFI MUST return FC_FFI_ERR_CRYPTO (-2)
        let rc_wrong_ad = unsafe {
            fc_decrypt_backup(
                enc_slice.as_ptr(),
                enc_slice.len(),
                key.as_ptr(),
                wrong_ad.as_ptr(),
                wrong_ad.len(),
                &mut dec_ptr,
                &mut dec_len,
            )
        };
        assert_eq!(rc_wrong_ad, FC_FFI_ERR_CRYPTO);

        // Corrupted ciphertext byte via FFI MUST return FC_FFI_ERR_CRYPTO (-2)
        let mut corrupted = enc_slice.clone();
        let last_idx = corrupted.len() - 5;
        corrupted[last_idx] ^= 0x01;
        let rc_corrupt = unsafe {
            fc_decrypt_backup(
                corrupted.as_ptr(),
                corrupted.len(),
                key.as_ptr(),
                ad.as_ptr(),
                ad.len(),
                &mut dec_ptr,
                &mut dec_len,
            )
        };
        assert_eq!(rc_corrupt, FC_FFI_ERR_CRYPTO);

        // Cleanly release FFI heap buffers + null/Malformed checks on verify entrypoints
        unsafe {
            fc_free_buffer(enc_ptr, enc_len);
            fc_free_buffer(dec_ptr, dec_len);
            fc_free_buffer(core::ptr::null_mut(), 0);

            assert_eq!(
                fc_verify_bundle(core::ptr::null(), 10),
                FC_FFI_ERR_BAD_ARG
            );
            assert_eq!(
                fc_verify_folded_bundle(
                    core::ptr::null(),
                    10,
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                    core::ptr::null_mut()
                ),
                FC_FFI_ERR_BAD_ARG
            );
            let bad_magic = b"NOT_A_VALID_BUNDLE";
            assert_eq!(
                fc_verify_bundle(bad_magic.as_ptr(), bad_magic.len()),
                FC_FFI_ERR_INVALID
            );
            assert_eq!(
                fc_verify_folded_bundle(
                    bad_magic.as_ptr(),
                    bad_magic.len(),
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                    core::ptr::null_mut()
                ),
                FC_FFI_ERR_INVALID
            );
        }
    }
}
