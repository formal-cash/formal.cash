/*
 * fc_wallet.h — C-ABI Mobile & Native FFI Surface for formal_cash (Path 2)
 *
 * Compatible with:
 *   - iOS / macOS Swift via Clang module (`module.modulemap` -> `import FcWalletFFI`)
 *   - Android Kotlin / Java via JNI / JNA (`libfc_wallet.so`)
 *   - Desktop C / C++ / Go / Python ctypes (`libfc_wallet.a` / `libfc_wallet.dylib`)
 */

#ifndef FC_WALLET_H
#define FC_WALLET_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Status codes returned by all `fc_*` C-ABI functions. */
#define FC_FFI_OK             1
#define FC_FFI_ERR_INVALID    0
#define FC_FFI_ERR_BAD_ARG   -1
#define FC_FFI_ERR_CRYPTO    -2

/* Key, nonce, and tag byte lengths for Post-Quantum Duplex SpongeWrap AEAD. */
#define FC_BACKUP_KEY_LEN    32
#define FC_BACKUP_NONCE_LEN  24
#define FC_BACKUP_TAG_LEN    32

/**
 * Verify a serialized single-hop `ProofBundle` (`MintAir`, `TransferAir`, or `PolicyAir`
 * 120-bit KoalaBear Poseidon2-16 WHIR proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
 *
 * Returns:
 *   `FC_FFI_OK` (1)          if cryptographically valid (>= 120-bit proven PQ security),
 *   `FC_FFI_ERR_INVALID` (0) if proof, public inputs, or Zcash carrier verification fails,
 *   `FC_FFI_ERR_BAD_ARG` (-1) if `bundle_ptr == NULL`.
 */
int32_t fc_verify_bundle(const uint8_t *bundle_ptr, size_t bundle_len);

/**
 * Verify a serialized constant-size recursive `FoldedPcdBundle` (`FoldAir` 120-bit WHIR
 * proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
 *
 * Optional output pointers (`out_depth`, `out_total_minted`, `out_total_burned`) may be
 * `NULL`; when non-NULL and verification succeeds, they are populated with the verified
 * 64-bit `FoldAir` claim values.
 *
 * Returns `FC_FFI_OK` (1), `FC_FFI_ERR_INVALID` (0), or `FC_FFI_ERR_BAD_ARG` (-1).
 */
int32_t fc_verify_folded_bundle(
    const uint8_t *bundle_ptr,
    size_t bundle_len,
    uint64_t *out_depth,
    uint64_t *out_total_minted,
    uint64_t *out_total_burned
);

/**
 * Encrypt and authenticate a wallet consignment backup payload using the 256-bit
 * Post-Quantum Duplex SpongeWrap AEAD (`FC-DUPLEX-AEAD-V1`).
 *
 * - `key32_ptr`:   32-byte (256-bit) master backup key (must not be NULL).
 * - `nonce24_ptr`: 24-byte (192-bit) unique backup nonce (must not be NULL).
 * - `ad_ptr`:      Optional associated data (e.g., 32-byte `wallet_id`); may be NULL iff `ad_len == 0`.
 * - `out_buf_ptr` / `out_buf_len`: Populated on `FC_FFI_OK` with a newly allocated buffer
 *   that MUST be released via `fc_free_buffer(*out_buf_ptr, *out_buf_len)`.
 */
int32_t fc_encrypt_backup(
    const uint8_t *plaintext_ptr,
    size_t plaintext_len,
    const uint8_t *key32_ptr,
    const uint8_t *nonce24_ptr,
    const uint8_t *ad_ptr,
    size_t ad_len,
    uint8_t **out_buf_ptr,
    size_t *out_buf_len
);

/**
 * Authenticate and decrypt a versioned `EncryptedWalletBackup` blob.
 *
 * Rejects tampered ciphertext, tampered 256-bit MAC tag, tampered associated data (`ad`),
 * tampered envelope headers, or wrong 256-bit key in constant time without releasing
 * unauthenticated plaintext.
 *
 * On `FC_FFI_OK` (1), `*out_buf_ptr` and `*out_buf_len` receive the decrypted buffer,
 * which MUST be released via `fc_free_buffer(*out_buf_ptr, *out_buf_len)`.
 */
int32_t fc_decrypt_backup(
    const uint8_t *blob_ptr,
    size_t blob_len,
    const uint8_t *key32_ptr,
    const uint8_t *ad_ptr,
    size_t ad_len,
    uint8_t **out_buf_ptr,
    size_t *out_buf_len
);

/**
 * Release a heap buffer previously returned by `fc_encrypt_backup` or `fc_decrypt_backup`.
 * Safe to call with `(NULL, 0)`.
 */
void fc_free_buffer(uint8_t *buf_ptr, size_t buf_len);

/* Benchmark kinds for `fc_bench_mobile`. */
#define FC_BENCH_MINT               0u
#define FC_BENCH_TRANSFER           1u
#define FC_BENCH_POLICY             2u
#define FC_BENCH_FOLD_LINEAR_2      3u
#define FC_BENCH_FOLD_DAG_8         4u
#define FC_BENCH_IN_CIRCUIT_1_PQ100 5u
#define FC_BENCH_IN_CIRCUIT_2_PQ120 6u

typedef struct FcMobileBenchResult {
    double   prove_ms_avg;
    double   prove_ms_min;
    double   verify_whir_ms_avg;
    double   verify_full_ms_avg;
    uint64_t whir_proof_bytes;
    uint64_t total_bundle_bytes;
    double   proven_security_bits;
    uint32_t verified_ok;
} FcMobileBenchResult;

/**
 * Run an on-device proving + verification benchmark for one `formal_cash` circuit kind
 * (`FC_BENCH_MINT`, `FC_BENCH_TRANSFER`, `FC_BENCH_POLICY`, `FC_BENCH_FOLD_LINEAR_2`,
 * or `FC_BENCH_FOLD_DAG_8`).
 *
 * Returns `FC_FFI_OK` (1) on success, `FC_FFI_ERR_BAD_ARG` (-1) on invalid kind/NULL,
 * or `FC_FFI_ERR_INVALID` (0) if proving or verification failed.
 */
/**
 * Configure the global prover thread count (e.g. `2` on mobile P-cores to avoid E-core
 * thermal throttling). Must be called before the first proving call; returns `FC_FFI_OK` (1)
 * if applied or `FC_FFI_ERR_INVALID` (0) if the global pool was already initialized.
 */
int32_t fc_set_prover_threads(uint32_t num_threads);

int32_t fc_bench_mobile(
    uint32_t kind,
    uint32_t iterations,
    FcMobileBenchResult *out
);

#ifdef __cplusplus
}
#endif

#endif /* FC_WALLET_H */
