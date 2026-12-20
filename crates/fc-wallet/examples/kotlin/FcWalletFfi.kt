/*
 * FcWalletFfi.kt — Minimal Android / JVM Kotlin FFI Bindings for formal_cash (Path 2)
 *
 * Matches `crates/fc-wallet/include/fc_wallet.h` (`libfc_wallet.so` / `libfc_wallet.dylib`)
 * exact C-ABI signatures for both JNA (`com.sun.jna`) and Android NDK JNI.
 *
 * Cross-compile `libfc_wallet.so` for Android arm64-v8a:
 *   cargo ndk -t arm64-v8a -o app/src/main/jniLibs build --release -p fc-wallet
 */
package cash.formal.wallet.ffi

import com.sun.jna.IntegerType
import com.sun.jna.Library
import com.sun.jna.Native
import com.sun.jna.Pointer
import com.sun.jna.ptr.LongByReference
import com.sun.jna.ptr.PointerByReference

/** ABI-width-aware unsigned `size_t` mapping for 32-bit and 64-bit Android/Desktop targets. */
class SizeT(value: Long = 0L) : IntegerType(Native.SIZE_T_SIZE, value, true) {
    constructor(size: Int) : this(size.toLong())
}

/** Mutable `size_t*` out-parameter (`out_buf_len`) matching `size_t *out_buf_len` in `fc_wallet.h`. */
class SizeTByReference : com.sun.jna.ptr.ByReference(Native.SIZE_T_SIZE) {
    fun getValue(): Long =
        if (Native.SIZE_T_SIZE == 8) pointer.getLong(0) else pointer.getInt(0).toLong() and 0xFFFF_FFFFL
}

/**
 * Direct JNA C-ABI interface matching `crates/fc-wallet/include/fc_wallet.h` byte-for-byte.
 */
interface FcWalletCLib : Library {
    companion object {
        const val FC_FFI_OK: Int = 1
        const val FC_FFI_ERR_INVALID: Int = 0
        const val FC_FFI_ERR_BAD_ARG: Int = -1
        const val FC_FFI_ERR_CRYPTO: Int = -2

        const val FC_BACKUP_KEY_LEN: Int = 32
        const val FC_BACKUP_NONCE_LEN: Int = 24
        const val FC_BACKUP_TAG_LEN: Int = 32

        val INSTANCE: FcWalletCLib by lazy {
            Native.load("fc_wallet", FcWalletCLib::class.java)
        }
    }

    /** `int32_t fc_verify_bundle(const uint8_t *bundle_ptr, size_t bundle_len);` */
    fun fc_verify_bundle(
        bundle_ptr: ByteArray,
        bundle_len: SizeT,
    ): Int

    /**
     * `int32_t fc_verify_folded_bundle(
     *     const uint8_t *bundle_ptr,
     *     size_t bundle_len,
     *     uint64_t *out_depth,
     *     uint64_t *out_total_minted,
     *     uint64_t *out_total_burned
     * );`
     */
    fun fc_verify_folded_bundle(
        bundle_ptr: ByteArray,
        bundle_len: SizeT,
        out_depth: LongByReference?,
        out_total_minted: LongByReference?,
        out_total_burned: LongByReference?,
    ): Int

    /**
     * `int32_t fc_encrypt_backup(
     *     const uint8_t *plaintext_ptr,
     *     size_t plaintext_len,
     *     const uint8_t *key32_ptr,
     *     const uint8_t *nonce24_ptr,
     *     const uint8_t *ad_ptr,
     *     size_t ad_len,
     *     uint8_t **out_buf_ptr,
     *     size_t *out_buf_len
     * );`
     */
    fun fc_encrypt_backup(
        plaintext_ptr: ByteArray?,
        plaintext_len: SizeT,
        key32_ptr: ByteArray,
        nonce24_ptr: ByteArray,
        ad_ptr: ByteArray?,
        ad_len: SizeT,
        out_buf_ptr: PointerByReference,
        out_buf_len: SizeTByReference,
    ): Int

    /**
     * `int32_t fc_decrypt_backup(
     *     const uint8_t *blob_ptr,
     *     size_t blob_len,
     *     const uint8_t *key32_ptr,
     *     const uint8_t *ad_ptr,
     *     size_t ad_len,
     *     uint8_t **out_buf_ptr,
     *     size_t *out_buf_len
     * );`
     */
    fun fc_decrypt_backup(
        blob_ptr: ByteArray,
        blob_len: SizeT,
        key32_ptr: ByteArray,
        ad_ptr: ByteArray?,
        ad_len: SizeT,
        out_buf_ptr: PointerByReference,
        out_buf_len: SizeTByReference,
    ): Int

    /** `void fc_free_buffer(uint8_t *buf_ptr, size_t buf_len);` */
    fun fc_free_buffer(
        buf_ptr: Pointer?,
        buf_len: SizeT,
    )
}

/** Verified claim outputs returned by `FoldAir` (`fc_verify_folded_bundle`). */
data class FoldedBundleSummary(
    val depth: ULong,
    val totalMinted: ULong,
    val totalBurned: ULong,
)

class FcWalletException(val code: Int, message: String) : RuntimeException("$message (rc=$code)")

/**
 * Memory-safe Kotlin wrapper around [FcWalletCLib].
 *
 * Guarantees every native buffer returned by `fc_encrypt_backup` / `fc_decrypt_backup`
 * is released via `fc_free_buffer` inside a `finally` block.
 */
class FcWallet(private val lib: FcWalletCLib = FcWalletCLib.INSTANCE) {

    /** Verify a single-hop 120-bit PQ WHIR `ProofBundle` + Zcash NU8 v7 PQ Bonsai carrier. */
    fun verifyBundle(bundleBytes: ByteArray): Boolean {
        if (bundleBytes.isEmpty()) return false
        val rc = lib.fc_verify_bundle(bundleBytes, SizeT(bundleBytes.size))
        return when (rc) {
            FcWalletCLib.FC_FFI_OK -> true
            FcWalletCLib.FC_FFI_ERR_INVALID -> false
            else -> throw FcWalletException(rc, "fc_verify_bundle failed")
        }
    }

    /**
     * Verify a constant-size recursive `FoldedPcdBundle` (`FoldAir`) and return verified
     * `(depth, totalMinted, totalBurned)` claim totals, or `null` if cryptographically invalid.
     */
    fun verifyFoldedBundle(bundleBytes: ByteArray): FoldedBundleSummary? {
        if (bundleBytes.isEmpty()) return null
        val outDepth = LongByReference()
        val outMinted = LongByReference()
        val outBurned = LongByReference()
        val rc = lib.fc_verify_folded_bundle(
            bundleBytes,
            SizeT(bundleBytes.size),
            outDepth,
            outMinted,
            outBurned,
        )
        return when (rc) {
            FcWalletCLib.FC_FFI_OK -> FoldedBundleSummary(
                depth = outDepth.value.toULong(),
                totalMinted = outMinted.value.toULong(),
                totalBurned = outBurned.value.toULong(),
            )
            FcWalletCLib.FC_FFI_ERR_INVALID -> null
            else -> throw FcWalletException(rc, "fc_verify_folded_bundle failed")
        }
    }

    /** Encrypt a wallet backup with 256-bit PQ Duplex SpongeWrap AEAD (`FC-DUPLEX-AEAD-V1`). */
    fun encryptBackup(
        plaintext: ByteArray,
        key32: ByteArray,
        nonce24: ByteArray,
        associatedData: ByteArray = ByteArray(0),
    ): ByteArray {
        require(key32.size == FcWalletCLib.FC_BACKUP_KEY_LEN) {
            "key32 must be ${FcWalletCLib.FC_BACKUP_KEY_LEN} bytes"
        }
        require(nonce24.size == FcWalletCLib.FC_BACKUP_NONCE_LEN) {
            "nonce24 must be ${FcWalletCLib.FC_BACKUP_NONCE_LEN} bytes"
        }

        val outPtrRef = PointerByReference()
        val outLenRef = SizeTByReference()
        val rc = lib.fc_encrypt_backup(
            if (plaintext.isEmpty()) null else plaintext,
            SizeT(plaintext.size),
            key32,
            nonce24,
            if (associatedData.isEmpty()) null else associatedData,
            SizeT(associatedData.size),
            outPtrRef,
            outLenRef,
        )
        val ptr = outPtrRef.value
        val len = outLenRef.getValue()
        try {
            if (rc != FcWalletCLib.FC_FFI_OK || ptr == null) {
                throw FcWalletException(rc, "fc_encrypt_backup failed")
            }
            return ptr.getByteArray(0, len.toInt())
        } finally {
            if (ptr != null && len > 0L) {
                lib.fc_free_buffer(ptr, SizeT(len))
            }
        }
    }

    /** Authenticate and decrypt an `EncryptedWalletBackup` blob in constant time. */
    fun decryptBackup(
        blob: ByteArray,
        key32: ByteArray,
        associatedData: ByteArray = ByteArray(0),
    ): ByteArray {
        require(blob.isNotEmpty()) { "encrypted backup blob must not be empty" }
        require(key32.size == FcWalletCLib.FC_BACKUP_KEY_LEN) {
            "key32 must be ${FcWalletCLib.FC_BACKUP_KEY_LEN} bytes"
        }

        val outPtrRef = PointerByReference()
        val outLenRef = SizeTByReference()
        val rc = lib.fc_decrypt_backup(
            blob,
            SizeT(blob.size),
            key32,
            if (associatedData.isEmpty()) null else associatedData,
            SizeT(associatedData.size),
            outPtrRef,
            outLenRef,
        )
        val ptr = outPtrRef.value
        val len = outLenRef.getValue()
        try {
            if (rc != FcWalletCLib.FC_FFI_OK || ptr == null) {
                throw FcWalletException(rc, "fc_decrypt_backup rejected tampered or unauthenticated backup")
            }
            return ptr.getByteArray(0, len.toInt())
        } finally {
            if (ptr != null && len > 0L) {
                lib.fc_free_buffer(ptr, SizeT(len))
            }
        }
    }
}

/**
 * Optional zero-JNA Android NDK JNI declarations (`System.loadLibrary("fc_wallet_jni")`)
 * forwarding directly to `fc_wallet.h` inside a thin C JNI shim (`fc_wallet_jni.c`).
 */
object FcWalletJni {
    @JvmStatic external fun nativeVerifyBundle(bundleBytes: ByteArray): Int

    /** Populates `outClaims3` = `[depth, total_minted, total_burned]` on `FC_FFI_OK` (1). */
    @JvmStatic external fun nativeVerifyFoldedBundle(bundleBytes: ByteArray, outClaims3: LongArray): Int

    @JvmStatic external fun nativeEncryptBackup(
        plaintext: ByteArray,
        key32: ByteArray,
        nonce24: ByteArray,
        associatedData: ByteArray,
    ): ByteArray?

    @JvmStatic external fun nativeDecryptBackup(
        blob: ByteArray,
        key32: ByteArray,
        associatedData: ByteArray,
    ): ByteArray?
}
