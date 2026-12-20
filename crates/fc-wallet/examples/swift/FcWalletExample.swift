// FcWalletExample.swift — Minimal iOS / macOS Swift FFI Example for formal_cash (Path 2)
//
// Uses `crates/fc-wallet/include/module.modulemap` (`module FcWalletFFI`) and `fc_wallet.h`.
//
// Build & run on macOS (from workspace root):
//   cargo build --release -p fc-wallet
//   swiftc -I crates/fc-wallet/include \
//          -L target/release -lfc_wallet \
//          -Xlinker -rpath -Xlinker "$PWD/target/release" \
//          crates/fc-wallet/examples/swift/FcWalletExample.swift \
//          -o target/fc_swift_example
//   ./target/fc_swift_example [--bundle path/to/transfer.bin] [--folded path/to/fold_dag8.bin]

import FcWalletFFI
import Foundation

public enum FcWalletFfiError: Error, CustomStringConvertible {
    case invalidProofOrCarrier
    case badArgument(String)
    case cryptoAuthFailed
    case unexpectedCode(Int32)

    static func from(code: Int32) -> FcWalletFfiError {
        switch code {
        case Int32(FC_FFI_ERR_INVALID):
            return .invalidProofOrCarrier
        case Int32(FC_FFI_ERR_BAD_ARG):
            return .badArgument("FFI rejected null or malformed pointer argument")
        case Int32(FC_FFI_ERR_CRYPTO):
            return .cryptoAuthFailed
        default:
            return .unexpectedCode(code)
        }
    }

    public var description: String {
        switch self {
        case .invalidProofOrCarrier:
            return "ProofBundle or Zcash NU8 v7 PQ Bonsai carrier failed 120-bit WHIR verification"
        case .badArgument(let msg):
            return "Bad argument: \(msg)"
        case .cryptoAuthFailed:
            return "PQ Duplex SpongeWrap AEAD authentication/decryption failed"
        case .unexpectedCode(let rc):
            return "Unexpected FFI status code: \(rc)"
        }
    }
}

/// Verified public summary extracted from a constant-size recursive `FoldedPcdBundle`.
public struct FoldedBundleSummary: Equatable {
    public let depth: UInt64
    public let totalMinted: UInt64
    public let totalBurned: UInt64
}

/// Idiomatic Swift wrapper around the `fc_wallet.h` C-ABI surface.
public enum FcWallet {
    /// Verify a serialized single-hop `ProofBundle` (`MintAir`, `TransferAir`, or `PolicyAir`
    /// 120-bit KoalaBear Poseidon2-16 WHIR proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier).
    public static func verifyBundle(_ bundle: Data) throws {
        guard !bundle.isEmpty else {
            throw FcWalletFfiError.invalidProofOrCarrier
        }
        let rc: Int32 = bundle.withUnsafeBytes { rawBuf in
            let ptr = rawBuf.bindMemory(to: UInt8.self).baseAddress
            return fc_verify_bundle(ptr, bundle.count)
        }
        guard rc == Int32(FC_FFI_OK) else {
            throw FcWalletFfiError.from(code: rc)
        }
    }

    /// Verify a serialized constant-size recursive `FoldedPcdBundle` (`FoldAir` 120-bit WHIR
    /// proof + Zcash NU8 v7 PQ Bonsai `OP_RETURN` carrier) and return verified claim totals.
    public static func verifyFoldedBundle(_ bundle: Data) throws -> FoldedBundleSummary {
        guard !bundle.isEmpty else {
            throw FcWalletFfiError.invalidProofOrCarrier
        }
        var depth: UInt64 = 0
        var totalMinted: UInt64 = 0
        var totalBurned: UInt64 = 0

        let rc: Int32 = bundle.withUnsafeBytes { rawBuf in
            let ptr = rawBuf.bindMemory(to: UInt8.self).baseAddress
            return fc_verify_folded_bundle(ptr, bundle.count, &depth, &totalMinted, &totalBurned)
        }
        guard rc == Int32(FC_FFI_OK) else {
            throw FcWalletFfiError.from(code: rc)
        }
        return FoldedBundleSummary(
            depth: depth,
            totalMinted: totalMinted,
            totalBurned: totalBurned
        )
    }

    /// Encrypt and authenticate a wallet consignment backup using 256-bit Post-Quantum
    /// Duplex SpongeWrap AEAD (`FC-DUPLEX-AEAD-V1`).
    public static func encryptBackup(
        plaintext: Data,
        key32: Data,
        nonce24: Data,
        associatedData: Data = Data()
    ) throws -> Data {
        guard key32.count == Int(FC_BACKUP_KEY_LEN) else {
            throw FcWalletFfiError.badArgument("key32 must be \(FC_BACKUP_KEY_LEN) bytes")
        }
        guard nonce24.count == Int(FC_BACKUP_NONCE_LEN) else {
            throw FcWalletFfiError.badArgument("nonce24 must be \(FC_BACKUP_NONCE_LEN) bytes")
        }

        var outPtr: UnsafeMutablePointer<UInt8>? = nil
        var outLen: Int = 0
        defer {
            if let allocated = outPtr {
                fc_free_buffer(allocated, outLen)
            }
        }

        let rc: Int32 = plaintext.withUnsafeBytes { ptRaw in
            key32.withUnsafeBytes { keyRaw in
                nonce24.withUnsafeBytes { nonceRaw in
                    associatedData.withUnsafeBytes { adRaw in
                        let ptPtr = plaintext.isEmpty
                            ? nil
                            : ptRaw.bindMemory(to: UInt8.self).baseAddress
                        let adPtr = associatedData.isEmpty
                            ? nil
                            : adRaw.bindMemory(to: UInt8.self).baseAddress
                        return fc_encrypt_backup(
                            ptPtr,
                            plaintext.count,
                            keyRaw.bindMemory(to: UInt8.self).baseAddress,
                            nonceRaw.bindMemory(to: UInt8.self).baseAddress,
                            adPtr,
                            associatedData.count,
                            &outPtr,
                            &outLen
                        )
                    }
                }
            }
        }

        guard rc == Int32(FC_FFI_OK), let validPtr = outPtr else {
            throw FcWalletFfiError.from(code: rc)
        }
        return Data(bytes: validPtr, count: outLen)
    }

    /// Authenticate and decrypt an `EncryptedWalletBackup` blob, releasing Rust heap memory
    /// cleanly via `fc_free_buffer` before returning.
    public static func decryptBackup(
        blob: Data,
        key32: Data,
        associatedData: Data = Data()
    ) throws -> Data {
        guard !blob.isEmpty else {
            throw FcWalletFfiError.cryptoAuthFailed
        }
        guard key32.count == Int(FC_BACKUP_KEY_LEN) else {
            throw FcWalletFfiError.badArgument("key32 must be \(FC_BACKUP_KEY_LEN) bytes")
        }

        var outPtr: UnsafeMutablePointer<UInt8>? = nil
        var outLen: Int = 0
        defer {
            if let allocated = outPtr {
                fc_free_buffer(allocated, outLen)
            }
        }

        let rc: Int32 = blob.withUnsafeBytes { blobRaw in
            key32.withUnsafeBytes { keyRaw in
                associatedData.withUnsafeBytes { adRaw in
                    let adPtr = associatedData.isEmpty
                        ? nil
                        : adRaw.bindMemory(to: UInt8.self).baseAddress
                    return fc_decrypt_backup(
                        blobRaw.bindMemory(to: UInt8.self).baseAddress,
                        blob.count,
                        keyRaw.bindMemory(to: UInt8.self).baseAddress,
                        adPtr,
                        associatedData.count,
                        &outPtr,
                        &outLen
                    )
                }
            }
        }

        guard rc == Int32(FC_FFI_OK), let validPtr = outPtr else {
            throw FcWalletFfiError.from(code: rc)
        }
        return Data(bytes: validPtr, count: outLen)
    }
}

// MARK: - Self-Test CLI Entrypoint

func runExample() throws {
    let key = Data(repeating: 0x5A, count: Int(FC_BACKUP_KEY_LEN))
    let wrongKey = Data(repeating: 0x5B, count: Int(FC_BACKUP_KEY_LEN))
    let nonce = Data(repeating: 0x33, count: Int(FC_BACKUP_NONCE_LEN))
    let walletIdAd = Data("ios-swift-wallet-v1".utf8)
    let consignmentState = Data("shielded-consignment-dag-and-zip333-quarantine-state".utf8)

    // 1. Encrypt + decrypt roundtrip via PQ Duplex SpongeWrap AEAD
    let ciphertext = try FcWallet.encryptBackup(
        plaintext: consignmentState,
        key32: key,
        nonce24: nonce,
        associatedData: walletIdAd
    )
    let recovered = try FcWallet.decryptBackup(
        blob: ciphertext,
        key32: key,
        associatedData: walletIdAd
    )
    precondition(recovered == consignmentState, "Decrypted backup mismatch")

    // 2. Verify wrong key is rejected with FC_FFI_ERR_CRYPTO
    var wrongKeyRejected = false
    do {
        _ = try FcWallet.decryptBackup(blob: ciphertext, key32: wrongKey, associatedData: walletIdAd)
    } catch FcWalletFfiError.cryptoAuthFailed {
        wrongKeyRejected = true
    }
    precondition(wrongKeyRejected, "Expected wrong key decryption to fail")
    print("[FcWalletExample.swift] PQ AEAD backup roundtrip + wrong-key rejection OK (\(ciphertext.count) B blob)")

    // 3. Optional CLI verification of real ProofBundle / FoldedPcdBundle files
    let args = CommandLine.arguments
    var idx = 1
    while idx + 1 < args.count {
        switch args[idx] {
        case "--bundle":
            let path = args[idx + 1]
            let data = try Data(contentsOf: URL(fileURLWithPath: path))
            try FcWallet.verifyBundle(data)
            print("[FcWalletExample.swift] fc_verify_bundle OK (\(data.count) B): \(path)")
            idx += 2
        case "--folded":
            let path = args[idx + 1]
            let data = try Data(contentsOf: URL(fileURLWithPath: path))
            let summary = try FcWallet.verifyFoldedBundle(data)
            print(
                "[FcWalletExample.swift] fc_verify_folded_bundle OK (\(data.count) B): "
                    + "depth=\(summary.depth) minted=\(summary.totalMinted) burned=\(summary.totalBurned)"
            )
            idx += 2
        default:
            idx += 1
        }
    }
}

do {
    try runExample()
} catch {
    fputs("[FcWalletExample.swift] ERROR: \(error)\n", stderr)
    exit(1)
}
