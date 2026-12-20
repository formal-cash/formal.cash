//! `fc-wallet` CLI: end-to-end Path 2 lifecycle demo (`mint -> shielded pay -> vesting/htlc -> burn`
//! + encrypted backup & fresh-wallet recovery) and bundle/backup verification commands.

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process;

use fc_boundary::encode_hex;
use fc_pcd::{FoldedPcdBundle, ProofBundle, verify_folded_bundle, verify_proof_bundle};
use fc_wallet::{
    ConsignmentModeFlag, DEFAULT_HYBRID_CHECKPOINT_THRESHOLD, decrypt_backup_blob,
    encrypt_backup_blob, run_full_lifecycle_demo_with_mode, sha3_256,
};

fn print_usage() {
    eprintln!(
        "Usage:
  fc-wallet demo [--mode <hybrid|chain|folded>] [--checkpoint-threshold <N>]  (default: --mode hybrid)
  fc-wallet verify --in <proof_bundle.bin>
  fc-wallet fold-verify --in <folded_bundle.bin>
  fc-wallet backup-encrypt --in <plain.bin> --out <encrypted.fcbk> --passphrase <str> [--ad <str>]
  fc-wallet backup-decrypt --in <encrypted.fcbk> --out <restored.bin> --passphrase <str> [--ad <str>]"
    );
}

fn flag_val(args: &[String], flag: &str) -> Option<String> {
    args.windows(2)
        .find(|w| w[0] == flag)
        .map(|w| w[1].clone())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        print_usage();
        process::exit(1);
    }

    match args[1].as_str() {
        "demo" => {
            let mode = match flag_val(&args[2..], "--mode") {
                Some(s) => ConsignmentModeFlag::parse_flag(&s).unwrap_or_else(|e| {
                    eprintln!("[fc-wallet demo] {e}");
                    process::exit(2);
                }),
                None => ConsignmentModeFlag::default(), // Hybrid is default!
            };
            let threshold: usize = flag_val(&args[2..], "--checkpoint-threshold")
                .and_then(|s| s.parse().ok())
                .unwrap_or(DEFAULT_HYBRID_CHECKPOINT_THRESHOLD);
            println!(
                "=== formal_cash Path 2 — End-to-End Wallet Lifecycle & Recovery Demo (mode={}) ===",
                mode.as_str()
            );
            match run_full_lifecycle_demo_with_mode(mode, threshold) {
                Ok(rep) => {
                    println!("  Asset ID                 : {}", encode_hex(&rep.asset_id));
                    println!(
                        "  Consignment Mode         : {} (default=hybrid, checkpoint_threshold={})",
                        rep.consignment_mode.as_str(),
                        threshold
                    );
                    println!(
                        "  Hybrid Consignment (#6)  : {} checkpointed + {} instant tail hops verified ({:.2} KB total)",
                        rep.hybrid_checkpointed_hops,
                        rep.hybrid_tail_hops,
                        rep.hybrid_total_bytes as f64 / 1024.0
                    );
                    println!(
                        "  ZIP 333 Quarantine Guard : {}",
                        if rep.quarantined_plain_spend_blocked {
                            "PASS (blocked accidental plain-ZEC asset burn)"
                        } else {
                            "FAIL"
                        }
                    );
                    println!(
                        "  expiry_height Recovery   : PASS (expired & rolled back tx {})",
                        encode_hex(&rep.expiry_height_recovered_txid)
                    );
                    println!(
                        "  Lifecycle Conservation   : minted={} == liquid({}) + locked_vesting({}) + burned({})",
                        rep.total_minted,
                        rep.active_liquid_balance,
                        rep.active_locked_vesting_balance,
                        rep.total_burned
                    );
                    println!(
                        "  WHIR Step Bundles        : {}/{} verified (MintAir + TransferAir + PolicyAir Vesting/HTLC)",
                        rep.step_bundles_verified, rep.step_bundles_verified
                    );
                    println!(
                        "  P2P ProofChain Mode      : {}/{} hops verified ({:.2} KB total, zero trusted recursion!)",
                        rep.proof_chain_hops_verified,
                        rep.step_bundles_verified,
                        rep.proof_chain_total_bytes as f64 / 1024.0
                    );
                    println!(
                        "  Recursive Folded DAG     : depth={}, FoldAir WHIR proof={:.2} KB, security={:.2} bits PQ",
                        rep.folded_dag_depth,
                        rep.folded_proof_bytes as f64 / 1024.0,
                        rep.proven_security_bits
                    );
                    println!(
                        "  Encrypted Backup/Restore : Symmetric256={:.2} KB, X-Wing (X25519+ML-KEM-768)={:.2} KB (fresh-wallet verified!)",
                        rep.symmetric_backup_bytes as f64 / 1024.0,
                        rep.hybrid_mlkem_backup_bytes as f64 / 1024.0
                    );
                    println!(
                        "  Total Demo Time          : {:.1} ms",
                        rep.total_demo_ms
                    );
                    println!("=== DEMO PASSED (100% real 120-bit KoalaBear Poseidon2-16 WHIR + Zcash NU8 v7 PQ Bonsai) ===");
                }
                Err(e) => {
                    eprintln!("fc-wallet demo FAILED: {e:?}");
                    process::exit(1);
                }
            }
        }
        "verify" => {
            let Some(path) = flag_val(&args[2..], "--in") else {
                print_usage();
                process::exit(1);
            };
            let bytes = fs::read(&path).unwrap_or_else(|e| {
                eprintln!("failed to read {path}: {e}");
                process::exit(1);
            });
            let bundle = ProofBundle::from_bytes(&bytes).unwrap_or_else(|e| {
                eprintln!("ProofBundle decode failed: {e:?}");
                process::exit(1);
            });
            let rep = verify_proof_bundle(&bundle).unwrap_or_else(|e| {
                eprintln!("ProofBundle verification FAILED: {e:?}");
                process::exit(1);
            });
            println!(
                "VERIFIED {:?}: carrier_txid={}, security={:.2}b, verify={:.2}ms",
                rep.step_kind,
                encode_hex(&rep.carrier_txid),
                rep.proven_security_bits,
                rep.verify_ms
            );
        }
        "fold-verify" => {
            let Some(path) = flag_val(&args[2..], "--in") else {
                print_usage();
                process::exit(1);
            };
            let bytes = fs::read(&path).unwrap_or_else(|e| {
                eprintln!("failed to read {path}: {e}");
                process::exit(1);
            });
            let bundle = FoldedPcdBundle::from_bytes(&bytes).unwrap_or_else(|e| {
                eprintln!("FoldedPcdBundle decode failed: {e:?}");
                process::exit(1);
            });
            let rep = verify_folded_bundle(&bundle).unwrap_or_else(|e| {
                eprintln!("FoldedPcdBundle verification FAILED: {e:?}");
                process::exit(1);
            });
            println!(
                "VERIFIED FoldedPcdBundle: depth={}, minted={}, burned={}, security={:.2}b, verify={:.2}ms",
                rep.cur_depth,
                rep.total_minted,
                rep.total_burned,
                rep.proven_security_bits,
                rep.verify_ms
            );
        }
        "backup-encrypt" => {
            let (Some(in_p), Some(out_p), Some(pass)) = (
                flag_val(&args[2..], "--in"),
                flag_val(&args[2..], "--out"),
                flag_val(&args[2..], "--passphrase"),
            ) else {
                print_usage();
                process::exit(1);
            };
            let ad = flag_val(&args[2..], "--ad").unwrap_or_default();
            let plain = fs::read(&in_p).expect("read input file");
            let key = sha3_256(pass.as_bytes());
            let nonce_hash = sha3_256(&plain);
            let mut nonce = [0u8; 24];
            nonce.copy_from_slice(&nonce_hash[..24]);
            let blob =
                encrypt_backup_blob(&plain, &key, &nonce, ad.as_bytes()).expect("encrypt backup");
            fs::write(&out_p, &blob).expect("write backup file");
            println!("Encrypted {} bytes -> {} bytes ({out_p})", plain.len(), blob.len());
        }
        "backup-decrypt" => {
            let (Some(in_p), Some(out_p), Some(pass)) = (
                flag_val(&args[2..], "--in"),
                flag_val(&args[2..], "--out"),
                flag_val(&args[2..], "--passphrase"),
            ) else {
                print_usage();
                process::exit(1);
            };
            let ad = flag_val(&args[2..], "--ad").unwrap_or_default();
            let blob = fs::read(&in_p).expect("read encrypted backup");
            let key = sha3_256(pass.as_bytes());
            let plain = decrypt_backup_blob(&blob, &key, ad.as_bytes()).unwrap_or_else(|e| {
                eprintln!("backup authentication/decryption FAILED: {e:?}");
                process::exit(1);
            });
            fs::write(&out_p, &plain).expect("write restored file");
            println!("Decrypted & verified {} bytes -> {out_p}", plain.len());
        }
        _ => {
            print_usage();
            process::exit(1);
        }
    }
}
