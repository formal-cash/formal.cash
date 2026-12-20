//! `fc-pcd` CLI:
//! - `fc-pcd prove --kind <mint|transfer|burn|policy|policy-vesting|policy-htlc> --out <path>`
//! - `fc-pcd verify --in <path>`
//! - `fc-pcd emit-tampers --in <path> --out-dir <dir>`
//! - `fc-pcd bench [--iters <N>] [--single <mint|transfer|policy>]`
//! - `fc-pcd fold-prove --mode <dag8|linear2|linear8|linear32> --out <path>`
//! - `fc-pcd fold-verify --in <path>`
//! - `fc-pcd fold-emit-tampers --in <path> --out-dir <dir>`
//! - `fc-pcd fold-bench [--single <linear2|linear8|linear32|dag8>]`

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, exit};
use std::time::Instant;

use fc_boundary::encode_hex;
use fc_pcd::{
    DagFoldBenchStats, FoldedPcdBundle, ProofBundle, StepKind, build_and_prove_linear_chain,
    build_and_prove_merged_dag_8hop, build_shielded_flow_fixtures, prepared_circuit,
    prove_bundle_with_carrier, prove_sample_bundle, tamper_corrupt_whir_proof_bit,
    tamper_folded_corrupt_proof, tamper_folded_legacy_ecdsa_carrier,
    tamper_folded_swap_claim_digest, tamper_folded_swap_opret_root, tamper_legacy_ecdsa_carrier,
    tamper_swap_public_input, tamper_wrong_carrier_opret, tamper_wrong_step_kind,
    verify_folded_bundle, verify_folded_pcd_proof, verify_proof_bundle, verify_whir_only,
};

fn usage() -> ! {
    eprintln!(
        "Usage:\n  \
         fc-pcd prove --kind <mint|transfer|burn|policy|policy-vesting|policy-htlc> --out <file>\n  \
         fc-pcd verify --in <file>\n  \
         fc-pcd emit-tampers --in <file> --out-dir <dir>\n  \
         fc-pcd bench [--iters <N>] [--single <mint|transfer|policy>]\n  \
         fc-pcd fold-prove --mode <dag8|linear2|linear8|linear32> --out <file>\n  \
         fc-pcd fold-verify --in <file>\n  \
         fc-pcd fold-emit-tampers --in <file> --out-dir <dir>\n  \
         fc-pcd fold-bench [--single <linear2|linear8|linear32|dag8>]\n  \
         fc-pcd recurse-exp [--policy <dev|pq100|pq120>] [--children <1|2>]  (requires --features in-circuit-recursion)"
    );
    exit(2);
}

fn parse_flag(args: &[String], flag: &str) -> Option<String> {
    for i in 0..args.len() {
        if args[i] == flag && i + 1 < args.len() {
            return Some(args[i + 1].clone());
        }
    }
    None
}

fn cmd_prove(args: &[String]) {
    let kind = parse_flag(args, "--kind").unwrap_or_else(|| usage());
    let out_path = parse_flag(args, "--out").unwrap_or_else(|| usage());

    let t0 = Instant::now();
    let bundle = prove_sample_bundle(&kind).unwrap_or_else(|e| {
        eprintln!("[fc-pcd prove] ERROR: {e}");
        exit(1);
    });
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let bytes = bundle.to_bytes().unwrap_or_else(|e| {
        eprintln!("[fc-pcd prove] encode ERROR: {e}");
        exit(1);
    });
    if let Some(parent) = Path::new(&out_path).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    fs::write(&out_path, &bytes).unwrap_or_else(|e| {
        eprintln!("[fc-pcd prove] write '{out_path}' ERROR: {e}");
        exit(1);
    });

    println!(
        "[fc-pcd prove] OK kind={} ({}) whir_kb={:.2} bundle_kb={:.2} opret={} total_ms={:.2} -> {}",
        kind,
        bundle.step_kind.name(),
        bundle.whir_proof_bytes.len() as f64 / 1024.0,
        bytes.len() as f64 / 1024.0,
        encode_hex(&bundle.opret_bytes),
        prove_ms,
        out_path
    );
}

fn cmd_verify(args: &[String]) {
    let in_path = parse_flag(args, "--in").unwrap_or_else(|| usage());
    let raw = fs::read(&in_path).unwrap_or_else(|e| {
        eprintln!("[fc-pcd verify] read '{in_path}' ERROR: {e}");
        exit(1);
    });
    let bundle = ProofBundle::from_bytes(&raw).unwrap_or_else(|e| {
        eprintln!("[fc-pcd verify] REJECTED (decode): {e:?}");
        exit(1);
    });
    let rep = verify_proof_bundle(&bundle).unwrap_or_else(|e| {
        eprintln!("[fc-pcd verify] REJECTED: {e:?}");
        exit(1);
    });
    println!(
        "[fc-pcd verify] OK air={} security_bits={:.2} whir_kb={:.2} verify_ms={:.2} carrier_txid={} opret={}",
        rep.step_kind.name(),
        rep.proven_security_bits,
        rep.whir_proof_bytes as f64 / 1024.0,
        rep.verify_ms,
        encode_hex(&rep.carrier_txid),
        encode_hex(&rep.opret_bytes),
    );
}

fn cmd_emit_tampers(args: &[String]) {
    let in_path = parse_flag(args, "--in").unwrap_or_else(|| usage());
    let out_dir = PathBuf::from(parse_flag(args, "--out-dir").unwrap_or_else(|| usage()));
    fs::create_dir_all(&out_dir).unwrap_or_else(|e| {
        eprintln!("[fc-pcd emit-tampers] mkdir ERROR: {e}");
        exit(1);
    });
    let raw = fs::read(&in_path).unwrap_or_else(|e| {
        eprintln!("[fc-pcd emit-tampers] read ERROR: {e}");
        exit(1);
    });
    let bundle = ProofBundle::from_bytes(&raw).unwrap_or_else(|e| {
        eprintln!("[fc-pcd emit-tampers] decode ERROR: {e:?}");
        exit(1);
    });

    let cases: [(&str, ProofBundle); 5] = [
        (
            "tamper_1_corrupt_proof_bit.bin",
            tamper_corrupt_whir_proof_bit(&bundle),
        ),
        (
            "tamper_2_swapped_public_input.bin",
            tamper_swap_public_input(&bundle),
        ),
        (
            "tamper_3_wrong_carrier_opret.bin",
            tamper_wrong_carrier_opret(&bundle),
        ),
        (
            "tamper_4_legacy_ecdsa_carrier.bin",
            tamper_legacy_ecdsa_carrier(&bundle),
        ),
        (
            "tamper_5_wrong_step_kind.bin",
            tamper_wrong_step_kind(&bundle),
        ),
    ];

    for (fname, tampered) in &cases {
        let p = out_dir.join(fname);
        let b = tampered.to_bytes().expect("serialize tampered ProofBundle");
        fs::write(&p, b).expect("write tampered ProofBundle");
        println!("[fc-pcd emit-tampers] wrote {}", p.display());
    }
}

struct SingleBenchMetrics {
    prove_ms: f64,
    whir_verify_ms: f64,
    full_verify_ms: f64,
    whir_kb: f64,
    bundle_kb: f64,
    security_bits: f64,
}

fn run_single_bench(kind_label: &str, iters: usize) -> SingleBenchMetrics {
    let f = build_shielded_flow_fixtures();
    let (step_kind, trace, pvs, opret, carrier) = match kind_label {
        "mint" => (
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            f.mint_inst.opret_bytes,
            &f.mint_carrier,
        ),
        "transfer" => (
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
            f.transfer_inst.opret_bytes,
            &f.transfer_carrier,
        ),
        "policy" => (
            StepKind::Policy,
            &f.vesting_inst.trace,
            &f.vesting_inst.public_values,
            f.vesting_inst.opret_bytes,
            &f.vesting_carrier,
        ),
        other => {
            eprintln!("unknown --single kind '{other}' (expected mint|transfer|policy)");
            exit(2);
        }
    };

    // Initialize fixed circuit VK (preprocessed commitment) + 1 warmup run.
    let key = prepared_circuit(step_kind);
    let mut bundle = prove_bundle_with_carrier(step_kind, trace, pvs, opret, carrier)
        .expect("warmup prove must succeed");
    let _ = verify_whir_only(&bundle).expect("warmup WHIR verify must succeed");

    let mut best_prove_ms = f64::MAX;
    let mut sum_prove_ms = 0.0;
    for _ in 0..iters {
        let t0 = Instant::now();
        bundle = prove_bundle_with_carrier(step_kind, trace, pvs, opret, carrier)
            .expect("timed prove must succeed");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        sum_prove_ms += ms;
        if ms < best_prove_ms {
            best_prove_ms = ms;
        }
    }
    let prove_ms = sum_prove_ms / (iters as f64);

    let verify_iters = (iters * 3).max(5);
    let mut sum_whir_v = 0.0;
    let mut sum_full_v = 0.0;
    let mut sec_bits = 0.0;
    for _ in 0..verify_iters {
        let w_ms = verify_whir_only(&bundle).expect("timed WHIR verify");
        sum_whir_v += w_ms;
        let rep = verify_proof_bundle(&bundle).expect("timed full bundle verify");
        sum_full_v += rep.verify_ms;
        sec_bits = rep.proven_security_bits;
    }

    let _ = key;
    let bundle_bytes = bundle.to_bytes().unwrap();
    SingleBenchMetrics {
        prove_ms,
        whir_verify_ms: sum_whir_v / (verify_iters as f64),
        full_verify_ms: sum_full_v / (verify_iters as f64),
        whir_kb: bundle.whir_proof_bytes.len() as f64 / 1024.0,
        bundle_kb: bundle_bytes.len() as f64 / 1024.0,
        security_bits: sec_bits,
    }
}

fn parse_time_l_maxrss_mb(stderr_text: &str) -> Option<f64> {
    for line in stderr_text.lines() {
        let trimmed = line.trim();
        if trimmed.contains("maximum resident set size") {
            if let Some(first_tok) = trimmed.split_whitespace().next() {
                if let Ok(val) = first_tok.parse::<u64>() {
                    // On macOS `/usr/bin/time -l` reports bytes; on Linux `/usr/bin/time -v` reports KB.
                    #[cfg(target_os = "macos")]
                    {
                        return Some(val as f64 / (1024.0 * 1024.0));
                    }
                    #[cfg(not(target_os = "macos"))]
                    {
                        return Some(val as f64 / 1024.0);
                    }
                }
            }
        }
    }
    None
}

fn spawn_measured_single(exe: &Path, kind: &str, iters: usize, threads: Option<usize>) -> (SingleBenchMetrics, Option<f64>) {
    let time_bin = Path::new("/usr/bin/time");
    let use_time_l = cfg!(target_os = "macos") && time_bin.exists();

    let mut cmd = if use_time_l {
        let mut c = Command::new(time_bin);
        c.arg("-l").arg(exe);
        c
    } else {
        Command::new(exe)
    };
    cmd.arg("bench")
        .arg("--single")
        .arg(kind)
        .arg("--iters")
        .arg(iters.to_string());
    if let Some(t) = threads {
        cmd.env("RAYON_NUM_THREADS", t.to_string());
    } else {
        cmd.env_remove("RAYON_NUM_THREADS");
    }

    let out = cmd.output().unwrap_or_else(|e| {
        eprintln!("[fc-pcd bench] failed to spawn child benchmark: {e}");
        exit(1);
    });
    if !out.status.success() {
        eprintln!(
            "[fc-pcd bench] child failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        exit(1);
    }

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let peak_ram_mb = parse_time_l_maxrss_mb(&stderr);

    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("BENCH_RESULT ") {
            let mut prove_ms = 0.0;
            let mut whir_verify_ms = 0.0;
            let mut full_verify_ms = 0.0;
            let mut whir_kb = 0.0;
            let mut bundle_kb = 0.0;
            let mut security_bits = 0.0;
            for kv in rest.split_whitespace() {
                if let Some((k, v)) = kv.split_once('=') {
                    match k {
                        "prove_ms" => prove_ms = v.parse().unwrap_or(0.0),
                        "whir_verify_ms" => whir_verify_ms = v.parse().unwrap_or(0.0),
                        "full_verify_ms" => full_verify_ms = v.parse().unwrap_or(0.0),
                        "whir_kb" => whir_kb = v.parse().unwrap_or(0.0),
                        "bundle_kb" => bundle_kb = v.parse().unwrap_or(0.0),
                        "security_bits" => security_bits = v.parse().unwrap_or(0.0),
                        _ => {}
                    }
                }
            }
            return (
                SingleBenchMetrics {
                    prove_ms,
                    whir_verify_ms,
                    full_verify_ms,
                    whir_kb,
                    bundle_kb,
                    security_bits,
                },
                peak_ram_mb,
            );
        }
    }

    eprintln!("[fc-pcd bench] missing BENCH_RESULT line in child output:\n{stdout}");
    exit(1);
}

fn cmd_bench(args: &[String]) {
    let iters: usize = parse_flag(args, "--iters")
        .and_then(|s| s.parse().ok())
        .unwrap_or(5);

    if let Some(single_kind) = parse_flag(args, "--single") {
        let m = run_single_bench(&single_kind, iters);
        println!(
            "BENCH_RESULT kind={} prove_ms={:.3} whir_verify_ms={:.3} full_verify_ms={:.3} whir_kb={:.2} bundle_kb={:.2} security_bits={:.2}",
            single_kind,
            m.prove_ms,
            m.whir_verify_ms,
            m.full_verify_ms,
            m.whir_kb,
            m.bundle_kb,
            m.security_bits
        );
        return;
    }

    let exe = env::current_exe().expect("locate current fc-pcd executable");
    let mc_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);

    println!(
        "=== fc-pcd KoalaBear + Poseidon2-16 WHIR Benchmark (iters={iters}, mc_threads={mc_threads}) ==="
    );
    println!(
        "| Circuit | Height × Width | Security (Proven) | Prove 1c (ms) | Prove {mc_threads}c (ms) | Peak RAM (MB) | WHIR Proof (KB) | Bundle+v7Tx (KB) | WHIR Verify (ms) | Full+v7 Verify (ms) |"
    );
    println!(
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"
    );

    for (label, kind) in [
        ("mint", StepKind::Mint),
        ("transfer", StepKind::Transfer),
        ("policy", StepKind::Policy),
    ] {
        let (m1, ram1) = spawn_measured_single(&exe, label, iters, Some(1));
        let (mmc, rammc) = spawn_measured_single(&exe, label, iters, Some(mc_threads));
        let peak_ram = rammc.or(ram1).unwrap_or(0.0);

        println!(
            "| `{}` | `{} × {}` | `{:.2} bits` | `{:.2} ms` | `{:.2} ms` | `{:.1} MB` | `{:.2} KB` | `{:.2} KB` | `{:.2} ms` | `{:.2} ms` |",
            kind.name(),
            kind.height(),
            kind.main_width(),
            mmc.security_bits,
            m1.prove_ms,
            mmc.prove_ms,
            peak_ram,
            mmc.whir_kb,
            mmc.bundle_kb,
            mmc.whir_verify_ms,
            mmc.full_verify_ms,
        );
    }
}

fn run_fold_mode(mode: &str) -> Result<(FoldedPcdBundle, DagFoldBenchStats), String> {
    match mode {
        "linear2" => build_and_prove_linear_chain(2),
        "linear8" => build_and_prove_linear_chain(8),
        "linear32" => build_and_prove_linear_chain(32),
        "dag8" => build_and_prove_merged_dag_8hop(),
        other => Err(format!(
            "unknown fold mode '{other}' (expected linear2|linear8|linear32|dag8)"
        )),
    }
}

fn cmd_fold_prove(args: &[String]) {
    let mode = parse_flag(args, "--mode").unwrap_or_else(|| usage());
    let out_path = parse_flag(args, "--out").unwrap_or_else(|| usage());

    let (bundle, stats) = run_fold_mode(&mode).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-prove] ERROR: {e}");
        exit(1);
    });
    let bytes = bundle.to_bytes().unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-prove] encode ERROR: {e}");
        exit(1);
    });
    if let Some(parent) = Path::new(&out_path).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    fs::write(&out_path, &bytes).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-prove] write '{out_path}' ERROR: {e}");
        exit(1);
    });

    println!(
        "[fc-pcd fold-prove] OK mode={} hops={} depth={} whir_kb={:.2} bundle_kb={:.2} total_ms={:.2} whir_verify_ms={:.2} opret={} -> {}",
        mode,
        stats.total_hops,
        stats.cur_depth,
        stats.whir_proof_bytes as f64 / 1024.0,
        bytes.len() as f64 / 1024.0,
        stats.total_prove_ms,
        stats.whir_verify_ms,
        encode_hex(&bundle.opret_bytes),
        out_path
    );
}

fn cmd_fold_verify(args: &[String]) {
    let in_path = parse_flag(args, "--in").unwrap_or_else(|| usage());
    let raw = fs::read(&in_path).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-verify] read '{in_path}' ERROR: {e}");
        exit(1);
    });
    let bundle = FoldedPcdBundle::from_bytes(&raw).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-verify] REJECTED (decode): {e:?}");
        exit(1);
    });
    let rep = verify_folded_bundle(&bundle).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-verify] REJECTED: {e:?}");
        exit(1);
    });
    // Also verify through fc-csv FoldedConsignment (zero ancestor replay!).
    let consignment = bundle.to_folded_consignment(2_700_000).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-verify] REJECTED (consignment): {e:?}");
        exit(1);
    });
    fc_csv::verify_folded_consignment(&consignment, verify_folded_pcd_proof).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-verify] REJECTED (fc_csv): {e:?}");
        exit(1);
    });

    println!(
        "[fc-pcd fold-verify] OK depth={} minted={} burned={} security_bits={:.2} whir_kb={:.2} verify_ms={:.2} opret={}",
        rep.cur_depth,
        rep.total_minted,
        rep.total_burned,
        rep.proven_security_bits,
        rep.whir_proof_bytes as f64 / 1024.0,
        rep.verify_ms,
        encode_hex(&rep.opret_bytes),
    );
}

fn cmd_fold_emit_tampers(args: &[String]) {
    let in_path = parse_flag(args, "--in").unwrap_or_else(|| usage());
    let out_dir = PathBuf::from(parse_flag(args, "--out-dir").unwrap_or_else(|| usage()));
    fs::create_dir_all(&out_dir).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-emit-tampers] mkdir ERROR: {e}");
        exit(1);
    });
    let raw = fs::read(&in_path).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-emit-tampers] read ERROR: {e}");
        exit(1);
    });
    let bundle = FoldedPcdBundle::from_bytes(&raw).unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-emit-tampers] decode ERROR: {e:?}");
        exit(1);
    });

    let cases: [(&str, FoldedPcdBundle); 4] = [
        (
            "fold_tamper_1_corrupt_proof.bin",
            tamper_folded_corrupt_proof(&bundle),
        ),
        (
            "fold_tamper_2_swap_claim_digest.bin",
            tamper_folded_swap_claim_digest(&bundle),
        ),
        (
            "fold_tamper_3_swap_opret_root.bin",
            tamper_folded_swap_opret_root(&bundle),
        ),
        (
            "fold_tamper_4_legacy_ecdsa_carrier.bin",
            tamper_folded_legacy_ecdsa_carrier(&bundle),
        ),
    ];

    for (fname, tampered) in &cases {
        let p = out_dir.join(fname);
        let b = tampered.to_bytes().expect("serialize tampered FoldedPcdBundle");
        fs::write(&p, b).expect("write tampered FoldedPcdBundle");
        println!("[fc-pcd fold-emit-tampers] wrote {}", p.display());
    }
}

fn spawn_measured_fold_single(
    exe: &Path,
    mode: &str,
    threads: Option<usize>,
) -> (DagFoldBenchStats, Option<f64>) {
    let time_bin = Path::new("/usr/bin/time");
    let use_time_l = cfg!(target_os = "macos") && time_bin.exists();

    let mut cmd = if use_time_l {
        let mut c = Command::new(time_bin);
        c.arg("-l").arg(exe);
        c
    } else {
        Command::new(exe)
    };
    cmd.arg("fold-bench").arg("--single").arg(mode);
    if let Some(t) = threads {
        cmd.env("RAYON_NUM_THREADS", t.to_string());
    } else {
        cmd.env_remove("RAYON_NUM_THREADS");
    }

    let out = cmd.output().unwrap_or_else(|e| {
        eprintln!("[fc-pcd fold-bench] failed to spawn child benchmark: {e}");
        exit(1);
    });
    if !out.status.success() {
        eprintln!(
            "[fc-pcd fold-bench] child failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        exit(1);
    }

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let peak_ram_mb = parse_time_l_maxrss_mb(&stderr);

    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("FOLD_BENCH_RESULT ") {
            let mut total_hops = 0usize;
            let mut cur_depth = 0u64;
            let mut total_minted = 0u64;
            let mut total_burned = 0u64;
            let mut total_prove_ms = 0.0;
            let mut avg_hop_prove_ms = 0.0;
            let mut final_fold_prove_ms = 0.0;
            let mut whir_proof_bytes = 0usize;
            let mut bundle_bytes = 0usize;
            let mut whir_verify_ms = 0.0;
            let mut full_verify_ms = 0.0;
            let mut proven_security_bits = 0.0;
            for kv in rest.split_whitespace() {
                if let Some((k, v)) = kv.split_once('=') {
                    match k {
                        "hops" => total_hops = v.parse().unwrap_or(0),
                        "depth" => cur_depth = v.parse().unwrap_or(0),
                        "minted" => total_minted = v.parse().unwrap_or(0),
                        "burned" => total_burned = v.parse().unwrap_or(0),
                        "total_prove_ms" => total_prove_ms = v.parse().unwrap_or(0.0),
                        "avg_hop_ms" => avg_hop_prove_ms = v.parse().unwrap_or(0.0),
                        "final_fold_ms" => final_fold_prove_ms = v.parse().unwrap_or(0.0),
                        "whir_bytes" => whir_proof_bytes = v.parse().unwrap_or(0),
                        "bundle_bytes" => bundle_bytes = v.parse().unwrap_or(0),
                        "whir_verify_ms" => whir_verify_ms = v.parse().unwrap_or(0.0),
                        "full_verify_ms" => full_verify_ms = v.parse().unwrap_or(0.0),
                        "security_bits" => proven_security_bits = v.parse().unwrap_or(0.0),
                        _ => {}
                    }
                }
            }
            return (
                DagFoldBenchStats {
                    label: mode.to_string(),
                    total_hops,
                    cur_depth,
                    total_minted,
                    total_burned,
                    total_prove_ms,
                    avg_hop_prove_ms,
                    final_fold_prove_ms,
                    whir_proof_bytes,
                    bundle_bytes,
                    whir_verify_ms,
                    full_verify_ms,
                    proven_security_bits,
                },
                peak_ram_mb,
            );
        }
    }

    eprintln!("[fc-pcd fold-bench] missing FOLD_BENCH_RESULT in child output:\n{stdout}");
    exit(1);
}

fn cmd_fold_bench(args: &[String]) {
    if let Some(mode) = parse_flag(args, "--single") {
        let (_bundle, s) = run_fold_mode(&mode).unwrap_or_else(|e| {
            eprintln!("[fc-pcd fold-bench] ERROR: {e}");
            exit(1);
        });
        println!(
            "FOLD_BENCH_RESULT mode={} hops={} depth={} minted={} burned={} total_prove_ms={:.3} avg_hop_ms={:.3} final_fold_ms={:.3} whir_bytes={} bundle_bytes={} whir_verify_ms={:.3} full_verify_ms={:.3} security_bits={:.2}",
            mode,
            s.total_hops,
            s.cur_depth,
            s.total_minted,
            s.total_burned,
            s.total_prove_ms,
            s.avg_hop_prove_ms,
            s.final_fold_prove_ms,
            s.whir_proof_bytes,
            s.bundle_bytes,
            s.whir_verify_ms,
            s.full_verify_ms,
            s.proven_security_bits,
        );
        return;
    }

    let exe = env::current_exe().expect("locate current fc-pcd executable");
    let mc_threads = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);

    println!(
        "=== fc-pcd Recursive FoldAir DAG Benchmark (120-bit KoalaBear Poseidon2-16 WHIR, mc_threads={mc_threads}) ==="
    );
    println!(
        "| Topology | Hops (Depth) | Security | Total Prove 1c (ms) | Total Prove {mc_threads}c (ms) | Avg Hop {mc_threads}c (ms) | Peak RAM (MB) | WHIR Proof (KB) | Bundle+v7Tx (KB) | WHIR Verify (ms) | Full+v7 Verify (ms) |"
    );
    println!(
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"
    );

    for (label, mode) in [
        ("Linear 2-hop", "linear2"),
        ("Linear 8-hop", "linear8"),
        ("Linear 32-hop", "linear32"),
        ("Merged 8-hop DAG (2-to-1)", "dag8"),
    ] {
        let (m1, ram1) = spawn_measured_fold_single(&exe, mode, Some(1));
        let (mmc, rammc) = spawn_measured_fold_single(&exe, mode, Some(mc_threads));
        let peak_ram = rammc.or(ram1).unwrap_or(0.0);

        println!(
            "| `{}` | `{} ({})` | `{:.2} bits` | `{:.1} ms` | `{:.1} ms` | `{:.2} ms` | `{:.1} MB` | `{:.2} KB` | `{:.2} KB` | `{:.2} ms` | `{:.2} ms` |",
            label,
            mmc.total_hops,
            mmc.cur_depth,
            mmc.proven_security_bits,
            m1.total_prove_ms,
            mmc.total_prove_ms,
            mmc.avg_hop_prove_ms,
            peak_ram,
            mmc.whir_proof_bytes as f64 / 1024.0,
            mmc.bundle_bytes as f64 / 1024.0,
            mmc.whir_verify_ms,
            mmc.full_verify_ms,
        );
    }
}

#[cfg(feature = "in-circuit-recursion")]
fn cmd_recurse_exp(args: &[String]) {
    use fc_pcd::in_circuit_recursion::{
        RecursionFriPolicy, aggregate_step_proofs_in_circuit_cached, prove_step_fri,
        run_in_circuit_experiment, run_in_circuit_whir_experiment, run_two_layer_recursive_chain,
    };

    let policy_name = parse_flag(args, "--policy").unwrap_or_else(|| "dev".to_string());
    let outer_mode = parse_flag(args, "--outer").unwrap_or_else(|| "fri".to_string());
    let use_cached = args.iter().any(|a| a == "--cached");
    let num_children: usize = parse_flag(args, "--children")
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let layers: usize = parse_flag(args, "--layers")
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    let policy = match policy_name.as_str() {
        "dev" | "dev_fast" => RecursionFriPolicy::dev_fast(),
        "pq100" | "pq_100" => RecursionFriPolicy::pq_100(),
        "pq120" | "pq_120" => RecursionFriPolicy::pq_120(),
        "pq120_tuned" | "pq120-tuned" => RecursionFriPolicy::pq_120_tuned(),
        "pq120_fast" | "pq120-fast" => RecursionFriPolicy::pq_120_fast(),
        other => {
            eprintln!(
                "[fc-pcd recurse-exp] unknown --policy '{other}' (use dev|pq100|pq120|pq120_tuned|pq120_fast)"
            );
            exit(2);
        }
    };

    let t_total = Instant::now();
    match outer_mode.as_str() {
        "whir" => {
            let (inner_ms, node) = run_in_circuit_whir_experiment(num_children, policy)
                .unwrap_or_else(|e| {
                    eprintln!("[fc-pcd recurse-exp] WHIR ERROR: {e}");
                    exit(1);
                });
            let total_ms = t_total.elapsed().as_secs_f64() * 1_000.0;
            println!(
                "[fc-pcd recurse-exp] OK outer=whir(120b) policy={} children={} inner_ms={:?} circuit_build_ms={:.1} trace_run_ms={:.1} outer_prove_ms={:.1} outer_verify_ms={:.2} proof_kb={:.1} tables={} max_trace_h={} total_ms={:.1}",
                policy.label,
                num_children,
                inner_ms
                    .iter()
                    .map(|v| format!("{v:.1}"))
                    .collect::<Vec<_>>(),
                node.circuit_build_ms,
                node.trace_run_ms,
                node.prove_ms,
                node.verify_ms,
                node.proof_bytes as f64 / 1024.0,
                node.num_tables,
                node.max_trace_height,
                total_ms
            );
        }
        "fri" => {
            if use_cached {
                let f = build_shielded_flow_fixtures();
                let mint_fri = prove_step_fri(
                    StepKind::Mint,
                    &f.mint_inst.trace,
                    &f.mint_inst.public_values,
                    policy,
                )
                .unwrap();
                let transfer_fri = prove_step_fri(
                    StepKind::Transfer,
                    &f.transfer_inst.trace,
                    &f.transfer_inst.public_values,
                    policy,
                )
                .unwrap();
                let children: Vec<&_> = if num_children >= 2 {
                    vec![&mint_fri, &transfer_fri]
                } else {
                    vec![&transfer_fri]
                };
                // Cold call (populates cache)
                let cold =
                    aggregate_step_proofs_in_circuit_cached(&children, policy, true).unwrap();
                // Warm call (0.0 ms circuit_build_ms!)
                let t_warm = Instant::now();
                let warm =
                    aggregate_step_proofs_in_circuit_cached(&children, policy, true).unwrap();
                let warm_total = t_warm.elapsed().as_secs_f64() * 1_000.0;
                println!(
                    "[fc-pcd recurse-exp] OK outer=fri(cached) policy={} children={} cold_build_ms={:.1} warm_build_ms={:.1} warm_run_ms={:.1} warm_prove_ms={:.1} warm_total_ms={:.1} verify_ms={:.2} proof_kb={:.1} max_trace_h={}",
                    policy.label,
                    num_children,
                    cold.circuit_build_ms,
                    warm.circuit_build_ms,
                    warm.trace_run_ms,
                    warm.prove_ms,
                    warm_total,
                    warm.verify_ms,
                    warm.proof_bytes as f64 / 1024.0,
                    warm.max_trace_height
                );
                return;
            }
            let (inner_ms, node) =
                run_in_circuit_experiment(num_children, policy).unwrap_or_else(|e| {
                    eprintln!("[fc-pcd recurse-exp] FRI ERROR: {e}");
                    exit(1);
                });
            let total_l1_ms = t_total.elapsed().as_secs_f64() * 1_000.0;
            println!(
                "[fc-pcd recurse-exp] OK outer=fri policy={} children={} layers={} inner_ms={:?} circuit_build_ms={:.1} trace_run_ms={:.1} outer_prove_ms={:.1} outer_verify_ms={:.2} proof_kb={:.1} tables={} max_trace_h={} total_ms={:.1}",
                policy.label,
                num_children,
                layers,
                inner_ms
                    .iter()
                    .map(|v| format!("{v:.1}"))
                    .collect::<Vec<_>>(),
                node.circuit_build_ms,
                node.trace_run_ms,
                node.prove_ms,
                node.verify_ms,
                node.proof_bytes as f64 / 1024.0,
                node.num_tables,
                node.max_trace_height,
                total_l1_ms
            );
            if layers >= 2 {
                let f = build_shielded_flow_fixtures();
                let mint_fri = prove_step_fri(
                    StepKind::Mint,
                    &f.mint_inst.trace,
                    &f.mint_inst.public_values,
                    policy,
                )
                .unwrap();
                let transfer_fri = prove_step_fri(
                    StepKind::Transfer,
                    &f.transfer_inst.trace,
                    &f.transfer_inst.public_values,
                    policy,
                )
                .unwrap();
                let (l1, l2) =
                    run_two_layer_recursive_chain(&[&mint_fri, &transfer_fri], policy)
                        .unwrap_or_else(|e| {
                            eprintln!("[fc-pcd recurse-exp] Layer-2 ERROR: {e}");
                            exit(1);
                        });
                println!(
                    "[fc-pcd recurse-exp] OK layer1_prove_ms={:.1} layer1_proof_kb={:.1} layer2_prove_ms={:.1} layer2_verify_ms={:.2} layer2_proof_kb={:.1}",
                    l1.prove_ms,
                    l1.proof_bytes as f64 / 1024.0,
                    l2.layer2_prove_ms,
                    l2.layer2_verify_ms,
                    l2.layer2_proof_bytes as f64 / 1024.0
                );
            }
        }
        other => {
            eprintln!("[fc-pcd recurse-exp] unknown --outer '{other}' (use fri|whir)");
            exit(2);
        }
    }
}

#[cfg(not(feature = "in-circuit-recursion"))]
fn cmd_recurse_exp(_args: &[String]) {
    eprintln!(
        "[fc-pcd recurse-exp] ERROR: rebuild with `--features in-circuit-recursion` to enable experimental Plonky3 in-circuit recursion."
    );
    exit(2);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
    }
    match args[1].as_str() {
        "prove" => cmd_prove(&args[2..]),
        "verify" => cmd_verify(&args[2..]),
        "emit-tampers" => cmd_emit_tampers(&args[2..]),
        "bench" => cmd_bench(&args[2..]),
        "fold-prove" => cmd_fold_prove(&args[2..]),
        "fold-verify" => cmd_fold_verify(&args[2..]),
        "fold-emit-tampers" => cmd_fold_emit_tampers(&args[2..]),
        "fold-bench" => cmd_fold_bench(&args[2..]),
        "recurse-exp" => cmd_recurse_exp(&args[2..]),
        _ => usage(),
    }
}
