//! `fc-pcd` CLI:
//! - `fc-pcd prove --kind <mint|transfer|burn|policy|policy-vesting|policy-htlc> --out <path>`
//! - `fc-pcd verify --in <path>`
//! - `fc-pcd emit-tampers --in <path> --out-dir <dir>`
//! - `fc-pcd bench [--iters <N>] [--single <mint|transfer|policy>]`

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, exit};
use std::time::Instant;

use fc_boundary::encode_hex;
use fc_pcd::{
    ProofBundle, StepKind, build_shielded_flow_fixtures, prepared_circuit,
    prove_bundle_with_carrier, prove_sample_bundle, tamper_corrupt_whir_proof_bit,
    tamper_legacy_ecdsa_carrier, tamper_swap_public_input, tamper_wrong_carrier_opret,
    tamper_wrong_step_kind, verify_proof_bundle, verify_whir_only,
};

fn usage() -> ! {
    eprintln!(
        "Usage:\n  \
         fc-pcd prove --kind <mint|transfer|burn|policy|policy-vesting|policy-htlc> --out <file>\n  \
         fc-pcd verify --in <file>\n  \
         fc-pcd emit-tampers --in <file> --out-dir <dir>\n  \
         fc-pcd bench [--iters <N>] [--single <mint|transfer|policy>]"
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
        _ => usage(),
    }
}
