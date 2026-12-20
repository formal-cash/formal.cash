use core::fmt::Write as _;
use std::env;
use std::process;
use std::time::Instant;

use fc_air::{FoldAir, MintAir, PolicyAir, TransferAir, export_air_spec};
use fc_sim::{
    AirKind, DEFAULT_FUZZ_ITERS, DEFAULT_FUZZ_SEED, FuzzConfig, PrecomputedPreps,
    build_positive_scenarios, run_check_constraints, run_fuzz,
};

fn print_usage() {
    eprintln!("usage:");
    eprintln!("  fc-sim check-constraints");
    eprintln!("  fc-sim fuzz [--iters <N>] [--seed <S>]");
    eprintln!("  fc-sim export-air [--out-dir <DIR>]");
    eprintln!("  fc-sim export-samples [--out <PATH>]");
}

fn parse_usize_flag(flag: &str, raw: Option<String>) -> usize {
    let Some(s) = raw else {
        eprintln!("missing value for {flag}");
        print_usage();
        process::exit(2);
    };
    match s.parse::<usize>() {
        Ok(v) if v > 0 => v,
        _ => {
            eprintln!("invalid positive integer for {flag}: {s}");
            process::exit(2);
        }
    }
}

fn parse_u64_flag(flag: &str, raw: Option<String>) -> u64 {
    let Some(s) = raw else {
        eprintln!("missing value for {flag}");
        print_usage();
        process::exit(2);
    };
    let parsed = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
    } else {
        s.parse::<u64>()
    };
    match parsed {
        Ok(v) => v,
        Err(_) => {
            eprintln!("invalid u64 for {flag}: {s}");
            process::exit(2);
        }
    }
}

fn main() {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("check-constraints") => {
            if let Some(extra) = args.next() {
                eprintln!("unexpected argument to check-constraints: {extra}");
                print_usage();
                process::exit(2);
            }
            let t0 = Instant::now();
            let rep = run_check_constraints();
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

            if !rep.is_ok() {
                eprintln!(
                    "fc-sim check-constraints FAILED ({} failures):",
                    rep.failures.len()
                );
                for f in &rep.failures {
                    eprintln!("  - {f}");
                }
                process::exit(1);
            }

            println!(
                "fc-sim check-constraints: PASS | positive={}/{} | negative_rejected={} | opret_32b={}/{} | rows={} | poly_evals={} | range_u16_lookups={} | {:.1} ms",
                rep.positive_scenarios_passed,
                rep.positive_scenarios_passed,
                rep.negative_attacks_rejected,
                rep.opret_bindings_verified,
                rep.positive_scenarios_passed,
                rep.total_rows_verified,
                rep.total_polynomial_evals,
                rep.total_range_u16_lookups,
                elapsed_ms
            );
        }
        Some("fuzz") => {
            let mut iters = DEFAULT_FUZZ_ITERS;
            let mut seed = DEFAULT_FUZZ_SEED;

            while let Some(arg) = args.next() {
                if arg == "--iters" {
                    iters = parse_usize_flag("--iters", args.next());
                } else if let Some(val) = arg.strip_prefix("--iters=") {
                    iters = parse_usize_flag("--iters", Some(val.to_string()));
                } else if arg == "--seed" {
                    seed = parse_u64_flag("--seed", args.next());
                } else if let Some(val) = arg.strip_prefix("--seed=") {
                    seed = parse_u64_flag("--seed", Some(val.to_string()));
                } else {
                    eprintln!("unknown fuzz flag: {arg}");
                    print_usage();
                    process::exit(2);
                }
            }

            let rep = run_fuzz(FuzzConfig { iters, seed });
            let secs = rep.elapsed.as_secs_f64();
            let rejection_pct = if rep.total_iters == 0 {
                100.0
            } else {
                (rep.rejected_iters as f64 / rep.total_iters as f64) * 100.0
            };

            if !rep.is_ok() {
                eprintln!(
                    "fc-sim fuzz FAILED: false_accepts={} crosscheck_mismatches={} ({}/{}) in {:.3} s",
                    rep.false_accepts,
                    rep.crosscheck_mismatches,
                    rep.rejected_iters,
                    rep.total_iters,
                    secs
                );
                if let Some(msg) = &rep.first_failure {
                    eprintln!("  first failure: {msg}");
                }
                process::exit(1);
            }

            println!(
                "fc-sim fuzz: PASS | iters={} | rejected={}/{} ({:.4}%) | false_accepts=0 | active_cell={} | pad_cell={} | pub_in={} | semantic_multi={} | crosschecks={} | air=[T:{}, M:{}, P:{}, F:{}] | {:.3} s",
                rep.total_iters,
                rep.rejected_iters,
                rep.total_iters,
                rejection_pct,
                rep.active_single_cell_iters,
                rep.padding_single_cell_iters,
                rep.public_input_iters,
                rep.semantic_multi_cell_iters,
                rep.full_trace_crosschecks,
                rep.transfer_iters,
                rep.mint_iters,
                rep.policy_iters,
                rep.fold_iters,
                secs
            );
        }
        Some("export-air") => {
            let mut out_dir = String::from("fixtures/air_specs");
            while let Some(arg) = args.next() {
                if arg == "--out-dir" {
                    let Some(dir) = args.next() else {
                        eprintln!("missing value for --out-dir");
                        print_usage();
                        process::exit(2);
                    };
                    out_dir = dir;
                } else if let Some(val) = arg.strip_prefix("--out-dir=") {
                    out_dir = val.to_string();
                } else {
                    eprintln!("unknown export-air flag: {arg}");
                    print_usage();
                    process::exit(2);
                }
            }
            let dir_path = std::path::Path::new(&out_dir);
            if let Err(e) = std::fs::create_dir_all(dir_path) {
                eprintln!("failed to create {}: {e}", dir_path.display());
                process::exit(1);
            }
            let specs = [
                ("transfer_air.json", export_air_spec(&TransferAir)),
                ("mint_air.json", export_air_spec(&MintAir)),
                ("policy_air.json", export_air_spec(&PolicyAir)),
                ("fold_air.json", export_air_spec(&FoldAir)),
            ];
            let mut combined_lean = String::from(
                "-- Auto-generated deterministic Lean 4 AIR metadata snapshot (fc-sim export-air)\n",
            );
            for (filename, spec) in &specs {
                let path = dir_path.join(filename);
                if let Err(e) = std::fs::write(&path, spec.to_json()) {
                    eprintln!("failed to write {}: {e}", path.display());
                    process::exit(1);
                }
                combined_lean.push('\n');
                combined_lean.push_str(&spec.to_lean_metadata());
            }
            let meta_path = dir_path.join("air_metadata.lean");
            if let Err(e) = std::fs::write(&meta_path, combined_lean) {
                eprintln!("failed to write {}: {e}", meta_path.display());
                process::exit(1);
            }
            println!(
                "fc-sim export-air: exported 4 AIR specs (TransferAir, MintAir, PolicyAir, FoldAir) + air_metadata.lean to {}",
                dir_path.display()
            );
        }
        Some("export-samples") => {
            let mut out_path = String::from("fixtures/air_specs/witness_samples.json");
            while let Some(arg) = args.next() {
                if arg == "--out" {
                    let Some(p) = args.next() else {
                        eprintln!("missing value for --out");
                        print_usage();
                        process::exit(2);
                    };
                    out_path = p;
                } else if let Some(val) = arg.strip_prefix("--out=") {
                    out_path = val.to_string();
                } else {
                    eprintln!("unknown export-samples flag: {arg}");
                    print_usage();
                    process::exit(2);
                }
            }
            let preps = PrecomputedPreps::build();
            let scenarios = match build_positive_scenarios() {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("failed to build scenarios: {e}");
                    process::exit(1);
                }
            };
            let picks = [
                (AirKind::Transfer, "transfer_2in_2out_normal"),
                (AirKind::Mint, "mint_initial"),
                (AirKind::Policy, "policy_vesting_linear_remainder"),
                (AirKind::Fold, "fold_2child_binary_merge"),
            ];

            fn push_kb_array(out: &mut String, vals: &[fc_air::Kb]) {
                out.push('[');
                for (i, v) in vals.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    let _ = write!(out, "{}", v.as_u32());
                }
                out.push(']');
            }

            let mut json = String::from("{\"version\":1,\"samples\":[");
            for (idx, (kind, scen_name)) in picks.iter().enumerate() {
                let scen = scenarios
                    .iter()
                    .find(|s| s.kind == *kind && s.name == *scen_name)
                    .unwrap_or_else(|| {
                        eprintln!("missing scenario {scen_name}");
                        process::exit(1);
                    });
                let prep = preps.for_kind(*kind);
                let h = scen.height;
                let sample_rows = [0usize, 14usize, h - 1];

                if idx > 0 {
                    json.push(',');
                }
                let _ = write!(
                    json,
                    "{{\"name\":\"{}\",\"publicValues\":",
                    kind.air_name()
                );
                push_kb_array(&mut json, &scen.public_values);
                json.push_str(",\"rows\":[");

                for (r_idx, &row) in sample_rows.iter().enumerate() {
                    let next_row = (row + 1) % h;
                    let is_first = row == 0;
                    let is_last = row + 1 == h;
                    let is_transition = row + 1 < h;
                    if r_idx > 0 {
                        json.push(',');
                    }
                    let _ = write!(json, "{{\"rowIndex\":{row},\"mainLocal\":");
                    push_kb_array(&mut json, scen.trace.row(row));
                    json.push_str(",\"mainNext\":");
                    push_kb_array(&mut json, scen.trace.row(next_row));
                    json.push_str(",\"prepLocal\":");
                    push_kb_array(&mut json, prep.row(row));
                    json.push_str(",\"prepNext\":");
                    push_kb_array(&mut json, prep.row(next_row));
                    let _ = write!(
                        json,
                        ",\"isFirst\":{is_first},\"isLast\":{is_last},\"isTransition\":{is_transition}}}"
                    );
                }
                json.push_str("]}");
            }
            json.push_str("]}");

            let path = std::path::Path::new(&out_path);
            if let Some(parent) = path.parent() {
                if let Err(e) = std::fs::create_dir_all(parent) {
                    eprintln!("failed to create {}: {e}", parent.display());
                    process::exit(1);
                }
            }
            if let Err(e) = std::fs::write(path, json) {
                eprintln!("failed to write {}: {e}", path.display());
                process::exit(1);
            }
            println!(
                "fc-sim export-samples: exported 3 representative rows x 4 AIRs (12 rows) to {}",
                path.display()
            );
        }
        Some(other) => {
            eprintln!("unknown subcommand: {other}");
            print_usage();
            process::exit(2);
        }
        None => {
            print_usage();
            process::exit(2);
        }
    }
}
