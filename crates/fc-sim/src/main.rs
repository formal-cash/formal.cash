use std::env;
use std::process;
use std::time::Instant;

use fc_sim::{DEFAULT_FUZZ_ITERS, DEFAULT_FUZZ_SEED, FuzzConfig, run_check_constraints, run_fuzz};

fn print_usage() {
    eprintln!("usage:");
    eprintln!("  fc-sim check-constraints");
    eprintln!("  fc-sim fuzz [--iters <N>] [--seed <S>]");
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
