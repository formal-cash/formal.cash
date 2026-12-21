use std::path::Path;
use std::process::ExitCode;

use fc_pcd::pcd::backend::fri::{
    prepare_cold_merge_with_statement, run_cold_merge_with_statement,
    run_cold_monetary_respend_with_statement, run_fork, run_linear, run_monetary_fork,
    run_monetary_prefix, run_path_budget, run_pay_ab, run_respend, ClaimStatement,
};

fn cold_statement(args: &[String]) -> Result<ClaimStatement, String> {
    match args {
        [] => Ok(ClaimStatement::Full),
        [mode] if mode == "full" => Ok(ClaimStatement::Full),
        [mode] if mode == "digest" => Ok(ClaimStatement::Digest),
        _ => Err("expected optional claim encoding (full or digest)".into()),
    }
}

fn run() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode] if mode == "paths" => run_path_budget(),
        [mode, layers] if mode == "linear" => {
            run_linear(layers.parse().map_err(|_| "expected a whole-number layer count")?)
        }
        [mode, layers] if mode == "monetary" => {
            run_monetary_prefix(layers.parse().map_err(|_| "expected a whole-number layer count")?, 100)
        }
        [mode, order] if mode == "monetary-fork" && (order == "forward" || order == "reverse") => {
            run_monetary_fork(order == "reverse")
        }
        [mode, encoding, layers] if mode == "pay-ab" && (encoding == "full" || encoding == "digest") => {
            run_pay_ab(layers.parse().map_err(|_| "expected a whole-number layer count")?, encoding == "digest")
        }
        [mode, order, tips, encoding @ ..] if mode == "cold-prepare" && (order == "forward" || order == "reverse") => {
            prepare_cold_merge_with_statement(order == "reverse", Path::new(tips), cold_statement(encoding)?)
        }
        [mode, order, tips, merged, encoding @ ..] if mode == "cold-merge" && (order == "forward" || order == "reverse") => {
            run_cold_merge_with_statement(order == "reverse", Path::new(tips), Path::new(merged), cold_statement(encoding)?)
        }
        [mode, order, merged, encoding @ ..] if mode == "cold-monetary-respend" && (order == "forward" || order == "reverse") => {
            run_cold_monetary_respend_with_statement(order == "reverse", Path::new(merged), cold_statement(encoding)?)
        }
        [mode, output] if mode == "fork" => {
            let worker = std::env::current_exe().map_err(|e| e.to_string())?;
            run_fork(Path::new(output), &worker)
        }
        [mode, verifier, backup] if mode == "respend" => {
            run_respend(Path::new(verifier), Path::new(backup))
        }
        _ => Err("usage: fri_feasibility linear <layers> | monetary <layers> | monetary-fork <forward|reverse> | pay-ab <full|digest> <layers> | cold-prepare <order> <tips> [full|digest] | cold-merge <order> <tips> <merged> [full|digest] | cold-monetary-respend <order> <merged> [full|digest] | fork <output-dir> | respend <verifier> <backup>".into()),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
