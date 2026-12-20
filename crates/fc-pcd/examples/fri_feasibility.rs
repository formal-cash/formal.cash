use std::path::Path;
use std::process::ExitCode;

use fc_pcd::pcd::backend::fri::{run_fork, run_linear, run_path_budget, run_respend};

fn run() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode] if mode == "paths" => run_path_budget(),
        [mode, layers] if mode == "linear" => {
            run_linear(layers.parse().map_err(|_| "expected a whole-number layer count")?)
        }
        [mode, output] if mode == "fork" => {
            let worker = std::env::current_exe().map_err(|e| e.to_string())?;
            run_fork(Path::new(output), &worker)
        }
        [mode, verifier, backup] if mode == "respend" => {
            run_respend(Path::new(verifier), Path::new(backup))
        }
        _ => Err("usage: fri_feasibility linear <layers> | fork <output-dir> | respend <verifier> <backup>".into()),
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
