use std::path::Path;
use std::process::ExitCode;

use fc_wallet::recursive_wallet::{provision, Worker};

fn run() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode, root, layers] if mode == "provision" => {
            provision(Path::new(root), layers.parse().map_err(|_| "invalid layer count")?)
        }
        [mode, public, wallet, height, rest @ ..] => {
            let worker = Worker::open(Path::new(public), Path::new(wallet),
                height.parse().map_err(|_| "invalid fixture head")?)?;
            match (mode.as_str(), rest) {
                ("prepare", []) => worker.prepare_payment(),
                ("include", []) => worker.record_inclusion(),
                ("finalize", [out]) => worker.finalize_payment(Path::new(out)),
                ("resume", [out]) => worker.resume_pending(Path::new(out)),
                ("ack", [packet]) => worker.acknowledge(Path::new(packet)),
                ("receive", [packet]) => worker.receive_payment(Path::new(packet)),
                ("restore", []) => worker.restore_payment(),
                _ => Err("unknown wallet worker operation or arguments".into()),
            }
        }
        _ => Err("usage: fc-pcd-wallet provision <root> <layers> | <operation> <public> <wallet> <height> [packet]".into()),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => {
            // Fixture-only fault injection at a durable operation boundary.
            if let Some(operation) = std::env::args().nth(1) {
                if std::env::var("FC_PCD_FIXTURE_CRASH_AFTER").as_deref() == Ok(operation.as_str())
                {
                    std::process::exit(91);
                }
            }
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
