use std::path::Path;
use std::process::ExitCode;

use fc_wallet::recursive_wallet::{
    audit_qualification, provision, provision_fork, provision_merge, MergeWorker, Worker,
};

fn run() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode, root] if mode == "audit-qualification" => audit_qualification(Path::new(root)),
        [mode, root, layers] if mode == "provision" => {
            provision(Path::new(root), layers.parse().map_err(|_| "invalid layer count")?)
        }
        [mode, source, parent, root] if mode == "provision-fork" => {
            provision_fork(Path::new(source), parent.parse().map_err(|_| "invalid parent ordinal")?, Path::new(root))
        }
        [mode, source, root] if mode == "provision-merge" => {
            provision_merge(Path::new(source), Path::new(root))
        }
        [mode, public, left, right, height, rest @ ..] if mode.ends_with("-merge") => {
            let worker = MergeWorker::open(Path::new(public), Path::new(left), Path::new(right),
                height.parse().map_err(|_| "invalid Merge fixture head")?)?;
            match (mode.as_str(), rest) {
                ("restore-merge", []) => worker.restore_tips(),
                ("prepare-merge", []) => worker.prepare(),
                ("include-merge", []) => worker.include(),
                ("finalize-merge" | "resume-merge", [out]) => worker.finalize(Path::new(out)),
                ("ack-merge", [packet]) => worker.acknowledge(Path::new(packet)),
                _ => Err("unknown Merge operation or arguments".into()),
            }
        }
        [mode, public, wallet, height, rest @ ..] => {
            let worker = Worker::open(Path::new(public), Path::new(wallet),
                height.parse().map_err(|_| "invalid fixture head")?)?;
            match (mode.as_str(), rest) {
                ("prepare-split", []) => worker.prepare_split(),
                ("include-split", []) => worker.include_split(),
                ("finalize-split", [left, right]) => worker.finalize_split([Path::new(left), Path::new(right)]),
                ("resume-split", [slot, out]) => worker.resume_split_slot(slot.parse().map_err(|_| "invalid slot")?, Path::new(out)),
                ("ack-split", [slot, packet]) => worker.acknowledge_split(slot.parse().map_err(|_| "invalid slot")?, Path::new(packet)),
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
        _ => Err("usage: fc-pcd-wallet provision <root> <layers> | provision-fork <source> <parent> <root> | <operation> <public> <wallet> <height> [packet]".into()),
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
