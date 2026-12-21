#!/usr/bin/env python3
"""Drive the complete FRI wallet qualification workload from a fresh mint."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import shutil
import subprocess

from pcd_relay import Relay, quantiles
from pcd_split_relay import ForkRelay
from pcd_merge_relay import MergeRelay


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def qualify(worker, output):
    output.mkdir(mode=0o700, parents=True)
    prefix = Relay(worker, output / "prefix", recovery=False)
    fork = ForkRelay(worker, output / "fork", prefix.fixture, 64, recovery=False)
    merge = MergeRelay(worker, output / "merge", fork.fixture, 64, recovery=False)
    if not prefix.sandbox:
        raise RuntimeError("qualification requires process isolation from the macOS wallet sandbox")
    for relay in (prefix, fork, merge):
        relay.output.mkdir(mode=0o700)
    write_json(output / "manifest.json", {
        "workload": "linear64-split-4-7-merge-re-spend",
        "backend": "FRI",
        "profile": "dev_fast",
        "statement": "full claim",
        "chain": "deterministic fixture",
        "revision": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "worker_sha256": digest(worker),
        "cargo_lock_sha256": digest(Path("Cargo.lock")),
        "platform": platform.platform(),
        "compiler": subprocess.check_output(["rustc", "--version"], text=True).strip(),
        "rayon_threads": prefix.environment["RAYON_NUM_THREADS"],
        "isolation": "macOS sandbox",
        "status": "audit pending",
    })
    with (output / "hops.jsonl").open("w") as trace:
        def record(phase, row):
            trace.write(json.dumps({"phase": phase, **row}) + "\n")
            trace.flush()

        try:
            setup = prefix.invoke("provision", [prefix.fixture, 64])
            prefix.check_isolation()
            payments = []
            for i in range(65):
                row = prefix.hop(i)
                record("prefix", row)
                if i:
                    payments.append(row["finalize"])
                if i in (0, 16, 32, 48, 64):
                    print(f"Credited W{i}", flush=True)
            try:
                branch_result = fork.run()
            finally:
                for row in fork.rows:
                    record("fork", row)
            if (prefix.fixture / "w064/backup").read_bytes() != (fork.fixture / "w064/backup").read_bytes():
                raise RuntimeError("Split did not inherit the qualification prefix backup")
            print("Restored both branch tips after 4 and 7 payments", flush=True)
            try:
                merge_result = merge.run()
            finally:
                for row in merge.rows:
                    record("merge", row)
            print("Cold-restored F and credited G", flush=True)
        except (RuntimeError, OSError, KeyError) as error:
            (output / "failures.jsonl").write_text(json.dumps({"reason": str(error)}) + "\n")
            raise
    (output / "failures.jsonl").touch()
    write_json(output / "summary.json", {
        "status": "wallet workload passed; audits pending",
        "prefix_payments": len(payments),
        "prefix_setup": setup,
        "prefix_finalize_elapsed_us": quantiles([row["elapsed_us"] for row in payments]),
        "prefix_finalize_peak_rss_bytes": max(row["peak_rss_bytes"] for row in payments),
        "fork": branch_result,
        "merge": merge_result,
    })


def archive_candidate(run, certificate):
    summary = json.loads((run / "summary.json").read_text())
    replay = (run / "rust-replay.txt").read_text().splitlines()
    lean_replay = (run / "lean-workload-replay.txt").read_text()
    audit_log = (run / "lean-audit.txt").read_text()
    if (summary["prefix_payments"] != 64 or summary["fork"]["branch_payments"] != [4, 7]
            or summary["merge"]["final_height"] != 279
            or (run / "failures.jsonl").stat().st_size != 0
            or sum(line.startswith("event_trace=") for line in replay) != 79
            or "[pcd-qualification] 79 Rust replay events" not in lean_replay
            or replay[-1] != "events=79 outputs=80 consumed_notes=79 live_outputs=1 owner=G amount=100"
            or "[nanoda_lib] OK:" not in audit_log or "[audit-lean] All registered Lean checks passed." not in audit_log):
        raise RuntimeError("candidate requires a passed wallet workload, archived replay and registered checks")
    verifiers = {}
    for phase in ("prefix", "fork", "merge"):
        paths = (run / phase / "fixture/public").glob("v[0-9][0-9][0-9]")
        for path in sorted(paths):
            actual = digest(path)
            if actual != verifiers.setdefault(path.name, actual):
                raise RuntimeError(f"verifier pin drifted between stages: {path.name}")
    if set(verifiers) != {f"v{i:03}" for i in range(80)}:
        raise RuntimeError("candidate is missing approved output verifiers")
    write_json(run / "verifier-sha256.json", verifiers)
    shutil.copyfile(certificate, run / "lean-certificate.export")
    paths = ["manifest.json", "summary.json", "hops.jsonl", "failures.jsonl",
             "rust-replay.txt", "lean-audit.txt", "lean-workload-replay.txt", "lean-certificate.export",
             "verifier-sha256.json"]
    paths.extend(f"{phase}/fixture/public/fixture.profile" for phase in ("prefix", "fork", "merge"))
    write_json(run / "baseline-candidate.json", {
        "status": "candidate; PR 7 baseline freeze blocked on refinement",
        "workload": json.loads((run / "manifest.json").read_text()),
        "fri_policy": {"num_queries": 4, "log_blowup": 2, "max_log_arity": 2,
                       "commit_grinding_bits": 0, "query_grinding_bits": 0},
        "audit_checker_lock_sha256": digest(Path("tools/fc-cert-check/Cargo.lock")),
        "sha256": {path: digest(run / path) for path in paths},
        "open_audit_gates": [
            "Derive canonical union compatibility from accepted local histories and authenticated settlement, "
            "and connect the replay to the full ledger model.",
            "Prove that the pinned compiled monetary, settlement and recursive constraints imply the Lean "
            "local decomposition law, including lookup and non-primitive AIR semantics.",
        ],
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--worker", type=Path)
    mode.add_argument("--archive-candidate", type=Path, metavar="LEAN_EXPORT")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.archive_candidate:
        archive_candidate(args.output.resolve(strict=True), args.archive_candidate.resolve(strict=True))
    else:
        qualify(args.worker.resolve(strict=True), args.output.resolve())


if __name__ == "__main__":
    main()
