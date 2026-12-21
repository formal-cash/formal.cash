#!/usr/bin/env python3
"""Drive the PCD v1 linear fixture through independent wallet invocations."""

import argparse
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import sys
import time

CHECKPOINT = 200
CHECKPOINTS = {1, 2, 4, 8, 16, 32, 64}


def quantiles(values):
    values = sorted(values)
    return {
        "p50": statistics.median(values),
        "p95": values[math.ceil(len(values) * .95) - 1],
        "maximum": values[-1],
    }


class Relay:
    def __init__(self, worker, output, recovery):
        self.worker = worker
        self.output = output
        self.fixture = output / "fixture"
        self.public = self.fixture / "public"
        self.recovery = recovery
        self.sandbox = "/usr/bin/sandbox-exec" if platform.system() == "Darwin" else None
        self.environment = dict(os.environ)
        self.environment.pop("FC_PCD_FIXTURE_CRASH_AFTER", None)
        self.environment.setdefault("RAYON_NUM_THREADS", "4")
        self.measure = ["/usr/bin/time", "-l"] if self.sandbox else []

    def confinement(self, wallet):
        if not self.sandbox:
            return []
        fixture, public, own = map(lambda p: json.dumps(str(p)), (self.fixture, self.public, wallet))
        profile = (
            "(version 1)(allow default)"
            f"(deny file-read* (require-all (subpath {fixture}) "
            f"(require-not (subpath {public})) (require-not (subpath {own}))))"
            f"(deny file-write* (require-all (subpath {fixture}) (require-not (subpath {own}))))"
        )
        return [self.sandbox, "-p", profile]

    def invoke(self, command, args, wallet=None, reject=False, crash=False):
        prefix = self.confinement(wallet) if wallet else []
        started = time.monotonic_ns()
        env = self.environment if not crash else {
            **self.environment, "FC_PCD_FIXTURE_CRASH_AFTER": command,
        }
        result = subprocess.run(
            [*self.measure, *prefix, str(self.worker), command, *map(str, args)],
            cwd=wallet or self.output, env=env, text=True, capture_output=True,
        )
        if (crash and result.returncode != 91) or (not crash and (result.returncode == 0) == reject):
            raise RuntimeError(f"{command} unexpected exit {result.returncode}")
        rss = re.search(r"(\d+)\s+maximum resident set size", result.stderr)
        metrics = {key: int(value) for key, value in re.findall(r"(\w+)=(\d+)", result.stdout)}
        return {
            "elapsed_us": (time.monotonic_ns() - started) // 1000,
            "peak_rss_bytes": int(rss[1]) if rss else None,
            **metrics,
        }

    def operation(self, command, wallet, height, packet=None, reject=False, crash=False):
        args = [self.public, wallet, height]
        if packet is not None:
            args.append(packet)
        return self.invoke(command, args, wallet, reject, crash)

    def check_isolation(self):
        if self.sandbox:
            mint = self.fixture / "mint"
            result = subprocess.run(
                [*self.confinement(mint), "/bin/cat", str(self.fixture / "w000" / "keys")],
                cwd=mint, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            )
            if result.returncode != 1 or b"Operation not permitted" not in result.stderr:
                raise RuntimeError("wallet sandbox did not deny sibling wallet keys")

    def hop(self, i):
        sender = self.fixture / ("mint" if i == 0 else f"w{i - 1:03}")
        recipient = self.fixture / f"w{i:03}"
        before, after = CHECKPOINT + i, CHECKPOINT + i + 1
        outbox, inbox = sender / "outgoing", recipient / "incoming"
        row = {"ordinal": i, "height": after}
        row["prepare"] = self.operation("prepare", sender, before, crash=self.recovery)
        if self.recovery:
            # The spend resumes from the journal even if the transient invoice is gone.
            (sender / "invoice").unlink()
            self.operation("prepare", sender, before)
            self.operation("finalize", sender, before, outbox, reject=True)
        row["inclusion"] = self.operation("include", sender, after, crash=self.recovery)
        if self.recovery:
            self.operation("resume", sender, before, outbox, reject=True)
            outbox.mkdir()
            self.operation("finalize", sender, after, outbox, reject=True)
            outbox.rmdir()
            row["finalize"] = self.operation("resume", sender, after, outbox, crash=True)
        else:
            row["finalize"] = self.operation("finalize", sender, after, outbox)
        shutil.copyfile(outbox, inbox)
        if self.recovery:
            original = inbox.read_bytes()
            corrupted = bytearray(original)
            corrupted[len(corrupted) // 2] ^= 1
            inbox.write_bytes(corrupted)
            self.operation("receive", recipient, after, inbox, reject=True)
            inbox.write_bytes(original)
            if i > 0:
                misdirected = recipient / "misdirected"
                shutil.copyfile(sender / "incoming", misdirected)
                self.operation("receive", recipient, after, misdirected, reject=True)
        row["receive"] = self.operation("receive", recipient, after, inbox, crash=self.recovery)
        if self.recovery:
            resent = sender / "resent"
            self.operation("resume", sender, after, resent)
            assert resent.read_bytes() == inbox.read_bytes()
            duplicate = self.operation("receive", recipient, after, inbox)
            assert duplicate["duplicate"] == i
            self.operation("restore", recipient, before, reject=True)
            backup = recipient / "backup"
            stored = backup.read_bytes()
            modified = bytearray(stored)
            modified[len(modified) // 2] ^= 1
            backup.write_bytes(modified)
            self.operation("restore", recipient, after, reject=True)
            backup.write_bytes(stored)
        row["acknowledge"] = self.operation("ack", sender, after, outbox)
        if i == 0 or i in CHECKPOINTS:
            row["restore"] = self.operation("restore", recipient, after)
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--layers", type=int, default=64, choices=range(1, 65), metavar="1..64")
    parser.add_argument("--recovery", action="store_true", help="exercise retry and rejection paths")
    args = parser.parse_args()
    worker, output = args.worker.resolve(strict=True), args.output.resolve()
    output.mkdir(mode=0o700, parents=True)
    relay = Relay(worker, output, args.recovery)
    manifest = {
        "fixture": "pcd-v1-linear-wallet", "layers": args.layers, "carrier": "simulated fixture",
        "profile": "fri-dev-fast", "isolation": "macOS sandbox" if relay.sandbox else "wallet working directory",
        "rayon_threads": relay.environment["RAYON_NUM_THREADS"], "recovery": args.recovery,
    }
    (output / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    try:
        setup = relay.invoke("provision", [relay.fixture, args.layers])
        relay.check_isolation()
        rows = []
        with (output / "hops.jsonl").open("w") as log:
            for i in range(args.layers + 1):
                row = relay.hop(i)
                rows.append(row)
                log.write(json.dumps(row) + "\n")
                log.flush()
                if i == 0 or i in CHECKPOINTS or i == args.layers:
                    print(f"credited W{i} in fresh processes", flush=True)
    except (RuntimeError, OSError) as error:
        (output / "failures.jsonl").write_text(json.dumps({"reason": str(error)}) + "\n")
        raise
    else:
        (output / "failures.jsonl").touch()
    payments = rows[1:]
    counts = [stage for row in rows for key, stage in row.items() if isinstance(stage, dict)]
    max_rss = max((op["peak_rss_bytes"] for op in counts if op["peak_rss_bytes"] is not None), default=None)
    summary = {
        "verified_payments": len(payments),
        "setup": setup,
        "measured_worker_invocations": len(counts),
        "peak_worker_rss_bytes": max_rss,
        "worker_elapsed_us": sum(op["elapsed_us"] for op in counts),
        "finalize_elapsed_us": quantiles([row["finalize"]["elapsed_us"] for row in payments]),
        "receive_elapsed_us": quantiles([row["receive"]["elapsed_us"] for row in payments]),
        "first_eight": payments[:8], "last_eight": payments[-8:],
        "final_backup": str(relay.fixture / f"w{args.layers:03}" / "backup"),
    }
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"verified {args.layers} encrypted FRI payments across fresh wallet processes")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError) as error:
        sys.exit(str(error))
