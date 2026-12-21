#!/usr/bin/env python3
"""Merge two saved PR 5 wallet tips, cold-restore F, and pay G."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from pcd_split_relay import CHECKPOINT, ForkRelay


class MergeRelay(ForkRelay):
    def __init__(self, worker, output, source, parent, recovery=True):
        super().__init__(worker, output, source, parent, recovery)
        self.head = CHECKPOINT + parent + 13
        self.merge = self.fixture / "merge"
        self.tips = [self.merge / f"w{parent + offset:03}" for offset in (9, 13)]
        self.f = self.wallet(parent + 14)
        self.g = self.wallet(parent + 15)

    def merge_op(self, command, *paths, reject=False, crash=False):
        metrics = self.invoke(
            command, [self.public, *self.tips, self.head, *paths], self.merge,
            reject=reject, crash=crash,
        )
        self.rows.append({"operation": command, "wallet": "merge", "head": self.head,
                          "expected_failure": reject, "expected_crash": crash, **metrics})
        return metrics

    def check_isolation(self):
        if not self.sandbox:
            raise RuntimeError("the Merge run requires macOS wallet sandboxing")
        denied_reads = [(self.f, self.tips[0] / "backup"), (self.f, self.tips[1] / "backup"),
                        (self.f, self.source / self.tips[0].name / "backup"),
                        (self.g, self.f / "keys"), (self.merge, self.f / "keys")]
        for wallet, denied in denied_reads:
            result = subprocess.run(
                [*self.confinement(wallet), "/bin/cat", str(denied)],
                cwd=wallet, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            )
            if result.returncode != 1 or b"Operation not permitted" not in result.stderr:
                raise RuntimeError("wallet sandbox allowed an unrelated backup or key read")

    def run(self):
        setup = self.invoke("provision-merge", [self.source, self.fixture])
        for tip in self.tips:
            if (tip / "backup").read_bytes() != (self.source / tip.name / "backup").read_bytes():
                raise RuntimeError("Merge input was not copied from the saved PR 5 backup")
        self.check_isolation()
        restored = self.merge_op("restore-merge")
        if restored["restored_tips"] != 2 or sorted((restored["slot0_amount"], restored["slot1_amount"])) != [40, 60]:
            raise RuntimeError("Merge did not restore the two unequal branch balances")
        self.merge_op("prepare-merge", crash=self.recovery)
        merged = self.merge / "outgoing"
        if self.recovery:
            (self.merge / "merge.invoice").unlink()
            self.merge_op("prepare-merge")
            self.merge_op("include-merge", reject=True)
            self.merge_op("finalize-merge", merged, reject=True)
        self.head += 1
        included = self.merge_op("include-merge", crash=self.recovery)
        if [included["wire_slot0"], included["wire_slot1"]] != [1, 0]:
            raise RuntimeError("Merge did not bind the reversed consuming slots")
        for tip in self.tips:
            self.op("restore", tip, reject=True)
        if self.recovery:
            # Fail publishing after the one Merge continuation has been journaled.
            merged.mkdir()
            merge_worker = self.merge_op("finalize-merge", merged, reject=True)
            if merge_worker.get("merge_proved") != self.parent + 14:
                raise RuntimeError("publication failed before the merged packet was durable")
            merged.rmdir()
            self.merge_op("resume-merge", merged, crash=True)
            repeat = self.merge / "resent"
            self.merge_op("resume-merge", repeat)
            if repeat.read_bytes() != merged.read_bytes():
                raise RuntimeError("resumed Merge changed its encrypted delivery")
        else:
            merge_worker = self.merge_op("finalize-merge", merged)
        f_inbox = self.f / "incoming"
        shutil.copyfile(merged, f_inbox)
        self.op("receive", self.f, f_inbox, crash=self.recovery)
        if self.recovery and self.op("receive", self.f, f_inbox)["duplicate"] != self.parent + 14:
            raise RuntimeError("Merge delivery replay was not idempotent")
        f_inbox.unlink()
        self.merge_op("ack-merge", merged)
        cold_f = self.op("restore", self.f)
        if cold_f["amount"] != 100:
            raise RuntimeError("cold-restored Merge output has an unexpected balance")

        f_out, g_inbox = self.f / "outgoing", self.g / "incoming"
        self.op("prepare", self.f)
        self.head += 1
        self.op("include", self.f)
        re_spend = self.op("finalize", self.f, f_out)
        shutil.copyfile(f_out, g_inbox)
        self.op("receive", self.g, g_inbox, crash=self.recovery)
        if self.recovery and self.op("receive", self.g, g_inbox)["duplicate"] != self.parent + 15:
            raise RuntimeError("G's delivery replay was not idempotent")
        g_inbox.unlink()
        self.op("ack", self.f, f_out)
        self.op("restore", self.f, reject=True)
        final_g = self.op("restore", self.g)
        if final_g["amount"] != 100 or self.head != CHECKPOINT + self.parent + 15:
            raise RuntimeError("final wallet balance or settlement height differs from the schedule")
        return {
            "prefix_parent": self.parent, "input_wallets": [tip.name for tip in self.tips],
            "merge_events": 1, "re_spends": 1, "final_height": self.head,
            "merged_restore": cold_f, "final_restore": final_g, "setup": setup,
            "merge_proving_worker": merge_worker, "re_spend_worker": re_spend,
            "merged_packet_bytes": merged.stat().st_size, "g_packet_bytes": f_out.stat().st_size,
            "peak_worker_rss_bytes": max(row["peak_rss_bytes"] for row in self.rows),
            "measured_worker_invocations": len(self.rows),
            "rayon_threads": self.environment["RAYON_NUM_THREADS"],
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True, help="saved PR 5 run's fixture directory")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--parent", type=int, default=64, choices=range(1, 65), metavar="1..64")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(mode=0o700, parents=True)
    relay = MergeRelay(args.worker.resolve(strict=True), output, args.source.resolve(strict=True), args.parent)
    try:
        summary = relay.run()
        (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        print("Merged both saved tips, cold-restored F, and credited G in a fresh process")
    finally:
        with (output / "hops.jsonl").open("w") as log:
            for row in relay.rows:
                log.write(json.dumps(row) + "\n")


if __name__ == "__main__":
    main()
