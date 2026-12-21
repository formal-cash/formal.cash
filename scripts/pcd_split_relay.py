#!/usr/bin/env python3
"""Run a wallet Split and independent 4- and 7-payment branches from a saved prefix."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from pcd_relay import CHECKPOINT, Relay


LEFT = (1, 3, 5, 7, 9)
RIGHT = (2, 4, 6, 8, 10, 11, 12, 13)


class ForkRelay(Relay):
    def __init__(self, worker, output, source, parent, recovery=True):
        super().__init__(worker, output, recovery=recovery)
        self.source = source
        self.parent = parent
        self.head = CHECKPOINT + parent + 1
        self.rows = []

    def confinement(self, wallet):
        command = super().confinement(wallet)
        if command:
            command[-1] += f"(deny file-read* (subpath {json.dumps(str(self.source))}))"
        return command

    def wallet(self, ordinal):
        return self.fixture / f"w{ordinal:03}"

    def op(self, command, wallet, *paths, reject=False, crash=False):
        metrics = self.invoke(
            command, [self.public, wallet, self.head, *paths],
            wallet, reject=reject, crash=crash,
        )
        self.rows.append({"operation": command, "wallet": wallet.name, "head": self.head,
                          "expected_failure": reject, "expected_crash": crash, **metrics})
        return metrics

    def check_fork_isolation(self):
        if not self.sandbox:
            raise RuntimeError("the fork run requires macOS wallet sandboxing")
        left, right = self.split_wallets()
        for wallet, denied in [(left, right / "keys"), (right, left / "keys"),
                               (left, self.source / f"w{self.parent:03}" / "backup"),
                               (right, self.wallet(self.parent) / "backup")]:
            result = subprocess.run(
                [*self.confinement(wallet), "/bin/cat", str(denied)], cwd=wallet,
                stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            )
            if result.returncode != 1 or b"Operation not permitted" not in result.stderr:
                raise RuntimeError("wallet sandbox allowed a sibling or ancestor read")

    def split_wallets(self):
        return self.wallet(self.parent + 1), self.wallet(self.parent + 2)

    def payment(self, source, destination):
        sender = self.wallet(self.parent + source)
        recipient = self.wallet(self.parent + destination)
        outbox, inbox = sender / "outgoing", recipient / "incoming"
        self.op("restore", sender)
        self.op("prepare", sender)
        self.head += 1
        self.op("include", sender)
        self.op("finalize", sender, outbox)
        shutil.copyfile(outbox, inbox)
        self.op("receive", recipient, inbox)
        inbox.unlink()
        self.op("ack", sender, outbox)

    def run(self):
        setup = self.invoke("provision-fork", [self.source, self.parent, self.fixture])
        sender = self.wallet(self.parent)
        left, right = self.split_wallets()
        left_file, right_file = sender / "left.out", sender / "right.out"
        left_in, right_in = left / "incoming", right / "incoming"
        self.check_fork_isolation()
        if self.op("restore", sender)["amount"] != 100:
            raise RuntimeError("restored parent amount differs from the expected 100")
        if self.recovery:
            self.op("prepare", sender, reject=True)
        self.op("prepare-split", sender, crash=self.recovery)
        if self.recovery:
            (sender / "split.invoice").unlink()
            self.op("prepare-split", sender)
            self.op("finalize-split", sender, left_file, right_file, reject=True)
        self.head += 1
        self.op("include-split", sender, crash=self.recovery)
        if self.recovery:
            self.op("restore", sender, reject=True)
            right_file.mkdir()
            self.op("finalize-split", sender, left_file, right_file, reject=True)
            right_file.rmdir()
        self.op("finalize-split", sender, left_file, right_file)
        shutil.copyfile(left_file, left_in)
        if self.recovery:
            shutil.copyfile(left_file, right_in)
            self.op("receive", right, right_in, reject=True)
        self.op("receive", left, left_in, crash=self.recovery)
        if self.recovery:
            if self.op("receive", left, left_in)["duplicate"] != self.parent + 1:
                raise RuntimeError("replayed left Split delivery was not idempotent")
            self.op("ack-split", sender, 1, left_file, reject=True)
        left_in.unlink()
        self.op("ack-split", sender, 0, left_file)
        self.payment(LEFT[0], LEFT[1])
        # The right recipient starts only after the first left spend has settled.
        if self.recovery:
            retry = sender / "right.retry"
            self.op("resume-split", sender, 1, retry)
            if retry.read_bytes() != right_file.read_bytes():
                raise RuntimeError("indexed Split resend changed its ciphertext")
        else:
            retry = right_file
        shutil.copyfile(retry, right_in)
        self.op("receive", right, right_in)
        right_in.unlink()
        restored_right = self.op("restore", right)
        if restored_right["amount"] != 40 or restored_right["output_slot"] != 1:
            raise RuntimeError("right branch failed its independent slot-1 restore")
        self.op("ack-split", sender, 1, right_file)
        for ordinal in range(4, 14):
            branch = LEFT if ordinal in LEFT else RIGHT
            self.payment(branch[branch.index(ordinal) - 1], ordinal)

        final = [self.op("restore", self.wallet(self.parent + branch[-1]))
                 for branch in (LEFT, RIGHT)]
        if [note["amount"] for note in final] != [60, 40] or self.head != CHECKPOINT + self.parent + 13:
            raise RuntimeError("final branch balances or settlement height differ from the schedule")
        return {
            "parent": self.parent, "split_events": 1, "branch_payments": [4, 7],
            "final_head": self.head, "final_tips": final, "setup": setup,
            "split_wire_bytes": [left_file.stat().st_size, right_file.stat().st_size],
            "peak_worker_rss_bytes": max(row["peak_rss_bytes"] for row in self.rows),
            "measured_worker_invocations": len(self.rows),
            "rayon_threads": self.environment["RAYON_NUM_THREADS"],
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True, help="saved linear run's fixture directory")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--parent", type=int, default=64, choices=range(1, 65), metavar="1..64")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(mode=0o700, parents=True)
    relay = ForkRelay(args.worker.resolve(strict=True), output, args.source.resolve(strict=True), args.parent)
    try:
        summary = relay.run()
        (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        print(f"Split W{args.parent} once and restored both tips after 4 and 7 encrypted payments")
    finally:
        with (output / "hops.jsonl").open("w") as log:
            for row in relay.rows:
                log.write(json.dumps(row) + "\n")


if __name__ == "__main__":
    main()
