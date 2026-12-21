#!/usr/bin/env python3
"""Run and summarize a macOS cold monetary FRI comparison."""

import argparse
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
from time import monotonic_ns


ORDERS = ("forward", "reverse")
CLAIMS = {"full": ("full",), "digest": ("digest",)}
ID_PACKINGS = {"u8": ("digest", "u8"), "u16": ("digest", "u16")}
SETTLEMENT_PATHS = {"baseline": ("digest", "u8"), "shared": ("digest", "u8")}
FRI_POLICIES = {name: ("digest", "u8", name) for name in ("dev_fast", "pq_120")}
STAGES = ("pair", "merge-step", "merge-link", "respend-step", "respend-link")
RSS_BUDGET_BYTES = 2**30


def measure(worker, log, threads, args, sandbox=None):
    command = ["/usr/bin/time", "-l"]
    if sandbox:
        command.extend(("/usr/bin/sandbox-exec", "-p", sandbox))
    start = monotonic_ns()
    with log.with_suffix(".log").open("w") as stdout, log.with_suffix(".time").open("w") as stderr:
        subprocess.run(
            [*command, worker, *args],
            check=True,
            stdout=stdout,
            stderr=stderr,
            env={**os.environ, "RAYON_NUM_THREADS": str(threads)},
        )
    elapsed_us = (monotonic_ns() - start) // 1000
    timing = log.with_suffix(".time").read_text()
    peak = int(re.search(r"(\d+)\s+maximum resident set size", timing)[1])
    stages = [
        dict(re.findall(r"(\w+)=(\[[^\]]*\]|\S+)", line))
        for line in log.with_suffix(".log").read_text().splitlines()
        if line.startswith("stage=")
    ]
    return {"elapsed_us": elapsed_us, "peak_rss_bytes": peak, "stages": stages}


def summarize(trials, variants):
    result = {}
    for threads in (2, 4):
        result[threads] = {}
        for mode in variants:
            runs = [r for r in trials if r["threads"] == threads and r["mode"] == mode]
            phases = ("merge", "respend")
            stages = [s for r in runs for phase in phases for s in r[phase]["stages"]]
            metrics = {
                "total_ms": median(sum(r[p]["elapsed_us"] for p in phases) for r in runs) / 1000,
                "timing_ms": {p: median(r[p]["elapsed_us"] for r in runs) / 1000 for p in phases},
                "peak_rss_mib": {p: max(r[p]["peak_rss_bytes"] for r in runs) / 2**20 for p in phases},
                "stages": {},
            }
            if variants == FRI_POLICIES:
                peak_bytes = max(r[p]["peak_rss_bytes"] for p in phases for r in runs)
                metrics["rss_budget"] = {
                    "limit_bytes": RSS_BUDGET_BYTES,
                    "peak_bytes": peak_bytes,
                    "within_limit": peak_bytes <= RSS_BUDGET_BYTES,
                }
            for stage in STAGES:
                rows = [s for s in stages if s["stage"] == f"cold-{stage}" and "proof_bytes" in s]
                samples = [
                    int(s["sampled_peak_rss_kib"][5:-1]) / 1024 for s in stages
                    if s["stage"] == f"cold-{stage}" and s.get("sampled_peak_rss_kib", "").startswith("Some(")
                ]
                metrics["stages"][stage] = {
                    "public_width": int(rows[0]["public_width"]),
                    "degree_bits": sorted({tuple(json.loads(r["degree_bits"])) for r in rows}),
                    "alu_rows": sorted({
                        int(r["alu_rows"].removeprefix("Some(").removesuffix(")"))
                        for r in rows if r.get("alu_rows", "None") != "None"
                    }),
                    "prove_ms": median(int(r["prove_us"]) for r in rows) / 1000,
                    "proof_bytes": sorted({int(r["proof_bytes"]) for r in rows}),
                    "sample_peak_mib": max(samples, default=None),
                }
            result[threads][mode] = metrics
    return result


def check_policy(mode, reading):
    policies = [stage["profile"] for stage in reading["stages"] if stage["stage"] == "cold-policy"]
    if policies != [mode]:
        raise RuntimeError(f"expected FRI profile {mode}, worker reported {policies}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    comparisons = {"claims": CLAIMS, "external-ids": ID_PACKINGS,
                   "settlement-paths": SETTLEMENT_PATHS, "fri-policy": FRI_POLICIES}
    parser.add_argument("--compare", choices=comparisons, default="claims")
    parser.add_argument("--baseline-worker", type=Path)
    opts = parser.parse_args()
    if (opts.compare == "settlement-paths") != (opts.baseline_worker is not None):
        parser.error("--baseline-worker is required for --compare settlement-paths")
    variants = comparisons[opts.compare]
    worker, out = opts.worker.resolve(strict=True), opts.output.resolve()
    workers = dict.fromkeys(variants, worker)
    if opts.baseline_worker:
        workers["baseline"] = opts.baseline_worker.resolve(strict=True)
    out.mkdir(parents=True)
    tips = {(mode, order): out / f"tips-{mode}-{order}" for mode in variants for order in ORDERS}
    sandbox = "(version 1)(allow default)" + "".join(
        f"(deny file-read* (subpath {json.dumps(str(path))}))" for path in tips.values()
    )
    for (mode, order), path in tips.items():
        preparation = measure(workers[mode], out / f"prepare-{mode}-{order}", 4,
                              ("cold-prepare", order, path, *variants[mode]))
        if opts.compare == "fri-policy":
            check_policy(mode, preparation)
    for order in ORDERS:
        for tip in ("tip-0.note", "tip-1.note"):
            claims = [(tips[mode, order] / tip).read_bytes()[4:182] for mode in variants]
            if claims[0] != claims[1] or len(claims[0]) != 178:
                raise RuntimeError(f"tip claim differs between encodings: {order} {tip}")

    trials = []
    merged_claims = {}
    with (out / "trials.jsonl").open("w") as raw:
        for repeat in range(1, 4):
            thread_order = (2, 4) if repeat % 2 else (4, 2)
            for order in ORDERS:
                for threads in thread_order:
                    modes = list(variants)
                    if (repeat + threads // 2 + ORDERS.index(order)) % 2 == 0:
                        modes.reverse()
                    for mode in modes:
                        name = f"{mode}-{order}-{threads}t-r{repeat}"
                        merged = out / name
                        merge = measure(workers[mode], out / f"{name}-merge", threads,
                                        ("cold-merge", order, tips[mode, order], merged, *variants[mode]))
                        claim = (merged / "merged.note").read_bytes()[4:182]
                        if len(claim) != 178 or claim != merged_claims.setdefault(order, claim):
                            raise RuntimeError(f"merged claim differs between encodings: {name}")
                        respend = measure(workers[mode], out / f"{name}-respend", threads,
                                          ("cold-monetary-respend", order, merged, *variants[mode]), sandbox)
                        if opts.compare == "fri-policy":
                            check_policy(mode, merge)
                            check_policy(mode, respend)
                        trial = dict(name=name, mode=mode, order=order, threads=threads,
                                     repeat=repeat, merge=merge, respend=respend)
                        trials.append(trial)
                        print(json.dumps(trial), file=raw, flush=True)
                        print(f"Verified {name}", flush=True)
    (out / "summary.json").write_text(json.dumps(summarize(trials, variants), indent=2) + "\n")


if __name__ == "__main__":
    main()
