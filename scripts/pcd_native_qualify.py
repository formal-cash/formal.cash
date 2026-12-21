"""Regenerate the isolated dev_fast FCQ2 mint and two-Pay qualification."""
import argparse
import os
from pathlib import Path
import struct
import subprocess

import pcd_fri_bindings as fri
from pcd_fri_bindings import require, sha3

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "fixtures/pcd/v2"
CATALOG = FIXTURE / "qualification-fri-bindings.txt"
POLICY = {"workload": {"profile": "dev_fast"}, "fri_policy": {
    "log_blowup": 2, "max_log_arity": 2, "num_queries": 4,
    "commit_grinding_bits": 0, "query_grinding_bits": 0}}


def reports(run):
    export, queries = run / "export", run / "queries"
    mint, pay, first, second = (FIXTURE / "regtest-verifiers.txt").read_text().split()
    outputs = dict(enumerate((mint, first, second)))
    bindings = fri.read_bindings(export, POLICY)
    edges = fri.read_edges(export, bindings)
    require(edges == {first: (mint, pay), second: (first, pay)}, "wrong native recursion")
    for i, artifact in outputs.items():
        claim = (run / f"claim-{i}.bin").read_bytes()
        packet = (run / f"packet-{i}.bin").read_bytes()
        require(len(claim) == 210 and claim.startswith(b"FCQ2\x02\x00")
                and packet[:424] == b"FCI2" + struct.pack("<105I", *struct.unpack("<105H", claim)),
                "FCQ2 statement differs from packet")
        # The attached P3RCART proof repeats the accepted public words.
        proof = packet[424:]
        require(443 <= len(proof) <= 64 * 2**20 and
                proof[:443] == b"P3RCART\x00" + struct.pack("<HBBB IHI", 2, 2, 3, 1,
                                                              len(proof) - 17, 1, 105) + packet[4:424],
                "attached proof statement differs from FCQ2")
        header = (queries / f"outer-{artifact}.queries").read_text().splitlines()[0]
        require(header.split()[-1] == sha3(packet[424:]), "wrong outer proof digest")
    airs, index = fri.air_catalog(export, bindings)
    return {
        "catalog": list(fri.catalog(bindings, edges, outputs)),
        "links": list(fri.link_catalog(export, bindings, edges, dict.fromkeys(edges, (1, 1, 0)), width=105)),
        "air-catalog": airs, "air-index": index,
        "opening-pins": list(fri.opening_catalog(export, bindings, edges)),
        "preprocessing": list(fri.preprocessing_links(export, bindings, edges)),
        "lookup-counts": list(fri.lookup_count_catalog(export, bindings)),
        "query-pins": list(fri.query_catalog(queries, outputs, edges)),
    }


def write_reports(run):
    for name, lines in reports(run).items():
        (run / f"{name}.txt").write_text("\n".join(lines) + "\n")


def manifest(run):
    names = ("links", "air-catalog", "air-index", "opening-pins", "preprocessing", "lookup-counts")
    return "".join(f"{sha3((run / (name + '.txt')).read_bytes())}  {name}.txt\n" for name in names)


def lean(name, *args, reject=False):
    cmd = ["lake", "--quiet", "exe", "pcd_" + name, *args]
    result = subprocess.run(cmd, cwd=ROOT / "formal", capture_output=reject, text=True)
    if reject:
        require(result.returncode != 0 and "compiled link rows do not enforce" in (result.stderr + result.stdout),
                "Lean did not reject the altered link report")
    else:
        result.check_returncode()


def check(run):
    write_reports(run)
    require((run / "catalog.txt").read_bytes() == CATALOG.read_bytes(), "changed artifact catalog")
    require(manifest(run) == (FIXTURE / "qualification-reports.txt").read_text(), "changed compiled reports")
    lean("vectors", "--native", FIXTURE, run)
    lean("fri_bindings", "--v2", CATALOG, run / "catalog.txt")
    lean("fri_links", "--v2", CATALOG, run / "links.txt")
    lean("fri_statement", "--v2", run / "export", run / "air-index.txt")
    lean("fri_openings", "--v2", CATALOG, run / "export", run / "queries")
    lean("fri_preprocessing", "--v2", CATALOG, run / "export", run / "preprocessing.txt")


def negative_tests(run):
    # Mutate only files in this fresh test run. Always restore before the next case.
    export = run / "export"
    for path, offset in [(run / "packet-2.bin", 4), (run / "packet-1.bin", -1),
                         (run / "packet-0.bin", 447),
                         (next(export.glob("*.edge")), 0), (next(export.glob("*.program")), 0),
                         (next(export.glob("*.wiring")), len("left 105 "))]:
        original = path.read_bytes()
        altered = bytearray(original)
        altered[offset] ^= 1
        try:
            path.write_bytes(altered)
            try:
                reports(run)
            except ValueError:
                continue
            raise ValueError(f"accepted altered {path.name}")
        finally:
            path.write_bytes(original)
    lines = (run / "links.txt").read_text().splitlines()
    lines[2] = lines[3]
    bad = run / "altered-links.txt"
    bad.write_text("\n".join(lines) + "\n")
    lean("fri_links", "--v2", CATALOG, bad, reject=True)
    print("Rejected altered statement, proof, attached words, edge, program, child wiring and ALU link")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", type=Path, required=True, help="built ironwood_fri example")
    parser.add_argument("--output", type=Path, required=True, help="new directory")
    args = parser.parse_args()
    run = args.output.resolve()
    run.mkdir(parents=True)
    with (run / "commits.txt").open("wb") as out:
        subprocess.run([args.worker.resolve()], check=True, stdout=out,
                       input=(FIXTURE / "inclusions.txt").read_bytes(),
                       env=dict(os.environ, FC_FRI_DEBUG_LOOKUPS="1", FC_NATIVE_AUDIT=str(run),
                                FC_PCD_FRI_RELATION_EXPORT=str(run / "export"),
                                FC_PCD_FRI_QUERY_EXPORT=str(run / "queries")))
    check(run)
    negative_tests(run)
