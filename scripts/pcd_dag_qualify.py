"""Audit the native 64/4+7/Merge/re-spend circuit graph for both Pair orders."""
import argparse
from pathlib import Path
import subprocess

import pcd_fri_bindings as fri
from pcd_fri_bindings import require, sha3
from pcd_native_qualify import FIXTURE, POLICY, ROOT

PINS = FIXTURE / "qualification-dag.txt"


def reports(run):
    directory = run / "export"
    bindings = fri.read_bindings(directory, POLICY)
    edges = fri.read_edges(directory, bindings)
    mint = (FIXTURE / "regtest-verifiers.txt").read_text().split()[0]
    identities = [mint]
    projections = {}
    pairs = set()
    steps = {}
    for line in (FIXTURE / "regtest-workload.txt").read_text().splitlines():
        kind, *parents, output = line.split()
        identities.append(output)
        left, step = edges[output]
        action = kind.rstrip("01")
        require(steps.setdefault(action, step) == step and step not in edges,
                "different step verifier for the same action")
        if kind == "merge":
            require(edges[left] == tuple(parents), "incorrect ordered Pair children")
            pairs.add(left)
            projections[output] = (2, 1, 0)
        else:
            require(parents == [left], "incorrect unary parent")
            projections[output] = {"pay": (1, 1, 0), "split0": (1, 2, 0),
                                   "split1": (1, 2, 1)}[kind]
    require(len(set(identities)) == len(identities) == 82 and len(pairs) == 2
            and len(steps) == 3 and len(bindings) == 87 and len(edges) == 83,
            "wrong DAG profile")
    require(all(bindings[v][-1] == 105 for v in identities), "bad FCQ2 width")
    roots = set(identities) - {c for children in edges.values() for c in children}
    require(len(roots) == 2, "expected both re-spend orders")
    airs, index = fri.air_catalog(directory, bindings)
    return {
        "catalog": list(fri.catalog(bindings, edges, dict(enumerate(identities)), roots=roots)),
        "links": list(fri.link_catalog(directory, bindings, edges, projections, width=105)),
        "air-catalog": airs, "air-index": index,
        "openings": list(fri.opening_catalog(directory, bindings, edges)),
        "preprocessing": list(fri.preprocessing_links(directory, bindings, edges)),
        "lookups": list(fri.lookup_count_catalog(directory, bindings)),
    }


def regenerate(run):
    pins = []
    for name, lines in reports(run).items():
        path = run / f"{name}.txt"
        path.write_text("\n".join(lines) + "\n")
        pins.append(f"{sha3(path.read_bytes())}  {path.name}")
    return "\n".join(pins) + "\n"


def check(run):
    require(regenerate(run) == PINS.read_text(), "compiled native DAG differs from pinned reports")
    catalog = run / "catalog.txt"
    export = run / "export"
    for name, args in [
        ("bindings", [catalog, catalog]),
        ("links", [catalog, run / "links.txt"]),
        ("statement", [export, run / "air-index.txt"]),
        ("openings", [catalog, export]),
        ("preprocessing", [catalog, export, run / "preprocessing.txt"]),
    ]:
        subprocess.run(["lake", "--quiet", "exe", f"pcd_fri_{name}", "--dag", *args],
                       cwd=ROOT / "formal", check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="directory containing the native workload export/")
    check(parser.parse_args().run.resolve())
