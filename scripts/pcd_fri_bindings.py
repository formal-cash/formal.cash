#!/usr/bin/env python3
"""Build the Lean adapter catalog from the Rust FRI qualification export."""

import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CANDIDATE = ROOT / "fixtures/pcd/v1/qualification-candidate.json"
IDENTITY = re.compile(r"[0-9a-f]{64}")
OUTPUT = re.compile(r"relation_output=(\d+) artifact=([0-9a-f]{64})")
EVENT = re.compile(r"event_trace=(\d+) inputs=([0-9:,]*) outputs=([0-9,]+)")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha3(data):
    return hashlib.sha3_256(data).hexdigest()


def validate_archive(run, lines, candidate):
    for name, digest in candidate["sha256"].items():
        require(hashlib.sha256((run / name).read_bytes()).hexdigest() == digest,
                f"qualification archive hash differs for {name}")
    hashes = json.loads((run / "verifier-sha256.json").read_text())
    observed = [(int(m[1]), m[2]) for line in lines if (m := OUTPUT.fullmatch(line))]
    require(len(observed) == len(hashes), "incomplete output artifact replay")
    outputs = {}
    for ordinal, artifact in observed:
        name = f"v{ordinal:03}"
        require(ordinal not in outputs and name in hashes, f"unexpected output {name}")
        files = list(run.glob(f"*/fixture/public/{name}"))
        require(files, f"missing archived verifier for {name}")
        for file in files:
            data = file.read_bytes()
            require(hashlib.sha256(data).hexdigest() == hashes[name] and sha3(data) == artifact,
                    f"recompiled artifact differs from archived output {file}")
        outputs[ordinal] = artifact
    return outputs


def read_bindings(directory, candidate):
    fields = candidate["fri_policy"]
    expected_policy = (
        f"policy {candidate['workload']['profile']} {fields['log_blowup']} "
        f"{fields['max_log_arity']} {fields['num_queries']} "
        f"{fields['commit_grinding_bits']} 2 1 0"
    )
    require(fields["commit_grinding_bits"] == fields["query_grinding_bits"],
            "qualification expected the same grinding parameter at both sites")
    bindings = {}
    for file in sorted(directory.glob("*.binding")):
        artifact, prep, program, label, width, count = file.read_text().split()
        require(all(IDENTITY.fullmatch(digest) for digest in (artifact, prep, program))
                and file.name == f"{artifact}-{program}.binding",
                f"malformed binding {file.name}")
        require(artifact not in bindings, f"conflicting compiled topology for {artifact}")
        for digest, ext in ((artifact, "verifier"), (prep, "preprocessing"), (program, "program")):
            data = (directory / f"{digest}.{ext}").read_bytes()
            require(sha3(data) == digest, f"{ext} digest mismatch for {artifact}")
        header, policy, schema, *body = data.decode("ascii").splitlines()
        version, program_label, witnesses, program_width = header.split()
        schema_tag, *widths = schema.split()
        require(version == "fri-circuit-v1" and label == program_label
                and program_width == width and int(witnesses) > 0
                and policy == expected_policy and schema_tag == "schema"
                and widths == ["1"] * int(width), f"unexpected schema or policy for {artifact}")
        operations = sum(line.startswith(("const ", "input ", "alu ", "hint ", "npo "))
                         for line in body)
        sinks = sum(line.startswith("npo statement ") for line in body)
        require(operations == int(count) and sinks == 1, f"unexpected topology for {artifact}")
        bindings[artifact] = (prep, program, sha3(policy.encode("ascii")), int(width))
    require(bindings, "empty compiled circuit export")
    return bindings


def read_edges(directory, bindings):
    edges = {}
    for file in directory.glob("*.edge"):
        parent, left, right = file.read_text().split()
        require(file.name == f"{parent}-{left}-{right}.edge"
                and all(key in bindings for key in (parent, left, right))
                and parent not in edges, f"unknown or conflicting edge {file.name}")
        edges[parent] = (left, right)
    return edges


def check_workload(lines, outputs, bindings, edges):
    events = [m for line in lines if (m := EVENT.fullmatch(line))]
    require(len(events) == 79, "unexpected number of workload events")
    require(len(set(outputs.values())) == len(outputs), "duplicate output artifact")
    by_slot = {}
    next_output = 0
    for expected, event in enumerate(events):
        ordinal, inputs, amounts = event.groups()
        require(int(ordinal) == expected, "unexpected workload event order")
        parents = [by_slot[slot] for slot in inputs.split(",") if slot]
        slots = len(amounts.split(","))
        for slot in range(slots):
            artifact = outputs[next_output]
            by_slot[f"{ordinal}:{slot}"] = artifact
            next_output += 1
            require(bindings[artifact][-1] == 89, "wrong output statement width")
            if not parents:
                require(expected == 0 and artifact not in edges, "unexpected leaf output")
                continue
            left, step = edges[artifact]
            require(step not in edges and bindings[step][-1] == 89 * (len(parents) + slots),
                    "wrong monetary step relation shape")
            if len(parents) == 2:
                require(set(edges[left]) == set(parents) and bindings[left][-1] == 178,
                        "Pair verifier does not reference the two archived branch tips")
            else:
                require(parents == [left], "continuation refers to a different prior output")
    require(next_output == len(outputs), "event trace omitted an output")


def catalog(bindings, edges, outputs):
    ranks = {}
    visiting = set()

    def visit(artifact):
        require(artifact not in visiting, f"cycle at {artifact}")
        if artifact not in ranks:
            visiting.add(artifact)
            children = edges.get(artifact, ())
            ranks[artifact] = 1 + max(map(visit, children)) if children else 0
            visiting.remove(artifact)
        return ranks[artifact]

    visit(outputs[max(outputs)])
    require(ranks.keys() == bindings.keys(), "export contains artifacts outside the final graph")
    for artifact in sorted(ranks):
        prep, program, profile, width = bindings[artifact]
        left, right = edges.get(artifact, ("-", "-"))
        yield f"bind {artifact} {prep} {program} {profile} {width} {ranks[artifact]} {left} {right}"
    for ordinal, artifact in sorted(outputs.items()):
        yield f"output {ordinal} {artifact}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="original hash-pinned archive")
    parser.add_argument("audit", type=Path, help="runtime-replay.txt and export/ from Rust")
    parser.add_argument("output", type=Path, help="destination for the Lean catalog")
    args = parser.parse_args()
    candidate = json.loads(CANDIDATE.read_text())
    lines = (args.audit / "runtime-replay.txt").read_text().splitlines()
    try:
        outputs = validate_archive(args.run, lines, candidate)
        bindings = read_bindings(args.audit / "export", candidate)
        edges = read_edges(args.audit / "export", bindings)
        check_workload(lines, outputs, bindings, edges)
        report = list(catalog(bindings, edges, outputs))
    except (ValueError, KeyError, OSError) as error:
        parser.exit(1, f"FRI artifact audit failed: {error}\n")
    args.output.write_text("\n".join(report) + "\n")
    print(f"[pcd-fri] {len(bindings)} compiled relations, {len(edges)} two-child verifiers, "
          f"{len(outputs)} archived outputs")


if __name__ == "__main__":
    main()
