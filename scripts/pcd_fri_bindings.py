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
    projections = {}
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
            projections[artifact] = (len(parents), slots, slot)
            require(step not in edges and bindings[step][-1] == 89 * (len(parents) + slots),
                    "wrong monetary step relation shape")
            if len(parents) == 2:
                require(set(edges[left]) == set(parents) and bindings[left][-1] == 178,
                        "Pair verifier does not reference the two archived branch tips")
            else:
                require(parents == [left], "continuation refers to a different prior output")
    require(next_output == len(outputs), "event trace omitted an output")
    return projections


def witness_rows(fields, tag):
    require(fields[0] == tag, f"missing {tag} witness indices")
    count, *wires = map(int, fields[1:])
    require(count == len(wires), f"wrong witness count for {tag}")
    return wires


def link_catalog(directory, bindings, edges, projections):
    require({path.stem for path in directory.glob("*.wiring")} == edges.keys(),
            "missing or unexpected composition wiring")
    for artifact, (left_child, right_child) in sorted(edges.items()):
        path = directory / f"{artifact}.wiring"
        left, right, output, zero, *links = [line.split() for line in path.read_text().splitlines()]
        left = witness_rows(left, "left")
        right = witness_rows(right, "right")
        output = witness_rows(output, "output")
        require(len(left) == bindings[left_child][-1] and len(right) == bindings[right_child][-1]
                and len(output) == bindings[artifact][-1], f"wiring width differs for {artifact}")
        program = bindings[artifact][1]
        text = (directory / f"{program}.program").read_text().splitlines()
        statement = next(line.split() for line in text if line.startswith("npo statement "))
        # One ordered Statement input group contains all base outputs.
        require(statement[3:] == ["1", str(len(output)), *map(str, output), "0"],
                f"Statement sink differs from the composition output for {artifact}")
        public = next(line.split() for line in text if line.startswith("public "))
        require(set(left + right) <= set(witness_rows(public, "public")),
                f"child statement target is outside the verifier public rows for {artifact}")
        if artifact not in projections:
            require(output == left + right and not links, f"wrong Pair statement order for {artifact}")
            yield f"pair {artifact} {program}"
            continue
        parents, slots, slot = projections[artifact]
        require(len(left) == 89 * parents and len(right) == 89 * (parents + slots)
                and len(output) == 89 and len(links) == len(left),
                f"wrong continuation statement layout for {artifact}")
        start = len(left) + 89 * slot
        require(output == right[start:start + 89],
                f"wrong continuation output slot {slot} for {artifact}")
        require(len(zero) == 2 and zero[0] == "zero" and f"const {zero[1]} 0 0 0 0" in text,
                f"wrong zero constant in {artifact}")
        zero_id = int(zero[1])
        adds = set()
        for line in text:
            if line.startswith("alu Add "):
                _, _, a, b, out, *_ = line.split()
                a, b, out = map(int, (a, b, out))
                adds.add((a, b, out))
                adds.add((b, a, out))
        yield f"linkset {artifact} {program} {parents} {slots} {slot}"
        yield f"zero {zero_id}"
        checked_adds = set()
        checked_links = []
        for a, b, link in zip(left, right, links):
            difference, negative, joined = witness_rows(link, "link")
            rows = {(b, difference, a), (a, negative, zero_id), (a, negative, joined)}
            require(rows <= adds, f"missing lowered ALU row for {artifact}, wires {a}/{b}")
            checked_adds.update(rows)
            checked_links.append((a, b, difference, negative, joined, zero_id))
        for row in sorted(checked_adds):
            yield "add " + " ".join(map(str, row))
        for link in checked_links:
            yield "link " + " ".join(map(str, link))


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


def air_catalog(directory, bindings):
    files = list(directory.glob("*.air-binding"))
    require({path.stem for path in files} == bindings.keys(),
            "missing or unexpected verifier AIR binding")
    report = []
    statement_index = set()
    alu_index = set()
    poseidon_index = set()
    recompose_index = set()
    air_cache = {}
    for file in sorted(files):
        version, artifact, statement, *tokens = file.read_text().split()
        require(version == "fri-air-bindings-v1" and artifact == file.stem and not len(tokens) % 4,
                f"malformed verifier AIR binding for {file.stem}")
        prep, program, _, width = bindings[artifact]
        program_lines = (directory / f"{program}.program").read_text().splitlines()
        degrees = next(line.split()[1:] for line in program_lines if line.startswith("degrees "))
        matrices = {fields[1]: fields[3] for line in program_lines
                    if (fields := line.split()) and fields[0] == "preprocessed"}
        require(len(tokens) == 4 * len(degrees) and int(statement) == len(degrees) - 1,
                f"unexpected verifier AIR order for {artifact}")
        for index in range(len(degrees)):
            tag, table, degree, digest = tokens[4 * index:4 * (index + 1)]
            require(tag == "air" and table == str(index) and degree == degrees[index]
                    and IDENTITY.fullmatch(digest), f"invalid AIR identity in {artifact}")
            if digest not in air_cache:
                data = (directory / f"{digest}.air").read_bytes()
                require(sha3(data) == digest, f"symbolic AIR digest mismatch for {digest}")
                header, *body = data.decode("ascii").splitlines()
                version, pp, main, public, periodic = header.split()
                require(version == "fri-air-v1" and int(main) > 0
                        and sum(line.startswith("period ") for line in body) == int(periodic)
                        and sum(line == "base" or line.startswith("base ") for line in body) == 1
                        and sum(line == "extension" or line.startswith("extension ") for line in body) == 1,
                        f"malformed symbolic AIR {digest}")
                lookup_count = sum(line.startswith("lookup ") for line in body)
                air_cache[digest] = (pp, int(public), lookup_count)
            pp, public, lookup_count = air_cache[digest]
            expected_lookup_count = next((int(line.split()[2]) for line in program_lines
                                          if line.startswith(f"lookups {index} ")), 0)
            require(pp == matrices.get(table, "0") and lookup_count == expected_lookup_count,
                    f"symbolic AIR layout differs from compiled table {artifact}/{index}")
            if table == statement:
                require(public == width, f"symbolic Statement width differs for {artifact}")
                statement_index.add((width, digest))
            if index == 2:
                alu_index.add(digest)
            if index == 3:
                poseidon_index.add(digest)
            if index == 4:
                recompose_index.add(digest)
            report.append(f"air {artifact} {prep} {table} {degree} {digest}")
    checked = [f"statement {digest} {width}" for width, digest in sorted(statement_index)]
    checked.extend(f"alu {digest}" for digest in sorted(alu_index))
    checked.extend(f"poseidon {digest}" for digest in sorted(poseidon_index))
    checked.extend(f"recompose {digest}" for digest in sorted(recompose_index))
    checked.extend(f"logup {digest}" for digest in sorted(air_cache))
    return report, checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="original hash-pinned archive")
    parser.add_argument("audit", type=Path, help="runtime-replay.txt and export/ from Rust")
    parser.add_argument("output", type=Path, help="destination for the Lean catalog")
    parser.add_argument("--links", type=Path, help="destination for compiled composition rows")
    parser.add_argument("--air", type=Path, help="destination for symbolic verifier AIR bindings")
    parser.add_argument("--air-index", type=Path, help="destination for the Lean AIR check index")
    args = parser.parse_args()
    if (args.air is None) != (args.air_index is None):
        parser.error("--air and --air-index must be supplied together")
    candidate = json.loads(CANDIDATE.read_text())
    lines = (args.audit / "runtime-replay.txt").read_text().splitlines()
    try:
        outputs = validate_archive(args.run, lines, candidate)
        bindings = read_bindings(args.audit / "export", candidate)
        edges = read_edges(args.audit / "export", bindings)
        projections = check_workload(lines, outputs, bindings, edges)
        report = list(catalog(bindings, edges, outputs))
        links = list(link_catalog(args.audit / "export", bindings, edges, projections)) if args.links else []
        if args.air:
            airs, index = air_catalog(args.audit / "export", bindings)
    except (ValueError, KeyError, OSError) as error:
        parser.exit(1, f"FRI artifact audit failed: {error}\n")
    args.output.write_text("\n".join(report) + "\n")
    if args.links:
        args.links.write_text("\n".join(links) + "\n")
    if args.air:
        args.air.write_text("\n".join(airs) + "\n")
        args.air_index.write_text("\n".join(index) + "\n")
        print(f"[pcd-fri] {len(airs)} symbolic AIR table instances pinned")
    print(f"[pcd-fri] {len(bindings)} compiled relations, {len(edges)} two-child verifiers, "
          f"{len(outputs)} archived outputs")


if __name__ == "__main__":
    main()
