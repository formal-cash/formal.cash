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


def link_catalog(directory, bindings, edges, projections, *, width=89):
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
        require(len(left) == width * parents and len(right) == width * (parents + slots)
                and len(output) == width and len(links) == len(left),
                f"wrong continuation statement layout for {artifact}")
        start = len(left) + width * slot
        require(output == right[start:start + width],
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


def catalog(bindings, edges, outputs, *, roots=None):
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

    for root in roots if roots is not None else [outputs[max(outputs)]]:
        visit(root)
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


def symbolic_layout(path):
    lines = path.read_text().splitlines()
    _, prep, main, _, periodic = lines[0].split()
    require(periodic == "0", "qualification opening layout expects no periodic AIR columns")
    degrees = []
    roots = []
    weight = 0
    lookups = 0
    next_main = next_prep = False
    for line in lines[1:]:
        record, *payload = line.split()
        op, *fields = payload or [""]
        if record == "node":
            if op in {"badd", "bsub", "eadd", "esub"}:
                degree = max(degrees[int(field)] for field in fields)
            elif op in {"bmul", "emul"}:
                degree = sum(degrees[int(field)] for field in fields)
            elif op in {"bneg", "eneg", "lift"}:
                degree = degrees[int(fields[0])]
            elif op in {"main", "prep", "perm", "first", "last"}:
                degree = 1
            else:
                require(op in {"bc", "ec", "public", "challenge", "terminal", "transition"},
                        f"unexpected symbolic AIR node {op}: {path.name}")
                degree = 0
            next_main |= op == "main" and fields[0] == "1"
            next_prep |= op == "prep" and fields[0] == "1"
            degrees.append(degree)
        elif record in {"base", "extension"} and op:
            roots.extend(map(int, [op, *fields]))
        elif record == "lookup":
            lookups += 1
            weight += int(fields[1])
    highest = max(degrees[root] for root in roots)
    quotient_log = (max(highest, 2) - 2).bit_length()
    return tuple(map(str, (main, int(next_main), prep, int(next_prep), quotient_log, lookups, weight)))


def opening_catalog(directory, bindings, edges):
    children = {child for pair in edges.values() for child in pair}
    layout_files = {p.stem: p for p in directory.glob("*.opening-layout")}
    require(layout_files.keys() == children, "missing or unexpected child opening layout")
    symbolic = {}
    for child, path in sorted(layout_files.items()):
        header, *records = [line.split() for line in path.read_text().splitlines()]
        prep, program, _, _ = bindings[child]
        require(header == ["child-layout-v1", child, prep], f"opening layout identity differs: {child}")
        _, *air_rows = (directory / f"{child}.air-binding").read_text().splitlines()
        program_lines = (directory / f"{program}.program").read_text().splitlines()
        prep_order = sorted((int(row[2]), row[1]) for line in program_lines
                            if (row := line.split()) and row[0] == "preprocessed")
        tables = [record for record in records if record[0] == "table"]
        require(len(tables) == len(air_rows)
                and records[len(tables):] == [["preprocessing", i] for _, i in prep_order],
                f"child preprocessing order differs: {child}")
        for record, row in zip(tables, air_rows):
            _, table, degree, air = row.split()
            if air not in symbolic:
                symbolic[air] = symbolic_layout(directory / f"{air}.air")
            require(record == ["table", table, degree, *symbolic[air]],
                    f"child opening layout differs from symbolic AIR {child}/{table}")
        yield f"{path.name} {sha3(path.read_bytes())}"
    observed = {p.stem: p for p in directory.glob("*.openings")}
    require(observed.keys() == {f"{parent}-{slot}" for parent in edges for slot in range(2)},
            "missing or unexpected recursive opening report")
    for parent, children in sorted(edges.items()):
        for slot, child in enumerate(children):
            path = observed[f"{parent}-{slot}"]
            header, *_ = path.read_text().splitlines()
            require(header.split() == ["child-openings-v1", parent, str(slot), child, bindings[child][0]],
                    f"opening report differs from its verifier edge {parent}/{slot}")
            yield f"{path.name} {sha3(path.read_bytes())}"


def query_catalog(directory, outputs, edges):
    reports = {path.stem: path for path in directory.glob("*.queries")}
    expected = {f"outer-{artifact}": ["outer-queries-v1", artifact] for artifact in outputs.values()}
    expected.update({
        f"child-{parent}-{slot}": ["child-queries-v1", parent, str(slot), child]
        for parent, children in edges.items() for slot, child in enumerate(children)
    })
    require(reports.keys() == expected.keys(), "missing or unexpected FRI query report")
    for name, prefix in sorted(expected.items()):
        path = reports[name]
        header, *_ = path.read_text().splitlines()
        fields = header.split()
        if prefix[0] == "outer-queries-v1":
            require(len(fields) == 3 and fields[:2] == prefix and IDENTITY.fullmatch(fields[2]),
                    f"accepted outer proof identity differs: {name}")
        else:
            require(fields == prefix, f"authenticated child query route differs: {name}")
        yield f"{path.name} {sha3(path.read_bytes())}"


def admission_catalog(directory, outputs, bindings):
    reports = {path.stem: path for path in directory.glob("*.admission")}
    require(reports.keys() == {f"outer-{artifact}" for artifact in outputs.values()},
            "missing or unexpected portable admission record")
    for ordinal, artifact in sorted(outputs.items()):
        stem = f"outer-{artifact}"
        query_header = (directory / f"{stem}.queries").read_text().splitlines()[0].split()
        require(len(query_header) == 3 and query_header[:2] == ["outer-queries-v1", artifact],
                f"unexpected outer query identity at output {ordinal}")
        path = reports[stem]
        header, *_ = path.read_text().splitlines()
        fields = header.split()
        require(len(fields) == 6
                and fields[:4] == ["admitted-statement-v1", artifact, bindings[artifact][0], query_header[2]],
                f"portable import identity differs at output {ordinal}")
        yield f"{ordinal} {artifact} {query_header[2]} {sha3(path.read_bytes())}"


def trace_commitment_catalog(directory, outputs):
    reports = {path.stem: path for path in directory.glob("trace-*.commitment")}
    require(reports.keys() == {f"trace-{artifact}" for artifact in outputs.values()},
            "missing or unexpected main trace commitment report")
    for ordinal, artifact in sorted(outputs.items()):
        path = reports[f"trace-{artifact}"]
        fields = path.read_text().split()
        require(len(fields) == 4 and fields[:3] == ["main-trace-v1", str(ordinal), artifact]
                and IDENTITY.fullmatch(fields[3]), f"main trace identity differs at output {ordinal}")
        yield f"{ordinal} {artifact} {fields[3]} {sha3(path.read_bytes())}"


def lookup_count_catalog(directory, bindings):
    reports = {path.stem: path for path in directory.glob("*.lookup-counts")}
    require(reports.keys() == bindings.keys(), "missing or unexpected lookup count report")
    terms_by_air = {}
    for artifact, path in sorted(reports.items()):
        header, *rows, terminal = [line.split() for line in path.read_text().splitlines()]
        require(header == ["fri-lookup-counts-v1", artifact], f"lookup count identity differs: {artifact}")
        _, *air_rows = (directory / f"{artifact}.air-binding").read_text().splitlines()
        require(len(rows) == len(air_rows), f"lookup count table coverage differs: {artifact}")
        sent_total = received_total = 0
        for row, air_row in zip(rows, air_rows):
            _, index, degree, air = air_row.split()
            if air not in terms_by_air:
                terms_by_air[air] = sum(
                    line.startswith("tuple ")
                    for line in (directory / f"{air}.air").read_text().splitlines()
                )
            require(len(row) == 6 and row[:4] == ["table", index, str(1 << int(degree)), str(terms_by_air[air])],
                    f"lookup count geometry differs: {artifact}/{index}")
            sent, received = map(int, row[4:])
            require(sent >= 0 and received >= 0, f"negative lookup count: {artifact}/{index}")
            sent_total += sent
            received_total += received
        require(terminal == ["total", str(sent_total), str(received_total)]
                and sent_total == received_total and sent_total < 2130706433,
                f"lookup count totals differ or exceed the KoalaBear bound: {artifact}")
        yield f"{artifact} {len(rows)} {sent_total} {received_total} {sha3(path.read_bytes())}"


def preprocessing_links(directory, bindings, edges):
    paths = {path.stem: path for path in directory.glob("*.preprocessing-links")}
    require(paths.keys() == {f"{parent}-{slot}" for parent in edges for slot in range(2)},
            "missing or unexpected preprocessing linkage")
    modulus = 2130706433
    inverse = pow(2 ** 32, -1, modulus)
    for parent, children in sorted(edges.items()):
        program = bindings[parent][1]
        lines = (directory / f"{program}.program").read_text().splitlines()
        public = next(line.split() for line in lines if line.startswith("public "))
        public = set(witness_rows(public, "public"))
        constants = set()
        adds = set()
        for line in lines:
            if line.startswith("const "):
                constants.add(tuple(map(int, line.split()[1:])))
            if line.startswith("alu Add "):
                a, b, out = map(int, line.split()[2:5])
                adds.add((a, b, out))
                adds.add((b, a, out))
        for slot, child in enumerate(children):
            prep = bindings[child][0]
            cap = (directory / f"{prep}.preprocessing").read_bytes()
            require(len(cap) == 33 and cap[0] == 1, f"unexpected preprocessing cap for {child}")
            encoded = [int.from_bytes(cap[i:i + 4], "little") for i in range(1, 33, 4)]
            require(all(word < modulus for word in encoded), f"invalid preprocessing cap for {child}")
            approved = [(word * inverse) % modulus for word in encoded]
            path = paths[f"{parent}-{slot}"]
            header, *pin_lines = [line.split() for line in path.read_text().splitlines()]
            require(header == ["child-preprocessing-v1", parent, str(slot), child, prep]
                    and len(pin_lines) == len(approved), f"unexpected preprocessing links: {path.name}")
            yield f"commit {parent} {slot} {child} {prep}"
            checked_adds = set()
            checked_constants = set()
            checked_pins = []
            for pin, word in zip(pin_lines, approved):
                require(pin[0] == "pin", "invalid preprocessing wire record")
                target, literal, diff, neg, joined, zero, *coeffs = map(int, pin[1:])
                require(target in public and coeffs == [word, 0, 0, 0],
                        f"preprocessing input or approved word differs: {path.name}")
                literals = {(literal, word, 0, 0, 0), (zero, 0, 0, 0, 0)}
                rows = {(target, neg, zero), (target, neg, joined)}
                if word != 0:
                    rows.add((literal, diff, target))
                else:
                    require(diff == target, f"zero preprocessing equality was not lowered: {path.name}")
                require(joined == diff and literals <= constants and rows <= adds,
                        f"compiled preprocessing linkage differs: {path.name}")
                checked_constants.update(literals)
                checked_adds.update(rows)
                checked_pins.append((target, literal, diff, neg, joined, zero, word))
            for row in sorted(checked_constants):
                yield "const " + " ".join(map(str, row))
            for row in sorted(checked_adds):
                yield "add " + " ".join(map(str, row))
            for pin in checked_pins:
                yield "pin " + " ".join(map(str, pin))
            yield "end"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="original hash-pinned archive")
    parser.add_argument("audit", type=Path, help="runtime-replay.txt and export/ from Rust")
    parser.add_argument("output", type=Path, help="destination for the Lean catalog")
    parser.add_argument("--links", type=Path, help="destination for compiled composition rows")
    parser.add_argument("--air", type=Path, help="destination for symbolic verifier AIR bindings")
    parser.add_argument("--air-index", type=Path, help="destination for the Lean AIR check index")
    parser.add_argument("--openings", type=Path, help="destination for checked child opening export pins")
    parser.add_argument("--preprocessing-links", type=Path,
                        help="destination for checked child preprocessing wiring")
    parser.add_argument("--lookup-counts", type=Path,
                        help="destination for checked counts from committed preprocessing")
    parser.add_argument("--query-pins", type=Path,
                        help="destination for authenticated query report identities")
    parser.add_argument("--trace-pins", type=Path,
                        help="destination for matched archived and recompiled trace commitments")
    parser.add_argument("--admission-pins", type=Path,
                        help="destination for exact portable proof Statement report pins")
    args = parser.parse_args()
    if (args.air is None) != (args.air_index is None):
        parser.error("--air and --air-index must be supplied together")
    if args.openings and not args.air:
        parser.error("--openings requires --air and --air-index")
    if args.lookup_counts and not args.air:
        parser.error("--lookup-counts requires --air and --air-index")
    if args.preprocessing_links and not args.openings:
        parser.error("--preprocessing-links requires --openings")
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
        if args.openings:
            opening_pins = list(opening_catalog(args.audit / "export", bindings, edges))
        if args.admission_pins:
            admission_pins = list(admission_catalog(args.audit / "queries", outputs, bindings))
        if args.trace_pins:
            trace_pins = list(trace_commitment_catalog(args.audit / "queries", outputs))
        if args.query_pins:
            query_pins = list(query_catalog(args.audit / "queries", outputs, edges))
        if args.lookup_counts:
            lookup_counts = list(lookup_count_catalog(args.audit / "export", bindings))
        if args.preprocessing_links:
            prep_links = list(preprocessing_links(args.audit / "export", bindings, edges))
    except (ValueError, KeyError, OSError) as error:
        parser.exit(1, f"FRI artifact audit failed: {error}\n")
    args.output.write_text("\n".join(report) + "\n")
    if args.links:
        args.links.write_text("\n".join(links) + "\n")
    if args.air:
        args.air.write_text("\n".join(airs) + "\n")
        args.air_index.write_text("\n".join(index) + "\n")
        print(f"[pcd-fri] {len(airs)} symbolic AIR table instances pinned")
    if args.openings:
        args.openings.write_text("\n".join(opening_pins) + "\n")
        print(f"[pcd-fri] {len(opening_pins)} child opening layout and route records pinned")
    if args.preprocessing_links:
        args.preprocessing_links.write_text("\n".join(prep_links) + "\n")
    if args.admission_pins:
        args.admission_pins.write_text("\n".join(admission_pins) + "\n")
        print(f"[pcd-fri] {len(admission_pins)} portable admission reports pinned")
    if args.trace_pins:
        args.trace_pins.write_text("\n".join(trace_pins) + "\n")
        print(f"[pcd-fri] {len(trace_pins)} matched archived and recompiled trace commitments pinned")
    if args.query_pins:
        args.query_pins.write_text("\n".join(query_pins) + "\n")
        print(f"[pcd-fri] {len(query_pins)} authenticated query reports pinned")
    if args.lookup_counts:
        args.lookup_counts.write_text("\n".join(lookup_counts) + "\n")
        maximum = max(int(row.split()[2]) for row in lookup_counts)
        print(f"[pcd-fri] {len(lookup_counts)} exact lookup count reports, maximum {maximum} per side")
    print(f"[pcd-fri] {len(bindings)} compiled relations, {len(edges)} two-child verifiers, "
          f"{len(outputs)} archived outputs")


if __name__ == "__main__":
    main()
