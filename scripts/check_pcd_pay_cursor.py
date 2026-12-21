"""Check a source-sliced extraction of the pinned Pay Reader cursor in Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RECURSION = "3a69ba61f713c8400b14eb3d8f0e52caa13512c7"
CHARON = "bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9"
AENEAS = "aeneas nightly-2026.12.19-ab0f217"
RUST = "nightly-2026-11-25"
WIRE = "recursion/src/artifact/wire.rs"
IMPORTS = (
    "Aeneas.Data.Discriminant",
    "Aeneas.Std.Slice",
    "Aeneas.Std.Core.CoreOption",
    "Aeneas.Std.Core.Convert",
    "Aeneas.Std.Scalar.CheckedOps.Add",
)


def command(*args, cwd, env=None):
    subprocess.run(args, cwd=cwd, env=env, check=True)


def exact_item(pattern, text):
    matches = re.findall(pattern, text, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"Expected one pinned item matching {pattern!r}")
    return matches[0]


def cursor_source(wire):
    reader = exact_item(r"^pub\(crate\) struct Reader<'a> \{.*?^\}", wire)
    read = exact_item(r"^    pub\(crate\) fn read_bytes\(.*?^    \}", wire)
    finish = exact_item(r"^    pub\(crate\) const fn finish\(self\).*?^    \}$", wire)
    # Neither method inspects ArtifactLimits. They construct only these errors.
    return ("pub struct ArtifactLimits;\n"
            "pub enum ArtifactError { LengthOverflow, Truncated, TrailingBytes }\n"
            f"{reader}\nimpl<'a> Reader<'a> {{\n{read}\n{finish}\n}}\n")


def check(source, dist):
    def output(*args, cwd=ROOT):
        return subprocess.check_output(args, cwd=cwd, text=True).strip()

    if output("git", "rev-parse", "HEAD", cwd=source) != RECURSION:
        raise ValueError("Unexpected p3-recursion revision")
    if output("git", "status", "--porcelain", "--", WIRE, cwd=source):
        raise ValueError("The pinned Reader source has local changes")
    if not output(dist / "charon", "version").endswith(f"({CHARON})"):
        raise ValueError("Unexpected Charon release")
    if output(dist / "aeneas", "-version") != AENEAS:
        raise ValueError("Unexpected Aeneas release")

    formal = ROOT / "formal"
    lean_toolchain = (formal / "lean-toolchain").read_text().strip()
    lean = ("elan", "run", lean_toolchain, "lean", "-DwarningAsError=true")
    command("lake", "build", "+FormalCash.PCD.Backend.FriRustBatchReader", cwd=formal)
    library = dist / "backends/lean"
    paths = [formal / ".lake/build/lib/lean", library / ".lake/build/lib/lean"]
    paths.extend(sorted(library.glob(".lake/packages/*/.lake/build/lib/lean")))
    if not (paths[1] / "Aeneas.olean").is_file():
        raise ValueError("Build the pinned distribution's Lean libraries before checking")

    with tempfile.TemporaryDirectory(prefix="pcd-pay-cursor-") as temp:
        work = Path(temp)
        wire = (source / WIRE).read_bytes()
        print(f"Reader source SHA-256 {hashlib.sha256(wire).hexdigest()}", flush=True)
        (work / "source_cursor.rs").write_text(cursor_source(wire.decode()))
        charon_env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST}
        command(dist / "charon", "rustc", "--preset=aeneas", "--sysroot", "default",
                "--dest-file", "source_cursor.llbc", "--", "--crate-name", "source_cursor",
                "--crate-type=lib", "source_cursor.rs", cwd=work, env=charon_env)
        if json.loads((work / "source_cursor.llbc").read_text())["has_errors"]:
            raise ValueError("The source slice failed extraction")
        command(dist / "aeneas", "-backend", "lean", "source_cursor.llbc", "-dest", ".",
                "-namespace", "PinnedPayCursor", "-no-progress-bar", cwd=work)
        generated = (work / "SourceCursor.lean").read_text()
        if generated.count("public import Aeneas\n") != 1 or re.search(r"\b(sorry|axiom)\b", generated):
            raise ValueError("Unexpected generated Lean cursor module")
        # Narrow the generated umbrella import. The extracted definitions are unchanged.
        (work / "PayCursorNative.lean").write_text(generated.replace(
            "public import Aeneas\n", "".join(f"public import {module}\n" for module in IMPORTS)
        ))
        lean_env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [work, *paths]))}
        command(*lean, "-o", "PayCursorNative.olean", "PayCursorNative.lean", cwd=work, env=lean_env)
        command(*lean, formal / "Extraction/PayCursorRefinement.lean", cwd=work, env=lean_env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("recursion_source", type=Path, help="clean checkout at the pinned p3-recursion revision")
    parser.add_argument("aeneas_distribution", type=Path, help="pinned Charon/Aeneas bundle with built Lean libraries")
    args = parser.parse_args()
    check(args.recursion_source.resolve(), args.aeneas_distribution.resolve())
