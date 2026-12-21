"""Check the source-sliced Pay cursor and KoalaBear-D4 reads in Lean."""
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
ASSEMBLY = "recursion/src/artifact/assembly.rs"
LIMITS = "recursion/src/verifier/limits.rs"
ARTIFACT = "recursion/src/artifact/mod.rs"
MMCS = "recursion/src/artifact/native/mmcs.rs"
FRI = "recursion/src/artifact/native/fri.rs"
IMPORTS = (
    "Aeneas.Data.Discriminant",
    "Aeneas.Std.Slice",
    "Aeneas.Std.Core.CoreOption",
    "Aeneas.Std.Core.Convert",
    "Aeneas.Std.Scalar.CheckedOps.Add",
    "Aeneas.Std.Scalar.CheckedOps.Mul",
    "Aeneas.Std.Scalar.Pow",
    "Aeneas.Std.Scalar.CoreConvertNum",
    "Aeneas.Std.Array.ArraySlice",
)


def command(*args, cwd, env=None):
    subprocess.run(args, cwd=cwd, env=env, check=True)


def exact_item(pattern, text):
    matches = re.findall(pattern, text, re.M | re.S)
    if len(matches) != 1:
        raise ValueError(f"Expected one pinned item matching {pattern!r}")
    return matches[0]


def cursor_source(wire, scalar_limit, container_limit):
    reader = exact_item(r"^pub\(crate\) struct Reader<'a> \{.*?^\}", wire)
    read = exact_item(r"^    pub\(crate\) fn read_bytes\(.*?^    \}", wire)
    finish = exact_item(r"^    pub\(crate\) const fn finish\(self\).*?^    \}$", wire)
    read_u32 = exact_item(r"^    pub\(crate\) fn read_u32\(.*?^    \}", wire)
    native_field = exact_item(r"^    pub\(crate\) fn read_field<.*?^    \}", wire)
    # Keep the upstream scalar charge and U32 branch. The slice records the
    # canonical word instead of its native Montgomery representation.
    charge = exact_item(r"^        let scalar_elements = self.*?^        self.scalar_elements = scalar_elements;", native_field)
    charge = charge.replace("self.limits.verifier.max_total_scalar_elements", "SCALAR_LIMIT")
    u32_branch = exact_item(r"^            FieldWidth::U32 => \{.*?^            \}", native_field)
    read_word = exact_item(r"^                let value = self.read_u32\(\)\?;$", u32_branch)
    exact_item(r"<F as QuotientMap<u32>>::from_canonical_checked\(value\)\s*"
               r"\.ok_or\(ArtifactError::NonCanonicalField\)", u32_branch)
    read_extension = exact_item(r"^    pub\(crate\) fn read_extension<.*?^    \}", wire)
    exact_item(r"EF::from_basis_coefficients_fn\(\|_\| \{", read_extension)
    exact_item(r"match self.read_field\(encoding\) \{", read_extension)
    koala = (f"    fn read_koalabear(&mut self) -> Result<u32, ArtifactError> {{\n{charge}\n"
             f"        {read_word.strip()}\n"
             "        if value < KOALABEAR_PRIME { Ok(value) } else { Err(ArtifactError::NonCanonicalField) }\n"
             "    }")
    # This is the first-order success path for the four coefficients, in
    # basis order. It avoids extracting the generic closure in read_extension.
    d4 = """    fn read_d4(&mut self) -> Result<[u32; 4], ArtifactError> {
        let c0 = self.read_koalabear()?;
        let c1 = self.read_koalabear()?;
        let c2 = self.read_koalabear()?;
        let c3 = self.read_koalabear()?;
        Ok([c0, c1, c2, c3])
    }"""
    product = exact_item(r"^pub\(crate\) fn checked_product\(.*?^\}", wire)
    remaining = exact_item(r"^    pub\(crate\) const fn remaining\(.*?^    \}", wire)
    native_vector = exact_item(r"^    pub\(crate\) fn read_vec_limited<.*?^    \}", wire)
    header = exact_item(r"^        let raw_count = self.read_u32\(\)\?;.*?(?=^        self.charge_container::<T>)",
                        native_vector)
    # For the deployed 64-bit reader the u32-to-usize conversion widens.
    header = header.replace(
        "usize::try_from(raw_count).map_err(|_| ArtifactError::LengthOverflow)?",
        "raw_count as usize",
    ).replace("self.limits.max_container_entries", "CONTAINER_LIMIT")
    native_charge = exact_item(r"^    pub\(crate\) fn charge_streamed_vec<.*?^    \}", wire)
    count_charge = exact_item(r"^        let entries = count.checked_add\(1\).*?(?=^        let storage)",
                              native_charge).rstrip().replace("self.limits.max_container_entries", "CONTAINER_LIMIT")
    # Project away the host-layout byte budget and reservation. A successful
    # native vector read must already have passed these wire-count checks.
    vector = ("    fn read_vector_header(&mut self, component: &'static str, max_count: usize, "
              "minimum_item_bytes: usize) -> Result<usize, ArtifactError> {\n"
              f"{header}{count_charge}\n"
              "        self.container_entries = actual_entries;\n"
              "        Ok(count)\n"
              "    }")
    # The pinned cap and final-polynomial guards use this same predicate.
    power = "fn accepts_power_of_two_length(length: usize) -> bool { length != 0 && length.is_power_of_two() }"
    return ("const KOALABEAR_PRIME: u32 = 0x7f000001;\n"
            f"const SCALAR_LIMIT: usize = {scalar_limit};\n"
            f"const CONTAINER_LIMIT: usize = {container_limit};\n"
            "pub struct ArtifactLimits;\n"
            "pub enum ArtifactError { LengthOverflow, Truncated, TrailingBytes, NonCanonicalField, "
            "DecodeLimitExceeded { component: &'static str, actual: usize, limit: usize } }\n"
            f"{product}\n{power}\n{reader}\nimpl<'a> Reader<'a> {{\n{read}\n{read_u32}\n"
            f"{koala}\n{d4}\n{remaining}\n{vector}\n{finish}\n}}\n")


def check(source, dist):
    def output(*args, cwd=ROOT):
        return subprocess.check_output(args, cwd=cwd, text=True).strip()

    if output("git", "rev-parse", "HEAD", cwd=source) != RECURSION:
        raise ValueError("Unexpected p3-recursion revision")
    if output("git", "status", "--porcelain", "--", WIRE, ASSEMBLY, LIMITS, ARTIFACT, MMCS, FRI, cwd=source):
        raise ValueError("The pinned Reader, suite binding or limits have local changes")
    if not output(dist / "charon", "version").endswith(f"({CHARON})"):
        raise ValueError("Unexpected Charon release")
    if output(dist / "aeneas", "-version") != AENEAS:
        raise ValueError("Unexpected Aeneas release")

    exact_item(r"^ordinary_impl!\(KoalaBearD4Poseidon2BinaryConfig, KoalaBear, "
               r"BinomialExtensionField<KoalaBear, 4>, 8, FieldEncoding::u32\(\), "
               r"koala_bear_d4_poseidon2_binary\);$", (source / ASSEMBLY).read_text())
    scalar_shift = int(exact_item(r"^\s+max_total_scalar_elements: 1 << (\d+),$",
                                  (source / LIMITS).read_text()))

    container_shift = int(exact_item(r"^\s+max_container_entries: 1 << (\d+),$",
                                     (source / ARTIFACT).read_text()))
    exact_item(r"if roots.is_empty\(\) \|\| !roots.len\(\).is_power_of_two\(\) \{",
               exact_item(r"^pub\(crate\) fn read_merkle_cap<.*?^\}", (source / MMCS).read_text()))
    exact_item(r"if final_poly.is_empty\(\) \|\| !final_poly.len\(\).is_power_of_two\(\) \{",
               exact_item(r"^pub\(crate\) fn read_fri_proof<.*?^\}", (source / FRI).read_text()))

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
        (work / "source_cursor.rs").write_text(cursor_source(wire.decode(), 1 << scalar_shift, 1 << container_shift))
        charon_env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST}
        command(dist / "charon", "rustc", "--preset=aeneas", "--sysroot", "default",
                "--dest-file", "source_cursor.llbc", "--", "--crate-name", "source_cursor",
                "--crate-type=lib", "--edition=2024", "source_cursor.rs", cwd=work, env=charon_env)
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
