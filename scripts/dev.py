#!/usr/bin/env python3
"""Tiered development runner for formal_cash (Rust + Lean 4)."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

DEFAULT_PROFILES = {
    "fast": "dev",
    "formal": "dev",
    "audit-lean": "dev",
    "sim": "iteration",
    "prove": "iteration",
    "demo": "iteration",
    "zcash": "dev",
}


def resolve_lake() -> str:
    """Locate the `lake` binary on PATH or in `~/.elan/bin`."""
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    return "lake"


def resolve_tool(name: str) -> str | None:
    """Locate an external binary (e.g. `wasm-opt`, `node`) on PATH or `/opt/homebrew/bin`."""
    found = shutil.which(name)
    if found:
        return found
    brew_bin = Path("/opt/homebrew/bin") / name
    if brew_bin.exists():
        return str(brew_bin)
    return None


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "tier",
        choices=["fast", "formal", "audit-lean", "sim", "prove", "demo", "zcash"],
        help="Verification/development tier to run",
    )
    parser.add_argument(
        "--profile",
        choices=["dev", "iteration", "release"],
        default=None,
        help="Cargo build profile (defaults: dev for fast, iteration for sim/prove)",
    )
    parser.add_argument(
        "--online",
        action="store_true",
        help="Allow Cargo to fetch network dependencies (unused when offline/zero-dep)",
    )
    parser.add_argument(
        "--live",
        action="store_true",
        help="Run live network integration tests (e.g. Zcash testnet lightwalletd gRPC for `zcash` tier)",
    )
    args = parser.parse_args()

    profile = args.profile or DEFAULT_PROFILES[args.tier]
    os.chdir(ROOT)
    env = os.environ.copy()
    env.setdefault("RAYON_NUM_THREADS", "4")

    # Prepend ~/.elan/bin so `lake` / `lean` work even in minimal non-login shells.
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"

    def run(*command: str, cwd: Path = ROOT) -> None:
        subprocess.run(command, cwd=cwd, env=env, check=True)

    def build_and_verify_wasm_v8(bundle_dir: Path | None = None) -> None:
        """Build `fc-wasm-verifier` (`wasm-release`), optimize via `wasm-opt -Oz`, and verify in Node.js V8."""
        run(
            "cargo",
            "build",
            "--target",
            "wasm32-unknown-unknown",
            "--profile",
            "wasm-release",
            "-p",
            "fc-wasm-verifier",
        )
        raw_wasm = ROOT / "target" / "wasm32-unknown-unknown" / "wasm-release" / "fc_wasm_verifier.wasm"
        opt_wasm = ROOT / "target" / "wasm32-unknown-unknown" / "wasm-release" / "fc_wasm_verifier.opt.wasm"
        rel_opt_wasm = ROOT / "target" / "wasm32-unknown-unknown" / "release" / "fc_wasm_verifier.opt.wasm"

        wasm_opt = resolve_tool("wasm-opt")
        active_wasm = raw_wasm
        if wasm_opt:
            run(
                wasm_opt,
                "-Oz",
                "--strip-debug",
                "--enable-bulk-memory",
                "--enable-nontrapping-float-to-int",
                "--enable-sign-ext",
                "--enable-mutable-globals",
                str(raw_wasm),
                "-o",
                str(opt_wasm),
            )
            rel_opt_wasm.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(opt_wasm, rel_opt_wasm)
            active_wasm = opt_wasm

        node_bin = resolve_tool("node")
        if node_bin:
            wasm_test_script = ROOT / "crates" / "fc-wasm-verifier" / "tests" / "wasm_runtime_test.mjs"
            node_cmd = [node_bin, str(wasm_test_script), "--wasm", str(active_wasm)]
            if bundle_dir is not None:
                node_cmd.extend(["--bundle-dir", str(bundle_dir)])
            run(*node_cmd)

    if args.tier == "fast":
        run(
            "cargo",
            "test",
            "--profile",
            profile,
            "-p",
            "fc-boundary",
            "-p",
            "fc-csv",
            "-p",
            "fc-air",
            "-p",
            "fc-sim",
            "-p",
            "fc-zcash",
            "-p",
            "fc-wallet",
            "--lib",
            "--bins",
        )
    elif args.tier == "formal":
        lake = resolve_lake()
        run(
            lake,
            "build",
            "FormalCash",
            "Tests.AxiomAudit",
            "vectors",
            "pcd_vectors",
            "pcd_fri_bindings",
            "pcd_fri_links",
            "pcd_fri_statement",
            "pcd_fri_openings",
            "pcd_fri_preprocessing",
            "cert_export",
            "prime_air_replay",
            cwd=ROOT / "formal",
        )
        proc = subprocess.run(
            [lake, "--quiet", "exe", "vectors"],
            cwd=ROOT / "formal",
            env=env,
            capture_output=True,
            text=True,
            check=True,
        )
        fixture_path = ROOT / "fixtures" / "lean_vectors.txt"
        expected = fixture_path.read_text(encoding="utf-8")
        if proc.stdout != expected:
            sys.stderr.write(
                "[formal] ERROR: `lake exe vectors` output drifted from fixtures/lean_vectors.txt!\n"
            )
            sys.exit(1)
        print(
            f"[formal] Verified `lake exe vectors` matches fixtures/lean_vectors.txt "
            f"({len(expected.splitlines())} lines)."
        )

        run(
            lake, "--quiet", "exe", "pcd_vectors",
            str(ROOT / "fixtures" / "pcd" / "v1" / "forward"),
            str(ROOT / "fixtures" / "pcd" / "v1" / "reverse"),
            cwd=ROOT / "formal",
        )

        run(lake, "--quiet", "exe", "pcd_vectors", "--v2",
            str(ROOT / "fixtures" / "pcd" / "v2" / "claim.bin"), cwd=ROOT / "formal")

        import hashlib
        import json

        candidate_path = ROOT / "fixtures" / "pcd" / "v1" / "qualification-candidate.json"
        evidence = json.loads(candidate_path.read_text())["artifact_audit"]
        fri_catalog = ROOT / evidence["catalog"]
        if hashlib.sha256(fri_catalog.read_bytes()).hexdigest() != evidence["sha256"]["catalog.txt"]:
            sys.exit("[formal] FRI catalog differs from the qualification manifest")
        run(lake, "--quiet", "exe", "pcd_fri_bindings", str(fri_catalog), str(fri_catalog),
            cwd=ROOT / "formal")

        native_catalog = ROOT / "fixtures" / "pcd" / "v2" / "qualification-fri-bindings.txt"
        run(lake, "--quiet", "exe", "pcd_fri_bindings", "--v2",
            str(native_catalog), str(native_catalog), cwd=ROOT / "formal")

        cert_path = ROOT / "target" / "formal_cash_cert.export"
        cert_path.parent.mkdir(parents=True, exist_ok=True)
        run(lake, "--quiet", "exe", "cert_export", str(cert_path), cwd=ROOT / "formal")

        manifest = ROOT / "tools" / "fc-cert-check" / "Cargo.toml"
        offline_flag = [] if args.online else ["--offline"]
        run("cargo", "test", "--locked", *offline_flag, "--manifest-path", str(manifest))
        run("cargo", "build", "--locked", "--release", *offline_flag, "--manifest-path", str(manifest))
        checker_bin = ROOT / "tools" / "fc-cert-check" / "target" / "release" / "fc-cert-check"
        run(str(checker_bin), str(cert_path))
        run(lake, "--quiet", "exe", "prime_air_replay", cwd=ROOT / "formal")
    elif args.tier == "sim":
        run(
            "cargo",
            "run",
            "--profile",
            profile,
            "-q",
            "-p",
            "fc-sim",
            "--",
            "check-constraints",
        )
        run(
            "cargo",
            "run",
            "--profile",
            profile,
            "-q",
            "-p",
            "fc-sim",
            "--",
            "fuzz",
            "--iters",
            "100000",
        )
    elif args.tier == "prove":
        run("cargo", "test", "--profile", profile, "-p", "fc-pcd")
        run("cargo", "build", "--profile", profile, "-q", "-p", "fc-pcd", "--bin", "fc-pcd")
        target_dir = "debug" if profile == "dev" else profile
        fc_pcd_bin = ROOT / "target" / target_dir / "fc-pcd"

        with tempfile.TemporaryDirectory(prefix="fc_pcd_prove_") as tmp:
            tmpdir = Path(tmp)
            honest_kinds = ["mint", "transfer", "burn", "policy-vesting", "policy-htlc"]
            for kind in honest_kinds:
                out_file = tmpdir / f"{kind}.bin"
                run(str(fc_pcd_bin), "prove", "--kind", kind, "--out", str(out_file))
                # Fresh child-process verification of serialized ProofBundle + Zcash NU8 v7 carrier
                run(str(fc_pcd_bin), "verify", "--in", str(out_file))

            tamper_dir = tmpdir / "tampers"
            run(
                str(fc_pcd_bin),
                "emit-tampers",
                "--in",
                str(tmpdir / "transfer.bin"),
                "--out-dir",
                str(tamper_dir),
            )
            tamper_files = [
                "tamper_1_corrupt_proof_bit.bin",
                "tamper_2_swapped_public_input.bin",
                "tamper_3_wrong_carrier_opret.bin",
                "tamper_4_legacy_ecdsa_carrier.bin",
                "tamper_5_wrong_step_kind.bin",
            ]
            for tf in tamper_files:
                tpath = tamper_dir / tf
                res = subprocess.run(
                    [str(fc_pcd_bin), "verify", "--in", str(tpath)],
                    cwd=ROOT,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                if res.returncode == 0:
                    sys.stderr.write(
                        f"[prove] SOUNDNESS FAILURE: tampered bundle {tf} unexpectedly VERIFIED!\n"
                    )
                    sys.exit(1)
                print(
                    f"[prove] Fresh-process tamper check REJECTED as expected: {tf} -> "
                    f"{res.stderr.strip()}"
                )

            # Fresh-process folded 8-hop merged DAG proof + tampering checks (Phase 5.3/5.4)
            dag8_file = tmpdir / "fold_dag8.bin"
            run(str(fc_pcd_bin), "fold-prove", "--mode", "dag8", "--out", str(dag8_file))
            run(str(fc_pcd_bin), "fold-verify", "--in", str(dag8_file))

            fold_tamper_dir = tmpdir / "fold_tampers"
            run(
                str(fc_pcd_bin),
                "fold-emit-tampers",
                "--in",
                str(dag8_file),
                "--out-dir",
                str(fold_tamper_dir),
            )
            fold_tamper_files = [
                "fold_tamper_1_corrupt_proof.bin",
                "fold_tamper_2_swap_claim_digest.bin",
                "fold_tamper_3_swap_opret_root.bin",
                "fold_tamper_4_legacy_ecdsa_carrier.bin",
            ]
            for tf in fold_tamper_files:
                tpath = fold_tamper_dir / tf
                res = subprocess.run(
                    [str(fc_pcd_bin), "fold-verify", "--in", str(tpath)],
                    cwd=ROOT,
                    env=env,
                    capture_output=True,
                    text=True,
                )
                if res.returncode == 0:
                    sys.stderr.write(
                        f"[prove] SOUNDNESS FAILURE: tampered folded bundle {tf} unexpectedly VERIFIED!\n"
                    )
                    sys.exit(1)
                print(
                    f"[prove] Fresh-process folded tamper check REJECTED as expected: {tf} -> "
                    f"{res.stderr.strip()}"
                )

            print(
                f"[prove] All {len(honest_kinds)}/5 fresh-process honest proofs + 8-hop merged DAG "
                f"VERIFIED and {len(tamper_files) + len(fold_tamper_files)}/{len(tamper_files) + len(fold_tamper_files)} "
                f"tampered bundles REJECTED (profile={profile})."
            )

            # Phase 7: Optimize wasm32 WHIR verifier (`wasm-opt -Oz`) and verify live inside Node.js V8!
            run("cargo", "test", "--profile", profile, "-p", "fc-wasm-verifier")
            build_and_verify_wasm_v8(bundle_dir=tmpdir)

        run(
            "cargo",
            "test",
            "--profile",
            profile,
            "-p",
            "fc-wallet",
            "--test",
            "whir_integration",
        )
        run("cargo", "run", "--profile", profile, "-q", "-p", "fc-wallet", "--bin", "fc-wallet", "--", "demo")
    elif args.tier == "demo":
        run("cargo", "run", "--profile", profile, "-q", "-p", "fc-wallet", "--bin", "fc-wallet", "--", "demo")
        build_and_verify_wasm_v8()
    elif args.tier == "audit-lean":
        import re

        formal_dir = ROOT / "formal"
        # 1. Scan all proof & spec files for forbidden escape hatches (ignoring line/block comments)
        forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
        scan_roots = [
            formal_dir / "FormalCash" / "HashCall.lean",
            formal_dir / "FormalCash" / "Spec",
            formal_dir / "FormalCash" / "Model",
            formal_dir / "FormalCash" / "PCD",
            formal_dir / "FormalCash" / "Proofs",
            formal_dir / "FormalCash" / "AirBridge",
            formal_dir / "Tests",
        ]
        hits = []
        lean_files = []
        for root_p in scan_roots:
            if root_p.is_file():
                lean_files.append(root_p)
            elif root_p.is_dir():
                lean_files.extend(sorted(root_p.rglob("*.lean")))
        for lf in lean_files:
            in_block = False
            for lineno, line in enumerate(lf.read_text().splitlines(), 1):
                code = line
                if in_block:
                    if "-/" in code:
                        code = code.split("-/", 1)[1]
                        in_block = False
                    else:
                        continue
                while "/-" in code:
                    pre, rest = code.split("/-", 1)
                    if "-/" in rest:
                        code = pre + rest.split("-/", 1)[1]
                    else:
                        code = pre
                        in_block = True
                        break
                if "--" in code:
                    code = code.split("--", 1)[0]
                if forbidden.search(code):
                    hits.append(f"{lf.relative_to(ROOT)}:{lineno}: {line.strip()}")
        if hits:
            sys.stderr.write("[audit-lean] FAILED: forbidden tokens found:\n" + "\n".join(hits) + "\n")
            sys.exit(1)
        print(f"[audit-lean] 1/5 Escape-hatch scan CLEAN across {len(lean_files)} Lean files (0 sorry/admit/axiom/native_decide).")

        # 2. Run full `formal` tier (Lean build + AxiomAudit + vectors + cert_export + nanoda_lib + prime_air_replay)
        run(sys.executable, str(ROOT / "scripts" / "dev.py"), "formal")
        print("[audit-lean] 2/5 Lean 4 AxiomAudit (-DwarningAsError=true) + 3/5 vectors + 5/5 nanoda_lib + prime_air_replay PASSED.")

        # 4. Run Rust AIR spec parity + fc-boundary Lean differential tests
        run("cargo", "test", "--profile", profile, "-q", "-p", "fc-air", "exported_air_specs_match_fixtures_and_lean_vectors")
        run("cargo", "test", "--profile", profile, "-q", "-p", "fc-boundary", "lean_vectors_byte_for_byte_differential")
        print("[audit-lean] 4/5 Rust<->Lean AIR spec & fc-boundary differential parity PASSED.")
        print("[audit-lean] All registered Lean checks passed. The independent checker reports the exported theorem count.")
    elif args.tier == "zcash":
        run("cargo", "test", "--profile", profile, "-p", "fc-zcash")
        if args.live:
            run(
                "cargo",
                "test",
                "--profile",
                profile,
                "-p",
                "fc-zcash",
                "--",
                "--ignored",
                "--nocapture",
            )


if __name__ == "__main__":
    main()
