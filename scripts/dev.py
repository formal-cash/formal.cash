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


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "tier",
        choices=["fast", "formal", "sim", "prove", "demo", "zcash"],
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
            "cert_export",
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

        cert_path = ROOT / "target" / "formal_cash_cert.export"
        cert_path.parent.mkdir(parents=True, exist_ok=True)
        run(lake, "--quiet", "exe", "cert_export", str(cert_path), cwd=ROOT / "formal")

        manifest = ROOT / "tools" / "fc-cert-check" / "Cargo.toml"
        offline_flag = [] if args.online else ["--offline"]
        run("cargo", "test", *offline_flag, "--manifest-path", str(manifest))
        run("cargo", "build", "--release", *offline_flag, "--manifest-path", str(manifest))
        checker_bin = ROOT / "tools" / "fc-cert-check" / "target" / "release" / "fc-cert-check"
        run(str(checker_bin), str(cert_path))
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

        # Phase 7: Verify native + wasm32 WHIR verifier, C-ABI FFI WHIR tests, and fc-wallet demo!
        run("cargo", "test", "--profile", profile, "-p", "fc-wasm-verifier")
        run(
            "cargo",
            "build",
            "--target",
            "wasm32-unknown-unknown",
            "--release",
            "-p",
            "fc-wasm-verifier",
        )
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
        run("cargo", "run", "--profile", profile, "-q", "-p", "fc-wallet", "--", "demo")
    elif args.tier == "demo":
        run("cargo", "run", "--profile", profile, "-q", "-p", "fc-wallet", "--", "demo")
        run(
            "cargo",
            "build",
            "--target",
            "wasm32-unknown-unknown",
            "--release",
            "-p",
            "fc-wasm-verifier",
        )
    elif args.tier == "zcash":
        run("cargo", "test", "--profile", profile, "-p", "fc-zcash")


if __name__ == "__main__":
    main()
