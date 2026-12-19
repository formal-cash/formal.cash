#!/usr/bin/env python3
"""Tiered development runner for formal_cash (Rust + Lean 4)."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]

DEFAULT_PROFILES = {
    "fast": "dev",
    "formal": "dev",
    "sim": "iteration",
    "prove": "iteration",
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
        choices=["fast", "formal", "sim", "prove", "zcash"],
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
        run("cargo", "test", "--profile", profile, "--workspace", "--lib", "--bins")
    elif args.tier == "formal":
        lake = resolve_lake()
        run(lake, "build", "FormalCash", "Tests.AxiomAudit", cwd=ROOT / "formal")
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
        )
    elif args.tier == "prove":
        print(
            f"[prove] Placeholder (profile={profile}): "
            "Plonky3 + WHIR proving via fc-pcd will be enabled in Phase 4."
        )
    elif args.tier == "zcash":
        print(
            f"[zcash] Placeholder (profile={profile}): "
            "Zcash NU8 Bonsai v7 integration via fc-zcash will be enabled in Phase 2."
        )


if __name__ == "__main__":
    main()
