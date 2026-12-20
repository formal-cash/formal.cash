#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
echo "Building libfc_wallet.a for aarch64-apple-ios (--release)..."
RUSTC_WRAPPER="" cargo build --release --target aarch64-apple-ios --lib -p fc-wallet
ls -lh "$ROOT/target/aarch64-apple-ios/release/libfc_wallet.a"
