#!/usr/bin/env node
/**
 * Real Node.js V8 WebAssembly Runtime Verification Suite for `fc-wasm-verifier`.
 *
 * Zero-dependency ES module that:
 *   1. Instantiates `fc_wasm_verifier.opt.wasm` (or `fc_wasm_verifier.wasm`) inside V8 WebAssembly,
 *   2. Exercises `fc_wasm_alloc` / `fc_wasm_free`, `fc_wasm_verify_bundle`,
 *      `fc_wasm_verify_folded_bundle`, and `fc_wasm_verify_opret` on real Plonky3 + 120-bit
 *      KoalaBear Poseidon2-16 WHIR proof bundles (`TransferAir` single-hop + 8-hop merged DAG
 *      `FoldAir`) and Zcash NU8 v7 PQ Bonsai carrier wire transactions,
 *   3. Verifies 9/9 tampered bundles + tampered `OP_RETURN` / Legacy ECDSA carriers are REJECTED,
 *   4. Measures and reports live V8 WebAssembly verification latency (ms) and `.wasm` byte sizes.
 */

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";
import zlib from "node:zlib";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const ROOT = path.resolve(__dirname, "..", "..", "..");

// Return codes matching `crates/fc-wasm-verifier/src/lib.rs` (and `fc_wallet.h`).
const FC_WASM_VERIFY_OK = 1;
const FC_WASM_VERIFY_INVALID = 0;
const FC_WASM_ERR_BAD_ARG = -1;

const SINGLE_HOP_TAMPERS = [
  "tamper_1_corrupt_proof_bit.bin",
  "tamper_2_swapped_public_input.bin",
  "tamper_3_wrong_carrier_opret.bin",
  "tamper_4_legacy_ecdsa_carrier.bin",
  "tamper_5_wrong_step_kind.bin",
];

const FOLDED_DAG_TAMPERS = [
  "fold_tamper_1_corrupt_proof.bin",
  "fold_tamper_2_swap_claim_digest.bin",
  "fold_tamper_3_swap_opret_root.bin",
  "fold_tamper_4_legacy_ecdsa_carrier.bin",
];

function parseArgs(argv) {
  const opts = {
    wasmPath: null,
    bundleDir: null,
    iters: 5,
  };
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === "--wasm" && i + 1 < argv.length) {
      opts.wasmPath = path.resolve(argv[++i]);
    } else if (argv[i] === "--bundle-dir" && i + 1 < argv.length) {
      opts.bundleDir = path.resolve(argv[++i]);
    } else if (argv[i] === "--iters" && i + 1 < argv.length) {
      opts.iters = Math.max(1, Number.parseInt(argv[++i], 10) || 5);
    }
  }
  return opts;
}

function resolveWasmArtifact(explicitPath) {
  if (explicitPath) {
    assert.ok(fs.existsSync(explicitPath), `WASM binary not found at ${explicitPath}`);
    return explicitPath;
  }
  const candidates = [
    path.join(ROOT, "target", "wasm32-unknown-unknown", "wasm-release", "fc_wasm_verifier.opt.wasm"),
    path.join(ROOT, "target", "wasm32-unknown-unknown", "release", "fc_wasm_verifier.opt.wasm"),
    path.join(ROOT, "target", "wasm32-unknown-unknown", "wasm-release", "fc_wasm_verifier.wasm"),
    path.join(ROOT, "target", "wasm32-unknown-unknown", "release", "fc_wasm_verifier.wasm"),
  ];
  for (const candidate of candidates) {
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }
  // Build automatically if invoked cold.
  execFileSync(
    "cargo",
    ["build", "--target", "wasm32-unknown-unknown", "--profile", "wasm-release", "-p", "fc-wasm-verifier"],
    { cwd: ROOT, stdio: "inherit", env: { ...process.env, RUSTC_WRAPPER: "" } },
  );
  const built = path.join(ROOT, "target", "wasm32-unknown-unknown", "wasm-release", "fc_wasm_verifier.wasm");
  assert.ok(fs.existsSync(built), "Failed to build fc_wasm_verifier.wasm");
  return built;
}

function resolveFcPcdBin() {
  const candidates = [
    path.join(ROOT, "target", "release", "fc-pcd"),
    path.join(ROOT, "target", "iteration", "fc-pcd"),
    path.join(ROOT, "target", "debug", "fc-pcd"),
  ];
  for (const bin of candidates) {
    if (fs.existsSync(bin)) {
      return bin;
    }
  }
  execFileSync(
    "cargo",
    ["build", "--profile", "iteration", "-q", "-p", "fc-pcd", "--bin", "fc-pcd"],
    { cwd: ROOT, stdio: "inherit", env: { ...process.env, RUSTC_WRAPPER: "" } },
  );
  const built = path.join(ROOT, "target", "iteration", "fc-pcd");
  assert.ok(fs.existsSync(built), "Failed to build fc-pcd CLI binary");
  return built;
}

/**
 * Decode unsigned LEB128 varint used by `postcard` v1.
 */
function readVarint(buf, offset) {
  let value = 0;
  let shift = 0;
  let pos = offset;
  while (pos < buf.length) {
    const byte = buf[pos++];
    value += (byte & 0x7f) * (2 ** shift);
    if ((byte & 0x80) === 0) {
      return { value, next: pos };
    }
    shift += 7;
    assert.ok(shift <= 35, "postcard u32/usize varint overflow");
  }
  throw new Error("Unexpected EOF while decoding postcard varint");
}

/**
 * Extract `opret_bytes` (32 B) and `carrier_tx_wire` directly from a serialized `ProofBundle`.
 */
function extractCarrierFromProofBundle(bundleBytes) {
  const magic = Buffer.from(bundleBytes.subarray(0, 4)).toString("ascii");
  assert.equal(magic, "FCP4", `Expected FCP4 ProofBundle magic, got ${magic}`);
  let pos = 4;
  pos = readVarint(bundleBytes, pos).next; // version: u16
  pos = readVarint(bundleBytes, pos).next; // step_kind enum discriminant

  const pubLenRes = readVarint(bundleBytes, pos);
  pos = pubLenRes.next;
  for (let i = 0; i < pubLenRes.value; i++) {
    pos = readVarint(bundleBytes, pos).next; // public_inputs[i]: u32
  }

  const opretBytes = bundleBytes.subarray(pos, pos + 32);
  assert.equal(opretBytes.length, 32);
  pos += 32;

  const whirLenRes = readVarint(bundleBytes, pos);
  pos = whirLenRes.next + whirLenRes.value;

  const txLenRes = readVarint(bundleBytes, pos);
  pos = txLenRes.next;
  const carrierTxWire = bundleBytes.subarray(pos, pos + txLenRes.value);
  assert.equal(pos + txLenRes.value, bundleBytes.length, "ProofBundle trailing bytes mismatch");
  return { opretBytes, carrierTxWire };
}

function populateBundleDirectory(dir) {
  const fcPcd = resolveFcPcdBin();
  const env = { ...process.env, RAYON_NUM_THREADS: process.env.RAYON_NUM_THREADS || "4" };
  const transferPath = path.join(dir, "transfer.bin");
  const tamperDir = path.join(dir, "tampers");
  const dag8Path = path.join(dir, "fold_dag8.bin");
  const foldTamperDir = path.join(dir, "fold_tampers");

  execFileSync(fcPcd, ["prove", "--kind", "transfer", "--out", transferPath], { cwd: ROOT, env, stdio: "inherit" });
  execFileSync(fcPcd, ["emit-tampers", "--in", transferPath, "--out-dir", tamperDir], { cwd: ROOT, env, stdio: "inherit" });
  execFileSync(fcPcd, ["fold-prove", "--mode", "dag8", "--out", dag8Path], { cwd: ROOT, env, stdio: "inherit" });
  execFileSync(fcPcd, ["fold-emit-tampers", "--in", dag8Path, "--out-dir", foldTamperDir], { cwd: ROOT, env, stdio: "inherit" });
}

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 0 ? 0.5 * (sorted[mid - 1] + sorted[mid]) : sorted[mid];
}

function mean(values) {
  return values.reduce((acc, v) => acc + v, 0) / values.length;
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const wasmPath = resolveWasmArtifact(opts.wasmPath);
  const wasmBytes = fs.readFileSync(wasmPath);
  const gzipBytes = zlib.gzipSync(wasmBytes, { level: 9 });

  const rawSibling = wasmPath.endsWith(".opt.wasm")
    ? wasmPath.replace(/\.opt\.wasm$/, ".wasm")
    : null;
  const rawSizeInfo = rawSibling && fs.existsSync(rawSibling)
    ? `raw=${fs.statSync(rawSibling).size} B (${(fs.statSync(rawSibling).size / 1024).toFixed(2)} KB) -> `
    : "";

  const tCompile0 = performance.now();
  const { instance } = await WebAssembly.instantiate(wasmBytes, {});
  const instantiateMs = performance.now() - tCompile0;

  const {
    memory,
    fc_wasm_alloc,
    fc_wasm_free,
    fc_wasm_verify_bundle,
    fc_wasm_verify_folded_bundle,
    fc_wasm_verify_opret,
  } = instance.exports;

  assert.ok(memory instanceof WebAssembly.Memory, "Missing exported WebAssembly.Memory");
  assert.equal(typeof fc_wasm_alloc, "function");
  assert.equal(typeof fc_wasm_free, "function");
  assert.equal(typeof fc_wasm_verify_bundle, "function");
  assert.equal(typeof fc_wasm_verify_folded_bundle, "function");
  assert.equal(typeof fc_wasm_verify_opret, "function");

  console.log(
    `[wasm-v8] Loaded ${path.relative(ROOT, wasmPath)}: ${rawSizeInfo}` +
      `wasm=${wasmBytes.length} B (${(wasmBytes.length / 1024).toFixed(2)} KB), ` +
      `gzip=${gzipBytes.length} B (${(gzipBytes.length / 1024).toFixed(2)} KB), ` +
      `instantiate=${instantiateMs.toFixed(2)} ms (Node ${process.version})`,
  );

  /**
   * Allocate WASM linear memory via `fc_wasm_alloc`, copy `bytes`, invoke `fn(ptr, len)`,
   * and guarantee deallocation via `fc_wasm_free`.
   */
  function withWasmBytes(bytes, fn) {
    const len = bytes.length;
    const ptr = fc_wasm_alloc(len) >>> 0;
    assert.notEqual(ptr, 0, "fc_wasm_alloc returned null pointer");
    try {
      if (len > 0) {
        new Uint8Array(memory.buffer, ptr, len).set(bytes);
      }
      return fn(ptr, len);
    } finally {
      fc_wasm_free(ptr, len);
    }
  }

  // 1. Null-pointer / bad-argument FFI safety guards inside V8 WASM
  assert.equal(fc_wasm_verify_bundle(0, 16), FC_WASM_ERR_BAD_ARG);
  assert.equal(fc_wasm_verify_folded_bundle(0, 16), FC_WASM_ERR_BAD_ARG);
  assert.equal(fc_wasm_verify_opret(0, 16, 0, 32), FC_WASM_ERR_BAD_ARG);

  let tempDirCreated = null;
  let bundleDir = opts.bundleDir;
  if (!bundleDir) {
    tempDirCreated = fs.mkdtempSync(path.join(os.tmpdir(), "fc_wasm_v8_"));
    bundleDir = tempDirCreated;
  }

  try {
    const transferPath = path.join(bundleDir, "transfer.bin");
    const dag8Path = path.join(bundleDir, "fold_dag8.bin");
    if (!fs.existsSync(transferPath) || !fs.existsSync(dag8Path)) {
      populateBundleDirectory(bundleDir);
    }

    // 2. Single-hop TransferAir ProofBundle verification + V8 timing
    const transferBytes = fs.readFileSync(transferPath);
    const warmupSingleRc = withWasmBytes(transferBytes, (p, n) => fc_wasm_verify_bundle(p, n));
    assert.equal(warmupSingleRc, FC_WASM_VERIFY_OK, "Honest TransferAir bundle failed WASM warmup verify");

    const singleTimingsMs = [];
    for (let i = 0; i < opts.iters; i++) {
      const rc = withWasmBytes(transferBytes, (p, n) => {
        const t0 = performance.now();
        const res = fc_wasm_verify_bundle(p, n);
        singleTimingsMs.push(performance.now() - t0);
        return res;
      });
      assert.equal(rc, FC_WASM_VERIFY_OK, "Honest TransferAir bundle failed WASM verify");
    }

    console.log(
      `[wasm-v8] TransferAir ProofBundle (${(transferBytes.length / 1024).toFixed(2)} KB) ` +
        `VERIFIED (rc=${FC_WASM_VERIFY_OK}): median=${median(singleTimingsMs).toFixed(2)} ms, ` +
        `mean=${mean(singleTimingsMs).toFixed(2)} ms, min=${Math.min(...singleTimingsMs).toFixed(2)} ms (n=${opts.iters})`,
    );

    // 3. Direct Zcash NU8 v7 PQ Bonsai carrier + 32-byte KoalaBear Poseidon2 OP_RETURN check
    const { opretBytes, carrierTxWire } = extractCarrierFromProofBundle(transferBytes);
    let opretMs = 0;
    const opretRc = withWasmBytes(carrierTxWire, (txPtr, txLen) =>
      withWasmBytes(opretBytes, (opPtr, opLen) => {
        const t0 = performance.now();
        const res = fc_wasm_verify_opret(txPtr, txLen, opPtr, opLen);
        opretMs = performance.now() - t0;
        return res;
      }),
    );
    assert.equal(opretRc, FC_WASM_VERIFY_OK, "Honest Zcash NU8 v7 PQ Bonsai carrier OP_RETURN check failed");

    // Also verify frozen NU8 v7 Bonsai fixture (`fixtures/zcash_nu8_v7_bonsai_opret.json`)
    const fixturePath = path.join(ROOT, "fixtures", "zcash_nu8_v7_bonsai_opret.json");
    const fixture = JSON.parse(fs.readFileSync(fixturePath, "utf8"));
    const fixtureTx = Buffer.from(fixture.raw_tx_hex, "hex");
    const fixtureOpret = Buffer.from(fixture.opret_commitment, "hex");
    const fixtureRc = withWasmBytes(fixtureTx, (txPtr, txLen) =>
      withWasmBytes(fixtureOpret, (opPtr, opLen) => fc_wasm_verify_opret(txPtr, txLen, opPtr, opLen)),
    );
    assert.equal(fixtureRc, FC_WASM_VERIFY_OK, "Frozen Zcash NU8 v7 Bonsai fixture failed fc_wasm_verify_opret");

    // Tampered OP_RETURN commitment MUST be rejected (rc = 0)
    const badOpret = Uint8Array.from(opretBytes);
    badOpret[0] ^= 0x01;
    const badOpretRc = withWasmBytes(carrierTxWire, (txPtr, txLen) =>
      withWasmBytes(badOpret, (opPtr, opLen) => fc_wasm_verify_opret(txPtr, txLen, opPtr, opLen)),
    );
    assert.equal(badOpretRc, FC_WASM_VERIFY_INVALID, "Tampered OP_RETURN unexpectedly verified");

    console.log(
      `[wasm-v8] Zcash NU8 v7 PQ Bonsai fc_wasm_verify_opret (${carrierTxWire.length} B tx) ` +
        `VERIFIED in ${opretMs.toFixed(2)} ms (+ frozen fixture OK, tampered OP_RETURN REJECTED)`,
    );

    // 4. 5/5 Tampered single-hop ProofBundles MUST be rejected (rc = 0)
    const tamperDir = path.join(bundleDir, "tampers");
    for (const tf of SINGLE_HOP_TAMPERS) {
      const badBytes = fs.readFileSync(path.join(tamperDir, tf));
      const badRc = withWasmBytes(badBytes, (p, n) => fc_wasm_verify_bundle(p, n));
      assert.equal(badRc, FC_WASM_VERIFY_INVALID, `SOUNDNESS FAILURE: tampered bundle ${tf} verified in WASM!`);
    }
    // Also check Legacy ECDSA tampered carrier directly via `fc_wasm_verify_opret`
    const legacyBundle = fs.readFileSync(path.join(tamperDir, "tamper_4_legacy_ecdsa_carrier.bin"));
    const legacyExtracted = extractCarrierFromProofBundle(legacyBundle);
    const legacyOpretRc = withWasmBytes(legacyExtracted.carrierTxWire, (txPtr, txLen) =>
      withWasmBytes(legacyExtracted.opretBytes, (opPtr, opLen) =>
        fc_wasm_verify_opret(txPtr, txLen, opPtr, opLen),
      ),
    );
    assert.equal(legacyOpretRc, FC_WASM_VERIFY_INVALID, "Legacy ECDSA carrier unexpectedly passed fc_wasm_verify_opret");

    // 5. Constant-size 8-hop merged DAG FoldedPcdBundle verification + V8 timing
    const dag8Bytes = fs.readFileSync(dag8Path);
    const warmupFoldRc = withWasmBytes(dag8Bytes, (p, n) => fc_wasm_verify_folded_bundle(p, n));
    assert.equal(warmupFoldRc, FC_WASM_VERIFY_OK, "Honest 8-hop FoldedPcdBundle failed WASM warmup verify");

    const foldTimingsMs = [];
    for (let i = 0; i < opts.iters; i++) {
      const rc = withWasmBytes(dag8Bytes, (p, n) => {
        const t0 = performance.now();
        const res = fc_wasm_verify_folded_bundle(p, n);
        foldTimingsMs.push(performance.now() - t0);
        return res;
      });
      assert.equal(rc, FC_WASM_VERIFY_OK, "Honest 8-hop FoldedPcdBundle failed WASM verify");
    }

    console.log(
      `[wasm-v8] 8-hop Merged DAG FoldedPcdBundle (${(dag8Bytes.length / 1024).toFixed(2)} KB) ` +
        `VERIFIED (rc=${FC_WASM_VERIFY_OK}): median=${median(foldTimingsMs).toFixed(2)} ms, ` +
        `mean=${mean(foldTimingsMs).toFixed(2)} ms, min=${Math.min(...foldTimingsMs).toFixed(2)} ms (n=${opts.iters})`,
    );

    // 6. 4/4 Tampered 8-hop FoldedPcdBundles MUST be rejected (rc = 0)
    const foldTamperDir = path.join(bundleDir, "fold_tampers");
    for (const tf of FOLDED_DAG_TAMPERS) {
      const badBytes = fs.readFileSync(path.join(foldTamperDir, tf));
      const badRc = withWasmBytes(badBytes, (p, n) => fc_wasm_verify_folded_bundle(p, n));
      assert.equal(badRc, FC_WASM_VERIFY_INVALID, `SOUNDNESS FAILURE: tampered folded bundle ${tf} verified in WASM!`);
    }

    const totalTampers = SINGLE_HOP_TAMPERS.length + FOLDED_DAG_TAMPERS.length;
    console.log(
      `[wasm-v8] PASS: Honest TransferAir + 8-hop FoldAir + NU8 v7 OP_RETURN VERIFIED; ` +
        `${totalTampers}/${totalTampers} tampered bundles + 2 carrier tampers REJECTED inside V8 WebAssembly.`,
    );
  } finally {
    if (tempDirCreated) {
      fs.rmSync(tempDirCreated, { recursive: true, force: true });
    }
  }
}

main().catch((err) => {
  console.error("[wasm-v8] ERROR:", err);
  process.exit(1);
});
