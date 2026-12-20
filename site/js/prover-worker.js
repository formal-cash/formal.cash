/**
 * Dedicated Web Worker running `fc_wasm_verifier.opt.wasm` so real 120-bit
 * KoalaBear Poseidon2-16 WHIR proving + verifying never blocks the UI thread.
 */

let wasmExports = null;
let wasmBytesLen = 0;

async function ensureWasm(wasmUrl) {
  if (wasmExports) return wasmExports;
  const resp = await fetch(wasmUrl);
  if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status}) at ${wasmUrl}`);
  const bytes = await resp.arrayBuffer();
  wasmBytesLen = bytes.byteLength;
  const { instance } = await WebAssembly.instantiate(bytes, {});
  wasmExports = instance.exports;
  return wasmExports;
}

function bytesToHex(u8) {
  let out = "";
  for (let i = 0; i < u8.length; i++) {
    out += u8[i].toString(16).padStart(2, "0");
  }
  return out;
}

function verifyInWasm(e, buf, isFolded) {
  const ptr = e.fc_wasm_alloc(buf.length);
  if (!ptr) throw new Error("fc_wasm_alloc returned null");
  try {
    new Uint8Array(e.memory.buffer, ptr, buf.length).set(buf);
    const t0 = performance.now();
    const code = isFolded
      ? e.fc_wasm_verify_folded_bundle(ptr, buf.length)
      : e.fc_wasm_verify_bundle(ptr, buf.length);
    const ms = performance.now() - t0;
    return { ok: code === 1, code, ms };
  } finally {
    e.fc_wasm_free(ptr, buf.length);
  }
}

function readLastProved(e, len) {
  const ptr = e.fc_wasm_last_proved_ptr();
  const opPtr = e.fc_wasm_last_proved_opret_ptr();
  const bundle = new Uint8Array(e.memory.buffer.slice(ptr, ptr + len));
  const opret = bytesToHex(new Uint8Array(e.memory.buffer.slice(opPtr, opPtr + 32)));
  return { bundle, opret };
}

self.onmessage = async (event) => {
  const { id, cmd, wasmUrl, params } = event.data;
  try {
    const e = await ensureWasm(wasmUrl);

    if (cmd === "init") {
      self.postMessage({ id, ok: true, wasmBytesLen });
      return;
    }

    if (cmd === "prove_mint") {
      const t0 = performance.now();
      const len = e.fc_wasm_prove_mint(
        params.assetTag,
        BigInt(params.cap),
        BigInt(params.oldTotal),
        BigInt(params.mintAmount),
        BigInt(params.nonce),
        params.recipientTag
      );
      const proveMs = performance.now() - t0;
      if (len <= 0) {
        self.postMessage({ id, ok: false, error: "MintAir witness rejected (cap overflow or invalid witness)" });
        return;
      }
      const { bundle, opret } = readLastProved(e, len);
      const v = verifyInWasm(e, bundle, false);
      self.postMessage(
        { id, ok: true, bundle, opret, proveMs, verifyMs: v.ms, verifyOk: v.ok, code: v.code, wasmBytesLen },
        [bundle.buffer]
      );
      return;
    }

    if (cmd === "prove_transfer") {
      const t0 = performance.now();
      const len = e.fc_wasm_prove_transfer(
        params.assetTag,
        BigInt(params.inAmount),
        BigInt(params.outAmount),
        BigInt(params.changeAmount),
        BigInt(params.nonce),
        params.senderTag,
        params.recipientTag
      );
      const proveMs = performance.now() - t0;
      if (len <= 0) {
        self.postMessage({ id, ok: false, error: "TransferAir witness rejected (conservation violation)" });
        return;
      }
      const { bundle, opret } = readLastProved(e, len);
      const v = verifyInWasm(e, bundle, false);
      self.postMessage(
        { id, ok: true, bundle, opret, proveMs, verifyMs: v.ms, verifyOk: v.ok, code: v.code, wasmBytesLen },
        [bundle.buffer]
      );
      return;
    }

    if (cmd === "prove_policy") {
      const t0 = performance.now();
      const len = e.fc_wasm_prove_policy(
        params.assetTag,
        params.mode,
        BigInt(params.amount),
        BigInt(params.blockHeight),
        BigInt(params.cliffOrTimeout),
        BigInt(params.nonce),
        params.recipientTag
      );
      const proveMs = performance.now() - t0;
      if (len <= 0) {
        self.postMessage({ id, ok: false, error: "PolicyAir witness rejected" });
        return;
      }
      const { bundle, opret } = readLastProved(e, len);
      const v = verifyInWasm(e, bundle, false);
      self.postMessage(
        { id, ok: true, bundle, opret, proveMs, verifyMs: v.ms, verifyOk: v.ok, code: v.code, wasmBytesLen },
        [bundle.buffer]
      );
      return;
    }

    if (cmd === "verify") {
      const v = verifyInWasm(e, params.bundle, Boolean(params.isFolded));
      self.postMessage({ id, ok: true, verifyOk: v.ok, code: v.code, ms: v.ms, wasmBytesLen });
      return;
    }

    self.postMessage({ id, ok: false, error: `Unknown worker command: ${cmd}` });
  } catch (err) {
    self.postMessage({ id, ok: false, error: err instanceof Error ? err.message : String(err) });
  }
};
