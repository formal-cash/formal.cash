/**
 * Browser ES module wrapper around `fc_wasm_verifier.opt.wasm` (234 KB gzipped).
 *
 * Exports real 120-bit KoalaBear Poseidon2-16 WHIR verification directly in the
 * visitor's browser with zero backend calls.
 */

export const FC_WASM_VERIFY_OK = 1;
export const FC_WASM_VERIFY_INVALID = 0;
export const FC_WASM_ERR_BAD_ARG = -1;

let cachedVerifierPromise = null;

export async function loadWasmVerifier(wasmUrl) {
  if (!cachedVerifierPromise) {
    cachedVerifierPromise = (async () => {
      const t0 = performance.now();
      const resp = await fetch(wasmUrl);
      if (!resp.ok) {
        throw new Error(`Failed to fetch WASM verifier (${resp.status}) at ${wasmUrl}`);
      }
      const bytes = await resp.arrayBuffer();
      const { instance } = await WebAssembly.instantiate(bytes, {});
      const instantiateMs = performance.now() - t0;
      const exports = instance.exports;

      function callWithBytes(fn, data) {
        const ptr = exports.fc_wasm_alloc(data.length);
        if (!ptr) throw new Error("fc_wasm_alloc returned null");
        try {
          new Uint8Array(exports.memory.buffer, ptr, data.length).set(data);
          const tStart = performance.now();
          const code = fn(ptr, data.length);
          const ms = performance.now() - tStart;
          return { ok: code === FC_WASM_VERIFY_OK, code, ms };
        } finally {
          exports.fc_wasm_free(ptr, data.length);
        }
      }

      return {
        wasmBytes: bytes.byteLength,
        instantiateMs,
        verifyBundle(bytesU8) {
          return callWithBytes(exports.fc_wasm_verify_bundle, bytesU8);
        },
        verifyFoldedBundle(bytesU8) {
          return callWithBytes(exports.fc_wasm_verify_folded_bundle, bytesU8);
        },
      };
    })();
  }
  return cachedVerifierPromise;
}

const proofCache = new Map();

export async function fetchProofBytes(url) {
  if (!proofCache.has(url)) {
    const resp = await fetch(url);
    if (!resp.ok) {
      throw new Error(`Failed to fetch proof bundle (${resp.status}) at ${url}`);
    }
    const buf = new Uint8Array(await resp.arrayBuffer());
    proofCache.set(url, buf);
  }
  return proofCache.get(url);
}

/**
 * Return a copy of `bytes` with a single byte flipped at `offset` (used by
 * the interactive tamper buttons so the real WASM verifier rejects a forged note).
 */
export function flipByteCopy(bytes, offset) {
  const copy = new Uint8Array(bytes);
  const idx = Math.max(0, Math.min(copy.length - 1, offset));
  copy[idx] ^= 0xff;
  return copy;
}
