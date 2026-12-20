<p align="left">
  <a href="https://formal.cash/">
    <img src="assets/lockup.svg" alt="formal_cash" width="220" />
  </a>
</p>

# formal_cash

**Shielded bearer notes on Zcash, formally verified.**

Issue colored digital bearer notes and pass them directly between wallets. Only **32 opaque bytes** ever touch Zcash. Every supply cap, transfer conservation law, and spending covenant is proved with **120-bit post-quantum KoalaBear WHIR STARKs** and **33 Lean 4 theorems** independently re-checked by `nanoda_lib`.

**[Website](https://formal.cash/)** · **[Live WASM Demo](https://formal.cash/demo/)** · **[Technical Whitepaper](https://formal.cash/paper/)**

---

## How It Works

<p align="center">
  <img src="assets/architecture.svg" alt="How a formal_cash Bearer Note Works: Seal on Zcash, Hand Off Off-Chain, Verify Locally" width="100%" />
</p>

1. **Seal on Zcash (Public L1):** Eight 31-bit KoalaBear field limbs pack bijectively into one opaque 32-byte Zcash NU8 `OP_RETURN` — zero SHA-256 in-circuit and zero amounts, note colors, or addresses on-chain. Confirmed live on Zcash NU8 testnet at block `4,766,028` (`250 B` tx `cb160de7…5e23`).
2. **Hand Off Off-Chain (Private P2P):** The colored bearer note (`ƒBLACK`, `ƒBLUE`, `ƒPINK`, …) and its 120-bit hash-based WHIR proof travel privately between wallets (encrypted via IETF X-Wing `X25519 + ML-KEM-768`, with zero-lattice `Keccak-f[1600]` Duplex AEAD for self-backup).
3. **Verify Locally (3–12 ms):** The recipient checks that the 32-byte L1 anchor matches the proof and satisfies all formally verified conservation and policy invariants — `3.22 ms` on iPhone 16e, `~12 ms` in browser WebAssembly.

> **Try it in your browser right now:** Open **[formal.cash/demo](https://formal.cash/demo/)** to issue `ƒBLACK`, `ƒBLUE`, and `ƒPINK` notes, pass them between Alice, Bob, and Carol with real in-browser 120-bit WHIR proving, test Vesting cliffs, and tamper a byte to watch the WASM verifier reject it.

---

## Key Numbers

| Target / Check | Result | Notes |
| --- | --- | --- |
| **iPhone 16e (A18) `TransferAir`** | **38.8 ms** prove · **3.22 ms** verify | `36.9 MB` peak RAM (`phys_footprint`), ≥120-bit PQ |
| **Browser WASM (`fc-wasm-verifier`)** | **~12 ms** verify · **234 KB** gzip | Live in-browser prover + verifier (`1.1 MB`) in `/demo` |
| **Live Zcash NU8 Testnet Anchor** | **250 B** tx · **32 B** `OP_RETURN` | Mined block `4,766,028` (`fixtures/zcash_nu8_testnet_live_opret.json`) |
| **Formal Verification (`Lean 4.36`)** | **33 theorems** · **0 `sorry`** | Independently checked by Rust `nanoda_lib` (`{propext, Quot.sound, Classical.choice}`) |
| **Circuit Soundness Fuzzing (`fc-sim`)** | **100,000 / 100,000** mutations rejected | Polynomial AIR + `range_u16` LogUp checker |

Read the full breakdown, trust boundary (TCB), and CSV landscape comparison (RGB, Bitcoin Shielded CSV, Ragu PCD, and Zcash ZSA) in the **[Whitepaper](https://formal.cash/paper/)**.

---

## Programmability in Four Stages

| Stage | Status | Capabilities & Example Use Cases |
| --- | --- | --- |
| **01 · Core Bearer Notes** | **Live** | Hard supply caps, splits, and provable burns (`MintAir`, `TransferAir`) — *private stablecoins (`ƒBLACK`), tokenized T-bills (`ƒTBILL`), redeemable gold (`ƒGOLD`)*. |
| **02 · Parameterized Covenants** | **Live** | Linear vesting cliffs with multi-input anti-drain, Poseidon2 HTLCs, and stateless PQ `k-of-n` multisig (`PolicyAir`) — *team grants (`ƒEQTY`), PQ atomic swaps (`ƒBTC`), escrow*. |
| **03 · Composable Circuits** | Roadmap | Custom policy predicates compiled to KoalaBear `PrimeIR` — *clawbackable bonds (`ƒBOND`), allowlists, private limit orders, scheduled dividends*. |
| **04 · Proof-Carrying Code** | Roadmap | Custom policies shipped with Lean 4 + `nanoda_lib` safety certificates verified by recipient wallets before acceptance. |

---

## Repository Layout

```text
crates/
  fc-boundary/        #![no_std] canonical codecs, 32B KoalaBear OP_RETURN bijection, Merkle map
  fc-csv/             Client-side validation engine, ProofChain & Folded consignments, covenants
  fc-zcash/           Zcash NU8 v7 PQ Bonsai wire codec, expiry_height tracker, live lightwalletd gRPC
  fc-air/             KoalaBear Poseidon2-16 AIRs (MintAir, TransferAir, PolicyAir, FoldAir) + PrimeIR export
  fc-sim/             Fast polynomial + LogUp constraint checker & 100k witness-mutation fuzzer
  fc-pcd/             Plonky3 0.9.0-rc.2 + 120-bit DEEP-WHIR prover/verifier & DAG folding
  fc-wallet/          CLI, C-ABI FFI (iOS/Android), Keccak Duplex AEAD & IETF X-Wing backup
  fc-wasm-verifier/   wasm32-unknown-unknown prover & verifier powering formal.cash/demo
formal/               Lean 4.36 specification, 33 audited theorems, PrimeTranslation & cert export (no Mathlib)
tools/
  fc-cert-check/      Independent Rust Lean kernel checker (nanoda_lib)
  ios-bench/          SwiftUI real-device iPhone benchmark harness
fixtures/             Frozen NU8 v7 Bonsai fixture, live mined NU8 testnet tx, 155 Lean vectors, AIR specs
scripts/dev.py        Tiered developer verification CLI (fast, sim, formal, audit-lean, prove, zcash, demo)
```

---

## Quickstart & Verification

```bash
# 1. Fast Rust unit & differential tests (< 2s)
python3 scripts/dev.py fast

# 2. Polynomial AIR checker + 100,000-mutation soundness fuzzer (< 3s)
python3 scripts/dev.py sim

# 3. Full Lean 4 + nanoda_lib independent kernel audit (~5.5s, requires Lean v4.36.0)
python3 scripts/dev.py audit-lean

# 4. End-to-end 120-bit WHIR prove/verify + tamper rejection
python3 scripts/dev.py prove

# 5. Offline Zcash NU8 v7 + live mined testnet fixture checks (add --live for testnet.zec.rocks)
python3 scripts/dev.py zcash
```

---

## Links

- **Website:** https://formal.cash/
- **Interactive Browser Demo:** https://formal.cash/demo/
- **Technical Whitepaper:** https://formal.cash/paper/
