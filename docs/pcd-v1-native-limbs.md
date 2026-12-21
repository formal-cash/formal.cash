# Native Poseidon2 limbs and external-ID packing

The monetary circuit carries Poseidon2 digests as eight KoalaBear field limbs, stored in two extension elements. It compares note commitments, authenticated history and event roots, and the settlement anchor in that representation. The parent statement reuses the note commitment and prefix already derived from its opening. A canonical byte encoding is still required when a digest enters a V1 byte-hash preimage or a canonical claim. This preserves the settlement, transition and claim digests and the proof packet layout. The circuit change yields new verifier artifacts. A compatibility run verified and re-spent a saved Merge packet from the previous run using its original verifier artifact. New wallet fixture proofs require a schedule provisioned for the new circuit.

The A/B test varies the witness representation for opaque 32-byte transaction and block IDs, including the transaction IDs in carrier outpoints. The u8 arm takes 32 byte witnesses per ID. The u16 arm takes 16 little-endian word witnesses and enforces their 16-bit ranges. It uses those words directly for ID equality and aligned hash input. At odd byte offsets it derives the bytes from the range-constrained word. Both arms keep the canonical byte order, including for byte-level distinctness checks. The fixture genesis and asset are circuit constants in both arms. Amount arithmetic keeps its existing byte representation.

## Cold benchmark

Both arms use the eight-word claim digest and the same unequal-depth Split, Pair, Merge and re-spend fixture. The setup prepares independently verified tips for each packing and carrier-input order. Each measured trial uses one cold Pair + Merge process and one fresh re-spend process. The latter can read the merged note and verifier and is denied access to the prepared tip directories. The setup is outside the measured path.

Each packing ran both carrier-input orders three times at each thread setting. The runner checks that corresponding tip and Merge packets carry identical canonical claims across the two arms. Medians are calculated from external wall times. The total is calculated per trial. RSS is the highest kernel-reported process high-water mark in each group. The benchmark used the `iteration` profile and reduced `dev_fast` FRI parameters on an Apple M2 Pro running macOS 27.2.1.

| Rayon threads | ID packing | Pair + Merge | Re-spend | Total | Pair + Merge peak RSS | Re-spend peak RSS |
|---:|---|---:|---:|---:|---:|---:|
| 2 | u8 | 0.840 s | 0.558 s | 1.396 s | 182.3 MiB | 146.3 MiB |
| 2 | u16 | 1.198 s | 0.561 s | 1.758 s | 288.5 MiB | 146.2 MiB |
| 4 | u8 | 0.520 s | 0.341 s | 0.861 s | 163.6 MiB | 149.0 MiB |
| 4 | u16 | 0.707 s | 0.343 s | 1.052 s | 278.2 MiB | 143.1 MiB |

All 24 cold paths verified. At four threads u8 cut median total time by 18% and Pair + Merge peak RSS by 41% compared with u16. Re-spend timings were similar, and the Merge worker drove overall peak RSS in both arms.

| Circuit | ALU operations before scheduling, u8 / u16 | ALU degree bits, u8 / u16 | Four-thread prove p50, u8 / u16 |
|---|---:|---:|---:|
| Pair | 17,110 / 17,110 | 14 / 14 | 118 / 118 ms |
| Monetary Merge step | 31,377 / 32,785 | 15 / 16 | 108 / 210 ms |
| Recursive Merge link | 18,283 / 18,389 | 14 / 15 | 115 / 163 ms |
| Monetary re-spend step | 23,233 / 24,401 | 15 / 15 | 111 / 111 ms |
| Recursive re-spend link | 17,428 / 17,592 | 14 / 14 | 115 / 115 ms |

The u16 Merge step added 1,408 ALU operations and used the next padded table size. The prover schedules the operations before padding, so its operation count and final row count measure different stages. The packed witness saved input slots, while byte reconstruction for V1 preimages and checks added ALU work. The larger child proof also increased the recursive Merge link's padded ALU degree. The default remains u8.

With u8, the monetary Merge dropped from degree 16 in the [previous cold digest run](pcd-v1-cold-claim-ab.md) to 15 here. At four threads, that earlier run measured 1.090 s and 270.8 MiB for the sequential path and its highest process RSS. The current u8 run measured 0.861 s and 163.6 MiB. The previous run is a historical baseline. The paired comparison above isolates external-ID packing with native limbs enabled in both arms.

The follow-on comparison uses the native-limb u8 prover as the baseline for shared Split and Merge settlement paths. [Shared settlement benchmark](pcd-v1-shared-settlement.md)

## Reproduce on macOS

Use a new output directory. The recorded run lives under `target/pcd-runs/revision4-native-id-packing`.

```sh
cargo build --locked --offline --profile iteration -p fc-pcd --features pcd-fri \
  --example fri_feasibility
python3 scripts/pcd_cold_claim_ab.py --compare external-ids \
  "${CARGO_TARGET_DIR:-$PWD/target}/iteration/examples/fri_feasibility" \
  target/pcd-runs/native-id-packing-repeat
```
