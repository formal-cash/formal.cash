# Cold Split and Merge with digest-bound claims

The eight-word Poseidon2 statement now covers both Split projections and Merge. Each proof packet still carries the 178-byte canonical note claim. Split uses the existing monetary relation and proves each projection separately against the same event. Pair validates the two canonical claims with `PairClaim`, then constrains each verified child digest to its canonical output-ID slot. Merge links those two slots to the digests of the parent claims in its monetary relation and exports the merged note digest. The monetary relation still checks parent ordering, carrier slots, settlement paths, and amount conservation.

The digest Pair uses the fixture's locally approved claims to set the circuit constants, as the full-word Pair uses the fixture to pin output IDs. The benchmark provisions local verifier artifacts for both formats. The encrypted wallet continues to use its existing claim format. The regression test proves both Split outputs and rejects a mismatched output claim, swapped child proofs, and reversed canonical claims.

## Benchmark

The fixture splits 100 units into 60 and 40, makes one payment on one branch and two on the other, merges the tips, then re-spends the 100 units. Tip preparation verifies both Split projections and advances both branches in the selected statement format. The clock starts with the cold worker that reads both tip files and proves Pair and Merge. The re-spend runs in another fresh worker, with read access to all four prepared tip directories denied. It verifies and re-spends the saved merged continuation against the local settlement fixture. The setup and encrypted wallet operations are outside the measured path.

Each format ran both carrier-input orders three times per thread count, for 24 cold paths and 48 measured worker invocations. Runs were sequential. The order of the formats and thread counts varied across repeats. The runner compared the canonical claim bytes in both tips and the merged packets between formats. Times are medians of external wall times. The total is calculated per trial before taking the median. RSS is the maximum kernel-reported process high-water mark across the six workers for each cell. The machine was an Apple M2 Pro running macOS 27.2.1 with the `iteration` profile and reduced `dev_fast` FRI parameters.

| Rayon threads | Claim | Pair + Merge | Re-spend | Total | Pair + Merge peak RSS | Re-spend peak RSS |
|---:|---|---:|---:|---:|---:|---:|
| 2 | 89 words | 1.953 s | 0.847 s | 2.797 s | 403.8 MiB | 212.8 MiB |
| 2 | 8 words | 1.226 s | 0.583 s | 1.812 s | 279.0 MiB | 145.2 MiB |
| 4 | 89 words | 1.159 s | 0.524 s | 1.694 s | 406.6 MiB | 211.7 MiB |
| 4 | 8 words | 0.733 s | 0.354 s | 1.090 s | 270.8 MiB | 143.4 MiB |

All 24 paths verified. The digest cut median total time by 35% at two threads and 36% at four. It reduced peak RSS of the Pair + Merge worker by 31% and 33% respectively. Four threads gave the fastest result for both formats.

| Circuit | Public words, full / digest | Degree bits, full | Degree bits, digest | Four-thread prove p50, full / digest |
|---|---:|---|---|---:|
| Split continuation (setup) | 89 / 8 | `[9, 7, 15, 13, 14, 2]` | `[9, 7, 14, 12, 13, 2]` | — |
| Pair | 178 / 16 | `[9, 7, 15, 13, 14, 2]` | `[9, 7, 14, 12, 13, 2]` | 231 / 121 ms |
| Monetary Merge step | 267 / 24 | `[7, 2, 16, 9, 9, 2]` | `[7, 2, 16, 9, 9, 2]` | 224 / 222 ms |
| Recursive Merge link | 89 / 8 | `[9, 8, 16, 13, 14, 2]` | `[9, 7, 15, 12, 13, 2]` | 332 / 170 ms |
| Recursive re-spend | 89 / 8 | `[9, 7, 15, 13, 14, 2]` | `[9, 7, 14, 12, 13, 2]` | 229 / 117 ms |

The recursive Merge link drove peak memory in both modes. At four threads its sampled peak fell from 406.6 to 270.7 MiB. The monetary Merge step retained its `2^16` ALU table and nearly the same proving time. Despite that stable circuit size, its proof shrank from 105,888–106,240 bytes to 41,236–41,972 bytes. The final re-spend proof shrank from 60,376 to 38,292 bytes.

The follow-on run measures native Poseidon2 limbs and compares u8 with u16 external-ID packing on the digest path. [Native-limb benchmark](pcd-v1-native-limbs.md)

## Reproduce on macOS

Use a new output directory. It retains the stage logs, kernel timings, trial records, and `summary.json`. The measured run is under `target/pcd-runs/revision4-cold-claim-ab`.

```sh
cargo build --locked --offline --profile iteration -p fc-pcd --features pcd-fri \
  --example fri_feasibility
python3 scripts/pcd_cold_claim_ab.py \
  "${CARGO_TARGET_DIR:-$PWD/target}/iteration/examples/fri_feasibility" \
  target/pcd-runs/cold-claim-ab-repeat
```
