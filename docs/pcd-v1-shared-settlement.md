# Shared settlement authentication for Split and Merge

Split and Merge now compute the union of the required history paths in the circuit. The circuit uses the fixture's fixed leaf indices to determine the left/right order. It allocates each distinct block entry once, computes shared ancestors once, and binds the resulting history root to the canonical leaf count. It takes a sibling digest from the witness only when that subtree contains no other opened leaf. A coincident slot reuses the same block-entry targets. Each slot still binds its own parent height and certified prefix, and Merge still checks both ordered consuming slots against the single authenticated event fact.

Split proves the parent and both ordered successors in a single monetary step. The two continuations reuse that proof, link against the same verified parent, and each expose its own claim. The 178-byte claim packets, eight-word claim digest, monetary checks, and V1 settlement format are the same across the benchmark arms.

## Cold A/B

The baseline is revision `0121a88`. Both workers use digest-bound claims and native-limb u8 packing. Each arm prepares its own unequal-depth tips. Each measured trial starts a fresh Pair + Merge worker, then a separate re-spend worker. The re-spend worker reads the merged packet and its verifier artifact. Its sandbox denies access to all prepared tip directories. Tip preparation is outside the cold timing. The runner checks equality of the canonical tip and merged claims across arms.

The comparison runs both carrier-input orders three times per arm and thread count. Total time is the median of the summed external wall times per trial. Peak RSS is the maximum kernel-reported worker high-water mark across six trials per cell. The host was an Apple M2 Pro on macOS 27.2.1 with the `iteration` profile and reduced `dev_fast` FRI parameters.

| Rayon threads | Paths | Pair + Merge | Re-spend | Total | Pair + Merge peak RSS | Re-spend peak RSS |
|---:|---|---:|---:|---:|---:|---:|
| 2 | Baseline | 0.846 s | 0.560 s | 1.408 s | 162.4 MiB | 139.0 MiB |
| 2 | Shared | 0.836 s | 0.563 s | 1.398 s | 179.4 MiB | 147.0 MiB |
| 4 | Baseline | 0.523 s | 0.344 s | 0.871 s | 161.5 MiB | 143.1 MiB |
| 4 | Shared | 0.516 s | 0.345 s | 0.860 s | 162.5 MiB | 141.8 MiB |

All 24 cold paths verified. Median total time differed by roughly 1% at each thread count. At two threads, two shared Merge workers peaked near 179 MiB. Median worker peaks were 156.1 MiB for baseline and 155.1 MiB for shared. At four threads the median worker peaks were 158.7 MiB and 156.1 MiB. The six-trial maxima provide no evidence of lower cold-path peak RSS.

| Settlement work | Split baseline / shared | Merge baseline / shared |
|---|---:|---:|
| History and event compressions per settlement circuit | 60 / 36 | 84 / 37 |
| Poseidon2 permutations for node compression | 180 / 108 | 252 / 111 |
| History entry witnesses per settlement circuit | 2 / 2 | 3 / 2 |
| Monetary step proofs per event | 2 / 1 | 1 / 1 |

The Merge step's unscheduled ALU operation count fell from 31,377 to 27,084. Its Poseidon2 and Recompose tables moved from degree 9 to 8. Its ALU table stayed at degree 15. The four-thread Merge step prove median went from 110 to 107 ms, and the recursive Merge link stayed near 116 ms. Merged packet sizes were 36,618–37,002 bytes for baseline and 35,274–38,474 bytes for shared. Split's setup savings are outside the cold timing.

The follow-on run compares the same shared-path circuit under `dev_fast` and `pq_120`. [PQ120 cold benchmark](pcd-v1-pq120-cold.md)

## Reproduce on macOS

Use separate executables for the baseline and shared circuits. The recorded run is under `target/pcd-runs/revision4-shared-settlement`.

```sh
tmp="$(mktemp -d)"
git worktree add --detach "$tmp/baseline" 0121a88
CARGO_TARGET_DIR="$tmp/baseline-target" cargo build --locked --offline \
  --manifest-path "$tmp/baseline/Cargo.toml" --profile iteration -p fc-pcd --features pcd-fri \
  --example fri_feasibility
cargo build --locked --offline --profile iteration -p fc-pcd --features pcd-fri \
  --example fri_feasibility
python3 scripts/pcd_cold_claim_ab.py --compare settlement-paths \
  --baseline-worker "$tmp/baseline-target/iteration/examples/fri_feasibility" \
  "${CARGO_TARGET_DIR:-$PWD/target}/iteration/examples/fri_feasibility" \
  target/pcd-runs/shared-settlement-repeat
```
