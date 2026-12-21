# Cold Pair, Merge and re-spend with the PQ120 profile

The cold fixture accepts the existing `pq_120` FRI profile explicitly. The selected profile supplies the verifier configuration when importing saved proofs and the prover settings for every new step and recursive link. The A/B holds the eight-word digest statement, native-limb u8 encoding, shared settlement paths, and fixture constant across both arms. Both workers use the same executable.

| Configured parameter | `dev_fast` | `pq_120` |
|---|---:|---:|
| FRI queries | 4 | 60 |
| Log blowup | 2 | 2 |
| Maximum log folding arity | 2 | 2 |
| Commit / query grinding bits | 0 / 0 | 16 / 16 |

Each arm prepares and verifies its own unequal-depth tips outside the timed path. A fresh worker reads the tips and proves Pair plus Merge. A separate worker verifies and re-spends its saved merged note. The re-spend process cannot read any prepared tip directory. The runner checks the reported profile and equality of canonical note claims across the two arms.

Both carrier-input orders run three times per profile and thread count. Total time is the median of the sum of each trial's external worker times. Peaks are kernel-reported RSS high-water marks. The 1 GiB budget is `1,073,741,824` bytes for the largest worker across Pair + Merge and re-spend. The workers run sequentially. The run used an Apple M2 Pro on macOS 27.2.1 and the `iteration` build profile.

| Rayon threads | Profile | Pair + Merge median | Re-spend median | Total median | Pair + Merge peak | Re-spend peak | Cold path fits 1 GiB |
|---:|---|---:|---:|---:|---:|---:|---|
| 2 | `dev_fast` | 0.849 s | 0.565 s | 1.418 s | 161.9 MiB | 140.5 MiB | Yes |
| 2 | `pq_120` | 4.293 s | 2.347 s | 6.628 s | 773.8 MiB | 647.1 MiB | Yes |
| 4 | `dev_fast` | 0.523 s | 0.352 s | 0.880 s | 157.3 MiB | 140.4 MiB | Yes |
| 4 | `pq_120` | 2.625 s | 1.427 s | 4.047 s | 783.5 MiB | 645.7 MiB | Yes |

All 24 paths verified. PQ120 stayed within 1 GiB at both thread counts, with 250.2 MiB of headroom at two threads and 240.5 MiB at four. Four threads reduced the PQ120 median by 39% versus two. At four threads, PQ120 took 4.6× as long as `dev_fast` and used 5.0× the peak RSS.

The Merge link was the highest sampled PQ120 stage. Its ALU, Poseidon2, and Recompose degree bits went from `14 / 12 / 13` to `17 / 15 / 15`. The monetary Merge step kept its `[7, 2, 15, 8, 8, 2]` degree bits. Merged packet sizes were 35,274–38,474 bytes under `dev_fast` and 310,858–319,466 bytes under PQ120.

The separate four-thread tip-preparation worker peaked at 1,622.3 MiB under PQ120 and 329.7 MiB under `dev_fast`. The 1 GiB pass applies to the cold workers after tip preparation.

## Reproduce on macOS

The run retains the stage logs, worker peaks, trial records, and summary under `target/pcd-runs/revision4-pq120`.

```sh
cargo build --locked --offline --profile iteration -p fc-pcd --features pcd-fri \
  --example fri_feasibility
python3 scripts/pcd_cold_claim_ab.py --compare fri-policy \
  "${CARGO_TARGET_DIR:-$PWD/target}/iteration/examples/fri_feasibility" \
  target/pcd-runs/pq120-cold-repeat
```
