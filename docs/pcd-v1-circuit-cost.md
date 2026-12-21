# Revision 4 proving buffers and PayV1 claim digest

The FRI prover now releases packed inputs once the runner copies them, releases the compiled circuit before generating the proof, and releases traces and proving data before verifying and encoding it. The monetary prefix also releases the transfer-step and imported-parent proof as soon as recursion finishes. Both benchmarks use the cleaned-up prover.

## Cold Pair, Merge and re-spend

The fixture splits 100 units into 60 and 40. The branches make one and two payments respectively before merging back to 100. Tip proofs were prepared out of band. A fresh process loads both tips, proves Pair, proves and links the monetary Merge, and writes the merged continuation. A second fresh process verifies that continuation, proves and verifies a payment from it, and checks the final claim against the native fixture. The second process can read the merged packet and its fixture verifier file. Its sandbox denies reads from both tip directories. Both processes construct the deterministic settlement fixture locally. This benchmark uses the fixture continuation files and public verifier artifacts. Encrypted wallet transport and durable backup writes are outside its timing.

| Rayon threads | Pair + Merge median | Re-spend median | Sequential total median | Pair + Merge peak RSS | Re-spend peak RSS |
|---|---:|---:|---:|---:|---:|
| 2 | 1.878 s | 0.829 s | 2.705 s | 423.9 MiB | 216.4 MiB |
| 4 | 1.109 s | 0.505 s | 1.615 s | 404.8 MiB | 202.3 MiB |

All 12 trials verified. Each thread setting ran both merge orders three times. Times are external wall times, with the total computed per trial before taking the median. RSS is the largest kernel-reported high-water mark across the six workers for each column. Four threads cut median total time by **40%** on this host. The recursive Merge link was the highest sampled stage at **404.8 MiB** with four threads. Across the four-thread trials, the sampled maxima were **180.3 MiB** in Pair and **274.0 MiB** in the monetary Merge step. These stage samples include any memory retained from preceding stages.

## PayV1 statement A/B

Both modes run three independent 16-payment prefixes at four threads, with execution order alternating between repeats. Each starts with a fresh mint and processes identical fixture transfers using the same monetary and settlement checks. Both packets carry the full 178-byte canonical claim. In digest mode, the circuit hashes those bytes with domain-separated Poseidon2, exposes the resulting eight field words, and recursively checks equality of those words. The receiving side checks the packet claim against its local fixture projection and recomputes the statement before verifying it. The regression test checks rejection of a changed packet claim, a mismatched statement format and a different valid parent.

| Metric | 89-word claim | 8-word digest |
|---|---:|---:|
| Pay step public words | 178 | 16 |
| Continuation public words | 89 | 8 |
| Pay step degree bits | `[7, 2, 15, 9, 9, 2]` | `[7, 2, 15, 9, 9, 2]` |
| Continuation degree bits | `[9, 7, 15, 13, 14, 2]` | `[9, 6, 14, 12, 13, 2]` or `[9, 7, 14, 12, 13, 2]` |
| Pay step prove p50 | 111.1 ms | 111.9 ms |
| Continuation prove p50 | 218.8 ms | 115.6 ms |
| Payment p50 | 479.2 ms | 328.4 ms |
| Payment packet bytes | 58,414–60,910 | 36,138–38,826 |
| Peak RSS across the three prefix processes | 862.6 MiB | 673.3 MiB |

All 48 payments per arm verified. A payment includes importing the parent, proving the step and continuation, and exporting and verifying the new packet. The continuation ALU, Poseidon2 and Recompose tables each dropped one degree bit. The Pay step stayed at degree 15 in ALU. Digest binding cut median payment time by **31%** and the highest whole-prefix RSS by **22%**. The RSS figure includes the mint and 16 payments in one process.

The run used the `iteration` profile and reduced `dev_fast` FRI settings on an Apple M2 Pro running macOS 27.2.1. The digest experiment covers mint and PayV1. The cold Merge and the existing wallet use the original claim statement. The results characterize the fixture at reduced parameters. Raw stage logs, external timings and aggregates are under `target/pcd-runs/revision4-circuit-cost/final`.

The follow-on benchmark extends digest binding to both Split projections and compares the complete cold Merge path in both modes. [Cold Split and Merge benchmark](pcd-v1-cold-claim-ab.md)

## Reproduce on macOS

Build the benchmark and run the invocations sequentially. The sandbox in the re-spend command blocks both prepared tip directories.

```bash
cargo build --locked --offline --profile iteration -p fc-pcd --features pcd-fri \
  --example fri_feasibility
worker="${CARGO_TARGET_DIR:-$PWD/target}/iteration/examples/fri_feasibility"
out="$(mktemp -d)"
out="$(cd "$out" && pwd -P)"
for order in forward reverse; do
  RAYON_NUM_THREADS=4 "$worker" cold-prepare "$order" "$out/tips-$order" \
    > "$out/prepare-$order.log"
done
policy="(version 1)(allow default)(deny file-read* (subpath \"$out/tips-forward\") (subpath \"$out/tips-reverse\"))"

for trial in 1 2 3; do
  threads=(2 4)
  if [ "$trial" = 2 ]; then
    threads=(4 2)
  fi
  for n in "${threads[@]}"; do
    for order in forward reverse; do
      run="$out/cold-$order-${n}t-r$trial"
      RAYON_NUM_THREADS="$n" /usr/bin/time -l \
        "$worker" cold-merge "$order" "$out/tips-$order" "$run" \
        > "$run-merge.log" 2> "$run-merge.time"
      RAYON_NUM_THREADS="$n" /usr/bin/time -l /usr/bin/sandbox-exec -p "$policy" \
        "$worker" cold-monetary-respend "$order" "$run" \
        > "$run-respend.log" 2> "$run-respend.time"
    done
  done
done

for trial in 1 2 3; do
  modes=(full digest)
  if [ "$trial" = 2 ]; then modes=(digest full); fi
  for mode in "${modes[@]}"; do
    run="$out/pay-$mode-r$trial"
    RAYON_NUM_THREADS=4 /usr/bin/time -l "$worker" pay-ab "$mode" 16 \
      > "$run.log" 2> "$run.time"
  done
done
```
