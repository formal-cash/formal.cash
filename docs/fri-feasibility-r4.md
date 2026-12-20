# Revision 4 FRI feasibility spike

Baseline `c9692b7`. The locked dependency set keeps Plonky3 at `0.9.0-rc.2` and Plonky3-recursion at `3a69ba61f713c8400b14eb3d8f0e52caa13512c7`. The feature-disabled library check and the feature-enabled tests use the same lockfile.

## PR 0 compatibility

The baseline R-02 command reproduces four missing preprocessing accessors and three missing observed-prover methods. The compatibility change derives the step AIRs and common data locally. A revision-specific adapter uses public target allocation and checks the exact allocation interval before constraining every preprocessing-cap limb. The cached and uncached paths verify against the same locally derived relations. The R-02 tests include cross-verification of the cached proof and rejection of a changed cap limb. The second layer uses the upstream trusted prepared layer and carries the verified statement.

Proof production uses `PreparedCircuitProver::prove`. Table count and height come from the verifier's relation. The optional diagnostics retain the table degree vector and omit trace contents.

## PR 2 fixture

The counter claim uses three base-field words for output identity, amount and counter. A unary circuit verifies the previous continuation and a FRI step, constrains the full before-state equality, and exports the step's successor. The short fork projects the two fixture outputs and advances them one and two times. An ordered internal pair certifies both tips. Merge finalization links both complete input claims to the merge step and opens an ordinary continuation. A fresh worker imports the merged note with the separately provisioned public verifier, spends it, and verifies the serialized successor.

The `dev_fast` run uses four FRI queries, blowup four and zero grinding. The experiment exercises proof interoperability, statement transport, layout growth and memory under reduced parameters. Its public verifier artifacts come from the local deterministic fixture. A separately provisioned approved graph for external parties, the PR 1 settlement codec, monetary AIR integration and wallet integration are follow-on work. The path benchmark measures independent compression slots with deterministic indices and a native Poseidon2 cross-check. Leaf encoding, length binding, shared-entry consistency and asset-map checks remain for the settlement fixture.

## Reproduction on macOS

```sh
RUSTC_WRAPPER= cargo check --locked --offline -p fc-pcd --lib --profile iteration
RUSTC_WRAPPER= cargo test --locked --offline --profile iteration -p fc-pcd \
  --features pcd-fri --lib -- --test-threads=1
RUSTC_WRAPPER= cargo build --locked --offline --profile iteration -p fc-pcd \
  --features pcd-fri --example fri_feasibility

mkdir -p target/pcd-runs/revision4-fri
export RAYON_NUM_THREADS=4
worker=target/iteration/examples/fri_feasibility
/usr/bin/time -l "$worker" linear 64 > target/pcd-runs/revision4-fri/linear.log \
  2> target/pcd-runs/revision4-fri/linear.time
/usr/bin/time -l "$worker" fork target/pcd-runs/revision4-fri/fork \
  > target/pcd-runs/revision4-fri/fork.log 2> target/pcd-runs/revision4-fri/fork.time
/usr/bin/time -l "$worker" paths > target/pcd-runs/revision4-fri/paths.log \
  2> target/pcd-runs/revision4-fri/paths.time
```

## Measured results

Apple M2 Pro, Darwin arm64, Rust 1.100.1, four Rayon threads. The fresh locked build passed all 12 library tests, including the four R-02 regressions. The default library check and the recursion-enabled wallet compatibility check also passed.

The linear run verified all 64 recursive layers, including checkpoints at 2, 3, 8 and 16. It took 10.62 s with 131.8 MiB maximum RSS. Layer 1 used degree bits `[8, 5, 13, 10, 11, 2]`. Layers 2–64 used `[9, 6, 14, 11, 12, 2]` in table order Const, Public, ALU, Poseidon2, Recompose, Statement. The run generated 64 distinct verifier artifacts across 64 recursive layers. Each artifact was 357 bytes, and the steady layout used 1,685,568 bytes of base-domain preprocessed matrix values before PCS expansion. Serialized FRI proofs ranged from 33,280 to 36,064 bytes.

| Linear phase | p50 ms | p95 ms | Maximum ms |
|---|---:|---:|---:|
| Prepare | 35.4 | 63.3 | 71.9 |
| Trace and prove | 96.9 | 186.6 | 221.7 |
| Native verify | 1.6 | 2.4 | 2.7 |
| Artifact encode | 1.7 | 2.0 | 3.2 |

The short fork reached physical depths 2 and 3 after one and two post-split payments. Pairing and merge took 369.2 ms end to end, including the merge-step proof and both live parent buffers, with a 117.5 MiB peak across the RSS samples taken during that interval. The whole fork command took 1.90 s with 117.5 MiB maximum RSS. The new process verified the merge and produced the depth-6 continuation with claim `[3, 100, 4]`.

| Stage | Public words | Degree bits | Prepare ms | Trace/prove ms | Verify ms | Proof bytes | Verifier bytes | Sampled peak RSS MiB |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| Pair | 6 | `[9, 6, 14, 12, 13, 2]` | 57.4 | 147.1 | 1.6 | 38,028 | 360 | 116.5 |
| Merge step | 9 | `[2, 2, 4, 2]` | 0.7 | 2.7 | 0.6 | 12,010 | 289 | — |
| Merge | 3 | `[9, 6, 14, 11, 12, 2]` | 37.4 | 104.0 | 1.6 | 35,392 | 357 | 117.5 |
| Cold re-spend | 3 | `[9, 6, 14, 11, 12, 2]` | 37.5 | 101.0 | 1.6 | 35,104 | 357 | 79.3 |

The path kernel proved and verified all three geometries. The Poseidon2 table uses a different row layout from the 29-row `fc-air` permutation. The degree vectors include padding and the Statement export tables.

| Path kernel | Compressions | Revision 4 illustrative active rows | Circuit degree bits | Circuit Poseidon2 padded rows |
|---|---:|---:|---|---:|
| Mint | 36 | 1,044 | `[2, 5, 2, 6, 2, 2]` | 64 |
| Pay or split | 60 | 1,740 | `[2, 5, 2, 6, 3, 2]` | 64 |
| Merge | 84 | 2,436 | `[2, 6, 2, 7, 3, 2]` | 128 |

The local run directory is `target/pcd-runs/revision4-fri`. It contains raw logs and process timings, build logs, the verifier manifest, per-stage measurements in `hops.jsonl`, and `summary.json` with the first and last eight unary observations.
