# Revision 4 PR 3 monetary FRI prefix

The FRI runner now proves mint and payment relations over the v1 note claim. Each payment has a transfer-step proof and an outer continuation that verifies both the previous continuation and the transfer step. The composition constrains equality of the entire 178-byte previous claim, encoded in 89 base-field words. The runner round-trips every continuation through the proof codec and imports it under a locally retained verifier and the independently projected claim. It passes one continuation forward at each hop.

The monetary circuit derives input and output note commitments from the full v1 note bytes and PQ seal openings. Payment equates all eight amount bytes, split and merge use bytewise additions with Boolean carries, and mint binds the registered checkpoint authority, cap and initial note. The circuit checks positive amounts, zero burn, fresh outpoints relative to the event's inputs, and the action's fixed slots. The fixture numbers 100, 60 and 40 are workload values. The mint cap and initial commitment are local genesis parameters. The short fork also checks two independent projections and binds both tips through the internal pair.

The settlement circuit authenticates the encoded block entries and event fact, links the before-state to each parent's certified prefix and height, and derives the OP_RETURN through the single-entry asset map from the constrained transition bytes. The successor binds the current prefix, verified transaction ID and position, eligible fact rank, event ID, selected output and commitment. Merge accepts the two fixture wire orders, with a distinct registered correspondence for each. Coincident history entries are checked in their separate witness slots.

The run starts from caller-validated simulated block effects. The fixture does not validate live Zcash consensus or prove Bonsai signatures inside FRI. The benchmark uses the reduced `dev_fast` FRI profile, locally built verifier artifacts and an experimental transport. The legacy MintAir and TransferAir layouts stay available. The v1 monetary and settlement constraints run in the FRI circuit builder, with the native v1 ledger as an independent oracle. A full simulator and PrimeIR export of the new circuit and wallet worker integration remain open.

## Reproduction

```sh
export RUSTC_WRAPPER=
export RAYON_NUM_THREADS=4
cargo test --locked --offline --profile iteration -p fc-pcd --features pcd-fri --lib
cargo build --locked --offline --profile iteration -p fc-pcd --features pcd-fri --example fri_feasibility
/usr/bin/time -l target/iteration/examples/fri_feasibility monetary 64
/usr/bin/time -l target/iteration/examples/fri_feasibility monetary-fork forward
/usr/bin/time -l target/iteration/examples/fri_feasibility monetary-fork reverse
```

## Measured results

Apple M2 Pro, Rust 1.100.1, four Rayon threads. A mint and **64 consecutive monetary payments of 100 units** verified. The command took **31.25 s** and used **868.2 MiB** peak RSS. The final continuation was 60,376 bytes and certified the fixture claim at height 265.

| Phase | Count | Trace and prove p50 ms | p95 ms | Maximum ms | Serialized FRI proof bytes |
|---|---:|---:|---:|---:|---:|
| Transfer step | 64 | 107.8 | 112.0 | 140.2 | 77,532–80,924 |
| Recursive continuation | 64 | 213.7 | 218.0 | 222.4 | 57,176–60,728 |

The transfer-step degree bits stayed at `[7, 2, 15, 9, 9, 2]`. Continuation degree bits stayed at `[9, 7, 15, 13, 14, 2]` in table order Const, Public, ALU, Poseidon2, Recompose and Statement. The continuation run used 64 distinct verifier artifacts. Each imported continuation was checked against the separately computed reference claim for its block.

The short fork verified the split, one- and two-payment tips, typed pair, merge and serialized re-spend in both wire orders. The forward order took 4.46 s at 847.5 MiB peak RSS. The reverse order took 4.48 s at 848.3 MiB. The five PR 2 path-budget cases also verified after the settlement gadget refactor.

The FRI-enabled library suite passed 20 tests. The monetary regressions reject a modified amount, a modified history sibling supplied after native validation, and a different valid predecessor proof. The shared-only feature check and full-width amount carry test both passed. See `target/pcd-runs/revision4-pr3` for build and test logs, raw measurements, and `summary.json`.
