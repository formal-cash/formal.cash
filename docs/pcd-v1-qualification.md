# Revision 4 qualification run A

**Wallet workload passed. The formal baseline is still a candidate.** One execution started from a fresh mint, made 64 cold wallet payments, split W₆₄, advanced the two branches by four and seven spends, merged the exact tips, and cold-restored F to pay G. The verifier profile was FRI `dev_fast` with full claims on the deterministic settlement fixture. The relay ran fresh sandboxed workers. Each stage used the prior stage's credited backup, with byte comparisons at both stage boundaries.

The independent Rust replay reverified all 80 archived output proofs against their locally approved verifier artifacts. It walked the final public settlement feed, removed actual consumed carriers from the live map, and compared the live amount to the 100-unit issuance at every event. The resulting 79-event trace matched the kernel-checked Lean schedule, including the actual relative input event and output slot for each consumed carrier. The replay counted 78 post-mint transitions, 80 outputs, and 79 consumed note outputs, apart from the authority carrier. G held the sole live 100-unit output at height 279.

| Operation | Measured result |
|---|---:|
| Prefix payment finalize p50 / p95 | 0.754 / 1.427 s |
| Split and branch worker peak RSS | 290.9 MiB |
| Merge worker wall time / peak RSS | 1.424 s / 360.2 MiB |
| F payment worker wall time / peak RSS | 0.694 s / 207.1 MiB |
| Encrypted Merge packet / payment to G | 64,229 / 63,557 bytes |

The clean run and replay are recorded under `target/pcd-runs/revision4-qualification/run-a`. Earlier separate PR 4, PR 5 and PR 6 runs exercised interrupted writes, duplicate deliveries, wrong slots and spent-carrier rejection. This run uses `dev_fast`; the separate PQ120 benchmark covered the short cold Merge path.

## Audit evidence and remaining gates

| Check | Verified scope |
|---|---|
| Shared Lean audit | Compatible finite branch histories replay in canonical order with one application per shared record. Swapping the two branches leaves the canonical union unchanged. The fixture's two pre-Merge histories contain 77 unique events. The prior supply, live-slot, Pair and canonical carrier results also passed. |
| Rust artifact replay | Reverified the 80 archived proofs and recompiled all 79 events through the wallet's FRI backend. All 80 recompiled output verifier artifacts matched the approved archived bytes. The catalog pins 159 compiled relation graphs and preprocessing commitments, along with 80 ordered two-child verifier nodes. |
| FRI Lean audit | Checked the artifact catalog, exact verifier/preprocessing/topology bindings, full-claim statement encodings, and strict rank decrease on each verifier dependency. The largest wrapper rank was 75. The regenerated catalog passed, and changes to an identity or a dependency rank were rejected. |
| Independent checker | Replayed 5,375 declarations with all 56 registered headline theorems present. The Rust and Lean 79-event replays agreed. Vector, AIR replay, and Rust/Lean parity checks passed. |

The catalog describes the circuit produced by the pinned compiler, including the operation and witness wiring, public statement order, table degrees and lookup counts. Each record binds that topology to the serialized native verifier artifact and preprocessing commitment from the same prepared circuit. The audit exports no witness values, proof openings or wallet secrets. It compares the exact pins under the qualification profile, FRI `dev_fast` with the 89-word full-claim statement.

The original run remains hash-pinned. The follow-up catalog, replay, and independent certificate are pinned alongside it. The formal freeze for PR 7 remains pending. The shared proof takes compatibility as a premise, so authenticated settlement must still establish that premise for accepted histories. The FRI adapter still requires the local decomposition law. Proving it requires interpreting the exported constraints and their lookup and non-primitive AIR semantics, then showing that they enforce the monetary, settlement and recursive parent checks. [Candidate manifest](../fixtures/pcd/v1/qualification-candidate.json) · [Artifact catalog](../fixtures/pcd/v1/qualification-fri-bindings.txt) · [Revision 4 acceptance plan](../docs-private/recursive-pcd-1000-transfers.md)

## Reproduce

```sh
cargo build --locked --offline --profile iteration -p fc-wallet --features pcd-fri --bin fc-pcd-wallet
worker="${CARGO_TARGET_DIR:-$PWD/target}/iteration/fc-pcd-wallet"
run=target/pcd-runs/revision4-qualification/repeat
python3 scripts/pcd_qualify.py --worker "$worker" --output "$run"
"$worker" audit-qualification "$run" > "$run/rust-replay.txt"
(cd formal && lake --quiet exe pcd_qualification_replay "../$run/rust-replay.txt") > "$run/lean-workload-replay.txt"
python3 scripts/dev.py audit-lean > "$run/lean-audit.txt" 2>&1
python3 scripts/pcd_qualify.py --output "$run" --archive-candidate target/formal_cash_cert.export
```

To audit the pinned archive and regenerate the catalog:

```sh
run="$PWD/target/pcd-runs/revision4-qualification/run-a"
audit="$PWD/target/pcd-runs/revision4-qualification/fri-artifact-audit"
mkdir -p "$audit"
FC_PCD_FRI_RELATION_EXPORT="$audit/export" RAYON_NUM_THREADS=4 \
  "$worker" audit-qualification "$run" > "$audit/runtime-replay.txt"
python3 scripts/pcd_fri_bindings.py "$run" "$audit" "$audit/catalog.txt"
(cd formal && lake --quiet exe pcd_fri_bindings \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/catalog.txt")
```
