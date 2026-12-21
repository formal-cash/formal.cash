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
| Shared Lean audit | Canonical carrier and asset-event uniqueness under `IndexFaithful` and binding premises, exact Pair claims, Pair ledger identity, checked replay supply and live-slot behavior, no replay of an applied event, and the fixed 79-event schedule. |
| FRI Lean audit | Full-claim little-endian word round-trip and the 89-word width at 178 bytes, profile/verifier/preprocessing identity checks in the acceptance projection, and finite provenance given a local decomposition law and a checked rank. |
| Independent checker | The pinned Rust Lean kernel replayed 4,977 declarations and found all 50 registered headline theorems. The existing vector, AIR replay, and Rust/Lean parity checks passed. |
| Shared release obligation | Derive compatible canonical DAG replay and ledger refinement from the local accepted histories and settlement bindings. The ranked provenance theorem gives a tree. It does not establish compatibility and deduplication of arbitrary overlapping branches. |
| FRI release obligation | Link the actual exported Rust monetary, settlement and recursive composition constraints to the local semantics, rank and approved verifier/preprocessing graph. The current FRI theorem takes those obligations as explicit premises. The run reverified Rust artifacts, while the Lean executable compared the event projection. |

The hash-pinned candidate records the worker revision and digest, Cargo lock, trace, independent replay, audit certificate and 80 public output verifier pins. The qualifying freeze and PR 7 remain gated on the two refinement obligations above. [Candidate manifest](../fixtures/pcd/v1/qualification-candidate.json) · [Revision 4 acceptance plan](../docs-private/recursive-pcd-1000-transfers.md)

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
