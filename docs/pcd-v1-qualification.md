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
| Shared Lean audit | Local checks on the two histories and authenticated settlement imply compatible replay under the common canonical-prefix, carrier-resolution, and asset-binding premises. Zcash unique spending rules out conflicting consumers. Agreeing canonical positions decode to the same record. Lean also checked contiguous coverage and 77 unique events for the unequal pre-Merge fixture. |
| Rust artifact replay | Reverified 80 archived proofs and recompiled all 79 events. All 80 output verifier artifacts still match the approved archived bytes. The catalog of 159 compiled relations and 80 ordered two-child verifier nodes is byte-identical to the previous audit. |
| FRI statement and link audit | The compiled Statement sink uses the selected output slice in each of 79 continuations. The Pair sink uses the left and right child statements in order. Lean checked 7,120 parent-word links against the exported ALU rows and rejected altered witness connections and topology identities. |
| FRI refinement lemmas | Under the witness-bus multiset semantics, an active Statement AIR row binds the public base value to its selected witness. The modeled byte and carry equations imply exact amount conservation. Refined Note and Pair traces imply the local decomposition law when the monetary step relation implies legality. Merge's rank decrease goes through the registered Pair and both child edges. |
| Independent checker and runtime tests | Replayed 5,518 declarations and found all 68 registered theorems. The Rust and Lean replays agreed on all 79 events. The 31 Rust library tests and the encrypted cold wallet round-trip passed. |

The original workload and verifier catalog remain pinned. The follow-up link audit regenerated the catalog and tied its compiler witness indices to the pinned operation lists. It exports topology and public metadata, with no wallet secrets or witness values.

The formal freeze for PR 7 remains pending. The shared theorem takes a common canonical transaction lookup, authenticated carrier resolution, deterministic decoding of the committed transition, and the stated no-gap coverage premise. The runtime bridge still needs to show that accepted FRI histories supply those inputs and refine the full ledger model. On the FRI side, the local decomposition theorem now isolates two obligations. Accepted compiled verifier artifacts must yield the refined Note and Pair traces, including the recursive verifier, lookup and non-primitive AIR behavior. The compiled step relation must then imply full monetary and settlement legality, including the checked carrier and authenticated path constraints. [Candidate manifest](../fixtures/pcd/v1/qualification-candidate.json) · [Artifact catalog](../fixtures/pcd/v1/qualification-fri-bindings.txt) · [Revision 4 acceptance plan](../docs-private/recursive-pcd-1000-transfers.md)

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
audit="$PWD/target/pcd-runs/revision4-qualification/fri-link-audit"
mkdir -p "$audit"
FC_PCD_FRI_RELATION_EXPORT="$audit/export" RAYON_NUM_THREADS=4 \
  "$worker" audit-qualification "$run" > "$audit/runtime-replay.txt"
python3 scripts/pcd_fri_bindings.py "$run" "$audit" "$audit/catalog.txt" --links "$audit/links.txt"
(cd formal && lake --quiet exe pcd_fri_bindings \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/catalog.txt")
(cd formal && lake --quiet exe pcd_fri_links \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/links.txt")
```
