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
| Deployed AIR audit | Matched the Statement equations and WitnessChecks calls for widths 89, 178 and 267, and the baseline ALU Add and BoolCheck equations. Matched all 148 Poseidon2 round equations and 42 tagged sponge and Merkle chaining equations, the five Recompose bus tuples, and the fraction, accumulator and terminal equations for all nine symbolic AIR programs. The checker rejected five changes to these equation and tuple projections. |
| Witness refinement | Lean proves that the 16 Poseidon2 row inputs determine its permutation output columns. From exact bus balance and consistent producers, Lean constructs a single partial witness assignment. Recompose then binds each active coefficient wire to the correct component of its packed extension wire. |
| Recursive verifier and step refinement | The recursive quotient connections imply the native quotient equalities. Given the transcript and PCS opening checks for each child, Lean derives the Note and Pair traces using the checked statement words. Projected step rows imply arity, amount conservation, positive openings, and the local replay premises. Two authenticated openings of the same settlement position identify the same leaf under binding of the compared calls. |
| Independent checker and runtime tests | Replayed 5,880 declarations with all 105 registered theorems present. Reverified all 80 archived output verifiers byte for byte and matched the 79-event Rust and Lean replays. The 31 Rust library tests and the encrypted wallet round-trip passed. |

The regenerated verifier, compiled-link, and symbolic AIR catalogs match the prior audit bytes. The audit pins include the checked AIR equations, independent kernel certificate, and runtime replays. The original workload archive remains the reference for wallet timing and RSS.

The formal freeze for PR 7 remains pending. The checked LogUp equations determine fraction columns and terminal sums. The witness theorem needs the exact send/receive multiset and the circuit's producer invariant. Establishing those facts for accepted deployed proofs still requires the protocol and compiler refinement. The recursive wrapper theorems also require proof that an accepted outer proof gives correctly bound FRI openings for its child calls. The monetary and settlement theorems require the resulting circuit witness to satisfy the full step projection, including authorization, authenticated history and event paths, and the carrier-resolution premises for canonical replay. [Candidate manifest](../fixtures/pcd/v1/qualification-candidate.json) · [Artifact catalog](../fixtures/pcd/v1/qualification-fri-bindings.txt) · [Revision 4 acceptance plan](../docs-private/recursive-pcd-1000-transfers.md)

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
audit="$PWD/target/pcd-runs/revision4-qualification/fri-semantics-audit"
mkdir -p "$audit"
FC_PCD_FRI_RELATION_EXPORT="$audit/export" RAYON_NUM_THREADS=4 \
  "$worker" audit-qualification "$run" > "$audit/runtime-replay.txt"
python3 scripts/pcd_fri_bindings.py "$run" "$audit" "$audit/catalog.txt" \
  --links "$audit/links.txt" --air "$audit/air-catalog.txt" --air-index "$audit/air-index.txt"
(cd formal && lake --quiet exe pcd_fri_bindings \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/catalog.txt")
(cd formal && lake --quiet exe pcd_fri_links \
  ../fixtures/pcd/v1/qualification-fri-bindings.txt "$audit/links.txt")
(cd formal && lake --quiet exe pcd_fri_statement "$audit/export" "$audit/air-index.txt")
```
