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
| Deployed AIR audit | Exported base-field equations, extension-field equations, and lookup tuples for all 954 table instances reconstructed from the deployed verifier pins. Lean matched the full Statement equations and WitnessChecks calls for widths 89, 178 and 267, and the baseline ALU Add and BoolCheck equations. Altered roots were rejected. |
| FRI refinement lemmas | Full-claim statement equality identifies the canonical claim, including its output slot and settlement prefix. The wrapper lemmas derive Mint, Pay, Split, Merge and Pair traces from verified child statements and checked statement links. Monetary lemmas cover byte ranges, positive openings and conservation. Settlement lemmas recover individual authenticated paths from a correctly interpreted shared frontier and derive the consumed outpoint from the selected carrier bytes. |
| Independent checker and runtime tests | Replayed 5,741 declarations and found all 85 registered theorems. All 80 archived verifiers matched byte for byte and the 79-event Rust and Lean replays agreed. The 31 Rust library tests and the encrypted cold wallet round-trip passed. |

The original workload and verifier catalog remain pinned. The latest audit also reproduced the exact compiled link report and pinned the symbolic AIR catalog reconstructed from the same verifier descriptors and preprocessing commitments. The export contains public circuit topology and symbolic expressions, with no witness values, proof openings or wallet secrets.

The formal freeze for PR 7 remains pending. The wrapper lemmas start from verified child statements with the checked word links. The runtime proof still needs to derive those inputs for every accepted outer proof. That requires the remaining recursive verifier and AIR refinement, including Poseidon2, Recompose and the lookup contract connecting committed rows to circuit witnesses. The step proofs establish specific arithmetic and settlement consequences. A proof that the compiled monetary steps supply all those premises, including the authenticated history and event openings, is still required. That proof must also establish the common-prefix and carrier-resolution premises used by the shared replay. [Candidate manifest](../fixtures/pcd/v1/qualification-candidate.json) · [Artifact catalog](../fixtures/pcd/v1/qualification-fri-bindings.txt) · [Revision 4 acceptance plan](../docs-private/recursive-pcd-1000-transfers.md)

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
audit="$PWD/target/pcd-runs/revision4-qualification/fri-air-audit"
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
