# FCQ2 reference profile

PR 3 defines a Rust reference evaluator and wire formats. The V1 wallet,
FCE1 validation, deployed proof registry and Plonky3 verifier pins stay unchanged.
PR 4 adds a separate experimental native circuit. PR 6 enables the [Regtest wallet](#native-regtest-wallet) behind the pcd-fri feature. PR 7 adds [branching](#native-split-and-merge). PR 8 adds [local verifier derivation](#derived-verifier-identities). PR 9 adds [Pay lookup and receipt reuse](#cold-verification-and-receipt-reuse). Production dispatch stays disabled. Decoding FCW2 alone cannot authorize credit.

## Who knows what

The recipient reserves a native nullifier and independent blinding locally.
`SpendOpening` contains only those two values. It has no wire encoding or
debug formatter. The sender receives the owner seal and constructs an
`OutputNote` from the amount, nonce, owner seal and policy commitment. Before
crediting the recipient must check the proof, canonical receipt history, fresh
local allocation and `SpendOpening::matches`. The last check by itself proves
neither issuance nor settlement. A subsequent input supplies that opening to
the monetary relation. Native spending and viewing keys stay with the wallet.

The genesis preimage FCG2 fixes the ruleset, network, carrier mode, Ironwood
authorization tag, chain genesis, asset, checkpoint height and block, mint
authority and cap. This public scope is available before issuance. The application
genesis also commits to the initial FCN2 output, avoiding a circular dependency
between the initial seal and genesis. All note commitments use the resulting
application context. A caller must choose the trusted genesis and proof profile
before parsing a continuation.

## Wire layout

All integers are little-endian. The [Rust codec](../crates/fc-boundary/src/pcd/v2.rs)
and [Lean model](../formal/FormalCash/PCD/ClaimV2.lean) share a [210-byte fixture](../fixtures/pcd/v2/claim.bin).

| FCQ2 byte range, end excluded | Field |
|---|---|
| 0–4 | ASCII FCQ2 |
| 4–7 | Ruleset 2 as u16, network as u8 |
| 7–71 | Application genesis, asset |
| 71–104 | Effect ID, output slot 0 or 1 |
| 104–136 | Note commitment |
| 136–168 | Lineage, eight canonical KoalaBear limbs |
| 168–176 | Inclusion height and transaction position |
| 176–178 | Reserved rank, always zero |
| 178–210 | Policy commitment |

FCN2 is 109 bytes including its authorization tag. FCP2 holds two exact
claims ordered strictly by effect ID and slot. FCS2 binds the approved profile,
layer, step and header to the selected note or internal pair. Full public
inputs use 105 u16 words per note, with parents before outputs. Mint, Pay
and Split or Merge occupy 105, 210 and 315 words respectively. Digest mode
uses eight field words per complete FCQ2. The native proof profile supports full claims for Mint and Pay only.

FCW2 carries one claim, borrowed proof and encrypted delivery bytes, and a
table sorted strictly by effect ID. A parent reference uses a u16 table index
and a u8 slot. Resolve indices back to IDs before hashing. The table allows
1,024 rows, at most two parent edges per row, depth 512 including mint,
64 KiB per evidence field and 2 MiB total. The proof profile may impose
tighter proof and delivery limits. Iterative graph checks require a single
mint and a single selected tip, and reject repeated consumption of a slot.
Evidence remains opaque here. Actual slot existence, authentication of every
edge, inclusion on one chain and recomputation of the lineage remain verifier
obligations.

## Commitment order

The profile uses the existing length-bound Poseidon2 byte sponge. Tags
32 through 39 denote policy, genesis, seal, note, transition, effect,
lineage and full claim respectively. The only allowed policy hashes the
canonical unconditional policy byte 00 under tag 32. Zero and all other
digests fail. Enabling a covenant requires a different approved ruleset.

FCT2 binds the application context, action, body height, arities, ordered
parent claim digests, ordered raw spend tokens, output commitments, ordered
input policies, ordered output policies and zero burn. Mint uses the authority
token with no parents. Inclusion adds the block, height, transaction position,
txid, ordered Action indices and tokens, parent references and transition to
the effect preimage. The lineage commits to the context, parent count,
ordered parent lineages and effect ID. Both split slots share that effect.

The [reference ledger](../crates/fc-pcd/src/pcd/native.rs) assumes the caller
supplies validated chain effects. It checks both merge input IDs and tokens,
even when blindings differ. A split rejects equal seals. Different blindings
can conceal token reuse, which can strand a sibling. The reference ledger
rejects the second spend. Its in-memory live set models replay for tests.

## Native FRI profile

The [native builder](../crates/fc-pcd/src/pcd/backend/fri/native.rs) builds
separate Mint and Pay shapes. The [registry](../fixtures/pcd/v2/regtest-verifiers.txt)
contains SHA3-256 hashes of the precise serialized verifier artifacts in the
order Mint, Pay step, first continuation and second continuation. They are
specific to the public fixture genesis and the experimental `dev_fast` policy
(four queries and zero grinding). Never accept registry pins from a sender.
Only depths 0, 1 and 2 are supported. Changing the chain positions, transaction
IDs or Action indices does not select another verifier.

| Source | Bound values |
|---|---|
| Trusted profile | Genesis and network, asset, Ironwood OP_RETURN mode, authority, cap, initial note, checkpoint, action shape, zero burn, slot zero and unconditional policy |
| Private monetary witness | Nonzero u64 amounts, nonces, blinded output owner, consumed nullifier and input blinding. Mint pins the exact approved issuance. Pay equates all eight amount bytes. No native key or recipient opening enters the circuit. |
| Constrained transaction witness | Four-byte body and inclusion heights, block hash, position, txid, Action index, observed token and direct commitment. Height inequalities use byte borrows. Opaque 32-byte identifiers use sixteen range-checked u16 words. |
| Public statement | Mint exports 105 FCQ2 words. Pay exports 210. Recursion verifies both children and links all 105 parent words before exporting the new 105-word claim. |
| Independent recipient view | Validate every transaction and unique carrier, select the canonical block and exact Ironwood Action, and supply the ordered inclusions to the verifier. Recheck on a reorg. |

The circuit reuses the same FCT2 digest and token in the receipt effect.
The verifier starts at the pinned authority and recomputes each effect and
lineage from the independently authenticated path. It checks strictly increasing
heights, distinct tokens and the final claim. The FCI2 proof packet contains the
tag, public words as u32s and proof bytes. The pinned verifier artifact and
chain evidence are separate. PR 6 carries these fields in an encrypted
FCW2 delivery. PR 7 extends the profile to branching. Production parameters remain open.

### Funded qualification

Two fresh Zebra 8.0.1 Regtest chains mined the three native transactions at
heights 113–115. Each paid 4,000 zat in run A and 20,000 zat in run B.
The same four verifier hashes worked in both runs. The fee selections are
experimental. Public relay behavior and minimum fees remain unmeasured.

| Step | Packet bytes A / B | Proving ms A / B | Verification ms A / B |
|---|---:|---:|---:|
| Mint | 60,128 / 59,552 | 87 / 263 | 3 / 4 |
| Pay Alice → Bob | 64,640 / 64,960 | 488 / 1,290 | 3 / 3 |
| Pay Bob → Carol | 65,344 / 64,640 | 495 / 979 | 3 / 3 |

Single observations under different machine loads. Proving includes preparation
and recursive composition. Verification includes the proof and receipt path
after node projection. Both exclude mining, native transaction construction,
RPC, transport and the separate 459-byte verifier artifact. The harness uses
public keys and plays every role locally.

The [Lean extension](../formal/FormalCash/PCD/NativeSettlement.lean) derives
fixed-opening identity under binding for the compared seal calls, agreement
for a shared token under canonical uniqueness, equality of linked canonical
FCQ2 claims and preservation under view extension. Recovering those premises
from arbitrary accepted FRI proof bytes remains a separate refinement task.

## Reproduction

```sh
cargo test --locked -p fc-boundary lean_claim_fixture
cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib native::tests
python3 scripts/dev.py audit-lean
```

See the [funded Regtest driver](../tools/ironwood-regtest/README.md#funded-fcq2-run)
for the live local-node experiment. The [V1 qualification](pcd-v1-qualification.md)
covers the existing recursive wallet.

## Native Lean qualification

PR 5 covers the public Fixture genesis, Ironwood OP_RETURN, unconditional
policy, 100-unit mint and two unary payments. The qualification uses synthetic
inclusions at heights 113, 258 and 65,539. The funded PR 4 experiment above
supplies separate evidence about the carrier.

[ReceiptReplay](../formal/FormalCash/PCD/ReceiptReplay.lean) proves that equal
lineage roots recover the same ordered unfolding under binding on the compared
calls. This includes the two ordered children of an abstract merge. Each
effect ID must bind its transition and ordered parent IDs including slots.
The checked map must validate its entries and enumerate exactly the reachable
keys without duplicates. Under these premises each required key has a checked
entry, including an ancestor reached down both sides of a diamond. PR 7 implements this map contract for bounded branching paths.

[FriNative](../formal/FormalCash/PCD/Backend/FriNative.lean) separates three claims.

* `canonical_decode` gives uniqueness for valid candidates that exactly
  re-encode. `accepted_settles` uses an approved artifact, canonical FCQ2
  packing and the existing admission protocol. It requires sound PCS,
  program and geometry binding, batch identities and lookup soundness.
  The trace-to-application readout is an explicit premise. It includes the
  certified lineage, input opening or issuance authority, amount rows,
  ledger projection and checked receipt evidence. Arbitrary Rust proof bytes
  have yet to be refined to these premises.
* `lineage_settles` uses the checked entry for the certified effect ID.
  The same selected transaction supplies the Ironwood token, commitment,
  height and position. The caller authenticates the selected view, immutable
  domain, effect construction, projection, resolver and consensus uniqueness.
  The proof establishes local ledger validity and settlement. It leaves
  key ownership, availability and reorg recovery to the wallet.
* `replay_closed_union` invokes the shared agreement theorem for a prefix
  extension on one fork. Both branches must be locally valid and settled
  under a common schedule. Its distinct keys must cover the union exactly
  in increasing position order. Dense ordinals then follow from list indices.
  Heights can have gaps. The restricted native path requires increasing
  heights and does not cover two dependent payments in one block.

Run from the repository root with a fresh output path.

```sh
cargo build --locked --profile iteration -p fc-pcd --features pcd-fri --example ironwood_fri
python3 scripts/pcd_native_qualify.py \
  --worker "${CARGO_TARGET_DIR:-target}/iteration/examples/ironwood_fri" \
  --output target/pcd-runs/native-qualification
python3 scripts/dev.py audit-lean
```

The [runner](../scripts/pcd_native_qualify.py) regenerates the three proofs
and compares the four compiled relations and deterministic reports with
[separate V2 pins](../fixtures/pcd/v2). Lean independently recomputes the
transitions, effects, lineages and all 315 packed public words. It checks
210 parent links, 24 AIR table instances represented by eight distinct
symbolic programs, four ordered child calls, 104 matrices, 32 preprocessing
words and the geometry of 12 outer and 16 child queries. The runner checks
the attached statement and proof digest and exercises seven negative cases.
These are fixture checks under dev_fast. Production soundness parameters,
production wallet acceptance and arbitrary branching remain open.

## Native Regtest wallet

The [wallet](../crates/fc-wallet/src/recursive_wallet/native.rs) supports the
public 100-unit Fixture genesis and at most two Pay transitions. Each
recovery identity can reserve one receiving seal and spend one input.
An issuer identity has no incoming invoice. The locally selected registry
fixes genesis and the four verifier identities. Neither the sender nor a hop
number supplies verifier authority. Alice's initial note and opening are
public test constants. Subsequent recipients generate independent blindings
and X-Wing inbox seeds.

### Recovery contract

1. Supply two distinct, private directories and a recoverable 32-byte key.
   Keep the recovery directory on durable storage. Both directories are
   locked until the wallet is dropped. The recovery file is authoritative.
   Each commit encrypts a single bounded journal, syncs a temporary file,
   renames it and syncs the directory before mirroring it locally. On open,
   an older authenticated local copy is repaired. A newer or unrelated local
   journal fails closed. Restoring an empty device requires the latest
   recovery directory and key. Simultaneous rollback of both copies is
   outside this model.
2. The L1 wallet must allocate one unused Ironwood note exclusively to this
   identity and retain its own spending material. The journal stores the
   nullifier, blinding and transport secret. Reopening returns the same
   outstanding invoice. Duplicate provisioning fails. Independent recovery
   directories cannot detect deliberate reuse of the same L1 inventory.
   Deliver the invoice over an authenticated channel.
3. The signer constructs a transaction without broadcasting. The adapter
   inspects its exact bytes, token, single commitment, txid and expiry.
   Preparation reserves the source and records the signed bytes, body
   preimage, output nonce, clock and destination in the same snapshot as
   the private opening and parent consignment. The profile digest binds
   both the journal and invoice to the approved domain and verifier set.
4. Resume with a fresh validated view. An unconfirmed transaction can be
   submitted again byte-for-byte. Expiry and conflict retain the reservation.
   The first confirmed call persists the locator. A subsequent call derives
   the expected claim from the body and selected inclusion, proves it,
   resolves the path again and durably enqueues the encrypted consignment.
   Retry returns identical bytes until the receiver's acknowledgment is
   persisted. Records are retained indefinitely for this bounded experiment.
5. The receiver verifies every locator, proof, output opening and native
   spend status before persisting credit and returning the encrypted
   delivery's acknowledgment secret. Duplicate delivery recovers the same
   acknowledgment. Re-inclusion of the same transaction can replace a
   detached, unreserved credit. A changed locator invalidates the sender's
   prior proof and acknowledgment. A detached ancestor blocks descendants.
   A descendant whose signed commitment binds an obsolete parent claim
   requires manual reconciliation. The wallet never silently signs a replacement.

### Evidence boundary

The [transport](../crates/fc-wallet/src/recursive_wallet/native/delivery.rs)
encrypts the entire FCW2 packet to the invoice inbox. Its proof field contains
a Postcard pair of verifier bytes and FCI2 bytes. The inner encrypted field
contains FCN2 and a fresh acknowledgment secret, authenticated against the
invoice, effect ID and proof packet hash. Each receipt row contains a
canonical Postcard locator for block, height, transaction index, txid and
Action index. The linear wallet follows parent indices from the tip, accepts only
slot zero and derives the complete ordered path from independently selected
v6 effects. It recomputes every effect ID and verifies the pinned proof and
lineage. No recipient opening travels with the payment.

The Chain adapter must distinguish failed lookup from confirmed absence,
supply one validated fork, scope spend lookups to Ironwood and reject
ambiguous carriers. The [funded driver](../tools/ironwood-regtest/README.md#funded-wallet-recovery)
uses one isolated Zebra node and a closed set of fixture spends. It models
neither an untrusted remote provider nor a general-purpose L1 wallet.
The WASM entry point fc_wasm_verify_native_v2 reports incomplete verification
(-2) on nonempty inputs. Credit requires explicit success (1).

### Funded wallet measurements

One disposable chain at 1,000 zat per logical action, heights 113–115,
four logical actions per transaction, independent fee notes and concurrent
regression builds produced the following observations. Timing varies with
machine load and proof randomness.

| Recipient | Seal Action | FCI2 B | Receipt table B | Encrypted wire B | Ironwood proof ms | FRI ms | Chain read ms | Wallet RSS KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Alice | 1 | 60,128 | 106 | 63,600 | 1,658 | 133 | 208 | 2,656 |
| Bob | 1 | 65,696 | 213 | 69,275 | 1,499 | 1,278 | 292 | 61,088 |
| Carol | 0 | 62,528 | 320 | 66,214 | 3,177 | 1,355 | 375 | 192,176 |

Each verifier occupied 459 bytes inside the wire. RSS samples cover the
shared wallet process at each signing request, before proving that hop.
They exclude Zebra and the native signer and do not measure peak memory.
Chain read time covers the post-mining block, raw transaction and canonical
hash RPCs. Projection and ancestor checks added 83, 166 and 247 ms.
Bob restored to an empty local directory. All three recipients credited
100 units exactly once despite a repeated delivery. The funded run uses
public fixture keys. Fault injection and reorgs use the separate
[wallet tests](../crates/fc-wallet/src/recursive_wallet/native/tests.rs).

## Native Split and Merge

PR 7 adds a separate [DagWallet](../crates/fc-wallet/src/recursive_wallet/native/dag.rs)
and [branch verifier](../crates/fc-pcd/src/pcd/backend/fri/native/dag.rs).
The deployed scope of this experiment is disposable Ironwood Regtest with
dev_fast and unconditional policy. The original PR 7 registry pinned short diamonds and a
64-payment prefix with 4/7-payment arms, Merge and one further Pay. Both
parent orders are covered. PR 8 derives additional routes locally. Keep the
linear and branching wallet stores separate.

* Split proves the transition once. Two projections bind slots 0 and 1 to
  different output commitments under the same effect. Each invoice gets its
  own encrypted delivery and acknowledgment. The sender journals both before
  delivery and can resume with just the unacknowledged slot. The recipients
  keep their openings. Distinct seals cannot guarantee distinct hidden tokens.
* Merge spends two local reservations. The wallet sorts by event bytes then
  slot, carrying the opening, proof and Action locator with each claim.
  The Pair circuit enforces strict order and exports the two 105-word FCQ2
  claims in that order. The step checks both openings, different tokens and
  Action indices, the common carrier and amount conservation. The physical
  order of Ironwood Actions can differ. Joint signing across wallets is open.
* Receipt edges identify (effect ID, slot). FCW2 stores one row per effect
  and references its parents by index. The wallet rejects inconsistent
  copies when combining histories. It resolves locators against the same
  selected chain and the registry recomputes effects, lineage, verifier pins
  and longest depth in height order. Each parent must be strictly earlier.
  Repeated spends, missing parents and unreachable rows fail. Receipt size
  scales with distinct effects and edges. Chain authentication and consensus
  uniqueness remain external assumptions.

Lean's `merge_distinct` uses two observed Ironwood spends in the same selected
transaction. `ordered_pair_links` recovers both claims from their concatenated
words. The readout and admission assumptions above still apply. The DAG
audit checks 87 verifier bindings, 8,715 word links, 166 child calls and
1,328 preprocessing words. It checks opening requests without an outer
query replay for this profile. The separate linear audit covers its own queries.

### Reproduction

Use a fresh export directory at the repository root.

```sh
export RAYON_NUM_THREADS=4
run=$(mktemp -d)
FC_FRI_DEBUG_LOOKUPS=1 FC_PCD_FRI_RELATION_EXPORT="$run/export" \
  cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib \
  qualify_native_workload -- --ignored --nocapture
python3 scripts/pcd_dag_qualify.py "$run"
cargo test --profile iteration --locked -p fc-wallet --features pcd-fri --lib \
  native::dag -- --include-ignored --nocapture --test-threads=1
```

With real recursive proofs and synthetic chain records the restored final
wallet counted 79 effects and 100 units. Its encrypted delivery was 77,388 B.
In a separate [funded Zebra run](../tools/ironwood-regtest/README.md#funded-diamond)
the mint, 40/60 Split and 100-unit Merge occupied heights 113–115. The split
deliveries were 68,543 and 68,927 B. The merged delivery was 68,464 B.
Action indices 2 and 0 selected the seals around a fee input at 1.
These are individual observations. Proof sizes vary between runs.

## Derived verifier identities

**PR 8 removes the need to enumerate payment histories in the native wallet.**
The same Pay trace dimensions recur at every supported depth. Each parent
verifier carries a preprocessing commitment that the next circuit pins as
constants. Those constants change the successor's verifier identity.
Consequently a single Pay verifier cannot authorize every depth. The wallet
derives the exact verifier from the ordered receipt history. PR 9 ships the
precomputed linear prefix and retains direct compilation for other histories.

### Pay depth sweep

The [per-depth CSV](../fixtures/pcd/v2/pay-depths.csv) records every Pay
from depth 1 through 511. Depth 0 is the mint. Identity is SHA3-256 of the
complete portable verifier artifact. Here shape means the ordered trace
degree bits plus the public statement width. Matching these dimensions
alone gives no authority to accept a proof.

| Measurement | Result |
|---|---|
| Distinct Pay identities | 511 of 511 |
| Distinct identities including Mint | 512 |
| Pay trace degree bits at every depth | `[9, 8, 15, 13, 14, 2]` |
| Pay public statement at every depth | 105 base words (one FCQ2 claim) |
| Pay verifier at every depth | 459 bytes |
| Cold compilation of all 511 Pay successors | 97.13 s and 105.43 s in two runs with four Rayon threads |

This exercise compiled locally authorized relations and decoded their
verifier artifacts. It did not prove 511 transactions. The 459-byte figure
excludes the proof, receipt table and encrypted envelope. The timing includes
sample loading and compilation and varies with host load. Cold work grows
with the number of distinct uncached compositions.

### How the wallet selects a verifier

1. The [registry](../crates/fc-pcd/src/pcd/backend/fri/native/dag.rs) validates
   the reachable receipt union, ordered references, slots, lineage and depth
   before compiling. A child can only reference an earlier confirmed parent.
2. Starting at the locally pinned mint, the [compiler](../crates/fc-pcd/src/pcd/backend/fri/native/dag/topology.rs)
   derives Pay, both Split projections, or an ordered Pair followed by Merge.
   It uses the same [composition code](../crates/fc-pcd/src/pcd/backend/fri/compose.rs)
   as the prover. Four local leaf artifacts define Mint, Pay, Split and Merge.
   Seven [local samples](../fixtures/pcd/v2/topology) totaling 613,743 bytes
   supply allocation geometry, including Pair and two continuation shapes.
   Only the derived child verifier supplies the recursive AIRs and preprocessing.
3. A per-thread FIFO cache holds at most 1,024 compositions keyed by action and
   ordered parent artifact hashes. Split caches both output artifacts. Eviction
   requires recompilation. A cold recipient needs no sender cache or routing
   table. The verifier bytes in a delivery must match local compilation exactly
   before proof import. The wallet still needs authenticated chain evidence.
4. The signer checks that the next composition fits the envelope and supported
   geometry before signing. FCW2 permits 1,024 distinct effects and 512 levels
   including Mint. Unsupported geometries fail closed. New `DagWallet` stores
   use a separate profile ID. Use `DagWallet::open_pr7` for old stores and
   their original signing routes. The linear wallet and FCE1 remain separate.

### Qualification scope

Local compilation reproduced all 99 previously pinned native routes. Tests
cover reversed parent keys, both projection slots, cache clearing, replacement
of a verifier, and the supported combinations of child dimensions. A cold
wallet recovered 100 units after three consecutive split-merge diamonds with
seven distinct effects. An unlisted three-payment prefix with two- and
five-payment arms also passed. With real proofs and synthetic chain records,
the 65-payment prefix followed by Split, Merge and Pay restored 69 effects.
The original 64/4+7 exercise restored 79. A funded Zebra Regtest diamond
separately merged 40 and 60 back to 100 with seal Action indices 1 and 2.

In [Lean](../formal/FormalCash/PCD/Backend/FriNative.lean), `derived_artifacts`
proves that a map satisfying every local compilation equation agrees with
ordered tree replay. `lineage_artifact` transports that result to the selected
slot of the certified tree under lineage binding. These theorems assume a
fixed compiler and receipt interpretation. They do not establish Rust
compiler refinement, soundness of dev_fast or chain authentication. The
existing native DAG audit still omits outer query replay.

### Reproduce the measurements

Run from the repository root. The depth test writes the CSV only when
`FC_NATIVE_DEPTH_CSV` is set. The sample export regenerates verified examples
for the existing artifact identities. Proof bytes may vary between runs.

```sh
export RAYON_NUM_THREADS=4
run=$(mktemp -d)
FC_NATIVE_DEPTH_CSV="$run/pay-depths.csv" \
  cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib \
  full_depth_identities -- --ignored --nocapture
cmp "$run/pay-depths.csv" fixtures/pcd/v2/pay-depths.csv
cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib native::dag::topology
FC_NATIVE_SAMPLE_EXPORT="$run" \
  cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib qualify_ordered_graphs
cargo test --profile iteration --locked -p fc-wallet --features pcd-fri --lib \
  native::dag -- --include-ignored --nocapture --test-threads=1
```

## Cold verification and receipt reuse

PR 9 keeps the PR 8 proof and invoice formats. It moves the cost of compiling
the initial Pay sequence to qualification and lets a recipient reuse selected
receipts while their anchor remains on the authenticated chain. Neither
optimization permits a sender to supply a trusted verifier or a chain fact.

### Pay compilation and lookup

The [compiler](../crates/fc-pcd/src/pcd/backend/fri/native/dag/topology.rs)
uses the preceding verifier's SHA3-256 identity as the lookup key for Pay.
The index covers the uninterrupted Pay sequence from the Regtest mint.
Each of its 511 successors must match the corresponding local
[PR 8 digest](../fixtures/pcd/v2/pay-depths.csv). The first use validates
the full index. A different parent at the same depth misses the index.
The original compiler handles misses and branching. Its 1,024-entry FIFO
cache now uses a keyed map to avoid scanning every earlier entry.

Only 37 byte positions vary across these 459-byte verifier artifacts.
The [packed data](../fixtures/pcd/v2/topology/pay-prefix.bin) contains
one complete artifact followed by 510 sets of 37 bytes. It uses 19,329 B
in place of 234,549 B of raw artifacts. The binary also embeds the existing
46,985 B CSV. Neither file travels in the payment. Qualification compiles
every successor independently, compares all bytes and regenerates both files.

| Pay depth | Direct compilation, ms | Indexed reconstruction, ms |
|---:|---:|---:|
| 1 | 140.870 | 2.513 |
| 10 | 995.351 | 12.703 |
| 100 | 9642.119 | 74.429 |
| 511 | 49136.080 | 424.182 |

Both sweeps start at Mint and include decoding each successor. The indexed
run includes first-use validation. Times are cumulative wall-clock samples
from separate processes on a 16 GiB Apple Silicon host with four Rayon
threads and the iteration profile. A second full compilation with artifact
comparison took 90.54 s. These are local verifier preparation costs, excluding
proof generation, proof verification and network requests. Other regression
jobs ran concurrently. Direct compilation varied with machine load.

### Incremental receipt verification

A [VerificationSession](../crates/fc-wallet/src/recursive_wallet/native/dag.rs)
retains the last verified history in memory. A wallet handle uses an internal
session. Call `receive_with_session` to reuse a history across receiving
wallets. The session has no public importer and holds at most one FCW2 DAG.
It stores chain facts and input references, with no note openings or proof
authorization. Dropping the session restores full lookup on the next receive.

* An adapter can implement `Chain::selected_block` if it authenticates the
  block and preceding history on the same fork as all other reads. The
  selected hash at the old tip height must still match in the same domain.
  All other rows in the previous DAG have strictly lower heights. A missing
  anchor, shorter chain or changed hash forces fresh selection. Lookup
  errors propagate. Adapters without this capability default to full replay.
* Reuse requires the same effect ID, locator, action kind, Action indices
  and ordered parent references. Fresh rows still require transaction and
  spender lookups. The wallet repeats envelope, owner, DAG, lineage, local
  verifier and proof checks. New credit still checks the receiver's unspent
  token. A cached history alone cannot establish today's balance.
* This reduces chain reads. The envelope still carries every distinct row,
  and the verifier still walks those rows. Local verification can take
  similar time with an in-memory chain. No constant-time claim follows.

### Wallet measurements

The [wallet benchmark](../crates/fc-wallet/src/recursive_wallet/native/dag/tests/benchmark.rs)
generates recursive proofs and encrypted deliveries using synthetic selected
chain data. The test runs each Pay in sequence. The packet column measures
FCI2. The wire column includes the packet, verifier, receipts and encrypted
delivery. Receipt bytes include the two-byte count.

| Pay depth | Effects | Receipts B | FCI2 B | Wire B |
|---:|---:|---:|---:|---:|
| 1 | 2 | 217 | 65,344 | 68,927 |
| 10 | 11 | 1,198 | 65,696 | 70,260 |
| 100 | 101 | 11,094 | 63,904 | 78,364 |
| 511 | 512 | 56,304 | 63,488 | 123,158 |

| Pay depth | Full reads | Extension reads | Repeat reads | Full ms | Extension ms | Repeat ms |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 3 | 1 | 4.071 | 4.232 | 4.220 |
| 10 | 22 | 3 | 1 | 4.545 | 4.905 | 5.018 |
| 100 | 202 | 3 | 1 | 9.077 | 9.570 | 8.440 |
| 511 | 1,024 | 3 | 1 | 40.780 | 32.955 | 27.574 |

Measurements cover decryption through receipt and proof verification.
They exclude journal loading, credit writes, the separate recipient token
lookup and network latency. Each transaction, spender or anchor lookup
counts as one read. The full case starts with no receipt history. Extension
starts with the preceding payment. Repeat starts with the same payment.
The verifier index is already initialized in these wallet measurements.

The final wallet reopened with 100 units. Receipt data grew by about
110 bytes per additional Pay and accounted for 45.7% of the final wire.
At short depths the in-memory timings sometimes favored full lookup.
The clearest saving is the number of chain requests. Measure remote request
latency and mobile memory before adding a history commitment or changing
the envelope limit.

### Split and Merge scaling

In each real diamond a 100-unit note splits into 40 and 60 and merges back
to 100. The prior history ends at the preceding diamond or Mint. The new
rows require two transaction reads and three spender reads in addition
to the anchor. Both arms reference the same Split by different slots.

| Diamonds | Effects | Receipts B | Wire B | Full reads | Extension reads |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 330 | 69,072 | 7 | 6 |
| 5 | 11 | 1,218 | 70,696 | 27 | 6 |
| 10 | 21 | 2,334 | 70,372 | 52 | 6 |

The following FCW2 codec test uses the actual locator format with synthetic
IDs and placeholder proof and delivery payloads. It measures structural
decoding only. Each row costs 37 bytes plus its locator and three bytes per
parent edge. The first four graphs chain diamonds. The last graph splits
into two arms of 249 diamonds each, merges them and pays once. That fits
1,000 distinct effects within the depth bound. A linear chain of 1,000
payments remains outside the envelope.

| Effects | Edges | Depth | Receipts B | Median decode µs, 101 runs |
|---:|---:|---:|---:|---:|
| 3 | 3 | 2 | 330 | 0.375 |
| 21 | 30 | 20 | 2,334 | 4.166 |
| 201 | 300 | 200 | 22,494 | 18.958 |
| 511 | 765 | 510 | 57,214 | 59.333 |
| 1,000 | 1,498 | 501 | 111,980 | 141.250 |

### Qualification and reproduction

In [Lean](../formal/FormalCash/PCD/Backend/FriNative.lean),
`indexed_replay` proves the same ordered replay when every indexed successor
agrees with direct compilation. `cached_receipt` transports checked evidence
through a prefix agreement up to an anchor height. The adapter must establish
that agreement. The model assumes the same schedule and receipt interpretation.
The Rust runs separately check the lookup table, fallback and reorg behavior.
The funded Zebra Regtest diamond consumed seal Actions 0 and 2 and credited
100 units. The longer runs used synthetic chain views and dev_fast proofs.

Run from the repository root with an empty temporary directory. For a cold
measurement run the indexed test alone in a new process.

```sh
export RAYON_NUM_THREADS=4
run=$(mktemp -d)
cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib \
  indexed_pay_prefix -- --nocapture
FC_NATIVE_PAY_ARTIFACTS="$run/pay-prefix.bin" FC_NATIVE_DEPTH_CSV="$run/pay-depths.csv" \
  cargo test --profile iteration --locked -p fc-pcd --features pcd-fri --lib \
  full_depth_identities -- --ignored --nocapture
cmp "$run/pay-prefix.bin" fixtures/pcd/v2/topology/pay-prefix.bin
cmp "$run/pay-depths.csv" fixtures/pcd/v2/pay-depths.csv
cargo test --profile iteration --locked -p fc-wallet --features pcd-fri --lib \
  native::dag::tests::benchmark -- --include-ignored --nocapture --test-threads=1
```
