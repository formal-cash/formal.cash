# FCQ2 reference profile

PR 3 defines a Rust reference evaluator and wire formats. The V1 wallet,
FCE1 validation, deployed proof registry and Plonky3 verifier pins stay unchanged.
PR 4 adds a separate experimental native circuit. Wallet acceptance remains disabled. Never interpret a
successfully decoded FCW2 packet as proof of payment.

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
chain evidence are separate. This experiment uses a linear path and leaves
FCW2 wallet transport, Split and Merge proofs, and production parameters open.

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
entry, including an ancestor reached down both sides of a diamond. The map
contract and merge theorem specify future wallet behavior. The current Rust
verifier processes a bounded linear path.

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
wallet acceptance and native Split and Merge circuits remain open.
