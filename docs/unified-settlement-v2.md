# FCQ2 reference profile

PR 3 defines a Rust reference evaluator and wire formats. The V1 wallet,
FCE1 validation, deployed proof registry and Plonky3 verifier pins stay unchanged.
FCQ2 acceptance requires a separate circuit and approval. Never interpret a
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
uses eight field words per complete FCQ2. These are host layouts for PR 4.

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

## Reproduction

```sh
cargo test --locked -p fc-boundary lean_claim_fixture
cargo test --locked -p fc-pcd --features pcd-fri --lib pcd::native
python3 scripts/dev.py audit-lean
```

The [V1 qualification](pcd-v1-qualification.md) covers the existing recursive
wallet. The [funded Regtest](../tools/ironwood-regtest/README.md) exercises the
separate native carrier. The FCQ2 reference replay uses synthetic inclusion
records. Joining the proof and carrier paths remains future work.
