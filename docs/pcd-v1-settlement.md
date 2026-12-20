# PCD v1 shared schema and settlement benchmark

The `pcd-v1` feature builds the shared application without selecting a proof backend. `pcd-fri` adds the experimental FRI runner. The Rust reference application checks note openings, the registered action and its cardinality, the v1 anchor, canonical settlement and the live output map. The fixture uses one issuance of 100, an unconditional Bonsai carrier policy, a 60/40 split, branches advanced one and two times, a two-input merge and a re-spend. Each merge order has its own frozen block corpus. The merge fixture has one event fact for both spends and retains both coincident history path slots.

## Wire records

All integers are unsigned and little-endian. IDs and hashes are 32 bytes. An opaque transaction ID preserves all 256 bits. A root is eight canonical 32-bit KoalaBear words in lane order. Valid network bytes are 1 for mainnet, 2 for testnet and 3 for the fixture.

| Record | Tag | Field order following the tag |
|---|---|---|
| Event fact | `FCE1` | Network u8, block ID, inclusion height u32, transaction position u32, txid, 32-byte anchor, count u8, two slots of txid + vout u32 + kind u8 |
| Block entry | `FCB1` | Network u8, block ID, height u32, previous prefix root, eligible fact count u32, event root |
| Note claim | `FCQ1` | Ruleset u16 = 1, network u8, genesis, asset, event ID, output index u8, note commitment, prefix root, inclusion height u32, transaction position u32, eligible rank u16 |
| Internal pair | `FCP1` | Two full note claims in ascending output-ID order with identical context |
| Envelope | `FCW1` | Purpose u8 = 1, backend u8, approved profile ID, selector-present u8 and selector u16, note claim, proof length u32, delivery length u32, proof bytes, encrypted delivery bytes |

An active slot has kind 1. One input uses slot 0 and an all-zero slot 1. Two inputs use both slots in transaction order and require distinct full outpoints. The index emits one fact for an eligible transaction. It derives the anchor from the transaction outputs and separately records the transaction position and eligible rank. The envelope parser checks local profile limits before handing borrowed proof and delivery slices to the caller. The pair tag can only encode the internal statement. The envelope fixture uses opaque example bytes and tests the codec. The receiving API takes a decrypted opening and requires independent chain and carrier ownership checks.

The typed monetary transition digest binds network, genesis, asset, action, agreed body height, input references and commitments, ordered outpoints, ordered output commitments and zero burn. The reference transition permits body height from the latest parent height through inclusion height. Genesis pins the initial note commitment and authority seal. The monetary commitment reuses the existing `HashCall::Note`, `HashCall::Seal`, single-entry asset leaf and OP_RETURN codecs under the v1 monetary digest domain. The existing specialized MintAir and TransferAir layouts still need the separate refinement and circuit linkage from PR 3. The v1 event ID is derived after confirmation from context, canonical txid and transition digest. The output index distinguishes the two split deliveries.

## Index and benchmark relation

The 24-level history tree appends every block after the checkpoint. The 12-level event tree uses the zero-based eligible rank within its block. Empty leaves, both leaf record types, node hashes and root length bindings have separate domains listed in the [fixture manifest](../fixtures/pcd/v1/manifest.json). Word packing is lossless. The hash prefix includes domain and word count, and byte records also bind byte length. Trees use left/right child order and canonical zero padding in the hash preimage. The tree suffix uses recursively derived empty digests. The checkpoint derives the initial prefix root from network, height and block ID. The reference index validates capacity and links, records all observed spends, and builds a replacement suffix before committing a reorg.

The new `paths` worker uses the golden fixtures. It proves encoded fact and block leaves, exact path geometry and root lengths, parent prefix links, agreement of coincident entries, fixture carrier-slot bindings, and the one-entry asset-map opening. It verifies against expected roots independently derived by the shared index. Paths use fixture-selected positions and counts. The asset transition digest comes from the reference oracle. Recursive proof verification, note openings and transition conservation are outside this measurement.

The earlier synthetic kernel used one permutation per raw node. V1 hashes a full two-child preimage with a distinct domain and length, which uses three rate blocks per node. The measurements below report Poseidon2 calls separately for nodes, leaves, length binding and asset anchoring, alongside the actual padded table layouts.

## Results

Apple M2 Pro, Darwin arm64, Rust 1.100.1, four Rayon threads and the reduced `dev_fast` FRI profile. All five path proofs verified. The command used 81.3 MiB maximum RSS across 3.57 s wall time.

| Stage | Compressions | Poseidon2 calls, node / leaf / root / asset | Padded Poseidon2 rows | Trace run and prove ms | Proof bytes | Sampled RSS MiB |
|---|---:|---|---:|---:|---:|---:|
| Mint | 36 | 108 / 20 / 4 / 8 | 256 | 60.1 | 36,852 | 60.5 |
| Pay | 60 | 180 / 28 / 6 / 8 | 256 | 59.6 | 37,460 | 69.2 |
| Split projection | 60 | 180 / 28 / 6 / 8 | 256 | 57.7 | 38,612 | 74.6 |
| Merge, forward | 84 | 252 / 36 / 8 / 8 | 512 | 60.3 | 41,172 | 79.5 |
| Merge, reverse | 84 | 252 / 36 / 8 / 8 | 512 | 58.7 | 41,172 | 81.3 |

Both merge cases use degree bits `[8, 2, 14, 9, 9, 2]` for Const, Public, ALU, Poseidon2, Recompose and Statement. They expose 32 field words and use a 394-byte verifier artifact each. The forward witness binds slots `[0, 1]` and the reverse witness binds `[1, 0]`.

Rust passed five shared-feature tests and all 17 FRI-feature library tests. Rust and Lean independently derived matching prefixes, facts, claims and envelope bytes for both golden fixtures. The Lean audit and independent kernel replay passed with 35 audited theorems, including the outpoint uniqueness result and shared-carrier asset-digest corollary.

## Reproduction

```sh
RUSTC_WRAPPER= cargo test --locked --offline --profile iteration -p fc-pcd \
  --no-default-features --features pcd-v1 --lib pcd_v1_
RUSTC_WRAPPER= python3 scripts/dev.py audit-lean
RUSTC_WRAPPER= cargo build --locked --offline --profile iteration -p fc-pcd \
  --features pcd-fri --example fri_feasibility
RAYON_NUM_THREADS=4 /usr/bin/time -l target/iteration/examples/fri_feasibility paths
```

The local run directory `target/pcd-runs/revision4-pr1` contains the raw observations, build and audit logs, and `summary.json` with the verifier identities, preprocessing sizes and timings for each stage.
