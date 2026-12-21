# Ironwood settlement experiment

This separate Cargo workspace exercises a single native resource outside Plonky3.
It uses **public fixture keys**. The comparison uses a fixed 32-byte transition filled with 0x2a. The optional FRI run computes a fresh transfer digest at each step.
Never fund these keys outside disposable Regtest. The production wallet still uses FCE1.

## Reproduce

Use stable Rust, Python 3, Docker, and the Linux zebrad executable for the
container architecture from [Zebra 8.0.1](https://github.com/ZcashFoundation/zebra/releases/tag/v8.0.1).
Verify the release archive against its published checksum. The aarch64 archive
used here had SHA-256 `f130c6a7144b28c607b58351dabbacc60038cb1c017d9b9d8611357d10534199`.
Run from this directory.

```sh
cargo +stable test --locked --release
cargo +stable build --locked --release
python3 regtest.py --zebrad /absolute/path/to/zebrad --marginal 1000
python3 regtest.py --zebrad /absolute/path/to/zebrad --marginal 5000
```

Pass `--worker` if using a custom Cargo target directory. Each run creates and
removes a network-isolated Debian container. RPC is loopback only. Keep the
unauthenticated test configuration inside that container. The frozen binary
fixtures are the two mined transactions from the first 5,000-zat run. Offline
tests exercise projection and rejection with synthetic positions. Only the
driver exercises consensus and canonical inclusion.

## What was measured

Zebra 8.0.1 Regtest, NU7 at 7, branch 0x77190ad9, v6, orchard 0.16.0,
zcash_primitives 0.31.0-pre.1. Heights 9–11 fund three independent fee notes.
At height 112 the worker builds two different seals and a third transaction
reusing only the first seal. It checks the proof, signatures, fee and decrypted
change. Both carriers have two Ironwood Actions. The Action order is randomized.

| Carrier | Height | Tx bytes | Paid at 1,000 | Paid at 5,000 | Projection at 1,000 |
|---|---:|---:|---:|---:|---:|
| One zero-value OP_RETURN | 113 | 9,209 | 4,000 zat | 20,000 zat | 458 ns |
| One dedicated zero-value memo | 114 | 9,166 | 2,000 zat | 10,000 zat | 1,582,375 ns |

Both pairs reached the mempool and were mined. Zebra rejected the third transaction
with RPC -25 for a duplicate Ironwood nullifier in each run. These are selected fees.
The test measures neither minimums nor peer relay. Timings are single release-build
samples after parsing and txid computation, excluding node access and proving.
The locator fields total 76 bytes at fixed widths (height, block hash, tx index,
txid, Action index), plus 72 for a Pay parent before framing. No receipt wire
format or inclusion proof size is implied.

## Verification boundary

The driver checks fresh genesis and the canonical block hash, finds the txid
in that block, then fetches the transaction again. The verifier takes its
authority from the pinned fixture, independently checks the txid, and searches
only the Ironwood bundle for the designated nullifier. A fee Action may come
first. The public dedicated reader decrypts just this transaction. The memo is
0xff, ASCII FCM1, 32 commitment bytes and zero padding. Anyone with the reader
can recover the commitment. Keep OP_RETURN as the reference profile.

The [Lean model](../../formal/FormalCash/PCD/NativeSettlement.lean) assumes a
common validated view, pool-qualified uniqueness, a fixed authority, deterministic
parent resolution and a functional projection from transaction and digest to event.
It proves agreement under those assumptions. The caller must authenticate the
view and verify parent history again after reorgs. The default comparison tests one application resource and a synthetic Pay parent.

## Funded FCQ2 run

Build the worker as above. From the repository root, with the default Cargo target directories, run

```sh
cargo build --profile iteration --locked -p fc-pcd --features pcd-fri --example ironwood_fri
RAYON_NUM_THREADS=4 python3 tools/ironwood-regtest/regtest.py --marginal 1000 \
  --zebrad /absolute/path/to/zebrad --fri target/iteration/examples/ironwood_fri
```

This runs an OP_RETURN mint to Alice, Alice paying Bob and Bob paying Carol.
The FRI example obtains the four fixture seal IDs and verifier hashes from the
repository. The independent Zebra worker checks the seal IDs against its
local notes. At each step the example sends the application genesis, consumed
seal and FCT2 digest. The worker funds a new transaction from one of the
three independent coinbases and signs over the actual digest. The driver
re-reads the transaction from Zebra, verifies the receipt, checks each
ancestor's canonical block hash, then returns the position and Action index
to the prover. Block hashes use the RPC display order. Transaction IDs use
the transaction library's internal byte order.

The recipient checks the resulting serialized proof, the external receipt path
and its reserved opening. The harness plays all roles with public fixture data
and a single local node. It does not implement a remote inclusion proof,
production key custody or wallet recovery. See the [PR 4 measurements and
trust boundary](../../docs/unified-settlement-v2.md#native-fri-profile).

## Funded wallet recovery

Build the separate Zebra worker as above. From the repository root run

```sh
cargo build --profile iteration --locked -p fc-wallet --features pcd-fri --example native_regtest
RAYON_NUM_THREADS=4 python3 tools/ironwood-regtest/regtest.py --marginal 1000 \
  --zebrad /absolute/path/to/zebrad \
  --wallet "${CARGO_TARGET_DIR:-target}/iteration/examples/native_regtest"
cargo test --profile iteration --locked -p fc-wallet --features pcd-fri --lib recursive_wallet::native
```

Use disposable Regtest only. The [example](../../crates/fc-wallet/examples/native_regtest.rs)
uses public keys and four separate recovery identities. The signer constructs
and inspects a v6 transaction before publication. Its preflight position is
synthetic and discarded. The driver waits for the wallet to submit identical
journaled bytes before sending them to Zebra. It re-reads the mined bytes,
checks the selected position and every ancestor and compares the mined Action
with preflight. The closed test chain contains only the three fixture payments
and their fee inputs. The fixture adapter has no general nullifier index.

The wallet reopens between phases, restores Bob with an empty device directory,
redelivers each encrypted packet and checks a single 100-unit credit. Carol
uses her own inventory, local registry, delivered packet and the selected
chain projection. See [measurements and recovery limits](../../docs/unified-settlement-v2.md#native-regtest-wallet).

## Funded diamond

Use the same builds and disposable chain setup as funded wallet recovery.

```sh
RAYON_NUM_THREADS=4 python3 tools/ironwood-regtest/regtest.py --marginal 1000 \
  --zebrad /absolute/path/to/zebrad \
  --dag-wallet "${CARGO_TARGET_DIR:-target}/iteration/examples/native_regtest"
```

This mints 100, splits 40 and 60 to two reservations held by one wallet,
then spends both seals alongside a fee input. The worker verifies both
selected Actions against the mined transaction. The final wallet restores
100 units from the merged delivery. See the [branching profile](../../docs/unified-settlement-v2.md#native-split-and-merge)
for longer workloads using synthetic chain records.
