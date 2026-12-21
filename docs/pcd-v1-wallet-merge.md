# Revision 4 PR 6 · Encrypted wallet Merge and cold re-spend

The Merge fixture extends the exact saved PR 5 run. Provisioning verifies the two independently credited tip backups at height 277 and copies their encrypted backups, keys and approved verifier artifacts into M's wallet. It provisions verifier artifacts for the next two events and discards the setup proofs. M's measured worker restores the two current backups, checks both carriers are spendable, and sorts claims together with their proofs and openings by canonical output ID.

M acquires both wallet locks in a fixed order and writes one encrypted journal containing both input identities, the transition, and F's invoice. The confirmed Merge fact binds both distinct consuming slots in reversed carrier-input order. The wallet uses the fixture's internal Pair proof and then the Merge step to produce one spendable continuation. The journal records canonical inclusion for both inputs and stores the encrypted delivery before publishing it.

F first verifies and durably credits the encrypted Merge packet, then removes the transient incoming file. A separate F process restores the backup and pays G using only its own state, G's invoice and the approved public fixture. The worker sandbox denies F access to either parent wallet and the original PR 5 fixture. G verifies the payment, durably credits it and also restores from backup after the incoming file is removed.

## Result

| Event | Height | Verified state |
|---|---:|---|
| Restore both PR 5 tips | 277 | 60 and 40 units, both spendable at the common tip |
| Merge and cold-restore F | 278 | Both tips consumed, F restores 100 units |
| F pays G, then G restores | 279 | F's carrier consumed, G restores 100 units |

The run used the saved wallet fixture's `dev_fast` FRI profile, full-claim packets and four Rayon threads on macOS. It exercised 23 fresh wallet invocations, including deliberate interruption and rejection cases. Both copied input backups matched their source bytes.

| Measurement | Result |
|---|---:|
| Merge prover time, including Pair and Merge | 0.968 s |
| Merge worker peak RSS | 344.6 MiB |
| F payment worker wall time | 0.564 s |
| F payment worker peak RSS | 212.0 MiB |
| Encrypted Merge packet to F | 64,581 bytes |
| Encrypted payment packet to G | 62,053 bytes |
| Verifier and fixture setup | 2.410 s, 414.9 MiB peak RSS |

The Merge worker measurement includes the deliberate outbox publication failure after journaling the final packet. Recovery resent the same bytes. The run also checked interruption after preparing and including the Merge, rejection of finalization before inclusion, rejection of both consumed inputs at restore, and idempotent credit of the replayed packets at F and G. G's durable backup is in fixture wallet `w079`. This result covers the encrypted wallet fixture. Live settlement and the shared and FRI Lean acceptance audits are separate work.

The full run starts at a fresh mint and carries the credited outputs through every stage. [Qualification run and audit status](pcd-v1-qualification.md)

## Reproduce

Use the fixture directory from the completed PR 5 run and a new output directory.

```sh
cargo build --locked --offline --profile iteration -p fc-wallet --features pcd-fri \
  --bin fc-pcd-wallet
PYTHONDONTWRITEBYTECODE=1 python3 scripts/pcd_merge_relay.py \
  --worker "${CARGO_TARGET_DIR:-$PWD/target}/iteration/fc-pcd-wallet" \
  --source target/pcd-runs/revision4-pr5/w64-final/fixture \
  --output target/pcd-runs/revision4-pr6/repeat
```

The recorded run is under `target/pcd-runs/revision4-pr6/w64-final`.
