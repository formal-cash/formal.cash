# Revision 4 PR 5 · Encrypted wallet Split and independent branches

The fork fixture starts from the encrypted W₆₄ backup produced by PR 4. Provisioning verifies that backup with its original verifier and extends the public settlement feed from the same checkpoint. It copies only W₆₄'s wallet keys and credited backup into the new fixture. It uses the existing continuation to provision the fork verifier schedule and discards the provisioning proofs. The measured W₆₄ sender makes one Split from its restored backup. The proof verifies one authorized carrier spend and both outputs, then projects a spendable continuation for each slot.

The sender records both recipient invoices under one encrypted pending record before advancing the fixture head. It checks canonical inclusion before proving and durably stores both encrypted deliveries before publishing either. A retry sends the original ciphertext for its slot. Each recipient verifies its own invoice, claim, opening and proof against the approved public profile and stores its own encrypted backup. Fork package ordinals identify delivery slots in the schedule. The settlement height and output index identify the canonical event and output.

The run uses the registered `dev_fast` wallet profile of the saved prefix, the shared Split circuit, and the full-claim wallet codec. The settlement feed and carrier ownership are fixture data. Wallet processes were sandboxed on macOS with the public profile read-only and access to the source prefix and other wallets denied. The relay copied only encrypted packets between isolated wallets. It removed incoming packets after credit so subsequent restores used the durable backup.

## Result

The copied W₆₄ backup matched the saved backup byte for byte. One Split consumed the 100-unit note at height 266. Eleven subsequent payments advanced the two branches to height 277.

| Branch | Split output | Encrypted payments | Restored final balance |
|---|---:|---:|---:|
| Left | Slot 0 | 4 | 60 |
| Right | Slot 1 | 7 | 40 |

The measured run used four Rayon threads and 86 fresh wallet invocations, including recovery and rejection checks. Maximum worker RSS was 275.2 MiB. Setup took 9.63 s and peaked at 828.1 MiB. The two encrypted Split deliveries were 63,205 and 63,589 bytes.

The run summary and operation log are under `target/pcd-runs/revision4-pr5/w64-final`. The two independently restored tip backups are in fixture wallets `w073` and `w077`.

The run interrupted Split preparation and inclusion, removed the transient invoice, and forced an outbox failure after sealing both deliveries. It resumed from the journal, rejected slot 0 at the slot 1 recipient, credited a duplicate left delivery once, and rejected an acknowledgement for the wrong slot. The left branch completed its first payment while the right recipient was offline. The right slot's resent ciphertext matched the original byte for byte. The consumed W₆₄ input failed the current-spendability restore after Split.

Both saved tip backups were reused by the encrypted wallet Merge. [PR 6 wallet Merge and cold re-spend](pcd-v1-wallet-merge.md)

## Reproduce

Use the fixture directory from a verified PR 4 run and a new output directory.

```sh
cargo build --locked --offline --profile iteration -p fc-wallet --features pcd-fri \
  --bin fc-pcd-wallet
PYTHONDONTWRITEBYTECODE=1 python3 scripts/pcd_split_relay.py \
  --worker "${CARGO_TARGET_DIR:-$PWD/target}/iteration/fc-pcd-wallet" \
  --source target/pcd-runs/revision4-pr4/prefix-durable/fixture \
  --output target/pcd-runs/revision4-pr5/repeat
```
