# Revision 4 PR 4 · Cold wallet prefix

The fixture worker runs mint and the linear monetary FRI path against a deterministic settlement feed. The sender derives the transition from its restored input and the next recipient invoice. The recipient rebuilds its canonical prefix from public block effects, checks the event, anchor and note opening, then verifies the FRI continuation against the locally provisioned verifier schedule.

## Wallet boundaries

- **Provision.** Generate independent fixture carrier credentials, X-Wing inbox keys and symmetric backup keys. Provision recipient invoices and the approved public verifier schedule. Provisioning uses real proofs to construct the schedule and discards those proofs. The measured run starts with an empty recipient state and produces its own mint and payment continuations.
- **Prepare and include.** Before moving the fixture head, write an authenticated intent with the full invoice, expected claim and transition digest, keeping the previous backup available. The inclusion operation independently checks the canonical fact and stores its prefix in the pending record. The fixture uses the existing one-confirmation fast tier.
- **Finalize and resend.** Prove from the previous continuation in the local backup and seal the resulting continuation for the recipient. The transport uses a distinct versioned envelope, with X-Wing encryption for both the continuation envelope and the private delivery. Associated data binds the approved profile, ordinal, expected claim and recipient. The private delivery also binds the proof bytes. Sync the encrypted recovery record before writing the outgoing packet. Retries return the same packet bytes. Acknowledgement is a transport marker and leaves the recovery record available.
- **Credit and restore.** Check the recipient carrier against the local fixture credential and pinned funding reference, validate the opening and proof, and atomically write the encrypted versioned backup. Repeated deliveries credit once. Restore checks the recorded chain point, proof and current carrier spentness. A stale or rolled-back prefix rejects the payment. State updates use a per-wallet file lock, same-directory atomic replacement, file sync and directory sync.

Each operation runs in a fresh process. On macOS the driver denies wallet processes read access to sibling wallet directories and write access to the public profile. It verifies sibling-file denial before the run. Proof generation reads the local previous backup, local keys and invoice, and public fixture data. Recipient workers receive only the encrypted packet and their own local state and public data. The previous note opening and proof remain in their own wallet directories.

The worker is specific to the linear fixture. Carrier ownership is modeled by the locally provisioned credential and fixture funding reference. The relay supplies the visible height on the pinned block feed. Live Zcash broadcast, expiry-based unlocking, replacement-branch recovery and wallet split/merge remain separate work. The recovery test covers interruption at durable boundaries and evidence that has left the visible prefix.

## Measured results

The mint and all **64 encrypted payments** verified, including explicit restores at W₀, W₁, W₂, W₄, W₈, W₁₆, W₃₂ and W₆₄. The run used the reduced `dev_fast` profile and four Rayon threads.

| Measurement | Result |
|---|---:|
| Fresh measured worker invocations | 333 |
| Sum of worker wall times, excluding provisioning and relay overhead | 47.41 s |
| Peak measured wallet worker RSS | 226.5 MiB |
| Fixture provisioning | 46.99 s |
| Fixture provisioning peak RSS | 577.6 MiB |
| Finalize p50 / p95 | 604 / 691 ms |
| Receive and store p50 / p95 | 32 / 39 ms |
| Encrypted payment bytes | 60,293–63,557 |
| W₆₄ encrypted backup | 63,341 bytes |

The authenticated W₆₄ backup, its local fixture keys and the public profile are retained in the run directory for the next stage. The final run lives under `target/pcd-runs/revision4-pr4/prefix-durable`. The keys and private state stay in the fixture directories. The run summary and per-event measurements report only operation results and sizes.

The two-hop integration test forced fresh-process exits after prepare, inclusion, delivery and credit. It deleted the transient invoice after prepare, then recovered from the authenticated journal. It also checked byte-identical resend after an outbox failure, idempotent credit, wrong-recipient and tamper rejection, and refusal to restore outside the visible prefix. The existing wallet library tests, recursive envelope codec test and shared-only build passed.

The credited W₆₄ backup was used for the wallet Split and independent branches. [PR 5 wallet Split](pcd-v1-wallet-split.md)

## Reproduce

```sh
RUSTC_WRAPPER= cargo build --locked --offline --profile iteration \
  -p fc-wallet --features pcd-fri --bin fc-pcd-wallet
python3 scripts/pcd_relay.py --worker target/iteration/fc-pcd-wallet \
  --layers 64 --output target/pcd-runs/revision4-pr4-rerun
RUSTC_WRAPPER= cargo test --locked --offline --profile iteration \
  -p fc-wallet --features pcd-fri --test pcd_roundtrip
```
