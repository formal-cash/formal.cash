use super::super::tests::Account;
use super::*;
use std::cell::RefCell;

struct View {
    chain: Vec<(Position, Effect)>,
    signed: RefCell<Vec<u8>>,
}
impl View {
    fn mine(&mut self) {
        let tx = self.inspect(&self.signed.borrow()).unwrap();
        let height = self.height() + 1;
        self.chain.push((
            Position {
                height,
                block: sha3_256(
                    &pack(&(self.chain.last().map(|(p, _)| p.block), height, tx.txid)).unwrap(),
                ),
                index: 1,
            },
            tx,
        ));
    }
}
impl Chain for View {
    fn domain(&self) -> SettlementDomain {
        ironwood_registry().genesis.domain()
    }
    fn height(&self) -> u32 {
        112 + self.chain.len() as u32
    }
    fn inspect(&self, bytes: &[u8]) -> Result<Effect> {
        let (mut ironwood, transition): (Vec<Hash32>, Hash32) = unpack(bytes)?;
        ironwood.push([255; 32]);
        ironwood.reverse();
        Ok(Effect {
            txid: sha3_256(bytes),
            transition,
            ironwood,
            expiry: 1000,
        })
    }
    fn transaction(&self, id: Hash32) -> Result<Option<(Position, Effect)>> {
        Ok(self.chain.iter().find(|(_, t)| t.txid == id).cloned())
    }
    fn spender(&self, t: Token) -> Result<Option<Hash32>> {
        Ok(self
            .chain
            .iter()
            .find(|(_, tx)| tx.ironwood.contains(&t.0))
            .map(|(_, t)| t.txid))
    }
    fn submit(&self, bytes: &[u8]) -> Result<()> {
        *self.signed.borrow_mut() = bytes.to_vec();
        Ok(())
    }
}

fn account(keys: &[u8]) -> Account {
    let a = Account::new();
    let tokens = keys
        .iter()
        .map(|&k| {
            Token(if k == 1 {
                fc_boundary::decode_hash32_hex(
                    include_str!("../../../../../../fixtures/pcd/v2/regtest-seals.txt")
                        .lines()
                        .nth(1)
                        .unwrap(),
                )
                .unwrap()
            } else {
                [k; 32]
            })
        })
        .collect::<Vec<_>>();
    DagWallet::create(&a.local, &a.backup, [9; 32], &tokens).unwrap();
    a
}
fn open(a: &Account) -> DagWallet<'_> {
    DagWallet::open(&a.local, &a.backup, [9; 32]).unwrap()
}
fn sign(tokens: &[Token], digest: Hash32) -> Result<Vec<u8>> {
    pack(&(tokens.iter().map(|t| t.0).collect::<Vec<_>>(), digest))
}
fn send(c: &mut View, sender: &Account, outputs: &[(&Account, usize, u64)]) {
    let dest = outputs
        .iter()
        .map(|(a, i, n)| (open(a).invoice(c, *i).unwrap(), *n))
        .collect::<Vec<_>>();
    if dest.len() == 2 {
        let duplicate = [(dest[0].0.clone(), 40), (dest[0].0.clone(), 60)];
        assert!(open(sender)
            .prepare(c, &duplicate, |_, _| panic!("signed invalid split"))
            .is_err());
    }
    open(sender).prepare(c, &dest, sign).unwrap();
    assert_eq!(open(sender).resume(c).unwrap(), Status::Submitted);
    c.mine();
    assert_eq!(open(sender).resume(c).unwrap(), Status::Confirmed);
    let Status::Deliver(wires) = open(sender).resume(c).unwrap() else {
        panic!("missing outbox")
    };
    assert_eq!(wires.len(), outputs.len());
    for (slot, wire) in wires {
        let (dest, i, _) = outputs[slot];
        if outputs.len() == 2 {
            let (other, k, _) = outputs[1 - slot];
            assert!(open(other).receive(c, k, &wire).is_err());
        }
        let ack = open(dest).receive(c, i, &wire).unwrap();
        if slot == 0 && outputs.len() == 2 {
            assert!(open(sender).acknowledge(c, 1, ack).is_err());
        }
        open(sender).acknowledge(c, slot, ack).unwrap();
        if slot == 0 && outputs.len() == 2 {
            let Status::Deliver(rest) = open(sender).resume(c).unwrap() else {
                panic!("other slot lost")
            };
            assert_eq!(rest.len(), 1);
            assert_eq!(rest[0].0, 1);
        }
    }
    assert_eq!(open(sender).resume(c).unwrap(), Status::Acknowledged);
}

fn workload(prefix: u8, left: u8, right: u8) {
    let mut c = View {
        chain: vec![],
        signed: RefCell::default(),
    };
    let mint = account(&[]);
    let mut alice = account(&[1]);
    send(&mut c, &mint, &[(&alice, 0, 100)]);
    for k in 0..prefix {
        let next = account(&[20 + k]);
        send(&mut c, &alice, &[(&next, 0, 100)]);
        alice = next;
    }
    let merger = account(&[4, 3]);
    let arms = [account(&[5]), account(&[6])];
    // Invert the destination inventory to ensure claim order drives Merge.
    send(
        &mut c,
        &alice,
        &[
            (
                if left == 0 { &merger } else { &arms[0] },
                usize::from(left == 0),
                40,
            ),
            (if right == 0 { &merger } else { &arms[1] }, 0, 60),
        ],
    );
    for (side, mut wallet) in arms.into_iter().enumerate() {
        let n = [left, right][side];
        for k in 0..n {
            let next = account(&[100 + side as u8 * 20 + k]);
            let (dest, index) = if k + 1 == n {
                (&merger, 1 - side)
            } else {
                (&next, 0)
            };
            send(&mut c, &wallet, &[(dest, index, [40, 60][side])]);
            wallet = next;
        }
    }
    assert_eq!(open(&merger).spendable(&c).unwrap(), 100);
    let next = account(&[7]);
    send(&mut c, &merger, &[(&next, 0, 100)]);
    let carol = account(&[8]);
    send(&mut c, &next, &[(&carol, 0, 100)]);
    std::fs::remove_file(carol.local.join("native.fcj")).unwrap();
    assert_eq!(open(&carol).spendable(&c).unwrap(), 100);
    let journal = open(&carol).load().unwrap();
    let coins = open(&carol).coins(&journal, &c).unwrap();
    let facts = &coins[0].facts;
    assert_eq!(facts.len(), c.chain.len());
    let mut replaced = Packet {
        verifier: coins[0].packet.verifier.clone(),
        package: coins[0].packet.package.clone(),
    };
    replaced.verifier[0] ^= 1;
    assert_eq!(
        ironwood_registry()
            .verify_dag(
                &coins[0].claim,
                &replaced,
                &graph(facts, c.domain()).unwrap()
            )
            .unwrap_err(),
        "verifier differs from local compilation"
    );
    let merged = facts.values().find(|f| f.parents.len() == 2).unwrap();
    assert!(merged.parents[0] < merged.parents[1]);
    assert_eq!(merged.evidence.indices, [2, 1]);
    let mut bad = graph(facts, c.domain()).unwrap();
    bad.get_mut(
        &merged
            .tx(c.domain())
            .effect_id(merged.parents.iter().copied()),
    )
    .unwrap()
    .parents
    .reverse();
    assert!(ironwood_registry()
        .verify_dag(&coins[0].claim, &coins[0].packet, &bad)
        .is_err());
    let mut bad = graph(facts, c.domain()).unwrap();
    bad.retain(|_, r| r.action != Action::Mint);
    assert!(ironwood_registry()
        .verify_dag(&coins[0].claim, &coins[0].packet, &bad)
        .is_err());
    eprintln!(
        "native wallet: {} distinct effects, {} wire bytes, 100 units",
        facts.len(),
        journal.credit[0].as_ref().unwrap().wire.len()
    );
    c.chain[1].0.block = [0; 32];
    assert!(open(&carol).spendable(&c).is_err());
    assert_eq!(open(&merger).resume(&c).unwrap(), Status::Orphaned);
}

#[test]
fn direct_diamond() {
    workload(0, 0, 0)
}
#[test]
fn unequal_diamond() {
    workload(0, 1, 0)
}
#[test]
#[ignore = "extended native wallet qualification"]
fn native_wallet_qualification() {
    workload(64, 4, 7)
}

#[test]
fn repeated_diamonds() {
    let mut c = View {
        chain: vec![],
        signed: RefCell::default(),
    };
    let issuer = account(&[]);
    let mut owner = account(&[1]);
    send(&mut c, &issuer, &[(&owner, 0, 100)]);
    for k in [10, 20, 30] {
        let merger = account(&[k, k + 1]);
        send(&mut c, &owner, &[(&merger, 1, 40), (&merger, 0, 60)]);
        let next = account(&[k + 2]);
        send(&mut c, &merger, &[(&next, 0, 100)]);
        owner = next;
    }
    let journal = open(&owner).load().unwrap();
    let credit = journal.credit[0].as_ref().unwrap();
    assert_eq!(credit.positions.len(), 7);
    std::thread::scope(|s| {
        s.spawn(move || {
            assert_eq!(open(&owner).spendable(&c).unwrap(), 100);
        })
        .join()
        .unwrap();
    });
}

#[test]
fn unlisted_unequal_arms() {
    workload(3, 2, 5)
}

#[test]
#[ignore = "extended derived topology qualification"]
fn beyond_pinned_prefix() {
    workload(65, 0, 0)
}

#[test]
fn legacy_journal_requires_explicit_profile() {
    let a = Account::new();
    {
        let old = DagWallet::connect(&a.local, &a.backup, [9; 32], Routes::Legacy).unwrap();
        old.0.storage.initialize().unwrap();
        let mut journal = State {
            identity: [1; 32],
            revision: 0,
            receive: vec![],
            credit: vec![],
            pending: None,
        };
        old.0.save(&mut journal).unwrap();
    }
    assert!(DagWallet::open(&a.local, &a.backup, [9; 32]).is_err());
    let old = DagWallet::open_pr7(&a.local, &a.backup, [9; 32]).unwrap();
    assert_eq!(old.load().unwrap().identity, [1; 32]);
}

mod benchmark;
