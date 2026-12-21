use super::super::storage::INTERRUPT;
use super::*;
use std::{cell::RefCell, fs, path::PathBuf};

struct TestChain {
    height: u32,
    selected: Vec<(Position, Effect)>,
    submitted: RefCell<Vec<Vec<u8>>>,
    uncertain: std::cell::Cell<bool>,
}
impl Chain for TestChain {
    fn domain(&self) -> SettlementDomain {
        ironwood_registry().genesis.domain()
    }
    fn height(&self) -> u32 {
        self.height
    }
    fn transaction(&self, id: Hash32) -> Result<Option<(Position, Effect)>> {
        Ok(self.selected.iter().find(|(_, tx)| tx.txid == id).cloned())
    }
    fn spender(&self, t: Token) -> Result<Option<Hash32>> {
        Ok(self
            .selected
            .iter()
            .find(|(_, tx)| tx.ironwood.contains(&t.0))
            .map(|(_, tx)| tx.txid))
    }
    fn inspect(&self, raw: &[u8]) -> Result<Effect> {
        let (token, transition): (Hash32, Hash32) = unpack(raw)?;
        let mut ironwood = vec![[self.selected.len() as u8; 32], token];
        if self.selected.len() == 1 {
            ironwood.reverse();
        }
        Ok(Effect {
            txid: sha3_256(raw),
            transition,
            ironwood,
            expiry: 140,
        })
    }
    fn submit(&self, raw: &[u8]) -> Result<()> {
        self.submitted.borrow_mut().push(raw.to_vec());
        if self.uncertain.replace(false) {
            return Err("reply lost".into());
        }
        Ok(())
    }
}
impl TestChain {
    fn new() -> Self {
        Self {
            height: 112,
            selected: vec![],
            submitted: RefCell::default(),
            uncertain: false.into(),
        }
    }
    fn mine(&mut self) {
        self.height += 1;
        let tx = self
            .inspect(self.submitted.borrow().last().unwrap())
            .unwrap();
        self.selected.push((
            Position {
                height: self.height,
                block: [self.height as u8; 32],
                index: 1,
            },
            tx,
        ));
    }
}

pub(super) struct Account {
    root: PathBuf,
    pub(super) local: PathBuf,
    pub(super) backup: PathBuf,
}
impl Account {
    pub(super) fn new() -> Self {
        let root = std::env::temp_dir().join(fc_boundary::encode_hex(&nonce::<16>().unwrap()));
        let local = root.join("device");
        let backup = root.join("recovery");
        fs::create_dir(&root).unwrap();
        fs::create_dir(&local).unwrap();
        fs::create_dir(&backup).unwrap();
        Self {
            root,
            local,
            backup,
        }
    }
    fn create(&self, i: usize) -> Result<()> {
        let token = fc_boundary::decode_hash32_hex(
            include_str!("../../../../../fixtures/pcd/v2/regtest-seals.txt")
                .lines()
                .nth(i)
                .unwrap(),
        )
        .unwrap();
        Wallet::create(
            &self.local,
            &self.backup,
            [7; 32],
            (i > 0).then_some(Token(token)),
        )?;
        Ok(())
    }
    fn open(&self) -> Wallet<'_> {
        Wallet::open(&self.local, &self.backup, [7; 32]).unwrap()
    }
}
impl Drop for Account {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.root).unwrap();
    }
}
fn sign(t: Token, d: Hash32) -> Result<Vec<u8>> {
    pack(&(t.0, d))
}
fn deliver(sender: &Account, c: &TestChain) -> Vec<u8> {
    let Progress::Deliver(wire) = sender.open().resume(c).unwrap() else {
        panic!("no outbox")
    };
    wire
}

#[test]
fn durable_boundaries_and_reinclusion() {
    for cut in 1..=3 {
        let mut c = TestChain::new();
        let issuer = Account::new();
        let alice = Account::new();
        issuer.create(0).unwrap();
        INTERRUPT.set(cut);
        assert!(alice.create(1).is_err());
        if cut == 1 {
            alice.create(1).unwrap();
        }
        let invoice = alice.open().invoice(&c).unwrap();
        assert!(alice.create(1).is_err());
        assert_eq!(
            invoice.encode().unwrap(),
            alice.open().invoice(&c).unwrap().encode().unwrap()
        );
        let ciphertext = fs::read(alice.backup.join("native.fcj")).unwrap();
        assert!(!ciphertext.windows(32).any(|w| w == [11; 32]));
        assert!(Wallet::open(&alice.local, &alice.backup, [8; 32]).is_err());
        INTERRUPT.set(cut);
        assert!(issuer.open().prepare(&c, invoice.clone(), sign).is_err());
        assert!(c.submitted.borrow().is_empty());
        if cut == 1 {
            assert!(issuer.open().resume(&c).is_err());
            issuer.open().prepare(&c, invoice.clone(), sign).unwrap();
        }
        assert!(issuer.open().prepare(&c, invoice.clone(), sign).is_err());
        c.uncertain.set(true);
        assert!(issuer.open().resume(&c).is_err());
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Submitted);
        assert_eq!(c.submitted.borrow()[0], c.submitted.borrow()[1]);
        c.height = 140;
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Expired);
        assert!(issuer.open().prepare(&c, invoice.clone(), sign).is_err());
        c.height = 112;
        c.mine();
        c.selected[0].1.txid = [177; 32];
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Conflict);
        c.selected[0].1.txid = sha3_256(&c.submitted.borrow()[0]);
        INTERRUPT.set(cut);
        assert!(issuer.open().resume(&c).is_err());
        if cut == 1 {
            assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Confirmed);
        }
        INTERRUPT.set(cut);
        assert!(issuer.open().resume(&c).is_err());
        let wire = deliver(&issuer, &c);
        assert_eq!(deliver(&issuer, &c), wire);
        let mut bad = wire.clone();
        bad[0] ^= 1;
        assert!(alice.open().receive(&c, &bad).is_err());
        let seal = c.selected[0].1.ironwood.pop().unwrap();
        assert!(alice.open().receive(&c, &wire).is_err());
        c.selected[0].1.ironwood.push(seal);
        INTERRUPT.set(cut);
        assert!(alice.open().receive(&c, &wire).is_err());
        fs::remove_file(alice.local.join("native.fcj")).unwrap();
        let ack = alice.open().receive(&c, &wire).unwrap();
        assert!(alice.open().invoice(&c).is_err());
        assert_eq!(alice.open().spendable(&c).unwrap(), 100);
        assert!(issuer.open().acknowledge(&c, [0; 32]).is_err());
        INTERRUPT.set(cut);
        assert!(issuer.open().acknowledge(&c, ack).is_err());
        issuer.open().acknowledge(&c, ack).unwrap();
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Acknowledged);
        c.selected.clear();
        assert!(alice.open().spendable(&c).is_err());
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Orphaned);
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Submitted);
        c.mine();
        assert_eq!(issuer.open().resume(&c).unwrap(), Progress::Confirmed);
        let rebuilt = deliver(&issuer, &c);
        assert_ne!(wire, rebuilt);
        assert!(alice.open().receive(&c, &wire).is_err());
        assert!(issuer.open().acknowledge(&c, ack).is_err());
        alice.open().receive(&c, &rebuilt).unwrap();
        assert_eq!(alice.open().spendable(&c).unwrap(), 100);
    }
}

#[test]
fn parent_is_required_on_both_sides() {
    let mut c = TestChain::new();
    let issuer = Account::new();
    let alice = Account::new();
    let bob = Account::new();
    issuer.create(0).unwrap();
    alice.create(1).unwrap();
    bob.create(2).unwrap();
    for (sender, receiver) in [(&issuer, &alice), (&alice, &bob)] {
        let dest = receiver.open().invoice(&c).unwrap();
        sender.open().prepare(&c, dest, sign).unwrap();
        assert_eq!(sender.open().resume(&c).unwrap(), Progress::Submitted);
        c.mine();
        assert_eq!(sender.open().resume(&c).unwrap(), Progress::Confirmed);
        let wire = deliver(sender, &c);
        receiver.open().receive(&c, &wire).unwrap();
    }
    assert_eq!(alice.open().spendable(&c).unwrap(), 0);
    let wire = deliver(&alice, &c);
    c.selected.remove(0);
    assert!(bob.open().receive(&c, &wire).is_err());
    assert!(bob.open().spendable(&c).is_err());
    assert_eq!(alice.open().resume(&c).unwrap(), Progress::Orphaned);
}

#[test]
fn crash_during_reservation() {
    const CHILD: &str = "FC_TEST_NATIVE_RESERVATION";
    if let Some(root) = std::env::var_os(CHILD) {
        let root = PathBuf::from(root);
        let local = root.join("device");
        let recovery = root.join("recovery");
        let wallet = Wallet::open(&local, &recovery, [7; 32]).unwrap();
        let invoice = Invoice::decode(&fs::read(root.join("invoice")).unwrap()).unwrap();
        INTERRUPT.set(2);
        let err = wallet
            .prepare(&TestChain::new(), invoice, sign)
            .unwrap_err();
        assert_eq!(err, "interrupted durable write");
        std::process::exit(86);
    }
    let account = Account::new();
    account.create(0).unwrap();
    let alice = Account::new();
    alice.create(1).unwrap();
    let c = TestChain::new();
    let invoice = alice.open().invoice(&c).unwrap();
    fs::write(account.root.join("invoice"), invoice.encode().unwrap()).unwrap();
    let older = fs::read(account.backup.join("native.fcj")).unwrap();
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "recursive_wallet::native::tests::crash_during_reservation",
        ])
        .env(CHILD, &account.root)
        .status()
        .unwrap();
    assert_eq!(status.code(), Some(86));
    assert_eq!(account.open().resume(&c).unwrap(), Progress::Submitted);
    assert!(account.open().prepare(&c, invoice, sign).is_err());
    fs::write(account.backup.join("native.fcj"), older).unwrap();
    assert!(Wallet::open(&account.local, &account.backup, [7; 32]).is_err());
}
