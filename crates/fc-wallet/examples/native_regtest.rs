//! Disposable public fixture. regtest.py supplies verified signing and chain projections.
use fc_boundary::{
    decode_hash32_hex as hash, decode_hex, encode_hex,
    settlement::{IronwoodNullifier as Token, SettlementDomain},
    Hash32,
};
use fc_wallet::recursive_wallet::native::{Chain, Effect, Invoice, Position, Progress, Wallet};
use std::{
    cell::RefCell,
    fs,
    io::{self, Write},
    path::PathBuf,
};

type Result<T> = std::result::Result<T, String>;
struct Session {
    domain: SettlementDomain,
    selected: Vec<(Position, Effect)>,
    signed: RefCell<Option<(Vec<u8>, Effect)>>,
}

fn read() -> Result<Vec<String>> {
    let mut line = String::new();
    io::stdin()
        .read_line(&mut line)
        .map_err(|e| e.to_string())?;
    Ok(line.split_whitespace().map(String::from).collect())
}

impl Session {
    fn sign(&self, token: Token, digest: Hash32) -> Result<Vec<u8>> {
        println!(
            "commit {} {} {}",
            encode_hex(&self.domain.context.genesis),
            encode_hex(&token.0),
            encode_hex(&digest)
        );
        io::stdout().flush().unwrap();
        let args = read()?;
        let [txid, index, payer, raw] = args.as_slice() else {
            return Err("expected verified signed bytes".into());
        };
        let bytes = decode_hex(raw).ok_or("bad signed bytes")?;
        let mut ironwood = vec![hash(payer).ok_or("fee")?; 2];
        ironwood[index.parse::<usize>().unwrap()] = token.0;
        *self.signed.borrow_mut() = Some((
            bytes.clone(),
            Effect {
                txid: hash(txid).ok_or("txid")?,
                transition: digest,
                ironwood,
                expiry: 140,
            },
        ));
        Ok(bytes)
    }
    fn mine(&mut self) -> Result<()> {
        let args = read()?;
        let [h, b, i, id, action] = args.as_slice() else {
            return Err("missing confirmed position".into());
        };
        let (_, tx) = self.signed.take().ok_or("no signed tx")?;
        assert_eq!(hash(id), Some(tx.txid));
        assert!(action.parse::<usize>().unwrap() < 2);
        self.selected.push((
            Position {
                height: h.parse().unwrap(),
                block: hash(b).unwrap(),
                index: i.parse().unwrap(),
            },
            tx,
        ));
        Ok(())
    }
}
impl Chain for Session {
    fn domain(&self) -> SettlementDomain {
        self.domain
    }
    fn height(&self) -> u32 {
        112 + self.selected.len() as u32
    }
    fn inspect(&self, signed: &[u8]) -> Result<Effect> {
        self.signed
            .borrow()
            .as_ref()
            .filter(|(raw, _)| raw == signed)
            .map(|(_, e)| e.clone())
            .ok_or("wrong signed transaction".into())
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
    fn submit(&self, signed: &[u8]) -> Result<()> {
        self.inspect(signed)?;
        println!("submit {}", encode_hex(signed));
        io::stdout().flush().unwrap();
        Ok(())
    }
}

fn main() -> Result<()> {
    let seals: Vec<_> = include_str!("../../../fixtures/pcd/v2/regtest-seals.txt")
        .lines()
        .map(|s| Token(hash(s).unwrap()))
        .collect();
    let dirs: Vec<_> = (0..4)
        .map(|i| {
            (
                PathBuf::from(format!("local{i}")),
                PathBuf::from(format!("recovery{i}")),
            )
        })
        .collect();
    let key = |i: usize| [80 + i as u8; 32];
    for (i, (dir, backup)) in dirs.iter().enumerate() {
        fs::create_dir(dir).unwrap();
        fs::create_dir(backup).unwrap();
        Wallet::create(dir, backup, key(i), (i > 0).then_some(seals[i]))?;
    }
    let open = |i: usize| Wallet::open(&dirs[i].0, &dirs[i].1, key(i));
    let mut chain = Session {
        domain: open(0)?.domain(),
        selected: vec![],
        signed: RefCell::new(None),
    };
    for i in 0..3 {
        let invoice = Invoice::decode(&open(i + 1)?.invoice(&chain)?.encode()?)?;
        open(i)?.prepare(&chain, invoice, |token, digest| chain.sign(token, digest))?;
        assert!(matches!(open(i)?.resume(&chain)?, Progress::Submitted));
        chain.mine()?;
        assert!(matches!(open(i)?.resume(&chain)?, Progress::Confirmed));
        let Progress::Deliver(wire) = open(i)?.resume(&chain)? else {
            return Err("no outbox".into());
        };
        let metrics = open(i)?.metrics()?;
        let ack = open(i + 1)?.receive(&chain, &wire)?;
        if i == 1 {
            fs::rename(&dirs[2].0, "bob-offline").unwrap();
            fs::create_dir(&dirs[2].0).unwrap();
        }
        assert_eq!(open(i + 1)?.receive(&chain, &wire)?, ack);
        assert_eq!(open(i + 1)?.spendable(&chain)?, 100);
        open(i)?.acknowledge(&chain, ack)?;
        assert!(matches!(open(i)?.resume(&chain)?, Progress::Acknowledged));
        eprintln!(
            "wallet depth={i} wire={} packet={} verifier={} receipts={} fri_us={} credit=100",
            wire.len(),
            metrics.packet_bytes,
            metrics.verifier_bytes,
            metrics.receipt_bytes,
            metrics.fri_micros
        );
    }
    Ok(())
}
