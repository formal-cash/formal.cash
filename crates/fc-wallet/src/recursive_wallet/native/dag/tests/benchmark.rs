use super::*;
use std::{cell::Cell, time::Instant};

struct Meter<'a> {
    view: &'a View,
    reads: Cell<usize>,
    anchors: Cell<usize>,
    fail: bool,
}
impl<'a> Meter<'a> {
    fn new(view: &'a View) -> Self {
        Self {
            view,
            reads: Cell::new(0),
            anchors: Cell::new(0),
            fail: false,
        }
    }
}
impl Chain for Meter<'_> {
    fn domain(&self) -> SettlementDomain {
        self.view.domain()
    }
    fn height(&self) -> u32 {
        self.view.height()
    }
    fn inspect(&self, b: &[u8]) -> Result<Effect> {
        self.view.inspect(b)
    }
    fn submit(&self, _: &[u8]) -> Result<()> {
        panic!("read only")
    }
    fn selected_block(&self, height: u32) -> Result<Option<Hash32>> {
        self.anchors.set(self.anchors.get() + 1);
        if self.fail {
            return Err("offline".into());
        }
        Ok(self
            .view
            .chain
            .iter()
            .find(|(p, _)| p.height == height)
            .map(|(p, _)| p.block))
    }
    fn transaction(&self, id: Hash32) -> Result<Option<(Position, Effect)>> {
        self.reads.set(self.reads.get() + 1);
        self.view.transaction(id)
    }
    fn spender(&self, t: Token) -> Result<Option<Hash32>> {
        self.reads.set(self.reads.get() + 1);
        self.view.spender(t)
    }
}

fn measure(
    wallet: &DagWallet<'_>,
    view: &View,
    wire: &[u8],
    session: &mut VerificationSession,
) -> (u128, usize, usize) {
    let j = wallet.load().unwrap();
    let meter = Meter::new(view);
    let start = Instant::now();
    let coin = wallet
        .read_coin(&meter, 0, &j.receive[0], wire, session)
        .unwrap();
    let elapsed = start.elapsed().as_micros();
    assert_eq!(coin.note.amount, 100);
    (elapsed, meter.reads.get(), meter.anchors.get())
}

#[test]
#[ignore = "full 511-Pay wallet and receipt benchmark"]
fn pay_scaling() {
    let mut view = View {
        chain: vec![],
        signed: RefCell::default(),
    };
    let mut sender = account(&[]);
    let mut history = VerificationSession::default();
    for depth in 0..Envelope::MAX_DEPTH {
        let next = if depth == 0 {
            account(&[1])
        } else {
            let a = Account::new();
            let token = Token(sha3_256(&(depth as u64).to_le_bytes()));
            DagWallet::create(&a.local, &a.backup, [9; 32], &[token]).unwrap();
            a
        };
        {
            let s = open(&sender);
            let r = open(&next);
            s.prepare(&view, &[(r.invoice(&view, 0).unwrap(), 100)], sign)
                .unwrap();
            assert_eq!(s.resume(&view).unwrap(), Status::Submitted);
            view.mine();
            assert_eq!(s.resume(&view).unwrap(), Status::Confirmed);
            let Status::Deliver(out) = s.resume(&view).unwrap() else {
                panic!("missing payment")
            };
            let wire = &out[0].1;
            let meter = Meter::new(&view);
            if matches!(depth, 1 | 10 | 100 | 511) {
                let mut cold = VerificationSession::default();
                let full = measure(&r, &view, wire, &mut cold);
                let incremental = measure(&r, &view, wire, &mut history);
                assert_eq!(full.1, 2 * (depth + 1));
                assert_eq!(incremental.1, 2);
                assert_eq!(incremental.2, 1);
                assert_eq!(history.reused_receipts(), depth);
                let warm = measure(&r, &view, wire, &mut history);
                assert_eq!((warm.1, warm.2), (0, 1));
                let metrics = s.load().unwrap().pending.unwrap().outboxes[0].metrics;
                eprintln!("BENCH depth={depth} rows={} receipts={} package={} wire={} prove_us={} full_us={} incremental_us={} warm_us={} full_reads={} incremental_reads={} warm_reads={}",depth+1,metrics.receipt_bytes,metrics.packet_bytes,wire.len(),metrics.fri_micros,full.0,incremental.0,warm.0,full.1,incremental.1+1,warm.1+1);
            }
            r.receive_with_session(&meter, 0, wire, &mut history)
                .unwrap();
            if depth % 50 == 0 {
                eprintln!("credited depth={depth}");
            }
        }
        sender = next;
    }
    assert_eq!(open(&sender).spendable(&view).unwrap(), 100);
}

#[test]
fn session_requires_a_selected_anchor_and_exact_receipts() {
    let mut c = View {
        chain: vec![],
        signed: RefCell::default(),
    };
    let issuer = account(&[]);
    let alice = account(&[1]);
    send(&mut c, &issuer, &[(&alice, 0, 100)]);
    let w = open(&alice);
    let j = w.load().unwrap();
    let wire = &j.credit[0].as_ref().unwrap().wire;
    let mut session = VerificationSession::default();
    let check = |view: &dyn Chain, s: &mut VerificationSession| {
        w.read_coin(view, 0, &j.receive[0], wire, s)
    };
    check(&c, &mut session).unwrap();
    check(&Meter::new(&c), &mut session).unwrap();
    assert_eq!(session.reused_receipts(), 1);
    check(&c, &mut session).unwrap();
    assert_eq!(session.reused_receipts(), 0);
    let mut offline = Meter::new(&c);
    offline.fail = true;
    assert!(check(&offline, &mut session).is_err());
    assert_eq!(offline.reads.get(), 0);
    session
        .facts
        .values_mut()
        .next()
        .unwrap()
        .evidence
        .indices
        .clear();
    assert!(check(&Meter::new(&c), &mut session).is_err());
    check(&c, &mut session).unwrap();
    c.chain[0].0.block = [77; 32];
    let fork = Meter::new(&c);
    assert!(check(&fork, &mut session).is_err());
    assert_eq!(fork.reads.get(), 1);
    c.chain.clear();
    assert!(check(&Meter::new(&c), &mut session).is_err());
}

#[test]
#[ignore = "ten real split and merge diamonds"]
fn diamond_scaling() {
    let mut c = View {
        chain: vec![],
        signed: RefCell::default(),
    };
    let issuer = account(&[]);
    let mut owner = account(&[1]);
    send(&mut c, &issuer, &[(&owner, 0, 100)]);
    let mut history = VerificationSession::default();
    for i in 0..=10u8 {
        if i > 0 {
            let k = 10 + i * 3;
            let both = account(&[k, k + 1]);
            send(&mut c, &owner, &[(&both, 1, 40), (&both, 0, 60)]);
            let next = account(&[k + 2]);
            send(&mut c, &both, &[(&next, 0, 100)]);
            owner = next;
        }
        let w = open(&owner);
        let j = w.load().unwrap();
        let wire = &j.credit[0].as_ref().unwrap().wire;
        let (us, reads, anchors) = measure(&w, &c, wire, &mut history);
        let fact_count = history.facts.len();
        assert_eq!(fact_count, 1 + 2 * i as usize);
        if i == 0 {
            continue;
        }
        assert_eq!(history.reused_receipts(), fact_count - 2);
        assert_eq!((reads, anchors), (5, 1));
        if matches!(i, 1 | 5 | 10) {
            let mut fresh = VerificationSession::default();
            let full = measure(&w, &c, wire, &mut fresh);
            assert_eq!(full.1, 2 + 5 * i as usize);
            let encoded = history
                .facts
                .values()
                .map(|f| pack(&f.evidence).unwrap())
                .collect::<Vec<_>>();
            let bytes = 2 + table(&history.facts, &encoded)
                .unwrap()
                .iter()
                .map(|r| 37 + 3 * r.parents.len() + r.evidence.len())
                .sum::<usize>();
            eprintln!("DIAMOND n={i} effects={fact_count} receipts={bytes} wire={} full_us={} incremental_us={us} full_reads={} incremental_reads={}",wire.len(),full.0,full.1,reads+anchors);
        }
    }
}

// Codec scaling only. Use the actual locator representation and FCW2
// structural checks with synthetic IDs and one-byte payload placeholders.
#[test]
fn receipt_table_scaling() {
    let a = account(&[1]);
    let w = open(&a);
    let ctx = w.domain().context;
    for (diamonds, parallel) in [
        (1, false),
        (10, false),
        (100, false),
        (255, false),
        (249, true),
    ] {
        let mut facts = Facts::new();
        let mut append = |kind: Action, parents: Vec<OutputId>| {
            let height = 113 + facts.len() as u32;
            let id = sha3_256(&height.to_le_bytes());
            let evidence = Evidence {
                position: Position {
                    block: id,
                    height,
                    index: 1,
                },
                txid: id,
                kind: kind as u8,
                indices: if kind == Action::Merge {
                    vec![2, 1]
                } else {
                    vec![1]
                },
            };
            facts.insert(
                id,
                Fact {
                    evidence,
                    parents,
                    actions: vec![],
                    transition: [0; 32],
                },
            );
            [0, 1].map(|output_index| OutputId {
                event_id: id,
                output_index,
            })
        };
        let mint = append(Action::Mint, vec![])[0];
        let mut tips = if parallel {
            append(Action::Split, vec![mint]).to_vec()
        } else {
            vec![mint]
        };
        for tip in &mut tips {
            for _ in 0..diamonds {
                let slots = append(Action::Split, vec![*tip]);
                *tip = append(Action::Merge, slots.to_vec())[0];
            }
        }
        let tip = if parallel {
            tips.sort();
            let joined = append(Action::Merge, tips)[0];
            append(Action::Pay, vec![joined])[0]
        } else {
            tips[0]
        };
        let claim = NoteClaim {
            context: ctx,
            output: tip,
            commitment: [0; 32],
            lineage: fc_boundary::unpack_koala_root(&[0; 32]).unwrap(),
            height: facts[&tip.event_id].evidence.position.height,
            tx_position: 1,
            policy_commitment: fc_boundary::pcd::v2::UNCONDITIONAL,
        };
        let encoded = facts
            .values()
            .map(|f| pack(&f.evidence).unwrap())
            .collect::<Vec<_>>();
        let receipts = table(&facts, &encoded).unwrap();
        let edges = receipts.iter().map(|r| r.parents.len()).sum::<usize>();
        let bytes = 2 + receipts
            .iter()
            .map(|r| 37 + 3 * r.parents.len() + r.evidence.len())
            .sum::<usize>();
        let layer = 2 * diamonds + if parallel { 3 } else { 0 };
        let env = Envelope {
            claim,
            layer: Some(layer),
            proof: &[1],
            encrypted_delivery: &[2],
            receipts,
        };
        let wire = env.encode(ctx, &w.0.profile).unwrap();
        assert_eq!(wire.len(), bytes + 41 + NoteClaim::LEN + 8 + 2);
        let n = if parallel {
            1000
        } else {
            1 + 2 * usize::from(diamonds)
        };
        assert_eq!(facts.len(), n);
        let mut times = Vec::new();
        for _ in 0..101 {
            let start = Instant::now();
            let decoded = Envelope::decode(&wire, ctx, &w.0.profile).unwrap();
            times.push(start.elapsed().as_nanos());
            assert_eq!(decoded.receipts.len(), n);
        }
        times.sort_unstable();
        eprintln!(
            "TABLE rows={n} edges={edges} depth={layer} receipt_bytes={bytes} decode_ns={}",
            times[50]
        );
    }
}
