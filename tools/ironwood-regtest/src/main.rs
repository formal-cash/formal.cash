// Zebra Regtest only. Public fixture keys. Never use on a public chain.
use orchard::{
    builder::{Builder, BundleType},
    bundle::BundleVersion,
    circuit::ProvingKey,
    keys::{FullViewingKey, Scope, SpendAuthorizingKey, SpendingKey},
    note::{NoteVersion, RandomSeed, Rho},
    tree::{MerkleHashOrchard, MerklePath},
    value::NoteValue,
    Note,
};
use rand::{rand_core::UnwrapErr, rngs::SysRng};
use zcash_address::unified::{self, Encoding, Receiver, Uitem};
use zcash_primitives::transaction::{
    sighash::{signature_hash, SignableInput},
    txid::TxIdDigester,
    Authorized, TransactionData, Unauthorized,
};
use zcash_protocol::{address::Revision, consensus::NetworkType};
use zcash_protocol::{consensus::BranchId, value::ZatBalance};
use zcash_transparent::builder::TransparentBuilder;
fn address() {
    let fvk = FullViewingKey::from(&SpendingKey::from_bytes([33; 32]).unwrap());
    let r = fvk.address_at(0u32, Scope::External).to_raw_address_bytes();
    println!(
        "{}",
        unified::Address::try_from_items(Revision::R0, vec![Uitem::Data(Receiver::Orchard(r))])
            .unwrap()
            .encode(&NetworkType::Regtest)
    );
}

use incrementalmerkletree::Hashable;
use zcash_primitives::transaction::Transaction;

fn funding(payer: &FullViewingKey) -> Vec<(Note, MerklePath)> {
    // These are the first three Ironwood coinbases on the fresh regtest chain.
    let mut leaves = Vec::new();
    let mut notes = Vec::new();
    for h in 9..=11 {
        let raw = hex::decode(std::fs::read_to_string(format!("{h}.hex")).unwrap().trim()).unwrap();
        let tx = Transaction::read(&raw[..], BranchId::Nu7).unwrap();
        let bundle = tx.ironwood_bundle().unwrap();
        for (idx, action) in bundle.actions().iter().enumerate() {
            if let Some((note, _, _)) =
                bundle.decrypt_output_with_key(idx, &payer.to_ivk(Scope::External))
            {
                if note.value().inner() > 0 {
                    notes.push((leaves.len(), note));
                }
            }
            leaves.push(MerkleHashOrchard::from_cmx(action.cmx()));
        }
    }
    assert_eq!(notes.len(), 3);
    notes
        .into_iter()
        .map(|(pos, note)| {
            let mut layer = leaves.clone();
            let mut i = pos;
            let path = std::array::from_fn(|level| {
                let l = (level as u8).into();
                if layer.len() % 2 != 0 {
                    layer.push(MerkleHashOrchard::empty_root(l));
                }
                let sibling = layer[i ^ 1];
                layer = layer
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|pair| MerkleHashOrchard::combine(l, &pair[0], &pair[1]))
                    .collect();
                i >>= 1;
                sibling
            });
            (note, MerklePath::from_parts(pos as u32, path))
        })
        .collect()
}

// The fourth seal belongs to Carol and remains unspent.
fn seal(i: usize) -> (SpendingKey, Note) {
    let sk = SpendingKey::from_bytes([17 + i as u8; 32]).unwrap();
    let addr = FullViewingKey::from(&sk).address_at(0u32, Scope::External);
    let rho = Rho::from_bytes(&[1; 32]).unwrap();
    let seed = RandomSeed::from_bytes([2; 32], &rho).unwrap();
    (
        sk,
        Note::from_parts(addr, NoteValue::from_raw(0), rho, seed, NoteVersion::V3).unwrap(),
    )
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("address") => return address(),
        Some("seals" | "dag-seals") => {
            for i in 0..(if args[0] == "dag-seals" { 5 } else { 4 }) {
                let (sk, n) = seal(i);
                println!(
                    "{}",
                    hex::encode(n.nullifier(&FullViewingKey::from(&sk)).to_bytes())
                );
            }
            return;
        }
        Some("step" | "merge") if args.len() == 4 => (),
        Some("verify-merge") if args.len() == 15 => return verify_mined(&args[1..], 3),
        Some("verify") if matches!(args.len(), 9 | 11 | 15) => return verify_mined(&args[1..], 2),
        Some("build") if args.len() == 2 => (),
        _ => panic!("run with address, build or verify via the regtest driver"),
    }
    let marginal: u64 = args[1].parse().unwrap();
    assert!(matches!(marginal, 1000 | 5000));
    let mut rng = UnwrapErr(SysRng);
    let payer = SpendingKey::from_bytes([33; 32]).unwrap();
    let payfvk = FullViewingKey::from(&payer);
    let pk = ProvingKey::build(BundleVersion::ironwood_v3().circuit_version());
    let v = BundleVersion::ironwood_v3();
    let merging = args[0] == "merge";
    let step = (merging || args[0] == "step").then(|| args[2].parse::<usize>().unwrap());
    let commitment: [u8; 32] = if step.is_some() {
        hex::decode(&args[3]).unwrap().try_into().unwrap()
    } else {
        [42; 32]
    };
    let reader = fc_ironwood_regtest::test_reader();
    let recipient = reader.address_at(0u32, Scope::External);
    for (i, (fee_note, path)) in funding(&payfvk).into_iter().enumerate() {
        // The third transaction reuses ONLY the first seal, with independent funding.
        if step.is_some_and(|selected| selected != i) {
            continue;
        }
        let label = if step.is_some() {
            "opret"
        } else {
            ["opret", "memo", "duplicate"][i]
        };
        let memo_only = step.is_none() && i == 1;
        let fee = marginal
            * if memo_only {
                2
            } else if merging {
                5
            } else {
                4
            };
        let change = fee_note.value().inner() - fee;
        let (sk, note) = seal(step.unwrap_or(usize::from(memo_only)));
        let fvk = FullViewingKey::from(&sk);
        let anchor = path.root(fee_note.commitment().into());
        let mut b = Builder::new(BundleType::DEFAULT, v, v.default_flags(), anchor).unwrap();
        let positive = Note::from_parts(
            note.recipient(),
            NoteValue::from_raw(1),
            note.rho(),
            *note.rseed(),
            NoteVersion::V3,
        )
        .unwrap();
        assert!(b.add_spend(fvk.clone(), positive, path.clone()).is_err());
        let nf = note.nullifier(&fvk);
        b.add_spend(fvk.clone(), note, path.clone()).unwrap();
        let mut keys = vec![
            SpendAuthorizingKey::from(&sk),
            SpendAuthorizingKey::from(&payer),
        ];
        if merging {
            assert_eq!(step, Some(2));
            let (other, second) = seal(3);
            b.add_spend(FullViewingKey::from(&other), second, path.clone())
                .unwrap();
            keys.push(SpendAuthorizingKey::from(&other));
        }
        b.add_spend(payfvk.clone(), fee_note, path.clone()).unwrap();
        b.add_output(
            None,
            payfvk.address_at(1u32, Scope::Internal),
            NoteValue::from_raw(change),
            [0u8; 512],
        )
        .unwrap();
        let mut memo = [0u8; 512];
        memo[..5].copy_from_slice(b"\xffFCM1");
        memo[5..37].fill(42);
        if memo_only {
            b.add_output(None, recipient, NoteValue::from_raw(0), memo)
                .unwrap();
        }
        let (u, _) = b.build::<ZatBalance>(&mut rng).unwrap().unwrap();
        let transparent = |payload: [u8; 32]| {
            let mut t = TransparentBuilder::empty();
            t.add_null_data_output(&payload).unwrap();
            t.build().unwrap()
        };

        let hash = |payload: Option<[u8; 32]>| {
            let tx = TransactionData::<Unauthorized>::from_parts_v6(
                BranchId::Nu7,
                0,
                140u32.into(),
                payload.map(transparent),
                None,
                None,
                Some(u.clone()),
            );
            *signature_hash(&tx, &SignableInput::Shielded, &tx.digest(TxIdDigester)).as_ref()
        };
        let msg = hash((!memo_only).then_some(commitment));
        let mut changed = commitment;
        changed[0] ^= 1;
        let other = hash(Some(changed));
        assert_ne!(msg, other);
        let proof_start = std::time::Instant::now();
        let proved = u.create_proof(&pk, &mut rng).unwrap();
        if step.is_some() {
            eprintln!("ironwood_proof_us={}", proof_start.elapsed().as_micros());
        }
        let signed = proved.apply_signatures(rng, msg, &keys).unwrap();
        signed.verify_proof(&pk.verifying_key()).unwrap();
        assert_eq!(
            signed
                .actions()
                .iter()
                .filter(|a| a.nullifier() == &nf)
                .count(),
            1
        );
        for a in signed.actions() {
            a.rk().verify(&msg, a.authorization()).unwrap();
        }
        signed
            .binding_validating_key()
            .verify(&msg, signed.authorization().binding_signature())
            .unwrap();
        let a = signed
            .actions()
            .iter()
            .find(|a| a.nullifier() == &nf)
            .unwrap();
        assert!(a.rk().verify(&other, a.authorization()).is_err());
        let t = zcash_transparent::bundle::Bundle {
            vin: vec![],
            vout: transparent(commitment).vout,
            authorization: zcash_transparent::bundle::Authorized,
        };
        let tx = TransactionData::<Authorized>::from_parts_v6(
            BranchId::Nu7,
            0,
            140u32.into(),
            (!memo_only).then_some(t),
            None,
            None,
            Some(signed.clone()),
        )
        .freeze()
        .unwrap();
        let mut bytes = vec![];
        tx.write(&mut bytes).unwrap();
        assert_eq!(tx.txid().as_ref(), &msg);
        assert_eq!(signed.actions().len(), keys.len());
        let change_notes = signed.decrypt_outputs_with_keys(&[payfvk.to_ivk(Scope::Internal)]);
        assert_eq!(change_notes.len(), 1);
        assert_eq!(change_notes[0].2.value().inner(), change);
        let records = signed.decrypt_outputs_with_keys(&[reader.to_ivk(Scope::External)]);
        assert_eq!(records.len(), usize::from(memo_only));
        if memo_only {
            assert_eq!(records[0].3, recipient);
            assert_eq!(records[0].2.value(), NoteValue::from_raw(0));
            assert_eq!(records[0].4, memo);
            assert_ne!(&records[0].4[5..37], &[43; 32]);
        }

        std::fs::write(format!("{label}.hex"), hex::encode(&bytes)).unwrap();
        println!(
            "{label} {} {} {} {} {}",
            tx.txid(),
            hex::encode(nf.to_bytes()),
            bytes.len(),
            fee,
            hex::encode(fee_note.nullifier(&payfvk).to_bytes())
        );
    }
}

/// Read the independent block locator, txid, raw transaction and preselected seal
/// supplied by the regtest driver. Never use the receipt to select a chain.
fn verify_mined(args: &[String], action_count: usize) {
    use fc_boundary::{
        pcd::{Context, Network},
        settlement::{IronwoodEffect, IronwoodNullifier, SettlementDomain, SettlementMode},
    };
    use fc_ironwood_regtest::{verify, Canonical, Error, Position, Receipt, Source};
    let word = |s: &str| -> [u8; 32] { hex::decode(s).unwrap().try_into().unwrap() };
    let mode = match args[0].as_str() {
        "opret" => SettlementMode::IronwoodOpret,
        "memo" => SettlementMode::IronwoodMemo,
        _ => panic!("expected opret or memo"),
    };
    let raw = hex::decode(std::io::read_to_string(std::io::stdin()).unwrap().trim()).unwrap();
    let mut cursor = &raw[..];
    let tx = Transaction::read(&mut cursor, BranchId::Nu7).unwrap();
    assert!(cursor.is_empty());
    assert_eq!(tx.txid().to_string(), args[4]);
    let position = Position {
        height: args[1].parse().unwrap(),
        block: word(&args[2]),
        index: args[3].parse().unwrap(),
        txid: *tx.txid().as_ref(),
    };
    let token = IronwoodNullifier(word(&args[5]));
    let fee_nf = word(&args[6]);
    let bundle = tx.ironwood_bundle().unwrap();
    let fee = i64::from(*bundle.value_balance());
    assert_eq!(fee, args[7].parse::<i64>().unwrap());
    assert_eq!(bundle.actions().len(), action_count);
    assert_ne!(token.0, fee_nf);
    assert!(bundle
        .actions()
        .iter()
        .any(|a| a.nullifier().to_bytes() == fee_nf));
    let action = bundle
        .actions()
        .iter()
        .position(|a| a.nullifier().to_bytes() == token.0)
        .unwrap();
    let domain = SettlementDomain {
        context: Context {
            network: Network::Fixture,
            genesis: args.get(9).map(|s| word(s)).unwrap_or([1; 32]),
            asset: [2; 32],
        },
        mode,
        ruleset: 2,
        checkpoint_height: 0,
        checkpoint_block: word("029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"),
    };
    let chain = Canonical {
        domain,
        position,
        transaction: &tx,
        tip: position.height,
    };
    let claim = IronwoodEffect {
        domain,
        transition: args.get(8).map(|s| word(s)).unwrap_or([42; 32]),
        tokens: &[token],
    };
    let previous = args.get(10).map(|h| Position {
        height: h.parse().unwrap(),
        block: word(&args[11]),
        index: args[12].parse().unwrap(),
        txid: word(&args[13]),
    });
    let source = match previous {
        Some(parent) => Source::Pay { parent, token },
        None => Source::Mint { authority: token },
    };
    let receipt = Receipt {
        position,
        action: action.try_into().unwrap(),
        parent: previous,
    };
    let start = std::time::Instant::now();
    verify(&chain, claim, source, receipt).unwrap();
    let nanos = start.elapsed().as_nanos();
    if args.len() > 8 {
        println!(
            "{} {} {} {} {}",
            position.height,
            args[2],
            position.index,
            hex::encode(position.txid),
            action
        );
        return;
    }
    assert_eq!(
        verify(
            &chain,
            claim,
            source,
            Receipt {
                action: 1 - receipt.action,
                ..receipt
            }
        ),
        Err(Error::Token)
    );
    assert_eq!(
        verify(
            &chain,
            IronwoodEffect {
                transition: {
                    let mut d = claim.transition;
                    d[0] ^= 1;
                    d
                },
                ..claim
            },
            source,
            receipt
        ),
        Err(Error::Commitment)
    );
    let mut stale = receipt;
    stale.position.block[0] ^= 1;
    assert_eq!(verify(&chain, claim, source, stale), Err(Error::Position));
    let mut wrong = claim;
    wrong.domain.mode = SettlementMode::Fce1;
    assert_eq!(verify(&chain, wrong, source, receipt), Err(Error::Domain));
    let missing = IronwoodNullifier([0; 32]);
    assert_eq!(
        verify(
            &chain,
            IronwoodEffect {
                tokens: &[missing],
                ..claim
            },
            Source::Mint { authority: missing },
            receipt
        ),
        Err(Error::Token)
    );
    let parent = Position {
        height: position.height - 1,
        ..position
    };
    let pay = Source::Pay { parent, token };
    assert_eq!(
        verify(
            &chain,
            claim,
            pay,
            Receipt {
                parent: Some(position),
                ..receipt
            }
        ),
        Err(Error::Source)
    );
    println!("{mode:?}: height={} index={} seal_action={action} bytes={} fee={fee} projection_ns={nanos}",position.height,position.index,raw.len());
}
