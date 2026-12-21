// Mined Regtest bytes. Mutations below test projection only, never consensus.
use fc_boundary::{
    pcd::{Context, Network},
    settlement::*,
};
use fc_ironwood_regtest::*;
use zcash_primitives::transaction::{Authorized, Transaction, TransactionData};
use zcash_protocol::consensus::BranchId;

const OPRET: &[u8] = include_bytes!("fixtures/opret.bin");
const MEMO: &[u8] = include_bytes!("fixtures/memo.bin");

fn parse(bytes: &[u8]) -> Transaction {
    let mut input = bytes;
    let tx = Transaction::read(&mut input, BranchId::Nu7).unwrap();
    assert!(input.is_empty());
    tx
}

fn check(tx: &Transaction, mode: SettlementMode, action: u32, nf: &str) -> Result<(), Error> {
    let token = IronwoodNullifier(hex::decode(nf).unwrap().try_into().unwrap());
    let domain = SettlementDomain {
        context: Context {
            network: Network::Fixture,
            genesis: [1; 32],
            asset: [2; 32],
        },
        mode,
        ruleset: 2,
        checkpoint_height: 0,
        checkpoint_block: [3; 32],
    };
    let position = Position {
        height: 114,
        block: [4; 32],
        index: 1,
        txid: *tx.txid().as_ref(),
    };
    let chain = Canonical {
        domain,
        position,
        transaction: tx,
        tip: 114,
    };
    let expected = IronwoodEffect {
        domain,
        transition: [42; 32],
        tokens: &[token],
    };
    let receipt = Receipt {
        position,
        action,
        parent: None,
    };
    let mint = Source::Mint { authority: token };
    verify(&chain, expected, mint, receipt)?;
    let parent = Position {
        height: 113,
        block: [5; 32],
        index: 1,
        txid: [6; 32],
    };
    let pay = Source::Pay { parent, token };
    let child = Receipt {
        parent: Some(parent),
        ..receipt
    };
    verify(&chain, expected, pay, child)?;
    let changed = Position {
        block: [7; 32],
        ..parent
    };
    assert_eq!(
        verify(
            &chain,
            expected,
            pay,
            Receipt {
                parent: Some(changed),
                ..child
            }
        ),
        Err(Error::Source)
    );
    assert_eq!(verify(&chain, expected, mint, child), Err(Error::Source));
    assert_eq!(
        verify(
            &chain,
            IronwoodEffect {
                tokens: &[token, token],
                ..expected
            },
            mint,
            receipt
        ),
        Err(Error::Token)
    );
    assert_eq!(
        verify(
            &chain,
            IronwoodEffect {
                transition: [43; 32],
                ..expected
            },
            mint,
            receipt
        ),
        Err(Error::Commitment)
    );
    assert_eq!(
        verify(&Canonical { tip: 113, ..chain }, expected, mint, receipt),
        Err(Error::Position)
    );
    Ok(())
}
const FIRST: &str = "54311f803732ef103f8d2532f1f7cdddf3684023c938f907dfcc75816b51b61d";
const SECOND: &str = "ab875b8db343aa46064d43be2260523c19a994801f3508958d6c4c3fc33d5b0d";
use SettlementMode::{IronwoodMemo, IronwoodOpret};

#[test]
fn both_orders_and_ancestry() {
    check(&parse(OPRET), IronwoodOpret, 0, FIRST).unwrap();
    let tx = parse(MEMO);
    check(&tx, IronwoodMemo, 1, SECOND).unwrap();
    assert_eq!(check(&tx, IronwoodMemo, 0, SECOND), Err(Error::Token));
    assert_eq!(check(&tx, IronwoodMemo, 1, FIRST), Err(Error::Token));
    assert_eq!(check(&tx, IronwoodOpret, 1, SECOND), Err(Error::Commitment));
}

#[test]
fn two_identical_op_returns_are_ambiguous() {
    let mut raw = OPRET.to_vec();
    // V6 header, empty vin, vout count, zero-value output with a 34-byte script.
    assert_eq!(&raw[20..22], &[0, 1]);
    raw[21] = 2;
    raw.splice(65..65, OPRET[22..65].iter().copied());
    assert_eq!(
        check(&parse(&raw), IronwoodOpret, 0, FIRST),
        Err(Error::Commitment)
    );
}

#[test]
fn same_bytes_in_orchard_slot_do_not_count() {
    let tx = parse(MEMO);
    let other = TransactionData::<Authorized>::from_parts_v6(
        BranchId::Nu7,
        0,
        140u32.into(),
        None,
        None,
        tx.ironwood_bundle().cloned(),
        None,
    )
    .freeze()
    .unwrap();
    assert_eq!(check(&other, IronwoodMemo, 1, SECOND), Err(Error::Domain));
}

#[test]
fn changed_bulletin_ciphertext() {
    let tx = parse(MEMO);
    let mut raw = MEMO.to_vec();
    for action in tx.ironwood_bundle().unwrap().actions() {
        let data = &action.encrypted_note().enc_ciphertext.0;
        let start = raw.windows(data.len()).position(|w| w == data).unwrap();
        raw[start + 100] ^= 1;
    }
    assert_eq!(
        check(&parse(&raw), IronwoodMemo, 1, SECOND),
        Err(Error::Commitment)
    );
}
