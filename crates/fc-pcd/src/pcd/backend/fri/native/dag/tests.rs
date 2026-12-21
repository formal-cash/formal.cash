use super::super::tests::{approved, inclusion, note, opening, profile, seal};
use super::*;
use crate::pcd::native::{Input, SpendOpening};
use fc_boundary::{encode_hex, settlement::IronwoodNullifier as Token};

struct Coin {
    claim: Claim,
    packet: Packet,
    note: OutputNote,
    key: u8,
}

fn token(key: u8) -> Token {
    if key < 4 {
        seal(key as usize)
    } else {
        Token([key; 32])
    }
}
fn secret(key: u8) -> SpendOpening {
    SpendOpening::new(token(key), [key + 10; 32])
}
fn output(key: u8, amount: u64) -> OutputNote {
    OutputNote::new(
        amount,
        [key; 32],
        secret(key).owner_seal(&profile()).unwrap(),
    )
}
fn record(lines: &mut BTreeSet<String>, kind: &str, parents: &[&Packet], p: &Packet) {
    let mut row = kind.to_string();
    for packet in parents.iter().copied().chain([p]) {
        row.push(' ');
        row.push_str(&encode_hex(&pin(&packet.verifier)));
    }
    println!("PIN {row}");
    lines.insert(row);
}

fn pay(
    g: &Genesis,
    c: &Coin,
    key: u8,
    above: bool,
    pivot: Hash32,
    lines: &mut BTreeSet<String>,
) -> Coin {
    let o = output(key, c.note.amount);
    let own = secret(c.key);
    let b = Body {
        action: Action::Pay,
        body_height: c.claim.height,
        inputs: &[Input {
            claim: c.claim,
            note: c.note,
            opening: &own,
        }],
        outputs: &[o],
    };
    let a = [(1, token(c.key))];
    let mut tx = inclusion(g, &b, &a, key);
    for i in 0..=255 {
        tx.block = [i; 32];
        let id = tx.effect_id([c.claim.output].into_iter());
        if (id > pivot) == above {
            break;
        }
    }
    let [(claim, packet)] = compose_step(g, &b, &tx, &[&c.packet])
        .unwrap()
        .try_into()
        .ok()
        .unwrap();
    record(lines, "pay", &[&c.packet], &packet);
    Coin {
        claim,
        packet,
        note: o,
        key,
    }
}

fn join(g: &Genesis, l: &Coin, r: &Coin, lines: &mut BTreeSet<String>) {
    let (l, r) = if l.claim.output < r.claim.output {
        (l, r)
    } else {
        (r, l)
    };
    let keys = [secret(l.key), secret(r.key)];
    let inputs = [
        Input {
            claim: l.claim,
            note: l.note,
            opening: &keys[0],
        },
        Input {
            claim: r.claim,
            note: r.note,
            opening: &keys[1],
        },
    ];
    let out = output(7, 100);
    let b = Body {
        action: Action::Merge,
        body_height: l.claim.height.max(r.claim.height),
        inputs: &inputs,
        outputs: &[out],
    };
    let a = [(2, token(l.key)), (0, token(r.key))];
    let tx = inclusion(g, &b, &a, 7);
    let prior = [&l.packet, &r.packet];
    assert!(compose_step(g, &b, &tx, &[prior[1], prior[0]]).is_err());
    let [(claim, packet)] = compose_step(g, &b, &tx, &prior)
        .unwrap()
        .try_into()
        .ok()
        .unwrap();
    record(lines, "merge", &prior, &packet);
    pay(
        g,
        &Coin {
            claim,
            packet,
            note: out,
            key: 7,
        },
        8,
        true,
        [0; 32],
        lines,
    );
}

#[test]
fn qualify_ordered_graphs() {
    let g = profile().issue(note(1)).unwrap();
    let registry = approved(g);
    let b = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[note(1)],
    };
    let a = [(1, profile().authority)];
    let tx = inclusion(&g, &b, &a, 1);
    let q = b.expected_outputs(&g, &tx).unwrap()[0];
    let mint = registry.mint(&b, &tx, &q).unwrap();
    let own = opening(1);
    let outputs = [output(2, 40), output(3, 60)];
    let split = Body {
        action: Action::Split,
        body_height: q.height,
        inputs: &[Input {
            claim: q,
            note: note(1),
            opening: &own,
        }],
        outputs: &outputs,
    };
    let slots = [(0, seal(1))];
    let tx = inclusion(&g, &split, &slots, 2);
    let mut lines = BTreeSet::new();
    let mut coins = vec![];
    for (i, (claim, packet)) in compose_step(&g, &split, &tx, &[&mint])
        .unwrap()
        .into_iter()
        .enumerate()
    {
        record(&mut lines, &format!("split{i}"), &[&mint], &packet);
        coins.push(Coin {
            claim,
            packet,
            note: outputs[i],
            key: 2 + i as u8,
        });
    }
    let (a, b) = (&coins[0], &coins[1]);
    join(&g, a, b, &mut lines);
    for above in [false, true] {
        let x = pay(&g, a, 4, above, b.claim.output.event_id, &mut lines);
        let y = pay(&g, b, 5, !above, a.claim.output.event_id, &mut lines);
        assert_eq!(x.claim.output > y.claim.output, above);
        join(&g, &x, b, &mut lines);
        join(&g, a, &y, &mut lines);
        join(&g, &x, &y, &mut lines);
    }
    assert_eq!(lines.len(), 18);
    assert_eq!(lines, PINS.lines().map(String::from).collect());
}

// Pin the native analogue of linear64/split/4+7/merge/re-spend. Vary
// only the final inclusion on the longer arm to exercise both pair orders.
#[test]
#[ignore = "extended native verifier qualification"]
fn qualify_native_workload() {
    let g = profile().issue(note(1)).unwrap();
    let registry = approved(g);
    let b = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[note(1)],
    };
    let a = [(1, profile().authority)];
    let tx = inclusion(&g, &b, &a, 1);
    let claim = b.expected_outputs(&g, &tx).unwrap()[0];
    let mut coin = Coin {
        claim,
        packet: registry.mint(&b, &tx, &claim).unwrap(),
        note: note(1),
        key: 1,
    };
    let mut lines = BTreeSet::new();
    for key in 20..84 {
        coin = pay(&g, &coin, key, true, [0; 32], &mut lines);
    }
    let own = secret(coin.key);
    let outputs = [output(2, 40), output(3, 60)];
    let split = Body {
        action: Action::Split,
        body_height: coin.claim.height,
        inputs: &[Input {
            claim: coin.claim,
            note: coin.note,
            opening: &own,
        }],
        outputs: &outputs,
    };
    let slots = [(0, token(coin.key))];
    let tx = inclusion(&g, &split, &slots, 12);
    let mut branches = vec![];
    for (i, (claim, packet)) in compose_step(&g, &split, &tx, &[&coin.packet])
        .unwrap()
        .into_iter()
        .enumerate()
    {
        record(&mut lines, &format!("split{i}"), &[&coin.packet], &packet);
        branches.push(Coin {
            claim,
            packet,
            note: outputs[i],
            key: 2 + i as u8,
        });
    }
    for key in 90..94 {
        branches[0] = pay(&g, &branches[0], key, true, [0; 32], &mut lines);
    }
    for key in 100..106 {
        branches[1] = pay(&g, &branches[1], key, true, [0; 32], &mut lines);
    }
    for above in [false, true] {
        let last = pay(
            &g,
            &branches[1],
            106,
            above,
            branches[0].claim.output.event_id,
            &mut lines,
        );
        assert_eq!(last.claim.output > branches[0].claim.output, above);
        join(&g, &branches[0], &last, &mut lines);
    }
    assert_eq!(lines.len(), 81);
    assert_eq!(lines, WORKLOAD.lines().map(String::from).collect());
}
