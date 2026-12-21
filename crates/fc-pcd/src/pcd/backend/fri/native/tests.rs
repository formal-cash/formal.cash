use super::*;
use crate::pcd::native::{Input, Profile, ReferenceLedger, SpendOpening};
use fc_boundary::{
    pcd::Network,
    settlement::{IronwoodNullifier as Token, SettlementMode},
};

fn word(s: &str) -> Hash32 {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}
pub(super) fn seal(i: usize) -> Token {
    Token(word(
        include_str!("../../../../../../../fixtures/pcd/v2/regtest-seals.txt")
            .lines()
            .nth(i)
            .unwrap(),
    ))
}
pub(super) fn profile() -> Profile {
    Profile {
        network: Network::Fixture,
        chain_genesis: word("029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"),
        asset: [2; 32],
        mode: SettlementMode::IronwoodOpret,
        checkpoint_height: 0,
        checkpoint_block: word("029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"),
        authority: seal(0),
        cap: 100,
    }
}
pub(super) fn opening(id: u8) -> SpendOpening {
    SpendOpening::new(seal(id as usize), [id.wrapping_add(10); 32])
}
pub(super) fn note(id: u8) -> OutputNote {
    OutputNote::new(100, [id; 32], opening(id).owner_seal(&profile()).unwrap())
}
pub(super) fn inclusion<'a>(
    g: &Genesis,
    b: &Body<'_>,
    actions: &'a [(u32, Token)],
    id: u8,
) -> Inclusion<'a> {
    Inclusion {
        domain: g.domain(),
        block: [id; 32],
        height: b.body_height + 1,
        position: id.into(),
        txid: [id + 9; 32],
        actions,
        transition: b.transition_digest(g).unwrap(),
    }
}

#[test]
fn two_hops() {
    let initial = note(1);
    let g = profile().issue(initial).unwrap();
    let mut ledger = ReferenceLedger::new(g);
    let mint = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[initial],
    };
    let mint_actions = [(1, profile().authority)];
    let tx = inclusion(&g, &mint, &mint_actions, 1);
    let mut claim = ledger.apply(&mint, &tx).unwrap()[0];
    let mut cert = prove::<Continuation>(relation(&g, &mint, &tx, &claim).unwrap()).unwrap();
    let mut path = vec![tx];
    let mut pins = vec![pin(&cert.verifier_bytes)];
    let mut pay_pin = None;
    let actions = [[(0, seal(1))], [(2, seal(2))]];
    for (i, a) in actions.iter().enumerate() {
        let id = 1 + i as u8;
        let own = opening(id);
        let out = note(id + 1);
        let b = Body {
            action: Action::Pay,
            body_height: claim.height,
            inputs: &[Input {
                opening: &own,
                note: note(id),
                claim,
            }],
            outputs: &[out],
        };
        let tx = inclusion(&g, &b, a, 2 + i as u8);
        let next = ledger.apply(&b, &tx).unwrap()[0];
        let step = prove::<Payment>(relation(&g, &b, &tx, &next).unwrap()).unwrap();
        let hash = pin(&step.verifier_bytes);
        assert_eq!(*pay_pin.get_or_insert(hash), hash);
        cert = compose::native_advance(cert.input(), step.input()).unwrap();
        pins.push(pin(&cert.verifier_bytes));
        path.push(tx);
        claim = next;
        receipts(&g, &path, &claim).unwrap();
        assert!(opening(id + 1).matches(&g, &out, &claim));
    }
    let registry = approved(g);
    assert_eq!(
        [pins[0], pay_pin.unwrap(), pins[1], pins[2]],
        [
            registry.mint,
            registry.pay,
            registry.linked[0],
            registry.linked[1]
        ]
    );
    let mut p = packet(cert).unwrap();
    registry.verify(&claim, &p, &path).unwrap();
    assert!(registry.verify(&claim, &p, &path[1..]).is_err());
    path.swap(1, 2);
    assert!(registry.verify(&claim, &p, &path).is_err());
    path.swap(1, 2);
    path[0].block[31] ^= 1;
    assert!(registry.verify(&claim, &p, &path).is_err());
    path[0].block[31] ^= 1;
    let index = [(1, seal(2))];
    path[2].actions = &index;
    assert!(registry.verify(&claim, &p, &path).is_err());
    path[2].actions = &actions[1];
    assert!(registry.check_profile(3, &claim, &p).is_err());
    let mut altered = claim;
    altered.commitment[3] ^= 1;
    assert!(registry.verify(&altered, &p, &path).is_err());
    p.verifier[0] ^= 1;
    assert!(registry.verify(&claim, &p, &path).is_err());
    p.verifier[0] ^= 1;
    *p.package.last_mut().unwrap() ^= 1;
    assert!(registry.verify(&claim, &p, &path).is_err());
}

pub(super) fn approved(g: Genesis) -> Registry {
    let pins: Vec<_> = include_str!("../../../../../../../fixtures/pcd/v2/regtest-verifiers.txt")
        .lines()
        .map(word)
        .collect();
    Registry {
        genesis: g,
        mint: pins[0],
        pay: pins[1],
        linked: [pins[2], pins[3]],
    }
}

#[test]
fn serialized_parent_and_other_valid_receipt() {
    let initial = note(1);
    let g = profile().issue(initial).unwrap();
    let r = approved(g);
    let mut ledger = ReferenceLedger::new(g);
    let m = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[initial],
    };
    let a = [(0, profile().authority)];
    let tx = inclusion(&g, &m, &a, 1);
    let q = ledger.apply(&m, &tx).unwrap()[0];
    let mint = r.mint(&m, &tx, &q).unwrap();
    let path = [tx];
    r.verify(&q, &mint, &path).unwrap();
    let other_tx = inclusion(&g, &m, &a, 7);
    let other = ReferenceLedger::new(g).apply(&m, &other_tx).unwrap()[0];
    let other_proof = r.mint(&m, &other_tx, &other).unwrap();
    let other_path = [other_tx];
    r.verify(&other, &other_proof, &other_path).unwrap();
    assert!(r.verify(&q, &mint, &other_path).is_err());
    let own = opening(1);
    let out = note(2);
    let pay = Body {
        action: Action::Pay,
        body_height: q.height,
        inputs: &[Input {
            claim: q,
            note: initial,
            opening: &own,
        }],
        outputs: &[out],
    };
    let a = [(1, seal(1))];
    let tx = inclusion(&g, &pay, &a, 2);
    let next = ledger.apply(&pay, &tx).unwrap()[0];
    assert!(r.pay(&other_proof, &path, &pay, &tx, &next).is_err());
    // Also bypass the serialized input check. Two independently valid children
    // with different parent statements cannot compose.
    let step = prove::<Payment>(relation(&g, &pay, &tx, &next).unwrap()).unwrap();
    let (authority, verified) = wire::open_continuation(
        TAG,
        &other_proof.verifier,
        &other_proof.package,
        &words(&other).unwrap(),
    )
    .unwrap();
    assert!(compose::native_advance(
        monetary::imported_input(&authority, &verified).unwrap(),
        step.input()
    )
    .is_err());
    let linked = r.pay(&mint, &path, &pay, &tx, &next).unwrap();
    let [first] = path;
    r.verify(&next, &linked, &[first, tx]).unwrap();
}

#[test]
fn adversarial_pay_assignments() {
    let initial = note(1);
    let g = profile().issue(initial).unwrap();
    let mut ledger = ReferenceLedger::new(g);
    let mint = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[initial],
    };
    let a = [(0, profile().authority)];
    let claim = ledger.apply(&mint, &inclusion(&g, &mint, &a, 1)).unwrap()[0];
    let own = opening(1);
    let out = note(2);
    let pay = Body {
        action: Action::Pay,
        body_height: 11,
        inputs: &[Input {
            claim,
            note: initial,
            opening: &own,
        }],
        outputs: &[out],
    };
    let a = [(1, seal(1))];
    let tx = inclusion(&g, &pay, &a, 2);
    let next = ledger.apply(&pay, &tx).unwrap()[0];
    let valid = relation(&g, &pay, &tx, &next).unwrap();
    let compiled = prepared::prepare_exports(valid.builder, &valid.exports, true).unwrap();
    let run = |values: &[_]| {
        let mut runner = compiled.circuit.runner();
        runner.set_private_inputs(values).unwrap();
        runner.run().is_ok()
    };
    assert!(run(&valid.witness));
    // Always run the original compiled circuit. Only take witness assignments
    // from the damaged record. Do not call the ledger or honest prover.
    for fault in [
        "high token",
        "domain",
        "input amount",
        "output amount",
        "policy",
        "parent root",
        "slot",
        "height",
        "body height",
        "direct digest",
        "observed token",
        "blind",
    ] {
        let mut parent = claim;
        let mut input = initial;
        let mut output = out;
        let mut token = seal(1);
        let mut observed = token;
        let mut blind = [11; 32];
        let mut damaged = Inclusion { ..tx };
        let mut height = 11;
        match fault {
            "high token" => {
                token.0[31] ^= 0x80;
                observed = token;
            }
            "domain" => parent.context.genesis[31] ^= 1,
            "input amount" => input.amount += 1,
            "output amount" => output.amount += 1,
            "policy" => output.policy_commitment[0] ^= 1,
            "parent root" => parent.lineage.limbs[0] ^= 1,
            "slot" => parent.output.output_index = 1,
            "height" => damaged.height = 11,
            "body height" => height = 13,
            "direct digest" => damaged.transition[31] ^= 1,
            "observed token" => observed.0[31] ^= 1,
            "blind" => blind[31] ^= 1,
            _ => unreachable!(),
        }
        let a = [(1, observed)];
        damaged.actions = &a;
        let opening = SpendOpening::new(token, blind);
        let b = Body {
            action: Action::Pay,
            body_height: height,
            inputs: &[Input {
                claim: parent,
                note: input,
                opening: &opening,
            }],
            outputs: &[output],
        };
        let invalid = relation(&g, &b, &damaged, &next).unwrap();
        assert!(!run(&invalid.witness), "accepted {fault}");
    }
}

#[test]
fn full_width_order() {
    for (lo, hi, strict, ok) in [
        (0u32, 0u32, true, false),
        (0, 0, false, true),
        (0xff, 0x100, true, true),
        (0x100, 0xff, false, false),
        (0, u32::MAX, true, true),
        (u32::MAX, 0, true, false),
        (0x7fffffff, 0x80000000, true, true),
    ] {
        let mut c = Circuit::new();
        let a = c.bytes(&lo.to_le_bytes()).unwrap();
        let b = c.bytes(&hi.to_le_bytes()).unwrap();
        ordered(&mut c, &a, &b, strict).unwrap();
        let circuit = c.builder.build().unwrap();
        let mut runner = circuit.runner();
        runner.set_private_inputs(&c.witness).unwrap();
        assert_eq!(runner.run().is_ok(), ok);
    }
}

#[test]
fn mint_pins_issuance_and_authority() {
    let initial = note(1);
    let g = profile().issue(initial).unwrap();
    let mint = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[initial],
    };
    let a = [(1, profile().authority)];
    let tx = inclusion(&g, &mint, &a, 1);
    let claim = ReferenceLedger::new(g).apply(&mint, &tx).unwrap()[0];
    let valid = relation(&g, &mint, &tx, &claim).unwrap();
    let compiled = prepared::prepare_exports(valid.builder, &valid.exports, true).unwrap();
    for fault in ["authority", "zero", "cap", "recipient", "checkpoint"] {
        let mut out = initial;
        let mut authority = profile().authority;
        let mut damaged = Inclusion { ..tx };
        match fault {
            "authority" => authority.0[31] ^= 1,
            "zero" => out.amount = 0,
            "cap" => out.amount = 101,
            "recipient" => out.owner_seal = note(2).owner_seal,
            "checkpoint" => damaged.height = 0,
            _ => unreachable!(),
        }
        let actions = [(1, authority)];
        damaged.actions = &actions;
        let body = Body {
            outputs: &[out],
            ..mint
        };
        let bad = relation(&g, &body, &damaged, &claim).unwrap();
        let mut runner = compiled.circuit.runner();
        runner.set_private_inputs(&bad.witness).unwrap();
        assert!(runner.run().is_err(), "accepted mint with wrong {fault}");
    }
}
