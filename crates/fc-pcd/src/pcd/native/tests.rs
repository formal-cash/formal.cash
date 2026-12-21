use super::*;
use crate::pcd::{
    header::NativeHeader,
    registry::NativeRegistry,
    step::{native_step, StepId},
};
use fc_boundary::pcd::{
    self,
    v2::{Envelope, Receipt},
    BackendId, ProofProfile,
};

fn profile() -> Profile {
    Profile {
        network: Network::Fixture,
        chain_genesis: [1; 32],
        asset: [2; 32],
        mode: SettlementMode::IronwoodOpret,
        checkpoint_height: 10,
        checkpoint_block: [3; 32],
        authority: Token([0xff; 32]),
        cap: 100,
    }
}
fn opening(id: u8) -> SpendOpening {
    SpendOpening::new(Token([id; 32]), [id + 10; 32])
}
fn note(o: &SpendOpening, n: u64) -> OutputNote {
    OutputNote::new(n, [5; 32], o.owner_seal(&profile()).unwrap())
}
fn approved() -> ProofProfile {
    ProofProfile {
        backend: BackendId::Fri,
        profile_id: [9; 32],
        max_layer: Some(5),
        max_proof: 100,
        max_delivery: 200,
    }
}
fn apply(ledger: &mut ReferenceLedger, b: &Body<'_>) -> Result<Vec<NoteClaim>, Error> {
    let g = ledger.genesis;
    let actions: Vec<_> = b
        .tokens(&g)
        .into_iter()
        .enumerate()
        .map(|(i, t)| ((1 - i) as u32, t))
        .collect();
    let tx = Inclusion {
        domain: g.domain(),
        block: [4; 32],
        height: b.body_height + 1,
        position: 1,
        txid: [b.body_height as u8; 32],
        actions: &actions,
        transition: b.transition_digest(&g)?,
    };
    ledger.apply(b, &tx)
}
fn mint() -> (ReferenceLedger, NoteClaim, OutputNote) {
    let initial = note(&opening(1), 100);
    let g = profile().issue(initial).unwrap();
    let mut ledger = ReferenceLedger::new(g);
    let body = Body {
        action: Action::Mint,
        body_height: 10,
        inputs: &[],
        outputs: &[initial],
    };
    let claim = apply(&mut ledger, &body).unwrap()[0];
    assert_eq!(apply(&mut ledger, &body), Err(Error::Duplicate));
    (ledger, claim, initial)
}

#[test]
fn mint_alice_bob_carol_and_domain_pin() {
    let (mut l, mut claim, mut current) = mint();
    let g = l.genesis;
    let other = Profile {
        mode: SettlementMode::IronwoodMemo,
        ..profile()
    }
    .issue(current)
    .unwrap();
    assert_ne!(g.domain().context, other.domain().context);
    assert!(Profile {
        mode: SettlementMode::Fce1,
        ..profile()
    }
    .issue(current)
    .is_err());
    assert!(profile().issue(note(&opening(2), 101)).is_err());
    for id in 1..=2 {
        let own = opening(id);
        let receiver = opening(id + 1);
        let out = OutputNote::new(100, [id; 32], receiver.owner_seal(&profile()).unwrap());
        let input = Input {
            claim,
            note: current,
            opening: &own,
        };
        let b = Body {
            action: Action::Pay,
            body_height: claim.height,
            inputs: &[input],
            outputs: &[out],
        };
        let mut tx = Inclusion {
            domain: other.domain(),
            block: [7; 32],
            height: claim.height + 1,
            position: 2,
            txid: [id; 32],
            actions: &[(1, own.token)],
            transition: b.transition_digest(&g).unwrap(),
        };
        assert_eq!(l.apply(&b, &tx), Err(Error::Settlement));
        tx.domain = g.domain();
        tx.transition[31] ^= 1;
        assert_eq!(l.apply(&b, &tx), Err(Error::Settlement));
        tx.transition[31] ^= 1;
        let next = l.apply(&b, &tx).unwrap()[0];
        assert_eq!(l.apply(&b, &tx), Err(Error::Duplicate));
        assert_ne!(next.lineage, claim.lineage);
        assert!(receiver.matches(&g, &out, &next));
        assert!(!own.matches(&g, &out, &next));
        assert_eq!(OutputNote::decode(&out.encode().unwrap()), Ok(out));
        let registry = NativeRegistry {
            genesis: g,
            profile: approved(),
            steps: vec![StepId::Pay],
        };
        let header = || NativeHeader::Note(&next, &out);
        let statement = registry
            .statement(native_step(b.action, 0).unwrap(), header(), Some(1))
            .unwrap();
        assert!(statement.starts_with(b"FCS2"));
        assert!(statement.ends_with(&next.encode().unwrap()));
        assert!(registry.statement(StepId::Mint, header(), Some(1)).is_err());
        assert!(registry.statement(StepId::Pay, header(), Some(6)).is_err());
        assert!(NativeRegistry {
            genesis: other,
            ..registry
        }
        .statement(StepId::Pay, header(), Some(1))
        .is_err());
        claim = next;
        current = out;
    }
    assert_eq!(l.live.len(), 1);
    assert!(opening(3).matches(&g, &current, &claim));
}

#[test]
fn policy_and_claim_wire() {
    assert_eq!(
        digest(32, &fc_csv::Policy::Unconditional.encode()),
        UNCONDITIONAL
    );
    let (l, c, n) = mint();
    let ctx = c.context;
    let bytes = c.encode().unwrap();
    assert_eq!(bytes.len(), 210);
    assert_eq!(c.words().unwrap().len(), 105);
    assert_eq!(
        c.words()
            .unwrap()
            .into_iter()
            .flat_map(u16::to_le_bytes)
            .collect::<Vec<_>>(),
        bytes
    );
    assert_eq!(NoteClaim::decode(&bytes, ctx), Ok(c));
    assert!(pcd::NoteClaim::decode(&bytes).is_err());
    for offset in [3, 4, 7, 103, 176, 177, 178, 209] {
        let mut altered = bytes;
        altered[offset] ^= 0xff;
        assert!(NoteClaim::decode(&altered, ctx).is_err());
    }
    let mut bad_root = bytes;
    bad_root[136..140].fill(255);
    assert!(NoteClaim::decode(&bad_root, ctx).is_err());
    assert!(NoteClaim::decode(&bytes[..209], ctx).is_err());
    assert!(NoteClaim::decode(
        &bytes,
        Context {
            asset: [0; 32],
            ..ctx
        }
    )
    .is_err());
    let mut bad = c;
    bad.policy_commitment = [0; 32];
    assert!(claim_digest(&bad).is_err());
    assert!(!n.matches(&bad));
    let own = opening(1);
    let inputs = [Input {
        claim: bad,
        note: n,
        opening: &own,
    }];
    let body = Body {
        action: Action::Pay,
        body_height: c.height,
        inputs: &inputs,
        outputs: &[n],
    };
    assert_eq!(body.transition_digest(&l.genesis), Err(Error::Opening));
    let mut wrong = n.encode().unwrap();
    wrong[108] ^= 1;
    assert_eq!(OutputNote::decode(&wrong), Err(Error::Policy));
}

#[test]
fn split_checks_both_policies_and_merge_opens_resources() {
    for hidden_duplicate in [true, false] {
        let (mut l, c, n) = mint();
        let own = opening(1);
        let left = opening(2);
        let right = SpendOpening::new(
            if hidden_duplicate {
                left.token
            } else {
                Token([3; 32])
            },
            [18; 32],
        );
        let a = note(&left, 40);
        let b = note(&right, 60);
        let inputs = [Input {
            claim: c,
            note: n,
            opening: &own,
        }];
        let mut split = |outs: &[OutputNote]| {
            apply(
                &mut l,
                &Body {
                    action: Action::Split,
                    body_height: 11,
                    inputs: &inputs,
                    outputs: outs,
                },
            )
        };
        assert_eq!(
            split(&[
                a,
                OutputNote {
                    owner_seal: a.owner_seal,
                    ..b
                }
            ]),
            Err(Error::Duplicate)
        );
        assert_eq!(
            split(&[
                a,
                OutputNote {
                    policy_commitment: [0; 32],
                    ..b
                }
            ]),
            Err(Error::Policy)
        );
        assert_eq!(
            split(&[a, OutputNote { amount: 61, ..b }]),
            Err(Error::Amount)
        );
        let q = split(&[a, b]).unwrap();
        assert_ne!(q[0].output, q[1].output);
        assert_eq!(q[0].lineage, q[1].lineage);
        let pair = PairClaim::new([q[0], q[1]]).unwrap();
        assert_eq!(
            PairClaim::decode(&pair.encode().unwrap(), c.context),
            Ok(pair)
        );
        assert!(PairClaim::new([q[1], q[0]]).is_err());
        let input = |i: usize| Input {
            claim: q[i],
            note: [a, b][i],
            opening: [&left, &right][i],
        };
        let mut merge = |i, j| {
            apply(
                &mut l,
                &Body {
                    action: Action::Merge,
                    body_height: 12,
                    inputs: &[input(i), input(j)],
                    outputs: &[note(&opening(4), 100)],
                },
            )
        };
        assert_eq!(merge(0, 0), Err(Error::Parent));
        assert_eq!(merge(1, 0), Err(Error::Parent));
        if hidden_duplicate {
            assert_eq!(merge(0, 1), Err(Error::Duplicate));
            for i in 0..2 {
                let pay = Body {
                    action: Action::Pay,
                    body_height: 12,
                    inputs: &[input(i)],
                    outputs: &[note(&opening(4), [40, 60][i])],
                };
                let result = apply(&mut l, &pay);
                if i == 0 {
                    result.unwrap();
                } else {
                    assert_eq!(result, Err(Error::Duplicate));
                }
            }
        } else {
            assert_eq!(merge(0, 1).unwrap().len(), 1);
        }
    }
}

#[test]
fn bounded_canonical_receipt_dag() {
    let (_, mut claim, _) = mint();
    let ctx = claim.context;
    let p = approved();
    let row = |id: u8, parents| Receipt {
        effect_id: [id; 32],
        parents,
        evidence: &[8],
    };
    // The mint sorts after its child. Both output slots of one split are consumed.
    claim.output.event_id = [2; 32];
    let mut e = Envelope {
        claim,
        layer: Some(2),
        proof: &[1],
        encrypted_delivery: &[2],
        receipts: vec![
            row(1, vec![(2, 0)]),
            row(2, vec![(0, 0), (0, 1)]),
            row(3, vec![]),
        ],
    };
    let bytes = e.encode(ctx, &p).unwrap();
    assert_eq!(Envelope::decode(&bytes, ctx, &p).unwrap(), e);
    assert!(pcd::ContinuationEnvelope::decode(&bytes, &p).is_err());
    for n in 0..bytes.len() {
        assert!(Envelope::decode(&bytes[..n], ctx, &p).is_err());
    }
    assert!(Envelope::decode(&[bytes.as_slice(), &[0]].concat(), ctx, &p).is_err());
    assert!(Envelope::decode(
        &bytes,
        ctx,
        &ProofProfile {
            profile_id: [0; 32],
            ..p
        }
    )
    .is_err());
    e.receipts.swap(1, 2);
    assert!(e.encode(ctx, &p).is_err());
    e.receipts.swap(1, 2);
    for edge in [(0, 0), (0, 2), (3, 0), (1, 1)] {
        e.receipts[1].parents[1] = edge;
        assert!(e.encode(ctx, &p).is_err());
    }
    e.receipts.clear();
    for i in 0..=Envelope::MAX_DEPTH {
        let mut id = [0; 32];
        id[..4].copy_from_slice(&(i as u32).to_be_bytes());
        e.receipts.push(Receipt {
            effect_id: id,
            parents: if i == 0 {
                vec![]
            } else {
                vec![((i - 1) as u16, 0)]
            },
            evidence: &[8],
        });
        e.claim.output.event_id = id;
        if i + 1 == Envelope::MAX_DEPTH {
            e.encode(ctx, &p).unwrap();
        }
    }
    assert!(e.encode(ctx, &p).is_err());
}

#[test]
fn full_and_digest_statement_widths_and_unselected_policy() {
    use crate::pcd::step::NativeEncoding::{Digest, Full};
    let (_, c, _) = mint();
    let mut left = c;
    left.output.event_id = [6; 32];
    left.height += 1;
    let mut right = left;
    right.output.output_index = 1;
    right.commitment = [7; 32];
    for encoding in [Full, Digest] {
        let words = |action, parents: &[NoteClaim], outputs: &[NoteClaim]| {
            encoding.words(c.context, action, parents, outputs)
        };
        let width = encoding.width();
        assert_eq!(words(Action::Mint, &[], &[c]).unwrap().len(), width);
        assert_eq!(words(Action::Pay, &[c], &[left]).unwrap().len(), 2 * width);
        assert_eq!(
            words(Action::Split, &[c], &[left, right]).unwrap().len(),
            3 * width
        );
        assert_eq!(
            words(Action::Merge, &[left, right], &[c]).unwrap().len(),
            3 * width
        );
        assert!(words(Action::Split, &[c], &[right, left]).is_err());
        let mut bad = right;
        bad.policy_commitment[31] ^= 1;
        assert!(words(Action::Split, &[c], &[left, bad]).is_err());
    }
}

#[test]
fn repeated_diamonds_keep_one_receipt_per_effect() {
    let (_, mut claim, _) = mint();
    let ctx = claim.context;
    let p = approved();
    for d in [1u16, 10, 100, 255] {
        let mut receipts = Vec::new();
        for i in 0..=2 * d {
            let mut effect_id = [0; 32];
            effect_id[..2].copy_from_slice(&i.to_be_bytes());
            let parents = if i == 0 {
                vec![]
            } else if i % 2 == 1 {
                vec![(i - 1, 0)]
            } else {
                vec![(i - 1, 0), (i - 1, 1)]
            };
            receipts.push(Receipt {
                effect_id,
                parents,
                evidence: &[8],
            });
            claim.output.event_id = effect_id;
        }
        let mut env = Envelope {
            claim,
            layer: Some(1),
            proof: &[1],
            encrypted_delivery: &[2],
            receipts,
        };
        let bytes = env.encode(ctx, &p).unwrap();
        let decoded = Envelope::decode(&bytes, ctx, &p).unwrap();
        assert_eq!(decoded.receipts.len(), usize::from(1 + 2 * d));
        assert_eq!(
            decoded
                .receipts
                .iter()
                .map(|r| r.parents.len())
                .sum::<usize>(),
            usize::from(3 * d)
        );
        env.receipts[2].parents[1] = (1, 0);
        assert!(env.encode(ctx, &p).is_err());
    }
}
