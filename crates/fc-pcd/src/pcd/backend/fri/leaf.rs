use std::time::Instant;

use p3_circuit::{CircuitBuilder, ExprId};
use p3_field::PrimeCharacteristicRing;

use crate::in_circuit_recursion::{constrain_equal, FriChallenge, FriVal};

use super::{prepared, Certified, Note, Step, WIDTH};

#[derive(Clone, Copy)]
pub(super) enum Action {
    Mint,
    Pay,
    SplitLeft,
    SplitRight,
    Merge,
}

pub(super) fn prove_note() -> Result<Certified<Note>, String> {
    prove(Action::Mint, &[0, 100, 0])
}

pub(super) fn prove_step(action: Action, words: &[u32]) -> Result<Certified<Step>, String> {
    prove(action, words)
}

fn prove<K>(action: Action, words: &[u32]) -> Result<Certified<K>, String> {
    let start = Instant::now();
    let mut builder = prepared::builder();
    let statement_width = match action {
        Action::Mint => WIDTH,
        Action::Merge => WIDTH * 3,
        _ => WIDTH * 2,
    };
    if words.len() != statement_width {
        return Err("wrong step statement width".into());
    }
    let targets = builder.alloc_public_inputs(statement_width, "counter fixture statement");
    match action {
        Action::Mint => {
            for (&target, value) in targets.iter().zip([0, 100, 0]) {
                constant(&mut builder, target, value);
            }
        }
        Action::Pay => {
            for i in 0..2 {
                constrain_equal(&mut builder, targets[i], targets[WIDTH + i]);
            }
            let one = builder.define_const(FriChallenge::ONE);
            let next = builder.add(targets[2], one);
            constrain_equal(&mut builder, targets[WIDTH + 2], next);
        }
        Action::SplitLeft | Action::SplitRight => {
            let output = match action {
                Action::SplitLeft => [1, 60, 0],
                Action::SplitRight => [2, 40, 0],
                _ => unreachable!(),
            };
            for (&target, value) in targets.iter().zip([0, 100, 0].into_iter().chain(output)) {
                constant(&mut builder, target, value);
            }
        }
        Action::Merge => {
            // This provisional fixture has one registered ordered pair of branches.
            constant(&mut builder, targets[0], 1);
            constant(&mut builder, targets[WIDTH], 2);
            constant(&mut builder, targets[2], 1);
            constant(&mut builder, targets[WIDTH + 2], 2);
            constant(&mut builder, targets[2 * WIDTH], 3);
            let total = builder.add(targets[1], targets[WIDTH + 1]);
            constrain_equal(&mut builder, targets[2 * WIDTH + 1], total);
            let one = builder.define_const(FriChallenge::ONE);
            let next = builder.add(targets[WIDTH + 2], one);
            constrain_equal(&mut builder, targets[2 * WIDTH + 2], next);
        }
    }
    let prepared = prepared::prepare(builder, &targets, false)?;
    let preparation = start.elapsed();
    let claim = words
        .iter()
        .copied()
        .map(FriVal::from_u32)
        .collect::<Vec<_>>();
    let public = claim
        .iter()
        .copied()
        .map(FriChallenge::from)
        .collect::<Vec<_>>();
    let mut runner = prepared.circuit.runner();
    runner
        .set_public_inputs(&public)
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    let traces = runner.run().map_err(|e| e.to_string())?;
    let proof = prepared.prover.prove(&traces).map_err(|e| e.to_string())?;
    Certified::checked(
        proof,
        prepared.prover.verifier(),
        claim,
        preparation,
        start.elapsed(),
    )
}

fn constant(builder: &mut CircuitBuilder<FriChallenge>, target: ExprId, value: u32) {
    let expected = builder.define_const(FriChallenge::from_u32(value));
    constrain_equal(builder, target, expected);
}
