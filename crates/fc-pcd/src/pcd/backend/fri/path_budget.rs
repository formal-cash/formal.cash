use std::time::Instant;

use p3_circuit::ops::Poseidon2PermCall;
use p3_circuit::StatementExport;
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use p3_koala_bear::default_koalabear_poseidon2_16;
use p3_symmetric::Permutation;

use crate::in_circuit_recursion::{FriChallenge, FriVal, P2_REC_CFG};

use super::{prepared, Certified};

type Digest = [FriChallenge; 2];

/// Measure the independent history/event path slots in the revision 4 geometry.
/// This kernel omits leaf codecs, prefix/fact agreement and recursive verifier tables.
pub(super) fn run() -> Result<(), String> {
    for (stage, history_paths) in [("paths-mint", 1), ("paths-pay", 2), ("paths-merge", 3)] {
        prove_paths(stage, history_paths)?;
    }
    Ok(())
}

fn prove_paths(stage: &str, history_paths: usize) -> Result<(), String> {
    let start = Instant::now();
    let mut builder = prepared::builder();
    let mut public = Vec::new();
    let mut exports = Vec::new();
    let mut statement = Vec::new();
    let permutation = default_koalabear_poseidon2_16();
    for (path, depth) in std::iter::repeat_n(24, history_paths)
        .chain([12])
        .enumerate()
    {
        let mut root = [
            FriChallenge::from_u32(1 + path as u32),
            FriChallenge::from_u32(2 + path as u32),
        ];
        public.extend(root);
        let mut targets = builder.alloc_public_input_array::<2>("leaf digest");
        for level in 0..depth {
            let sibling = [
                FriChallenge::from_u32(10 + level),
                FriChallenge::from_u32(11 + level),
            ];
            public.extend(sibling);
            let sibling_targets = builder.alloc_public_input_array::<2>("path sibling");
            // The fixture uses fixed positions. Both left and right directions occur.
            let (ordered, field_inputs) = if (level as usize + path) % 2 == 0 {
                (
                    [targets, sibling_targets].concat(),
                    [root, sibling].concat(),
                )
            } else {
                (
                    [sibling_targets, targets].concat(),
                    [sibling, root].concat(),
                )
            };
            let (_, outputs) = builder
                .add_poseidon2_perm(&Poseidon2PermCall {
                    config: P2_REC_CFG,
                    new_start: true,
                    merkle_path: false,
                    mmcs_bit: None,
                    mmcs_bit2: None,
                    inputs: ordered.into_iter().map(Some).collect(),
                    out_ctl: vec![true; 2],
                    return_all_outputs: false,
                    absorb_len: 0,
                })
                .map_err(|e| e.to_string())?;
            targets = [
                outputs[0].ok_or("missing digest word")?,
                outputs[1].ok_or("missing digest word")?,
            ];
            let state: [FriVal; 16] =
                std::array::from_fn(|i| field_inputs[i / 4].as_basis_coefficients_slice()[i % 4]);
            let output = permutation.permute(state);
            root = digest(&output[..8])?;
        }
        exports.extend(targets.map(StatementExport::Extension));
        for word in root {
            statement.extend_from_slice(word.as_basis_coefficients_slice());
        }
    }
    let prepared = prepared::prepare_exports(builder, &exports, true)?;
    let preparation = start.elapsed();
    let mut runner = prepared.circuit.runner();
    runner
        .set_public_inputs(&public)
        .map_err(|e| e.to_string())?;
    let start = Instant::now();
    let traces = runner.run().map_err(|e| e.to_string())?;
    let proof = prepared.prover.prove(&traces).map_err(|e| e.to_string())?;
    let proof = Certified::<()>::checked(
        proof,
        prepared.prover.verifier(),
        statement,
        preparation,
        start.elapsed(),
    )?;
    proof.report(stage, 0);
    let compressions = history_paths * 24 + 12;
    println!("stage={stage} history_paths={history_paths} event_paths=1 compressions={compressions} legacy_active_rows={}", compressions * 29);
    Ok(())
}

fn digest(words: &[FriVal]) -> Result<Digest, String> {
    Ok([
        FriChallenge::from_basis_coefficients_slice(&words[..4]).ok_or("wrong digest encoding")?,
        FriChallenge::from_basis_coefficients_slice(&words[4..]).ok_or("wrong digest encoding")?,
    ])
}
