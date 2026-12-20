use std::time::Instant;

use p3_circuit::{CircuitBuilder, ExprId, NonPrimitiveOpId};
use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_field::PrimeCharacteristicRing;
use p3_lookup::logup::LogUpGadget;
use p3_recursion::backend::transcript::replay_trusted_batch_layer_transcript;
use p3_recursion::verifier::trusted_batch_tables;
use p3_recursion::{verify_batch_circuit, FriRecursionConfig};

use crate::in_circuit_recursion::{
    allocate_fri_batch, constrain_equal, pack_fri_batch, FriBatchInputs, FriChallenge,
    FriStarkConfig, FriVal, P2_REC_CFG,
};

use super::{prepared, Certified, Note, Pair, Step, WIDTH};

#[derive(Clone, Copy)]
pub(super) struct Input<'a> {
    pub proof: &'a BatchStarkProof<FriStarkConfig>,
    pub verifier: &'a CircuitVerifier<FriStarkConfig>,
    pub claim: &'a [FriVal],
}

struct Allocated<'a> {
    input: Input<'a>,
    targets: FriBatchInputs,
    operation_ids: Vec<NonPrimitiveOpId>,
    values: Vec<Vec<FriVal>>,
    statement_table: usize,
}

impl<'a> Allocated<'a> {
    fn new(builder: &mut CircuitBuilder<FriChallenge>, input: Input<'a>) -> Result<Self, String> {
        input
            .verifier
            .verify(input.proof, input.claim)
            .map_err(|e| e.to_string())?;
        let tables =
            trusted_batch_tables::<_, 4>(input.verifier, input.claim).map_err(|e| e.to_string())?;
        let statement_table = input
            .verifier
            .statement_layout()
            .table_instance()
            .ok_or("child has no Statement table")?;
        let common = input.verifier.common_data();
        let targets =
            allocate_fri_batch(builder, &input.proof.proof, &tables.public_values, common)?;
        let config = input.verifier.config();
        let operation_ids = verify_batch_circuit::<_, _, _, _, _, _, _, 16, 8>(
            config,
            &tables.airs,
            builder,
            &targets.proof_targets,
            &targets.air_public_targets,
            config.pcs_verifier_params(),
            &targets.common_data,
            &LogUpGadget,
            P2_REC_CFG,
        )
        .map_err(|e| format!("compile child FRI verifier: {e:?}"))?;
        Ok(Self {
            input,
            targets,
            operation_ids,
            values: tables.public_values,
            statement_table,
        })
    }

    fn statement(&self) -> &[ExprId] {
        &self.targets.air_public_targets[self.statement_table]
    }

    fn pack(&self) -> Result<(Vec<FriChallenge>, Vec<FriChallenge>), String> {
        pack_fri_batch(
            &self.targets,
            &self.input.proof.proof,
            &self.values,
            self.input.verifier.common_data(),
        )
    }
}

pub(super) fn advance(
    parent: Input<'_>,
    step: &Certified<Step>,
) -> Result<Certified<Note>, String> {
    compose(parent, step.input(), WIDTH, Some(WIDTH))
}

pub(super) fn pair(
    left: &Certified<Note>,
    right: &Certified<Note>,
) -> Result<Certified<Pair>, String> {
    compose(left.input(), right.input(), WIDTH, None)
}

pub(super) fn merge(
    pair: &Certified<Pair>,
    step: &Certified<Step>,
) -> Result<Certified<Note>, String> {
    compose(pair.input(), step.input(), WIDTH * 2, Some(WIDTH))
}

fn compose<K>(
    left: Input<'_>,
    right: Input<'_>,
    left_width: usize,
    successor_width: Option<usize>,
) -> Result<Certified<K>, String> {
    let start = Instant::now();
    let mut builder = prepared::builder();
    let left_child = Allocated::new(&mut builder, left)?;
    let right_child = Allocated::new(&mut builder, right)?;
    let left_targets = left_child.statement();
    let right_targets = right_child.statement();
    if left_targets.len() != left_width
        || right_targets.len() != left_width + successor_width.unwrap_or_default()
    {
        return Err("child statement widths do not match composition".into());
    }
    let (exports, claim) = if successor_width.is_some() {
        for (&parent, &before) in left_targets.iter().zip(right_targets) {
            constrain_equal(&mut builder, parent, before);
        }
        (
            right_targets[left_width..].to_vec(),
            right.claim[left_width..].to_vec(),
        )
    } else {
        // The fixture's two distinct output identities are their fixed branch tags.
        let left_tag = builder.define_const(FriChallenge::ONE);
        let right_tag = builder.define_const(FriChallenge::from_u8(2));
        constrain_equal(&mut builder, left_targets[0], left_tag);
        constrain_equal(&mut builder, right_targets[0], right_tag);
        (
            left_targets.iter().chain(right_targets).copied().collect(),
            left.claim.iter().chain(right.claim).copied().collect(),
        )
    };
    let prepared = prepared::prepare(builder, &exports, true)?;
    let preparation = start.elapsed();
    let start = Instant::now();
    let (mut public, mut private) = left_child.pack()?;
    let (right_public, right_private) = right_child.pack()?;
    public.extend(right_public);
    private.extend(right_private);
    let mut runner = prepared.circuit.runner();
    runner
        .set_public_inputs(&public)
        .map_err(|e| e.to_string())?;
    runner
        .set_private_inputs(&private)
        .map_err(|e| e.to_string())?;
    for child in [left_child, right_child] {
        let input = child.input;
        let transcript =
            replay_trusted_batch_layer_transcript::<_, 4>(input.verifier, input.proof, input.claim)
                .map_err(|e| e.to_string())?;
        FriStarkConfig::set_fri_private_data(
            input.verifier.config(),
            &mut runner,
            &child.operation_ids,
            &input.proof.proof.opening_proof,
            transcript,
        )
        .map_err(|e| format!("restore FRI openings: {e}"))?;
    }
    let traces = runner
        .run()
        .map_err(|e| format!("run linked circuit: {e}"))?;
    let proof = prepared.prover.prove(&traces).map_err(|e| e.to_string())?;
    Certified::checked(
        proof,
        prepared.prover.verifier(),
        claim,
        preparation,
        start.elapsed(),
    )
}
