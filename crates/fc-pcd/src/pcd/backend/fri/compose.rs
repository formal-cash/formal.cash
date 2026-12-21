use std::time::Instant;

use fc_boundary::pcd::{NoteClaim, PairClaim};
use p3_circuit::{CircuitBuilder, ExprId, NonPrimitiveOpId};
use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_lookup::logup::LogUpGadget;
use p3_recursion::backend::transcript::replay_trusted_batch_layer_transcript;
use p3_recursion::verifier::trusted_batch_tables;
use p3_recursion::{verify_batch_circuit, FriRecursionConfig};

use crate::in_circuit_recursion::{
    allocate_fri_batch_with_pins, constrain_equal, pack_fri_batch, FriBatchInputs, FriChallenge,
    FriPreprocessingPin, FriStarkConfig, FriVal, RecursionFriPolicy, P2_REC_CFG,
};

use super::monetary::{
    ClaimStatement, ColdProfile, MonetaryNote, MonetaryPair, MonetarySplitStep, MonetaryStep,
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
    preprocessing_pins: Option<Vec<FriPreprocessingPin>>,
}

impl<'a> Allocated<'a> {
    fn allocate(
        builder: &mut CircuitBuilder<FriChallenge>,
        input: Input<'a>,
    ) -> Result<Self, String> {
        let tables =
            trusted_batch_tables::<_, 4>(input.verifier, input.claim).map_err(|e| e.to_string())?;
        let statement_table = input
            .verifier
            .statement_layout()
            .table_instance()
            .ok_or("child has no Statement table")?;
        let common = input.verifier.common_data();
        let mut preprocessing_pins = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT")
            .is_some()
            .then(Vec::new);
        let targets = allocate_fri_batch_with_pins(
            builder,
            &input.proof.proof,
            &tables.public_values,
            common,
            preprocessing_pins.as_mut(),
        )?;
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
            preprocessing_pins,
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

enum Composition<'a> {
    Link(usize),
    Split { width: usize, slot: usize },
    CounterPair,
    NativePair,
    MonetaryPair,
    DigestPair(&'a PairClaim),
}

pub(super) fn advance(
    parent: Input<'_>,
    step: &Certified<Step>,
) -> Result<Certified<Note>, String> {
    compose(
        parent,
        step.input(),
        WIDTH,
        Composition::Link(WIDTH),
        prepared::POLICY,
    )
}

// FCQ2 places the event ID at an odd byte offset and the slot directly
// after it. Compare the bytes lexicographically, independent of witness
// values. Each strictly more significant differing bit overrides the result.
fn ordered_native_ids(
    builder: &mut CircuitBuilder<FriChallenge>,
    left: &[ExprId],
    right: &[ExprId],
) -> Result<(), String> {
    use fc_boundary::pcd::v2::NoteClaim as Q;
    let mut bits = |words: &[ExprId]| -> Result<Vec<ExprId>, String> {
        let mut out = Vec::new();
        for &w in &words[Q::EVENT.start / 2..=Q::SLOT / 2] {
            out.extend(
                builder
                    .decompose_to_bits::<FriVal>(w, 16)
                    .map_err(|e| e.to_string())?,
            );
        }
        Ok(out)
    };
    let a = bits(left)?;
    let b = bits(right)?;
    let one = builder.define_const(FriChallenge::ONE);
    let mut less = ExprId::ZERO;
    for byte in (Q::EVENT.start..=Q::SLOT).rev() {
        let base = (byte - 2 * (Q::EVENT.start / 2)) * 8;
        for i in base..base + 8 {
            let delta = builder.sub(a[i], b[i]);
            let different = builder.mul(delta, delta);
            let change = builder.sub(b[i], less);
            less = builder.mul_add(different, change, less);
        }
    }
    constrain_equal(builder, less, one);
    Ok(())
}

pub(super) fn native_pair(
    left: Input<'_>,
    right: Input<'_>,
) -> Result<Certified<super::native::OrderedPair>, String> {
    compose(
        left,
        right,
        fc_boundary::pcd::v2::NoteClaim::WORDS,
        Composition::NativePair,
        prepared::POLICY,
    )
}

pub(super) fn native_projection(
    parent: Input<'_>,
    step: Input<'_>,
    slot: usize,
) -> Result<Certified<super::native::Continuation>, String> {
    if slot > 1 {
        return Err("invalid native Split slot".into());
    }
    let width = fc_boundary::pcd::v2::NoteClaim::WORDS;
    compose(
        parent,
        step,
        width,
        Composition::Split { width, slot },
        prepared::POLICY,
    )
}

pub(super) fn native_merge(
    pair: &Certified<super::native::OrderedPair>,
    step: Input<'_>,
) -> Result<Certified<super::native::Continuation>, String> {
    let width = fc_boundary::pcd::v2::NoteClaim::WORDS;
    compose(
        pair.input(),
        step,
        2 * width,
        Composition::Link(width),
        prepared::POLICY,
    )
}

pub(super) fn native_advance(
    parent: Input<'_>,
    step: Input<'_>,
) -> Result<Certified<super::native::Continuation>, String> {
    let width = fc_boundary::pcd::v2::NoteClaim::WORDS;
    compose(
        parent,
        step,
        width,
        Composition::Link(width),
        prepared::POLICY,
    )
}

pub(super) fn monetary_advance(
    parent: Input<'_>,
    step: &Certified<MonetaryStep>,
) -> Result<Certified<MonetaryNote>, String> {
    monetary_advance_with_statement(parent, step, ClaimStatement::Full)
}

pub(super) fn monetary_advance_with_statement(
    parent: Input<'_>,
    step: &Certified<MonetaryStep>,
    profile: impl Into<ColdProfile>,
) -> Result<Certified<MonetaryNote>, String> {
    let profile = profile.into();
    let width = profile.statement.width();
    compose(
        parent,
        step.input(),
        width,
        Composition::Link(width),
        profile.fri,
    )
}

pub(super) fn monetary_pair(
    left: Input<'_>,
    right: Input<'_>,
    profile: impl Into<ColdProfile>,
    claims: &[NoteClaim],
) -> Result<Certified<MonetaryPair>, String> {
    let profile = profile.into();
    let mode = profile.statement;
    match mode {
        ClaimStatement::Full => compose(
            left,
            right,
            mode.width(),
            Composition::MonetaryPair,
            profile.fri,
        ),
        ClaimStatement::Digest => {
            let ordered = claims.try_into().map_err(|_| "monetary pair arity")?;
            let pair =
                PairClaim::new(ordered).map_err(|_| "monetary pair is not canonically ordered")?;
            compose(
                left,
                right,
                mode.width(),
                Composition::DigestPair(&pair),
                profile.fri,
            )
        }
    }
}

pub(super) fn monetary_split_projection(
    parent: Input<'_>,
    step: &Certified<MonetarySplitStep>,
    profile: impl Into<ColdProfile>,
    slot: usize,
) -> Result<Certified<MonetaryNote>, String> {
    if slot >= 2 {
        return Err("invalid Split projection".into());
    }
    let profile = profile.into();
    let width = profile.statement.width();
    compose(
        parent,
        step.input(),
        width,
        Composition::Split { width, slot },
        profile.fri,
    )
}

pub(super) fn monetary_merge(
    pair: &Certified<MonetaryPair>,
    step: &Certified<MonetaryStep>,
    profile: impl Into<ColdProfile>,
) -> Result<Certified<MonetaryNote>, String> {
    let profile = profile.into();
    let width = profile.statement.width();
    compose(
        pair.input(),
        step.input(),
        2 * width,
        Composition::Link(width),
        profile.fri,
    )
}

pub(super) fn pair(
    left: &Certified<Note>,
    right: &Certified<Note>,
) -> Result<Certified<Pair>, String> {
    compose(
        left.input(),
        right.input(),
        WIDTH,
        Composition::CounterPair,
        prepared::POLICY,
    )
}

pub(super) fn merge(
    pair: &Certified<Pair>,
    step: &Certified<Step>,
) -> Result<Certified<Note>, String> {
    compose(
        pair.input(),
        step.input(),
        WIDTH * 2,
        Composition::Link(WIDTH),
        prepared::POLICY,
    )
}

fn pin_ordered_pair(
    builder: &mut CircuitBuilder<FriChallenge>,
    left: Input<'_>,
    right: Input<'_>,
    left_targets: &[ExprId],
    right_targets: &[ExprId],
) -> Result<(), String> {
    let decode = |words: &[FriVal]| {
        let mut bytes = Vec::with_capacity(NoteClaim::LEN);
        for word in words {
            bytes.extend(
                u16::try_from(word.as_canonical_u32())
                    .map_err(|_| "noncanonical monetary claim word")?
                    .to_le_bytes(),
            );
        }
        NoteClaim::decode(&bytes).map_err(|_| "invalid monetary pair claim")
    };
    PairClaim::new([decode(left.claim)?, decode(right.claim)?])
        .map_err(|_| "monetary pair is not canonically ordered")?;
    // Pin the ordered output-ID words to the fixture's locally approved pair.
    // Both complete statements are exported from their verified child targets.
    for (targets, claim) in [(left_targets, left.claim), (right_targets, right.claim)] {
        for (&target, &word) in targets[35..52].iter().zip(&claim[35..52]) {
            let constant = builder.define_const(FriChallenge::from(word));
            link_equal(builder, target, constant);
        }
    }
    Ok(())
}

fn link_equal(
    builder: &mut CircuitBuilder<FriChallenge>,
    left: ExprId,
    right: ExprId,
) -> [ExprId; 3] {
    let difference = builder.sub(left, right);
    let negative = builder.sub(ExprId::ZERO, left);
    let zero = builder.add(left, negative);
    builder.connect(difference, zero);
    [difference, negative, zero]
}

/// The allocation pass also derives local verifier identities. Only
/// compose runs witnesses, after verifying both children.
fn compile<'a>(
    left: Input<'a>,
    right: Input<'a>,
    left_width: usize,
    composition: Composition<'_>,
    policy: RecursionFriPolicy,
) -> Result<
    (
        prepared::Prepared,
        Allocated<'a>,
        Allocated<'a>,
        Vec<FriVal>,
    ),
    String,
> {
    let mut builder = prepared::builder();
    let left_child = Allocated::allocate(&mut builder, left)?;
    let right_child = Allocated::allocate(&mut builder, right)?;
    let left_targets = left_child.statement();
    let right_targets = right_child.statement();
    let successor = match composition {
        Composition::Link(width) => Some((width, left_width..left_width + width)),
        Composition::Split { width, slot } => {
            let start = left_width + slot * width;
            Some((2 * width, start..start + width))
        }
        Composition::NativePair
        | Composition::CounterPair
        | Composition::MonetaryPair
        | Composition::DigestPair(_) => None,
    };
    let successor_width = successor.as_ref().map_or(0, |(width, _)| *width);
    if left_targets.len() != left_width || right_targets.len() != left_width + successor_width {
        return Err("child statement widths do not match composition".into());
    }
    let mut audit_links = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT")
        .is_some()
        .then(Vec::new);
    let (exports, claim) = if let Some((_, range)) = &successor {
        for (&parent, &before) in left_targets.iter().zip(right_targets) {
            let sources = link_equal(&mut builder, parent, before);
            if let Some(links) = &mut audit_links {
                links.push(sources);
            }
        }
        (
            right_targets[range.clone()].to_vec(),
            right.claim[range.clone()].to_vec(),
        )
    } else {
        match composition {
            Composition::CounterPair => {
                let left_tag = builder.define_const(FriChallenge::ONE);
                let right_tag = builder.define_const(FriChallenge::from_u8(2));
                constrain_equal(&mut builder, left_targets[0], left_tag);
                constrain_equal(&mut builder, right_targets[0], right_tag);
            }
            Composition::NativePair => {
                ordered_native_ids(&mut builder, left_targets, right_targets)?;
            }
            Composition::MonetaryPair => {
                pin_ordered_pair(&mut builder, left, right, left_targets, right_targets)?;
            }
            Composition::DigestPair(pair) => {
                // Each verified child is bound to its own canonical slot.
                // Digest values have no ordering relationship to output IDs.
                for (targets, claim) in [left_targets, right_targets]
                    .into_iter()
                    .zip(pair.parents())
                {
                    for (&target, word) in targets.iter().zip(ClaimStatement::Digest.words(claim)?)
                    {
                        let constant = builder.define_const(FriChallenge::from(word));
                        link_equal(&mut builder, target, constant);
                    }
                }
            }
            Composition::Link(_) | Composition::Split { .. } => unreachable!(),
        }
        (
            left_targets.iter().chain(right_targets).copied().collect(),
            left.claim.iter().chain(right.claim).copied().collect(),
        )
    };
    let prepared = prepared::prepare_with_policy(builder, &exports, true, policy)?;
    super::constraint_export::capture_children(
        &prepared.prover.verifier(),
        [left.verifier, right.verifier],
    )?;
    if let Some(links) = audit_links {
        super::constraint_export::capture_wiring(
            &prepared.circuit,
            &prepared.prover.verifier(),
            left_targets,
            right_targets,
            &exports,
            &links,
        )?;
    }
    Ok((prepared, left_child, right_child, claim))
}

pub(super) enum Topology {
    Pay,
    Split(usize),
    Pair,
    Merge,
}

pub(super) fn derive(left: Input<'_>, right: Input<'_>, op: Topology) -> Result<Vec<u8>, String> {
    use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};
    let width = fc_boundary::pcd::v2::NoteClaim::WORDS;
    let (n, composition) = match op {
        Topology::Pay => (width, Composition::Link(width)),
        Topology::Split(slot @ 0..=1) => (width, Composition::Split { width, slot }),
        Topology::Split(_) => return Err("bad projection".into()),
        Topology::Pair => (width, Composition::NativePair),
        Topology::Merge => (2 * width, Composition::Link(width)),
    };
    let (compiled, ..) = compile(left, right, n, composition, prepared::POLICY)?;
    compiled
        .prover
        .verifier()
        .encode_verifier_artifact(ArtifactLimits::default())
        .map_err(|e| format!("derive verifier: {e:?}"))
}

fn compose<K>(
    left: Input<'_>,
    right: Input<'_>,
    left_width: usize,
    composition: Composition<'_>,
    policy: RecursionFriPolicy,
) -> Result<Certified<K>, String> {
    for child in [left, right] {
        child
            .verifier
            .verify(child.proof, child.claim)
            .map_err(|e| e.to_string())?;
    }
    let start = Instant::now();
    let (prepared, left_child, right_child, claim) =
        compile(left, right, left_width, composition, policy)?;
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
    // The runner owns copies of the packed inputs. The loop consumes the two
    // allocations and transfers only the operation data needed by the runner.
    drop((public, private));
    for (slot, child) in [left_child, right_child].into_iter().enumerate() {
        let input = child.input;
        let transcript =
            replay_trusted_batch_layer_transcript::<_, 4>(input.verifier, input.proof, input.claim)
                .map_err(|e| e.to_string())?;
        super::opening_export::capture(
            &prepared.prover.verifier(),
            slot,
            input.verifier,
            input.proof,
            &child.targets,
            &transcript,
        )?;
        if let Some(pins) = &child.preprocessing_pins {
            super::opening_export::capture_preprocessing(
                &prepared.circuit,
                &prepared.prover.verifier(),
                slot,
                input.verifier,
                pins,
            )?;
        }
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
    // run() consumes the runner. Proving uses the prepared relation and traces.
    drop(prepared.circuit);
    let proof = prepared::prove(&prepared.prover, &traces)?;
    drop(traces);
    let verifier = prepared.prover.verifier();
    drop(prepared.prover);
    Certified::checked(proof, verifier, claim, preparation, start.elapsed())
}

#[test]
fn native_pair_constrains_event_then_slot() {
    use fc_boundary::pcd::v2::NoteClaim as Q;
    let mut builder = prepared::builder();
    let inputs: Vec<_> = (0..2 * Q::WORDS)
        .map(|_| builder.alloc_private_input("packed FCQ2"))
        .collect();
    let (left, right) = inputs.split_at(Q::WORDS);
    ordered_native_ids(&mut builder, left, right).unwrap();
    let circuit = builder.build().unwrap();
    let accepts = |a: [u8; 2 * Q::WORDS], b: [u8; 2 * Q::WORDS]| {
        let values: Vec<_> = [a, b]
            .iter()
            .flat_map(|bytes| bytes.as_chunks::<2>().0)
            .map(|&word| FriChallenge::from_u16(u16::from_le_bytes(word)))
            .collect();
        let mut runner = circuit.runner();
        runner.set_private_inputs(&values).unwrap();
        runner.run().is_ok()
    };
    let mut left = [0; 2 * Q::WORDS];
    let mut right = left;
    left[Q::EVENT.start - 1] = 255;
    assert!(!accepts(left, right));
    right[Q::SLOT] = 1;
    assert!(accepts(left, right));
    assert!(!accepts(right, left));
    left[Q::EVENT.end - 1] = 255;
    assert!(!accepts(left, right));
    right[Q::EVENT.start] = 1;
    assert!(accepts(left, right));
    assert!(!accepts(right, left));
}
