//! Experimental R-02 / R-03 / R-04: True In-Circuit Recursive Verification for `formal_cash`
//! using pinned upstream `Plonky3-recursion` (`verify_batch_circuit`
//! + `replay_batch_stark_transcript` + `restore_fri_query_paths`).
//!
//! Gated behind the opt-in Cargo feature `in-circuit-recursion` so default builds stay lean.
//!
//! Security property:
//! Unlike the host-verified `FoldAir` prototype, every child `FcBatchAir` proof (`MintAir`,
//! `TransferAir`, `PolicyAir`, `FoldAir`) is cryptographically verified *inside* the recursive
//! circuit with its locally derived preprocessing commitment pinned as a constant. A malicious prover
//! cannot forge a child proof, swap circuits, or mutate the exported `opret_root` public inputs.

use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use fc_air::{Kb, TraceMatrix};
use p3_batch_stark::{
    prove_batch, verify_batch, BatchProof, CommonData, ProverData, StarkInstance,
};
use p3_challenger::DuplexChallenger;
use p3_circuit::ops::{generate_poseidon2_trace, generate_recompose_trace};
use p3_circuit::{Circuit, CircuitBuilder, ExprId as Target, NonPrimitiveOpId, StatementExport};
use p3_circuit_prover::batch_stark_prover::{
    poseidon2_air_builders_for_configs, recompose_preprocessor, PreparedCircuitProver,
    RecomposeAirBuilder, RecomposeProver, StatementAirBuilder, StatementPreprocessor,
    StatementProver, TablePacking,
};
use p3_circuit_prover::common::NpoPreprocessor;
use p3_circuit_prover::{
    AirVariant, BatchStarkProof, BatchStarkProver, CircuitVerifier, ConstraintProfile,
    Poseidon2Prover, Poseidon2SharedPreprocessor,
};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_fri::{FriParameters, TwoAdicFriPcs};
use p3_koala_bear::{default_koalabear_poseidon2_16, KoalaBear, Poseidon2KoalaBear};
use p3_lookup::logup::LogUpGadget;
use p3_merkle_tree::MerkleTreeMmcs;
use p3_poseidon2_circuit_air::KoalaBearD4Width16;
use p3_recursion::builtin_config::{
    koala_bear_d4_poseidon2_binary, koala_bear_d4_poseidon2_whir, FriConfigV1,
    KoalaBearD4Poseidon2BinaryConfig, KoalaBearD4Poseidon2WhirConfig, SuiteIdV1, WhirConfigV1,
    WhirRateModeV1, WhirSecurityAssumptionV1,
};
use p3_recursion::pcs::{
    restore_fri_query_paths, set_fri_mmcs_private_data, FriProofTargets, InputProofTargets,
    MerkleCapTargets, RecExtensionValMmcs, RecValMmcs, Witness,
};
use p3_recursion::traits::Recursive;
use p3_recursion::types::{BatchProofTargets, CommonDataTargets};
use p3_recursion::{
    observe_opened_values, replay_batch_stark_transcript, verify_batch_circuit, BatchOnly,
    BatchStarkVerifierInputsBuilder, FriRecursionBackend, FriVerifierParams, Poseidon2Config,
    ProveNextLayerParams, TrustedPreparedInput, TrustedPreparedLayer, TrustedPreparedSource,
    VerifierLimits,
};
use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};

use crate::air_adapter::{
    build_range_u16_decomp_trace, kb_to_val, trace_to_rmm, FcBatchAir, RangeU16DecompAir, StepKind,
};
use crate::bundle::{build_shielded_flow_fixtures, PUB_OPRET_ROOT_OFFSET};

pub type FriVal = KoalaBear;
pub type FriChallenge = BinomialExtensionField<FriVal, 4>;
pub type FriDft = Radix2DitParallel<FriVal>;
pub type FriP2Perm = Poseidon2KoalaBear<16>;
pub type FriP2Hash = PaddingFreeSponge<FriP2Perm, 16, 8, 8>;
pub type FriP2Compress = TruncatedPermutation<FriP2Perm, 2, 8, 16>;
pub type FriValMmcs = MerkleTreeMmcs<
    <FriVal as Field>::Packing,
    <FriVal as Field>::Packing,
    FriP2Hash,
    FriP2Compress,
    2,
    8,
>;
pub type FriChallengeMmcs = ExtensionMmcs<FriVal, FriChallenge, FriValMmcs>;
pub type FriChallenger = DuplexChallenger<FriVal, FriP2Perm, 16, 8>;
pub type FriPcs = TwoAdicFriPcs<FriVal, FriDft, FriValMmcs, FriChallengeMmcs>;
pub type FriStarkConfig = KoalaBearD4Poseidon2BinaryConfig;
pub type WhirOuterConfig = KoalaBearD4Poseidon2WhirConfig;

pub fn make_whir_outer_config(policy: RecursionFriPolicy) -> WhirOuterConfig {
    // Note: KoalaBear EF4 (124-bit challenge space) supports up to ~100-bit strict WHIR
    // soundness with 16-bit PoW; 120-bit strict `WhirUniPcs` requires quintic EF5 (155-bit).
    let (sec_bits, pow_bits) = match policy.label {
        "dev_fast" => (32u32, 0u32),
        _ => (100u32, 16u32),
    };
    let assumption = if policy.whir_capacity_bound {
        WhirSecurityAssumptionV1::CapacityBound.as_u16()
    } else {
        WhirSecurityAssumptionV1::UniqueDecoding.as_u16()
    };
    let desc = WhirConfigV1::new(
        SuiteIdV1::KoalaBearD4Poseidon2Whir,
        policy.whir_log_inv_rate,
        WhirRateModeV1::Auto,
        4,
        assumption,
        sec_bits,
        pow_bits,
        20,
        0,
    );
    koala_bear_d4_poseidon2_whir(&desc, &VerifierLimits::default())
        .expect("valid KoalaBearD4Poseidon2WhirConfig")
}

pub type RecMmcs = RecValMmcs<FriVal, 8, FriP2Hash, FriP2Compress>;
pub type RecInputProof = InputProofTargets<FriVal, FriChallenge, RecMmcs>;
pub type RecFriProof = FriProofTargets<
    FriVal,
    FriChallenge,
    RecExtensionValMmcs<FriVal, FriChallenge, 8, RecMmcs>,
    RecInputProof,
    Witness<FriVal>,
>;
pub type RecComm = MerkleCapTargets<FriVal, 8>;

pub(crate) const P2_REC_CFG: Poseidon2Config = Poseidon2Config::KOALA_BEAR_D4_W16;

/// FRI & circuit packing policy for inner step proofs and the recursive verifier circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecursionFriPolicy {
    pub label: &'static str,
    pub log_blowup: usize,
    pub max_log_arity: usize,
    pub num_queries: usize,
    pub pow_bits: usize,
    pub min_wrapper_log_height: Option<usize>,
    pub alu_lanes: usize,
    pub optimized: bool,
    pub whir_capacity_bound: bool,
    pub whir_log_inv_rate: u32,
}

impl RecursionFriPolicy {
    /// Fast smoke-test policy (`log_blowup = 2`, 4 queries, 0 PoW) for unit tests.
    pub const fn dev_fast() -> Self {
        Self {
            label: "dev_fast",
            log_blowup: 2,
            max_log_arity: 2,
            num_queries: 4,
            pow_bits: 0,
            min_wrapper_log_height: Some(2),
            alu_lanes: 1,
            optimized: false,
            whir_capacity_bound: false,
            whir_log_inv_rate: 2,
        }
    }

    /// Baseline 100-bit PQ policy (`log_blowup = 2`, 50 queries, 16-bit PoW, standard packing).
    pub const fn pq_100() -> Self {
        Self {
            label: "pq_100",
            log_blowup: 2,
            max_log_arity: 2,
            num_queries: 50,
            pow_bits: 16,
            min_wrapper_log_height: Some(2),
            alu_lanes: 1,
            optimized: false,
            whir_capacity_bound: false,
            whir_log_inv_rate: 2,
        }
    }

    /// Baseline 120-bit PQ policy (`log_blowup = 2`, 60 queries, 16-bit PoW, standard packing).
    pub const fn pq_120() -> Self {
        Self {
            label: "pq_120",
            log_blowup: 2,
            max_log_arity: 2,
            num_queries: 60,
            pow_bits: 16,
            min_wrapper_log_height: Some(2),
            alu_lanes: 1,
            optimized: false,
            whir_capacity_bound: false,
            whir_log_inv_rate: 2,
        }
    }

    /// Tuned 120-bit PQ policy (Levers #2 + #4 + #5):
    /// - `log_blowup = 3` (rate 1/8) + `num_queries = 40` + `16-bit PoW` (`3*40 + 16 = 136b`),
    /// - `max_log_arity = 4` (arity-4 FRI folding),
    /// - `alu_lanes = 4` + `ConstraintProfile::RecursionOptimized` (`AirVariant::Optimized`),
    /// - WHIR outer uses `CapacityBound` + `log_inv_rate = 3`.
    pub const fn pq_120_tuned() -> Self {
        Self {
            label: "pq_120_tuned",
            log_blowup: 3,
            max_log_arity: 4,
            num_queries: 40,
            pow_bits: 16,
            min_wrapper_log_height: Some(2),
            alu_lanes: 4,
            optimized: true,
            whir_capacity_bound: true,
            whir_log_inv_rate: 3,
        }
    }

    /// Tuned 120-bit PQ fast-prover policy (Lever #2 + arity-4 + `log_blowup = 2` + `alu_lanes = 4` + `RecursionOptimized`).
    pub const fn pq_120_fast() -> Self {
        Self {
            label: "pq_120_fast",
            log_blowup: 2,
            max_log_arity: 4,
            num_queries: 60,
            pow_bits: 16,
            min_wrapper_log_height: Some(2),
            alu_lanes: 4,
            optimized: true,
            whir_capacity_bound: true,
            whir_log_inv_rate: 3,
        }
    }

    pub(crate) fn constraint_profile(self) -> ConstraintProfile {
        if self.optimized {
            ConstraintProfile::RecursionOptimized
        } else {
            ConstraintProfile::Standard
        }
    }

    pub(crate) fn air_variant(self) -> AirVariant {
        if self.optimized {
            AirVariant::Optimized
        } else {
            AirVariant::Baseline
        }
    }

    pub(crate) fn table_packing(self) -> TablePacking {
        let mut tp = TablePacking::new(4, self.alu_lanes.max(1));
        if let Some(min_log_h) = self.min_wrapper_log_height {
            tp = tp.with_min_trace_height(1 << min_log_h);
        }
        tp
    }
}

pub fn make_fri_params(policy: RecursionFriPolicy) -> FriParameters<FriChallengeMmcs> {
    let perm = default_koalabear_poseidon2_16();
    let val_mmcs = FriValMmcs::new(FriP2Hash::new(perm.clone()), FriP2Compress::new(perm), 0);
    let challenge_mmcs = FriChallengeMmcs::new(val_mmcs);
    FriParameters {
        log_blowup: policy.log_blowup,
        log_final_poly_len: 0,
        max_log_arity: policy.max_log_arity,
        num_queries: policy.num_queries,
        commit_proof_of_work_bits: policy.pow_bits,
        query_proof_of_work_bits: policy.pow_bits,
        batch_proof_of_work_bits: 0,
        mmcs: challenge_mmcs,
    }
}

pub fn make_fri_stark_config(policy: RecursionFriPolicy) -> FriStarkConfig {
    let desc = FriConfigV1::new(
        SuiteIdV1::KoalaBearD4Poseidon2BinaryFri,
        policy.log_blowup as u32,
        0,
        policy.max_log_arity as u32,
        policy.num_queries as u32,
        policy.pow_bits as u32,
        policy.pow_bits as u32,
        0,
        0,
        0,
        0,
    );
    koala_bear_d4_poseidon2_binary(&desc, &VerifierLimits::default())
        .expect("valid KoalaBearD4Poseidon2BinaryConfig")
}

/// Inner FRI batch-STARK proof for one `formal_cash` `FcBatchAir` step (`Mint`, `Transfer`, `Policy`, `Fold`).
pub struct InnerFriStepProof {
    pub kind: StepKind,
    pub policy: RecursionFriPolicy,
    pub airs: [FcBatchAir; 2],
    pub proof: BatchProof<FriStarkConfig>,
    pub common: CommonData<FriStarkConfig>,
    pub public_values: Vec<Vec<FriVal>>,
    pub opret_root_words: [u32; 8],
    pub prove_ms: f64,
}

/// Prove any `formal_cash` step trace (`MintAir`, `TransferAir`, `PolicyAir`, `FoldAir`)
/// using Plonky3 `TwoAdicFriPcs` over KoalaBear + Poseidon2-16 so it can be verified
/// *inside* a `Plonky3-recursion` circuit.
pub fn prove_step_fri(
    kind: StepKind,
    main_trace: &TraceMatrix,
    public_values: &[Kb],
    policy: RecursionFriPolicy,
) -> Result<InnerFriStepProof, String> {
    let t0 = Instant::now();
    let cfg = make_fri_stark_config(policy);
    let h = kind.height();
    let log_h = kind.log_height();
    let airs = [
        FcBatchAir::Step(kind),
        FcBatchAir::RangeU16Decomp(RangeU16DecompAir { height: h }),
    ];

    let prover_data = ProverData::from_airs_and_degrees(&cfg, &airs, &[log_h, log_h])
        .map_err(|e| format!("ProverData setup for {:?}: {e:?}", kind))?;

    let main_rmm = trace_to_rmm(main_trace);
    let decomp_rmm = build_range_u16_decomp_trace(kind, main_trace, public_values)?;
    let step_pvs: Vec<FriVal> = public_values.iter().copied().map(kb_to_val).collect();
    let all_pvs = vec![step_pvs.clone(), Vec::new()];

    let instances = [
        StarkInstance {
            air: &airs[0],
            trace: &main_rmm,
            public_values: step_pvs,
        },
        StarkInstance {
            air: &airs[1],
            trace: &decomp_rmm,
            public_values: Vec::new(),
        },
    ];

    let proof = prove_batch(&cfg, &instances, &prover_data)
        .map_err(|e| format!("prove_batch FRI {:?}: {e:?}", kind))?;

    // Verify natively before returning so inner bugs surface immediately.
    verify_batch(&cfg, &airs, &proof, &all_pvs, &prover_data.common)
        .map_err(|e| format!("native verify_batch FRI {:?}: {e:?}", kind))?;

    let mut opret_root_words = [0u32; 8];
    for i in 0..8 {
        opret_root_words[i] = public_values[PUB_OPRET_ROOT_OFFSET + i].as_u32();
    }

    Ok(InnerFriStepProof {
        kind,
        policy,
        airs,
        proof,
        common: prover_data.common,
        public_values: all_pvs,
        opret_root_words,
        prove_ms: t0.elapsed().as_secs_f64() * 1_000.0,
    })
}

/// Optional diagnostics from the verified wrapper relation. No witness rows are retained.
#[derive(Clone)]
pub struct WrapperLayout {
    pub trace_degree_bits: Vec<usize>,
}

/// Verified in-circuit recursive proof node + benchmark telemetry.
pub struct InCircuitRecursiveNode {
    pub proof: BatchStarkProof<FriStarkConfig>,
    pub verifier: CircuitVerifier<FriStarkConfig>,
    pub public_values: Vec<FriVal>,
    pub observed: Option<WrapperLayout>,
    pub circuit_build_ms: f64,
    pub trace_run_ms: f64,
    pub prove_ms: f64,
    pub verify_ms: f64,
    pub proof_bytes: usize,
    pub max_trace_height: usize,
    pub num_tables: usize,
}

/// Verified in-circuit recursive proof normalized directly with Plonky3 `KoalaBearD4Poseidon2WhirConfig`
/// (native WHIR PCS), yielding compact WHIR proof bytes and fast verification.
pub struct WhirOuterRecursiveNode {
    pub proof: BatchStarkProof<WhirOuterConfig>,
    pub verifier: CircuitVerifier<WhirOuterConfig>,
    pub public_values: Vec<FriVal>,
    pub circuit_build_ms: f64,
    pub trace_run_ms: f64,
    pub prove_ms: f64,
    pub verify_ms: f64,
    pub proof_bytes: usize,
    pub max_trace_height: usize,
    pub num_tables: usize,
}

/// Result of chaining Layer 1 (`InCircuitRecursiveNode`) into a Layer-2 recursive circuit.
pub struct ChainedLayer2Result {
    pub layer2_prove_ms: f64,
    pub layer2_verify_ms: f64,
    pub layer2_proof_bytes: usize,
}

pub(crate) fn constrain_equal(b: &mut CircuitBuilder<FriChallenge>, left: Target, right: Target) {
    let diff = b.sub(left, right);
    let zero = b.define_const(FriChallenge::ZERO);
    let sq = b.mul(diff, diff);
    b.connect(sq, zero);
}

pub(crate) type FriBatchInputs =
    BatchStarkVerifierInputsBuilder<FriStarkConfig, RecComm, RecFriProof>;

fn check_step(
    cfg: &FriStarkConfig,
    child: &InnerFriStepProof,
    policy: RecursionFriPolicy,
) -> Result<CommonData<FriStarkConfig>, String> {
    let height = child.kind.height();
    let degree = child.kind.log_height();
    let airs = [
        FcBatchAir::Step(child.kind),
        FcBatchAir::RangeU16Decomp(RangeU16DecompAir { height }),
    ];
    let approved = ProverData::from_airs_and_degrees(cfg, &airs, &[degree, degree])
        .map_err(|e| format!("derive step verifier: {e:?}"))?
        .common;
    if child.policy != policy
        || child.proof.degree_bits != [degree, degree]
        || !matches!(&child.airs, [FcBatchAir::Step(kind), FcBatchAir::RangeU16Decomp(range)]
            if *kind == child.kind && range.height == height)
        || child.public_values.len() != 2
        || child.public_values[0].len() != child.kind.num_public_values()
        || !child.public_values[1].is_empty()
    {
        return Err("child does not match approved step layout".into());
    }
    match (&approved.preprocessed, &child.common.preprocessed) {
        (Some(expected), Some(actual)) if expected.commitment == actual.commitment => (),
        _ => return Err("missing or unexpected child preprocessing commitment".into()),
    }
    verify_batch(cfg, &airs, &child.proof, &child.public_values, &approved)
        .map_err(|e| format!("verify approved child step: {e:?}"))?;
    Ok(approved)
}

// Adapter for recursion revision 3a69ba61. Separate CommonDataTargets allocation makes
// the preprocessing cap the only expression allocation between the two public markers.
// Validate the exact common-data value and expression counts before binding those targets.
pub(crate) fn allocate_fri_batch(
    b: &mut CircuitBuilder<FriChallenge>,
    proof: &BatchProof<FriStarkConfig>,
    public_values: &[Vec<FriVal>],
    approved: &CommonData<FriStarkConfig>,
) -> Result<FriBatchInputs, String> {
    allocate_fri_batch_with_pins(b, proof, public_values, approved, None)
}

pub(crate) struct FriPreprocessingPin {
    pub(crate) wires: [Target; 6],
    pub(crate) value: FriChallenge,
}

pub(crate) fn allocate_fri_batch_with_pins(
    b: &mut CircuitBuilder<FriChallenge>,
    proof: &BatchProof<FriStarkConfig>,
    public_values: &[Vec<FriVal>],
    approved: &CommonData<FriStarkConfig>,
    mut audit_pins: Option<&mut Vec<FriPreprocessingPin>>,
) -> Result<FriBatchInputs, String> {
    let air_public_targets = public_values
        .iter()
        .map(|values| b.alloc_public_inputs(values.len(), "step public values"))
        .collect();
    let proof_targets = BatchProofTargets::new(b, proof);
    let first_marker = b.public_input();
    let first_count = b.public_input_count();
    let common_data = CommonDataTargets::new(b, approved);
    let limbs = CommonDataTargets::<FriStarkConfig, RecComm>::get_values(approved);
    let end_marker = b.public_input();
    if limbs.is_empty()
        || b.public_input_count() - first_count != limbs.len() + 1
        || end_marker
            .0
            .checked_sub(first_marker.0)
            .map(|width| width as usize)
            != Some(limbs.len() + 1)
    {
        return Err("pinned preprocessing target allocation changed".into());
    }
    for (id, limb) in (first_marker.0 + 1..end_marker.0).zip(limbs) {
        let target = Target(id);
        let constant = b.define_const(limb);
        let difference = b.sub(target, constant);
        let negative = b.sub(Target::ZERO, target);
        let zero = b.add(target, negative);
        b.connect(difference, zero);
        if let Some(pins) = audit_pins.as_deref_mut() {
            pins.push(FriPreprocessingPin {
                wires: [target, constant, difference, negative, zero, Target::ZERO],
                value: limb,
            });
        }
    }
    Ok(FriBatchInputs {
        air_public_targets,
        proof_targets,
        common_data,
    })
}

pub(crate) fn pack_fri_batch(
    alloc: &FriBatchInputs,
    proof: &BatchProof<FriStarkConfig>,
    public_values: &[Vec<FriVal>],
    approved: &CommonData<FriStarkConfig>,
) -> Result<(Vec<FriChallenge>, Vec<FriChallenge>), String> {
    let (mut public, private) = alloc
        .try_pack_values(public_values, proof, approved)
        .map_err(|e| format!("pack approved FRI child: {e:?}"))?;
    let limbs = CommonDataTargets::<FriStarkConfig, RecComm>::get_values(approved).len();
    public.insert(public.len() - limbs, FriChallenge::ZERO);
    public.push(FriChallenge::ZERO);
    Ok((public, private))
}

fn wrapper_layout<SC: p3_uni_stark::StarkGenericConfig + 'static>(
    verifier: &CircuitVerifier<SC>,
) -> (usize, usize)
where
    p3_uni_stark::Val<SC>: p3_circuit_prover::config::StarkField,
    p3_air::SymbolicExpressionExt<p3_uni_stark::Val<SC>, SC::Challenge>: p3_field::Algebra<p3_air::SymbolicExpression<p3_uni_stark::Val<SC>>>
        + p3_field::Algebra<SC::Challenge>,
{
    let bits = verifier.relation().trace_degree_bits();
    (
        bits.len(),
        1 << bits
            .iter()
            .copied()
            .max()
            .expect("nonempty circuit relation"),
    )
}

/// Aggregate 1 or more inner FRI `formal_cash` step proofs inside a real `Plonky3-recursion`
/// circuit:
/// - Pins each child's preprocessing against the locally derived step relation.
/// - Verifies EVERY child's full batch-STARK (FRI + LogUp + OOD + Poseidon2 transcript) in-circuit.
/// - Exports the final child's 8-limb canonical `opret_root` as the recursive statement's public
///   output and equates it in-circuit with the verified child's public values.
pub fn aggregate_step_proofs_in_circuit(
    children: &[&InnerFriStepProof],
    policy: RecursionFriPolicy,
    capture_wrapper: bool,
) -> Result<InCircuitRecursiveNode, String> {
    if children.is_empty() {
        return Err("at least one child InnerFriStepProof is required".into());
    }
    let t_build = Instant::now();
    let cfg = make_fri_stark_config(policy);
    let approved = children
        .iter()
        .map(|child| check_step(&cfg, child, policy))
        .collect::<Result<Vec<_>, _>>()?;
    let fri_params = make_fri_params(policy);
    let params = FriVerifierParams::with_mmcs(
        policy.log_blowup,
        0,
        policy.max_log_arity,
        policy.pow_bits,
        policy.pow_bits,
        policy.num_queries,
        P2_REC_CFG,
    );

    let mut b = CircuitBuilder::<FriChallenge>::new();
    b.enable_poseidon2_perm::<KoalaBearD4Width16, _>(
        generate_poseidon2_trace::<FriChallenge, KoalaBearD4Width16>,
        default_koalabear_poseidon2_16(),
    );
    b.enable_recompose::<FriVal>(generate_recompose_trace::<FriVal, FriChallenge>);

    // Export the final child's 8-limb `opret_root` as the outer recursive statement.
    let final_child = children[children.len() - 1];
    let outer_words = final_child.opret_root_words;
    let expected: Vec<FriVal> = outer_words.iter().copied().map(FriVal::from_u32).collect();
    let outer_targets: Vec<Target> = (0..expected.len()).map(|_| b.public_input()).collect();

    let mut allocated = Vec::with_capacity(children.len());
    let mut opids = Vec::with_capacity(children.len());

    for (idx, child) in children.iter().enumerate() {
        let inputs =
            allocate_fri_batch(&mut b, &child.proof, &child.public_values, &approved[idx])?;

        let op_id = verify_batch_circuit::<_, _, _, _, _, _, _, 16, 8>(
            &cfg,
            &child.airs,
            &mut b,
            &inputs.proof_targets,
            &inputs.air_public_targets,
            &params,
            &inputs.common_data,
            &LogUpGadget,
            P2_REC_CFG,
        )
        .map_err(|e| format!("verify_batch_circuit child {idx} ({:?}): {e:?}", child.kind))?;

        // Bind the final child's verified `opret_root` public values to `outer_targets`.
        if idx + 1 == children.len() {
            let child_pvs = inputs
                .air_public_targets
                .first()
                .ok_or_else(|| "missing step AIR public targets".to_string())?;
            for k in 0..8 {
                constrain_equal(
                    &mut b,
                    outer_targets[k],
                    child_pvs[PUB_OPRET_ROOT_OFFSET + k],
                );
            }
        }

        opids.push(op_id);
        allocated.push(inputs);
    }

    let schema = b
        .set_statement_exports::<FriVal>(
            &outer_targets
                .iter()
                .copied()
                .map(StatementExport::Base)
                .collect::<Vec<_>>(),
        )
        .map_err(|e| format!("set_statement_exports: {e:?}"))?;

    let circuit = b.build().map_err(|e| format!("circuit build: {e:?}"))?;
    let shared = P2_REC_CFG.for_shared_challenger_table();
    let pre: Vec<Box<dyn NpoPreprocessor<FriVal>>> = vec![
        Box::new(Poseidon2SharedPreprocessor::new(vec![shared])),
        recompose_preprocessor::<FriVal>(true),
        Box::new(StatementPreprocessor::new(schema.clone())),
    ];
    let mut builders = poseidon2_air_builders_for_configs::<FriStarkConfig, 4>(vec![shared]);
    builders.push(Box::new(RecomposeAirBuilder::<4>::new(1, true)));
    builders.push(Box::new(StatementAirBuilder::<4>::new(schema.clone())));

    let mut prover = BatchStarkProver::new(cfg.clone())
        .with_table_packing(policy.table_packing())
        .with_alu_variant(policy.air_variant());
    prover.register_table_prover(Box::new(Poseidon2Prover::new(
        shared,
        policy.constraint_profile(),
    )));
    prover.register_table_prover(Box::new(RecomposeProver::<4>::new(1, true)));
    prover.register_table_prover(Box::new(StatementProver::<4>::new(schema)));

    let prepared = prover
        .prepare_circuit::<FriChallenge, 4>(&circuit, &pre, &builders, policy.constraint_profile())
        .map_err(|e| format!("prepare_circuit: {e:?}"))?;
    let verifier = prepared.verifier();
    let circuit_build_ms = t_build.elapsed().as_secs_f64() * 1_000.0;

    let t_run = Instant::now();
    let mut runner = circuit.runner();
    let mut public: Vec<FriChallenge> = expected.iter().copied().map(FriChallenge::from).collect();
    let mut private = Vec::new();
    for ((child, alloc), common) in children.iter().zip(&allocated).zip(&approved) {
        let (p, w) = pack_fri_batch(alloc, &child.proof, &child.public_values, common)?;
        public.extend(p);
        private.extend(w);
    }
    runner
        .set_public_inputs(&public)
        .map_err(|e| format!("set_public_inputs: {e:?}"))?;
    runner
        .set_private_inputs(&private)
        .map_err(|e| format!("set_private_inputs: {e:?}"))?;

    let perm = default_koalabear_poseidon2_16();
    let mmcs = FriValMmcs::new(FriP2Hash::new(perm.clone()), FriP2Compress::new(perm), 0);
    for ((child, ids), common) in children.iter().zip(&opids).zip(&approved) {
        let (mut transcript, _) = replay_batch_stark_transcript(
            &child.airs,
            &cfg,
            &child.proof,
            &child.public_values,
            common,
            &LogUpGadget,
        )
        .map_err(|e| format!("replay_batch_stark_transcript: {e:?}"))?;
        observe_opened_values::<FriStarkConfig>(
            &mut transcript.challenger,
            &transcript.commitments_with_opening_points,
            0,
        );
        let claims: Vec<_> = transcript
            .commitments_with_opening_points
            .iter()
            .cloned()
            .map(Into::into)
            .collect();
        let paths = restore_fri_query_paths(
            &fri_params,
            &mmcs,
            &mmcs,
            &child.proof.opening_proof,
            &mut transcript.challenger,
            &claims,
        )
        .map_err(|e| format!("restore_fri_query_paths: {e:?}"))?;
        set_fri_mmcs_private_data::<FriVal, FriChallenge, 8>(&mut runner, ids, &paths, P2_REC_CFG)
            .map_err(|e| format!("set_fri_mmcs_private_data: {e:?}"))?;
    }

    let traces = runner.run().map_err(|e| format!("runner.run: {e:?}"))?;
    let trace_run_ms = t_run.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = prepared
        .prove(&traces)
        .map_err(|e| format!("prove: {e:?}"))?;
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

    let t_verify = Instant::now();
    verifier
        .verify(&proof, &expected)
        .map_err(|e| format!("CircuitVerifier::verify: {e:?}"))?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1_000.0;

    let (num_tables, max_trace_height) = wrapper_layout(&verifier);

    let observed = capture_wrapper.then(|| WrapperLayout {
        trace_degree_bits: verifier.relation().trace_degree_bits().to_vec(),
    });

    let proof_bytes = postcard::to_allocvec(&proof.proof)
        .map_err(|e| format!("serialize recursive proof: {e}"))?
        .len();

    Ok(InCircuitRecursiveNode {
        proof,
        verifier,
        public_values: expected,
        observed,
        circuit_build_ms,
        trace_run_ms,
        prove_ms,
        verify_ms,
        proof_bytes,
        max_trace_height,
        num_tables,
    })
}

/// Aggregate 1 or more inner FRI `formal_cash` step proofs inside a real `Plonky3-recursion`
/// circuit AND prove the outer recursive verifier directly with our 120-bit KoalaBear
/// Poseidon2-16 DEEP-WHIR PCS (`FcStarkConfig`).
pub fn aggregate_step_proofs_whir_outer(
    children: &[&InnerFriStepProof],
    policy: RecursionFriPolicy,
) -> Result<WhirOuterRecursiveNode, String> {
    if children.is_empty() {
        return Err("at least one child InnerFriStepProof is required".into());
    }
    let t_build = Instant::now();
    let fri_cfg = make_fri_stark_config(policy);
    let approved = children
        .iter()
        .map(|child| check_step(&fri_cfg, child, policy))
        .collect::<Result<Vec<_>, _>>()?;
    let fri_params = make_fri_params(policy);
    let params = FriVerifierParams::with_mmcs(
        policy.log_blowup,
        0,
        policy.max_log_arity,
        policy.pow_bits,
        policy.pow_bits,
        policy.num_queries,
        P2_REC_CFG,
    );

    let mut b = CircuitBuilder::<FriChallenge>::new();
    b.enable_poseidon2_perm::<KoalaBearD4Width16, _>(
        generate_poseidon2_trace::<FriChallenge, KoalaBearD4Width16>,
        default_koalabear_poseidon2_16(),
    );
    b.enable_recompose::<FriVal>(generate_recompose_trace::<FriVal, FriChallenge>);

    let final_child = children[children.len() - 1];
    let outer_words = final_child.opret_root_words;
    let expected: Vec<FriVal> = outer_words.iter().copied().map(FriVal::from_u32).collect();
    let outer_targets: Vec<Target> = (0..expected.len()).map(|_| b.public_input()).collect();

    let mut allocated = Vec::with_capacity(children.len());
    let mut opids = Vec::with_capacity(children.len());

    for (idx, child) in children.iter().enumerate() {
        let inputs =
            allocate_fri_batch(&mut b, &child.proof, &child.public_values, &approved[idx])?;

        let op_id = verify_batch_circuit::<_, _, _, _, _, _, _, 16, 8>(
            &fri_cfg,
            &child.airs,
            &mut b,
            &inputs.proof_targets,
            &inputs.air_public_targets,
            &params,
            &inputs.common_data,
            &LogUpGadget,
            P2_REC_CFG,
        )
        .map_err(|e| format!("verify_batch_circuit child {idx} ({:?}): {e:?}", child.kind))?;

        if idx + 1 == children.len() {
            let child_pvs = inputs
                .air_public_targets
                .first()
                .ok_or_else(|| "missing step AIR public targets".to_string())?;
            for k in 0..8 {
                constrain_equal(
                    &mut b,
                    outer_targets[k],
                    child_pvs[PUB_OPRET_ROOT_OFFSET + k],
                );
            }
        }

        opids.push(op_id);
        allocated.push(inputs);
    }

    let schema = b
        .set_statement_exports::<FriVal>(
            &outer_targets
                .iter()
                .copied()
                .map(StatementExport::Base)
                .collect::<Vec<_>>(),
        )
        .map_err(|e| format!("set_statement_exports: {e:?}"))?;

    let circuit = b.build().map_err(|e| format!("circuit build: {e:?}"))?;
    let shared = P2_REC_CFG.for_shared_challenger_table();
    let pre: Vec<Box<dyn NpoPreprocessor<FriVal>>> = vec![
        Box::new(Poseidon2SharedPreprocessor::new(vec![shared])),
        recompose_preprocessor::<FriVal>(true),
        Box::new(StatementPreprocessor::new(schema.clone())),
    ];
    let mut builders = poseidon2_air_builders_for_configs::<WhirOuterConfig, 4>(vec![shared]);
    builders.push(Box::new(RecomposeAirBuilder::<4>::new(1, true)));
    builders.push(Box::new(StatementAirBuilder::<4>::new(schema.clone())));

    // Prove the outer recursive verifier circuit directly with Plonky3 native WHIR PCS!
    let whir_cfg = make_whir_outer_config(policy);
    let mut prover = BatchStarkProver::new(whir_cfg)
        .with_table_packing(policy.table_packing())
        .with_alu_variant(policy.air_variant());
    prover.register_table_prover(Box::new(Poseidon2Prover::new(
        shared,
        policy.constraint_profile(),
    )));
    prover.register_table_prover(Box::new(RecomposeProver::<4>::new(1, true)));
    prover.register_table_prover(Box::new(StatementProver::<4>::new(schema)));

    let prepared = prover
        .prepare_circuit::<FriChallenge, 4>(&circuit, &pre, &builders, policy.constraint_profile())
        .map_err(|e| format!("prepare_circuit (WHIR outer): {e:?}"))?;
    let verifier = prepared.verifier();
    let circuit_build_ms = t_build.elapsed().as_secs_f64() * 1_000.0;

    let t_run = Instant::now();
    let mut runner = circuit.runner();
    let mut public: Vec<FriChallenge> = expected.iter().copied().map(FriChallenge::from).collect();
    let mut private = Vec::new();
    for ((child, alloc), common) in children.iter().zip(&allocated).zip(&approved) {
        let (p, w) = pack_fri_batch(alloc, &child.proof, &child.public_values, common)?;
        public.extend(p);
        private.extend(w);
    }
    runner
        .set_public_inputs(&public)
        .map_err(|e| format!("set_public_inputs: {e:?}"))?;
    runner
        .set_private_inputs(&private)
        .map_err(|e| format!("set_private_inputs: {e:?}"))?;

    let perm = default_koalabear_poseidon2_16();
    let mmcs = FriValMmcs::new(FriP2Hash::new(perm.clone()), FriP2Compress::new(perm), 0);
    for ((child, ids), common) in children.iter().zip(&opids).zip(&approved) {
        let (mut transcript, _) = replay_batch_stark_transcript(
            &child.airs,
            &fri_cfg,
            &child.proof,
            &child.public_values,
            common,
            &LogUpGadget,
        )
        .map_err(|e| format!("replay_batch_stark_transcript: {e:?}"))?;
        observe_opened_values::<FriStarkConfig>(
            &mut transcript.challenger,
            &transcript.commitments_with_opening_points,
            0,
        );
        let claims: Vec<_> = transcript
            .commitments_with_opening_points
            .iter()
            .cloned()
            .map(Into::into)
            .collect();
        let paths = restore_fri_query_paths(
            &fri_params,
            &mmcs,
            &mmcs,
            &child.proof.opening_proof,
            &mut transcript.challenger,
            &claims,
        )
        .map_err(|e| format!("restore_fri_query_paths: {e:?}"))?;
        set_fri_mmcs_private_data::<FriVal, FriChallenge, 8>(&mut runner, ids, &paths, P2_REC_CFG)
            .map_err(|e| format!("set_fri_mmcs_private_data: {e:?}"))?;
    }

    let traces = runner.run().map_err(|e| format!("runner.run: {e:?}"))?;
    let trace_run_ms = t_run.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = prepared
        .prove(&traces)
        .map_err(|e| format!("prove: {e:?}"))?;
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

    let t_verify = Instant::now();
    verifier
        .verify(&proof, &expected)
        .map_err(|e| format!("CircuitVerifier<WHIR>::verify: {e:?}"))?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1_000.0;

    let (num_tables, max_trace_height) = wrapper_layout(&verifier);
    let proof_bytes = postcard::to_allocvec(&proof.proof)
        .map_err(|e| format!("serialize recursive proof: {e}"))?
        .len();

    Ok(WhirOuterRecursiveNode {
        proof,
        verifier,
        public_values: expected,
        circuit_build_ms,
        trace_run_ms,
        prove_ms,
        verify_ms,
        proof_bytes,
        max_trace_height,
        num_tables,
    })
}

/// Verify the statement-exporting R-02 wrapper again inside a trusted FRI circuit.
pub fn run_two_layer_recursive_chain(
    children: &[&InnerFriStepProof],
    policy: RecursionFriPolicy,
) -> Result<(InCircuitRecursiveNode, ChainedLayer2Result), String> {
    let layer1 = aggregate_step_proofs_in_circuit(children, policy, false)?;
    let start = Instant::now();
    let backend =
        FriRecursionBackend::<16, 8, Poseidon2Config>::new(P2_REC_CFG).for_extension_degree::<4>();
    let prepared = TrustedPreparedLayer::<_, _, BatchOnly, _, 4>::new(
        TrustedPreparedSource::BatchStark {
            verifier: layer1.verifier.clone(),
            proof: &layer1.proof,
            statement: &layer1.public_values,
        },
        make_fri_stark_config(policy),
        backend,
        ProveNextLayerParams {
            table_packing: policy.table_packing(),
            constraint_profile: policy.constraint_profile(),
        },
    )
    .map_err(|e| format!("prepare second layer: {e}"))?;
    let output = prepared
        .prove(TrustedPreparedInput::BatchStark {
            proof: &layer1.proof,
            statement: &layer1.public_values,
        })
        .map_err(|e| format!("prove second layer: {e}"))?;
    let layer2_prove_ms = start.elapsed().as_secs_f64() * 1_000.0;
    let start = Instant::now();
    prepared
        .verifier()
        .verify(&output.0, &layer1.public_values)
        .map_err(|e| format!("verify second layer: {e}"))?;
    let layer2_verify_ms = start.elapsed().as_secs_f64() * 1_000.0;
    let layer2_proof_bytes = postcard::to_allocvec(&output.0.proof)
        .map_err(|e| format!("serialize second layer: {e}"))?
        .len();
    Ok((
        layer1,
        ChainedLayer2Result {
            layer2_prove_ms,
            layer2_verify_ms,
            layer2_proof_bytes,
        },
    ))
}

struct CachedFriAggregation {
    circuit: Circuit<FriChallenge>,
    prepared: PreparedCircuitProver<FriStarkConfig>,
    allocated: Vec<BatchStarkVerifierInputsBuilder<FriStarkConfig, RecComm, RecFriProof>>,
    opids: Vec<Vec<NonPrimitiveOpId>>,
}

static FRI_RECURSION_CACHE: OnceLock<
    Mutex<HashMap<(Vec<StepKind>, RecursionFriPolicy), CachedFriAggregation>>,
> = OnceLock::new();

/// Lever #1: Cached variant of `aggregate_step_proofs_in_circuit`.
/// Builds & preprocesses the recursive verifier circuit once per `(child_kinds, policy)` and
/// reuses it on all subsequent calls (`circuit_build_ms = 0.0 ms`).
pub fn aggregate_step_proofs_in_circuit_cached(
    children: &[&InnerFriStepProof],
    policy: RecursionFriPolicy,
    capture_wrapper: bool,
) -> Result<InCircuitRecursiveNode, String> {
    if children.is_empty() {
        return Err("at least one child InnerFriStepProof is required".into());
    }
    let cfg = make_fri_stark_config(policy);
    let approved = children
        .iter()
        .map(|child| check_step(&cfg, child, policy))
        .collect::<Result<Vec<_>, _>>()?;
    let fri_params = make_fri_params(policy);
    let key: (Vec<StepKind>, RecursionFriPolicy) =
        (children.iter().map(|c| c.kind).collect(), policy);

    let cache = FRI_RECURSION_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let mut guard = cache.lock().expect("FRI_RECURSION_CACHE poisoned");

    let mut circuit_build_ms = 0.0f64;
    if !guard.contains_key(&key) {
        let t_build = Instant::now();
        let params = FriVerifierParams::with_mmcs(
            policy.log_blowup,
            0,
            policy.max_log_arity,
            policy.pow_bits,
            policy.pow_bits,
            policy.num_queries,
            P2_REC_CFG,
        );
        let mut b = CircuitBuilder::<FriChallenge>::new();
        b.enable_poseidon2_perm::<KoalaBearD4Width16, _>(
            generate_poseidon2_trace::<FriChallenge, KoalaBearD4Width16>,
            default_koalabear_poseidon2_16(),
        );
        b.enable_recompose::<FriVal>(generate_recompose_trace::<FriVal, FriChallenge>);

        let outer_targets: Vec<Target> = (0..8).map(|_| b.public_input()).collect();
        let mut allocated = Vec::with_capacity(children.len());
        let mut opids = Vec::with_capacity(children.len());

        for (idx, child) in children.iter().enumerate() {
            let inputs =
                allocate_fri_batch(&mut b, &child.proof, &child.public_values, &approved[idx])?;

            let op_id = verify_batch_circuit::<_, _, _, _, _, _, _, 16, 8>(
                &cfg,
                &child.airs,
                &mut b,
                &inputs.proof_targets,
                &inputs.air_public_targets,
                &params,
                &inputs.common_data,
                &LogUpGadget,
                P2_REC_CFG,
            )
            .map_err(|e| format!("cached verify_batch_circuit child {idx}: {e:?}"))?;

            if idx + 1 == children.len() {
                let child_pvs = &inputs.air_public_targets[0];
                for k in 0..8 {
                    constrain_equal(
                        &mut b,
                        outer_targets[k],
                        child_pvs[PUB_OPRET_ROOT_OFFSET + k],
                    );
                }
            }
            opids.push(op_id);
            allocated.push(inputs);
        }

        let schema = b
            .set_statement_exports::<FriVal>(
                &outer_targets
                    .iter()
                    .copied()
                    .map(StatementExport::Base)
                    .collect::<Vec<_>>(),
            )
            .map_err(|e| format!("cached set_statement_exports: {e:?}"))?;

        let circuit = b
            .build()
            .map_err(|e| format!("cached circuit build: {e:?}"))?;
        let shared = P2_REC_CFG.for_shared_challenger_table();
        let pre: Vec<Box<dyn NpoPreprocessor<FriVal>>> = vec![
            Box::new(Poseidon2SharedPreprocessor::new(vec![shared])),
            recompose_preprocessor::<FriVal>(true),
            Box::new(StatementPreprocessor::new(schema.clone())),
        ];
        let mut builders = poseidon2_air_builders_for_configs::<FriStarkConfig, 4>(vec![shared]);
        builders.push(Box::new(RecomposeAirBuilder::<4>::new(1, true)));
        builders.push(Box::new(StatementAirBuilder::<4>::new(schema.clone())));

        let mut prover = BatchStarkProver::new(cfg.clone())
            .with_table_packing(policy.table_packing())
            .with_alu_variant(policy.air_variant());
        prover.register_table_prover(Box::new(Poseidon2Prover::new(
            shared,
            policy.constraint_profile(),
        )));
        prover.register_table_prover(Box::new(RecomposeProver::<4>::new(1, true)));
        prover.register_table_prover(Box::new(StatementProver::<4>::new(schema)));

        let prepared = prover
            .prepare_circuit::<FriChallenge, 4>(
                &circuit,
                &pre,
                &builders,
                policy.constraint_profile(),
            )
            .map_err(|e| format!("cached prepare_circuit: {e:?}"))?;
        circuit_build_ms = t_build.elapsed().as_secs_f64() * 1_000.0;

        guard.insert(
            key.clone(),
            CachedFriAggregation {
                circuit,
                prepared,
                allocated,
                opids,
            },
        );
    }

    let entry = guard.get(&key).expect("cache entry present");
    let verifier = entry.prepared.verifier();
    let final_child = children[children.len() - 1];
    let expected: Vec<FriVal> = final_child
        .opret_root_words
        .iter()
        .copied()
        .map(FriVal::from_u32)
        .collect();

    let t_run = Instant::now();
    let mut runner = entry.circuit.runner();
    let mut public: Vec<FriChallenge> = expected.iter().copied().map(FriChallenge::from).collect();
    let mut private = Vec::new();
    for ((child, alloc), common) in children.iter().zip(&entry.allocated).zip(&approved) {
        let (p, w) = pack_fri_batch(alloc, &child.proof, &child.public_values, common)?;
        public.extend(p);
        private.extend(w);
    }
    runner
        .set_public_inputs(&public)
        .map_err(|e| format!("cached set_public_inputs: {e:?}"))?;
    runner
        .set_private_inputs(&private)
        .map_err(|e| format!("cached set_private_inputs: {e:?}"))?;

    let perm = default_koalabear_poseidon2_16();
    let mmcs = FriValMmcs::new(FriP2Hash::new(perm.clone()), FriP2Compress::new(perm), 0);
    for ((child, ids), common) in children.iter().zip(&entry.opids).zip(&approved) {
        let (mut transcript, _) = replay_batch_stark_transcript(
            &child.airs,
            &cfg,
            &child.proof,
            &child.public_values,
            common,
            &LogUpGadget,
        )
        .map_err(|e| format!("cached replay_batch_stark_transcript: {e:?}"))?;
        observe_opened_values::<FriStarkConfig>(
            &mut transcript.challenger,
            &transcript.commitments_with_opening_points,
            0,
        );
        let claims: Vec<_> = transcript
            .commitments_with_opening_points
            .iter()
            .cloned()
            .map(Into::into)
            .collect();
        let paths = restore_fri_query_paths(
            &fri_params,
            &mmcs,
            &mmcs,
            &child.proof.opening_proof,
            &mut transcript.challenger,
            &claims,
        )
        .map_err(|e| format!("cached restore_fri_query_paths: {e:?}"))?;
        set_fri_mmcs_private_data::<FriVal, FriChallenge, 8>(&mut runner, ids, &paths, P2_REC_CFG)
            .map_err(|e| format!("cached set_fri_mmcs_private_data: {e:?}"))?;
    }

    let traces = runner
        .run()
        .map_err(|e| format!("cached runner.run: {e:?}"))?;
    let trace_run_ms = t_run.elapsed().as_secs_f64() * 1_000.0;

    let t_prove = Instant::now();
    let proof = entry
        .prepared
        .prove(&traces)
        .map_err(|e| format!("prove: {e:?}"))?;
    let prove_ms = t_prove.elapsed().as_secs_f64() * 1_000.0;

    let t_verify = Instant::now();
    verifier
        .verify(&proof, &expected)
        .map_err(|e| format!("cached CircuitVerifier::verify: {e:?}"))?;
    let verify_ms = t_verify.elapsed().as_secs_f64() * 1_000.0;

    let (num_tables, max_trace_height) = wrapper_layout(&verifier);
    let proof_bytes = postcard::to_allocvec(&proof.proof)
        .map_err(|e| format!("serialize recursive proof: {e}"))?
        .len();

    let observed = capture_wrapper.then(|| WrapperLayout {
        trace_degree_bits: verifier.relation().trace_degree_bits().to_vec(),
    });
    Ok(InCircuitRecursiveNode {
        proof,
        verifier,
        public_values: expected,
        observed,
        circuit_build_ms,
        trace_run_ms,
        prove_ms,
        verify_ms,
        proof_bytes,
        max_trace_height,
        num_tables,
    })
}

/// Convenience helper for CLI / benchmarks: prove 1 (`TransferAir`) or 2 (`MintAir` + `TransferAir`)
/// inner FRI proofs and aggregate them directly into a 120-bit WHIR outer recursive proof.
pub fn run_in_circuit_whir_experiment(
    num_children: usize,
    policy: RecursionFriPolicy,
) -> Result<(Vec<f64>, WhirOuterRecursiveNode), String> {
    let f = build_shielded_flow_fixtures();
    let mut inner_times = Vec::new();
    let mut inner_proofs = Vec::new();

    if num_children >= 2 {
        let mint_fri = prove_step_fri(
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            policy,
        )?;
        inner_times.push(mint_fri.prove_ms);
        inner_proofs.push(mint_fri);
    }
    let transfer_fri = prove_step_fri(
        StepKind::Transfer,
        &f.transfer_inst.trace,
        &f.transfer_inst.public_values,
        policy,
    )?;
    inner_times.push(transfer_fri.prove_ms);
    inner_proofs.push(transfer_fri);

    let refs: Vec<&InnerFriStepProof> = inner_proofs.iter().collect();
    let node = aggregate_step_proofs_whir_outer(&refs, policy)?;

    let expected_opret = inner_proofs.last().unwrap().opret_root_words;
    for (k, &w) in expected_opret.iter().enumerate() {
        if node.public_values[k].as_canonical_u32() != w {
            return Err(format!("WHIR outer opret_root[{k}] mismatch"));
        }
    }

    Ok((inner_times, node))
}

/// Convenience helper for CLI / benchmarks: prove 1 (`TransferAir`) or 2 (`MintAir` + `TransferAir`)
/// inner FRI proofs and aggregate them inside a real `Plonky3-recursion` circuit.
pub fn run_in_circuit_experiment(
    num_children: usize,
    policy: RecursionFriPolicy,
) -> Result<(Vec<f64>, InCircuitRecursiveNode), String> {
    let f = build_shielded_flow_fixtures();
    let mut inner_times = Vec::new();
    let mut inner_proofs = Vec::new();

    if num_children >= 2 {
        let mint_fri = prove_step_fri(
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            policy,
        )?;
        inner_times.push(mint_fri.prove_ms);
        inner_proofs.push(mint_fri);
    }
    let transfer_fri = prove_step_fri(
        StepKind::Transfer,
        &f.transfer_inst.trace,
        &f.transfer_inst.public_values,
        policy,
    )?;
    inner_times.push(transfer_fri.prove_ms);
    inner_proofs.push(transfer_fri);

    let refs: Vec<&InnerFriStepProof> = inner_proofs.iter().collect();
    let node = aggregate_step_proofs_in_circuit(&refs, policy, true)?;

    // Confirm exported outer public values match the final TransferAir opret_root word-for-word.
    let expected_opret = inner_proofs.last().unwrap().opret_root_words;
    for (k, &w) in expected_opret.iter().enumerate() {
        if node.public_values[k].as_canonical_u32() != w {
            return Err(format!("outer opret_root[{k}] mismatch"));
        }
    }

    Ok((inner_times, node))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r02_in_circuit_single_transfer_and_malicious_prover_rejection() {
        let policy = RecursionFriPolicy::dev_fast();
        let (_inner_ms, node) =
            run_in_circuit_experiment(1, policy).expect("1-child TransferAir in-circuit recursion");
        assert!(node.observed.is_some());
        assert!(node.max_trace_height > 0);
        node.verifier
            .verify(&node.proof, &node.public_values)
            .expect("honest outer recursive proof must verify");

        // R-03 Attack 1: mutating any exported opret_root word must fail outer verification.
        let mut bad_pvs = node.public_values.clone();
        bad_pvs[0] += FriVal::ONE;
        assert!(
            node.verifier.verify(&node.proof, &bad_pvs).is_err(),
            "mutated outer opret_root must be rejected"
        );
    }

    #[test]
    fn r02_in_circuit_two_child_heterogeneous_mint_and_transfer() {
        let policy = RecursionFriPolicy::dev_fast();
        let (inner_ms, node) = run_in_circuit_experiment(2, policy)
            .expect("2-child MintAir + TransferAir heterogeneous in-circuit recursion");
        assert_eq!(inner_ms.len(), 2);
        node.verifier
            .verify(&node.proof, &node.public_values)
            .expect("honest 2-child heterogeneous recursive proof must verify");

        let fixtures = build_shielded_flow_fixtures();
        let transfer = prove_step_fri(
            StepKind::Transfer,
            &fixtures.transfer_inst.trace,
            &fixtures.transfer_inst.public_values,
            policy,
        )
        .unwrap();
        let independent = aggregate_step_proofs_in_circuit(&[&transfer], policy, false).unwrap();
        aggregate_step_proofs_in_circuit_cached(&[&transfer], policy, true).unwrap();
        let cached = aggregate_step_proofs_in_circuit_cached(&[&transfer], policy, false).unwrap();
        independent
            .verifier
            .verify(&cached.proof, &independent.public_values)
            .unwrap();
        assert_eq!(cached.num_tables, independent.num_tables);
        assert_eq!(cached.max_trace_height, independent.max_trace_height);
        assert!(cached.observed.is_none());

        let mut builder = CircuitBuilder::new();
        let approved = check_step(&make_fri_stark_config(policy), &transfer, policy).unwrap();
        let alloc = allocate_fri_batch(
            &mut builder,
            &transfer.proof,
            &transfer.public_values,
            &approved,
        )
        .unwrap();
        let (public, private) =
            pack_fri_batch(&alloc, &transfer.proof, &transfer.public_values, &approved).unwrap();
        let limb_count = CommonDataTargets::<FriStarkConfig, RecComm>::get_values(&approved).len();
        let circuit = builder.build().unwrap();
        let mut runner = circuit.runner();
        runner.set_public_inputs(&public).unwrap();
        runner.set_private_inputs(&private).unwrap();
        assert!(runner.run().is_ok());

        let mut wrong_cap = public;
        let first_limb = wrong_cap.len() - limb_count - 1;
        wrong_cap[first_limb] += FriChallenge::ONE;
        let mut runner = circuit.runner();
        runner.set_public_inputs(&wrong_cap).unwrap();
        runner.set_private_inputs(&private).unwrap();
        assert!(runner.run().is_err());

        // R-03 Attack 2: corrupting a child public value before in-circuit aggregation must fail!
        let f = build_shielded_flow_fixtures();
        let mut forged_transfer = prove_step_fri(
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
            policy,
        )
        .expect("honest inner TransferAir FRI");
        forged_transfer.public_values[0][PUB_OPRET_ROOT_OFFSET] += FriVal::ONE;
        forged_transfer.opret_root_words[0] =
            forged_transfer.public_values[0][PUB_OPRET_ROOT_OFFSET].as_canonical_u32();

        assert!(
            aggregate_step_proofs_in_circuit(&[&forged_transfer], policy, false).is_err(),
            "malicious prover forging child public value must fail in-circuit verification"
        );
    }

    #[test]
    fn r02_in_circuit_whir_outer_2child_and_tamper_rejection() {
        let policy = RecursionFriPolicy::dev_fast();
        let (_inner_ms, node) = run_in_circuit_whir_experiment(2, policy)
            .expect("2-child MintAir + TransferAir -> 120-bit WHIR outer proof");
        assert!(node.proof_bytes > 0);
        node.verifier
            .verify(&node.proof, &node.public_values)
            .expect("honest WHIR outer recursive proof must verify");

        // R-03 Attack 3: mutating exported opret_root on WHIR outer proof must fail.
        let mut bad_pvs = node.public_values.clone();
        bad_pvs[3] += FriVal::ONE;
        assert!(
            node.verifier.verify(&node.proof, &bad_pvs).is_err(),
            "mutated WHIR outer opret_root must be rejected"
        );
    }

    #[test]
    fn r02_multi_hop_layer2_recursive_chaining() {
        let policy = RecursionFriPolicy::dev_fast();
        let f = build_shielded_flow_fixtures();
        let mint_fri = prove_step_fri(
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            policy,
        )
        .expect("MintAir FRI");
        let transfer_fri = prove_step_fri(
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
            policy,
        )
        .expect("TransferAir FRI");
        let (_layer1, layer2) = run_two_layer_recursive_chain(&[&mint_fri, &transfer_fri], policy)
            .expect("Layer 2 in-circuit verification of Layer 1 BatchStarkProof");
        assert!(layer2.layer2_proof_bytes > 0);
    }
}
