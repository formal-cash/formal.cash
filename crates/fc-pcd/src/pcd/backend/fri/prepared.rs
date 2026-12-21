use p3_circuit::ops::{generate_poseidon2_trace, generate_recompose_trace};
use p3_circuit::tables::Traces;
use p3_circuit::{Circuit, CircuitBuilder, ExprId, StatementExport};
use p3_circuit_prover::batch_stark_prover::{
    poseidon2_air_builders_for_configs, recompose_preprocessor, PreparedCircuitProver,
    RecomposeAirBuilder, RecomposeProver, StatementAirBuilder, StatementProver,
};
use p3_circuit_prover::common::NpoPreprocessor;
use p3_circuit_prover::{
    BatchStarkProof, BatchStarkProver, Poseidon2Prover, Poseidon2SharedPreprocessor,
    StatementPreprocessor,
};
use p3_koala_bear::default_koalabear_poseidon2_16;
use p3_poseidon2_circuit_air::KoalaBearD4Width16;

use crate::in_circuit_recursion::{
    make_fri_stark_config, FriChallenge, FriStarkConfig, FriVal, RecursionFriPolicy, P2_REC_CFG,
};

pub(super) const POLICY: RecursionFriPolicy = RecursionFriPolicy::dev_fast();
// Fixture limits, checked before handing a proof to the next recursive layer.
pub(super) const MAX_DEGREE_BITS: usize = 19;
pub(super) const MAX_TABLES: usize = 8;

pub(super) fn builder() -> CircuitBuilder<FriChallenge> {
    let mut builder = CircuitBuilder::new();
    builder.enable_poseidon2_perm::<KoalaBearD4Width16, _>(
        generate_poseidon2_trace::<FriChallenge, KoalaBearD4Width16>,
        default_koalabear_poseidon2_16(),
    );
    builder.enable_recompose::<FriVal>(generate_recompose_trace::<FriVal, FriChallenge>);
    builder
}

pub(super) struct Prepared {
    pub circuit: Circuit<FriChallenge>,
    pub prover: PreparedCircuitProver<FriStarkConfig>,
}

pub(super) fn prepare(
    builder: CircuitBuilder<FriChallenge>,
    exports: &[ExprId],
    recursive: bool,
) -> Result<Prepared, String> {
    prepare_with_policy(builder, exports, recursive, POLICY)
}

pub(super) fn prepare_with_policy(
    builder: CircuitBuilder<FriChallenge>,
    exports: &[ExprId],
    recursive: bool,
    policy: RecursionFriPolicy,
) -> Result<Prepared, String> {
    let exports = exports
        .iter()
        .copied()
        .map(StatementExport::Base)
        .collect::<Vec<_>>();
    prepare_exports_with_policy(builder, &exports, recursive, policy)
}

pub(super) fn prepare_exports(
    builder: CircuitBuilder<FriChallenge>,
    exports: &[StatementExport],
    with_permutation_tables: bool,
) -> Result<Prepared, String> {
    prepare_exports_with_policy(builder, exports, with_permutation_tables, POLICY)
}

pub(super) fn prepare_exports_with_policy(
    mut builder: CircuitBuilder<FriChallenge>,
    exports: &[StatementExport],
    with_permutation_tables: bool,
    policy: RecursionFriPolicy,
) -> Result<Prepared, String> {
    let schema = builder
        .set_statement_exports::<FriVal>(exports)
        .map_err(|e| format!("export statement: {e}"))?;
    let circuit = builder
        .build()
        .map_err(|e| format!("build relation: {e}"))?;
    let mut prover = BatchStarkProver::new(make_fri_stark_config(policy))
        .with_table_packing(policy.table_packing())
        .with_alu_variant(policy.air_variant());
    if std::env::var_os("FC_FRI_DEBUG_LOOKUPS").is_some() {
        prover = prover.with_debug_lookups();
    }

    let mut preprocessors: Vec<Box<dyn NpoPreprocessor<FriVal>>> = Vec::new();
    let mut airs = Vec::new();
    if with_permutation_tables {
        let shared = P2_REC_CFG.for_shared_challenger_table();
        preprocessors.push(Box::new(Poseidon2SharedPreprocessor::new(vec![shared])));
        preprocessors.push(recompose_preprocessor::<FriVal>(true));
        airs = poseidon2_air_builders_for_configs::<FriStarkConfig, 4>(vec![shared]);
        airs.push(Box::new(RecomposeAirBuilder::<4>::new(1, true)));
        prover.register_table_prover(Box::new(Poseidon2Prover::new(
            shared,
            policy.constraint_profile(),
        )));
        prover.register_table_prover(Box::new(RecomposeProver::<4>::new(1, true)));
    }
    preprocessors.push(Box::new(StatementPreprocessor::new(schema.clone())));
    airs.push(Box::new(StatementAirBuilder::<4>::new(schema.clone())));
    prover.register_table_prover(Box::new(StatementProver::<4>::new(schema)));
    let prepared = prover
        .prepare_circuit::<FriChallenge, 4>(
            &circuit,
            &preprocessors,
            &airs,
            policy.constraint_profile(),
        )
        .map_err(|e| format!("prepare relation: {e}"))?;
    let verifier = prepared.verifier();
    let degrees = verifier.relation().trace_degree_bits();
    if degrees.len() > MAX_TABLES || degrees.iter().any(|&bits| bits > MAX_DEGREE_BITS) {
        return Err(format!(
            "trace budget exceeded with degree bits {degrees:?}"
        ));
    }
    super::constraint_export::capture(&circuit, &verifier, policy)?;
    Ok(Prepared {
        circuit,
        prover: prepared,
    })
}

pub(super) fn prove(
    prover: &PreparedCircuitProver<FriStarkConfig>,
    traces: &Traces<FriChallenge>,
) -> Result<BatchStarkProof<FriStarkConfig>, String> {
    if let Some(dir) = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT") {
        let (proof, data) = prover
            .prove_with_legacy_data(traces)
            .map_err(|err| err.to_string())?;
        super::air_export::capture_lookup_counts(
            std::path::Path::new(&dir),
            &prover.verifier(),
            &data,
        )?;
        return Ok(proof);
    }
    prover.prove(traces).map_err(|err| err.to_string())
}
