//! Audit the request routing shared by the recursive FRI compiler and native
//! opening transcript replay. Export geometry and trusted identities only.

use std::{fmt::Write as _, fs, path::Path};

use p3_air::{symbolic::AirLayout, BaseAir};
use p3_batch_stark::symbolic::get_log_num_quotient_chunks;
use p3_circuit::Circuit;
use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_commit::{Pcs, PolynomialSpace};
use p3_field::{BasedVectorSpace, PrimeField32};
use p3_fri::FriParameters;
use p3_koala_bear::default_koalabear_poseidon2_16;
use p3_lookup::{check_multiplicity_height_bound, logup::LogUpGadget};
use p3_recursion::{
    artifact::{ArtifactLimits, PortableArtifactExport},
    generation::{observe_opened_values, OpeningTranscript},
    pcs::mmcs::replay_fri_query_layout,
};
use p3_uni_stark::StarkGenericConfig;

use crate::in_circuit_recursion::{
    FriBatchInputs, FriChallenge, FriChallengeMmcs, FriChallenger, FriP2Compress, FriP2Hash,
    FriPcs, FriPreprocessingPin, FriStarkConfig, FriVal, FriValMmcs,
};

use super::constraint_export::audit_id;

fn id(verifier: &CircuitVerifier<FriStarkConfig>) -> Result<String, String> {
    verifier
        .encode_verifier_artifact(ArtifactLimits::default())
        .map(|bytes| audit_id(&bytes))
        .map_err(|e| format!("audit opening verifier: {e:?}"))
}

/// Recheck the exact PCS argument before recording its public geometry.
/// Query indices, evaluation values, and Merkle siblings stay in memory.
fn query_geometry(
    config: &FriStarkConfig,
    proof: &BatchStarkProof<FriStarkConfig>,
    opening: &OpeningTranscript<FriStarkConfig>,
) -> Result<String, String> {
    let mut challenger = opening.challenger.clone();
    let claims: Vec<_> = opening
        .commitments_with_opening_points
        .iter()
        .cloned()
        .map(Into::into)
        .collect();
    let raw = &proof.proof.opening_proof;
    <FriPcs as Pcs<FriChallenge, FriChallenger>>::verify(
        config.pcs(),
        claims.clone(),
        raw,
        &mut challenger,
    )
    .map_err(|err| format!("audit FRI PCS authentication: {err:?}"))?;

    let mut challenger = opening.challenger.clone();
    let descriptor = config.descriptor();
    let tree = |cap_height| {
        let perm = default_koalabear_poseidon2_16();
        FriValMmcs::new(
            FriP2Hash::new(perm.clone()),
            FriP2Compress::new(perm),
            cap_height,
        )
    };
    let input_mmcs = tree(descriptor.input_cap_height() as usize);
    let params = FriParameters {
        max_log_arity: descriptor.max_log_arity() as usize,
        log_blowup: descriptor.log_blowup() as usize,
        log_final_poly_len: descriptor.log_final_poly_len() as usize,
        num_queries: descriptor.num_queries() as usize,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: descriptor.commit_pow_bits() as usize,
        query_proof_of_work_bits: descriptor.query_pow_bits() as usize,
        mmcs: FriChallengeMmcs::new(tree(descriptor.commit_cap_height() as usize)),
    };
    observe_opened_values::<FriStarkConfig>(
        &mut challenger,
        &opening.commitments_with_opening_points,
        params.batch_proof_of_work_bits,
    );
    let layout = replay_fri_query_layout(&params, &input_mmcs, raw, &mut challenger, &claims)
        .map_err(|err| format!("audit FRI query replay: {err:?}"))?;
    let n = layout.indices.len();
    let mut height = layout.log_global_max_height;
    let mut geometry = format!(
        "shape {n} {height} {} {} {}\n",
        params.log_blowup, params.log_final_poly_len, params.max_log_arity
    );
    let mut consumed = 0;
    for (round, &arity) in layout.log_arities.iter().enumerate() {
        height -= arity;
        consumed += arity;
        let width = 1 << arity;
        let groups = &layout.group_indices_by_round[round];
        let rows = &layout.rows_by_round[round];
        if groups.len() != n
            || rows.len() != n
            || groups
                .iter()
                .zip(&layout.indices)
                .any(|(&group, &query)| group != query >> consumed)
            || rows
                .iter()
                .any(|row_group| row_group.len() != 1 || row_group[0].len() != width)
        {
            return Err(format!(
                "authenticated FRI geometry differs at round {round}"
            ));
        }
        writeln!(geometry, "round {round} {arity} {height} {width} {n}").unwrap();
    }
    Ok(geometry)
}

/// Record the portable framing and attached public words actually read by
/// the successful typed import. The proof body remains private to the audit
/// worker; the full proof and verifier are identified by their digests.
fn capture_admitted_statement(
    directory: &Path,
    verifier_id: &str,
    proof_id: &str,
    proof_bytes: &[u8],
    verifier: &CircuitVerifier<FriStarkConfig>,
    statement: &[FriVal],
) -> Result<(), String> {
    // P3RCART framing (17 bytes), protocol revision (2 bytes), statement
    // element count (4 bytes), then four bytes per KoalaBear field word.
    let statement_bytes: Vec<_> = statement
        .iter()
        .flat_map(|word| word.as_canonical_u32().to_le_bytes())
        .collect();
    let head = proof_bytes
        .get(..23 + statement_bytes.len())
        .ok_or("accepted portable statement prefix is missing")?;
    let cap = verifier
        .common_data()
        .preprocessed
        .as_ref()
        .ok_or("accepted qualification proof is missing preprocessing")?;
    let cap_bytes = postcard::to_allocvec(&cap.commitment).map_err(|err| err.to_string())?;
    let cap_id = audit_id(&cap_bytes);
    let report = format!(
        "admitted-statement-v1 {verifier_id} {cap_id} {proof_id} {} {}\nprefix {}\nstatement {}\n",
        proof_bytes.len(),
        statement.len(),
        fc_boundary::encode_hex(head),
        fc_boundary::encode_hex(&statement_bytes),
    );
    fs::write(
        directory.join(format!("outer-{verifier_id}.admission")),
        report,
    )
    .map_err(|err| err.to_string())
}

pub(super) fn capture_outer_queries(
    directory: &Path,
    proof_bytes: &[u8],
    verifier: &CircuitVerifier<FriStarkConfig>,
    proof: &BatchStarkProof<FriStarkConfig>,
    claim: &[FriVal],
) -> Result<(), String> {
    let opening = p3_recursion::backend::transcript::replay_trusted_batch_layer_transcript::<_, 4>(
        verifier, proof, claim,
    )
    .map_err(|err| err.to_string())?;
    let verifier_id = id(verifier)?;
    let digest = audit_id(proof_bytes);
    let geometry = query_geometry(verifier.config(), proof, &opening)?;
    fs::create_dir_all(directory).map_err(|err| err.to_string())?;
    capture_admitted_statement(
        directory,
        &verifier_id,
        &digest,
        proof_bytes,
        verifier,
        claim,
    )?;
    fs::write(
        directory.join(format!("outer-{verifier_id}.queries")),
        format!("outer-queries-v1 {verifier_id} {digest}\n{geometry}"),
    )
    .map_err(|err| err.to_string())
}

pub(super) fn capture(
    parent: &CircuitVerifier<FriStarkConfig>,
    slot: usize,
    child: &CircuitVerifier<FriStarkConfig>,
    proof: &BatchStarkProof<FriStarkConfig>,
    targets: &FriBatchInputs,
    opening: &OpeningTranscript<FriStarkConfig>,
) -> Result<(), String> {
    let Some(dir) = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT") else {
        return Ok(());
    };
    let parent_id = id(parent)?;
    let child_id = id(child)?;
    if let Some(query_dir) = std::env::var_os("FC_PCD_FRI_QUERY_EXPORT") {
        let directory = Path::new(&query_dir);
        let geometry = query_geometry(child.config(), proof, opening)?;
        fs::create_dir_all(directory).map_err(|err| err.to_string())?;
        fs::write(
            directory.join(format!("child-{parent_id}-{slot}.queries")),
            format!("child-queries-v1 {parent_id} {slot} {child_id}\n{geometry}"),
        )
        .map_err(|err| err.to_string())?;
    }
    let preprocessed = child
        .common_data()
        .preprocessed
        .as_ref()
        .ok_or("qualification expected child preprocessing")?;
    let prep = postcard::to_allocvec(&preprocessed.commitment).map_err(|e| e.to_string())?;
    let prep_id = audit_id(&prep);
    let degrees = child.relation().trace_degree_bits();
    let proof = &proof.proof;
    if targets.proof_targets.degree_bits != degrees || proof.degree_bits != degrees {
        return Err("opening request differs from trusted degree layout".into());
    }
    let permutation = proof
        .commitments
        .permutation
        .as_ref()
        .ok_or("expected child permutation commitment")?;
    let [trace, quotient, preprocessing, perm] = opening.commitments_with_opening_points.as_slice()
    else {
        return Err("qualification opening commitment count differs from its profile".into());
    };
    if child.config().is_zk() != 0
        || proof.commitments.random.is_some()
        || trace.0 != proof.commitments.main
        || quotient.0 != proof.commitments.quotient_chunks
        || preprocessing.0 != preprocessed.commitment
        || &perm.0 != permutation
    {
        return Err("FRI transcript did not use the trusted child commitment routes".into());
    }

    let airs = child.table_airs::<4>().map_err(|e| e.to_string())?;
    let lookups = &child.common_data().lookups;
    if airs.len() != degrees.len()
        || lookups.len() != degrees.len()
        || preprocessed.instances.len() != degrees.len()
    {
        return Err("child AIR and opening metadata cardinality differs".into());
    }
    let heights = degrees
        .iter()
        .map(|&degree| {
            1usize
                .checked_shl(degree as u32)
                .ok_or("invalid child AIR height")
        })
        .collect::<Result<Vec<_>, _>>()?;
    check_multiplicity_height_bound(lookups, &heights).map_err(|e| e.to_string())?;

    let mut layout_report = format!("child-layout-v1 {child_id} {prep_id}\n");
    let mut matrix_counts = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for (index, (air, &degree)) in airs.iter().zip(degrees).enumerate() {
        let width = air.width();
        let trace_next = !air.main_next_row_columns().is_empty();
        let prep_width = preprocessed.instances[index]
            .as_ref()
            .map_or(0, |meta| meta.width);
        let prep_next = !air.preprocessed_next_row_columns().is_empty();
        let lookup_count = lookups[index].len();
        let height = heights[index];
        let quotient_log = get_log_num_quotient_chunks::<FriVal, FriChallenge, _, _>(
            air,
            AirLayout {
                preprocessed_width: prep_width,
                ..AirLayout::from_air(air)
            },
            height,
            &lookups[index],
            0,
            &LogUpGadget,
        );
        let chunks = 1usize
            .checked_shl(quotient_log as u32)
            .ok_or("invalid quotient chunk count")?;
        let weight = lookups[index].total_count_weight();
        writeln!(layout_report,
            "table {index} {degree} {width} {} {prep_width} {} {quotient_log} {lookup_count} {weight}",
            u8::from(trace_next), u8::from(prep_next),
        ).unwrap();
        matrix_counts[0].push((index, 0, degree, vec![width; 1 + usize::from(trace_next)]));
        for chunk in 0..chunks {
            matrix_counts[1].push((index, chunk, degree, vec![4]));
        }
        if lookup_count != 0 {
            matrix_counts[3].push((index, 0, degree, vec![4 * (1 + lookup_count); 2]));
        }
    }
    for (matrix, &index) in preprocessed.matrix_to_instance.iter().enumerate() {
        let meta = preprocessed
            .instances
            .get(index)
            .and_then(Option::as_ref)
            .ok_or("invalid child preprocessing route")?;
        if meta.matrix_index != matrix || meta.degree_bits != degrees[index] || meta.width == 0 {
            return Err("child preprocessing route disagrees with the trusted table layout".into());
        }
        writeln!(layout_report, "preprocessing {index}").unwrap();
        let points = 1 + usize::from(!airs[index].preprocessed_next_row_columns().is_empty());
        matrix_counts[2].push((index, matrix, degrees[index], vec![meta.width; points]));
    }
    fs::write(
        Path::new(&dir).join(format!("{child_id}.opening-layout")),
        layout_report,
    )
    .map_err(|e| e.to_string())?;

    let mut report = format!("child-openings-v1 {parent_id} {slot} {child_id} {prep_id}\n");
    let mut zeta = None;
    for (role, (matrices, (_, observed))) in matrix_counts
        .into_iter()
        .zip(opening.commitments_with_opening_points.iter())
        .enumerate()
    {
        if matrices.len() != observed.len() {
            return Err(format!(
                "FRI opening matrix count differs at commitment {role}"
            ));
        }
        for ((instance, chunk, degree, expected), (domain, points)) in
            matrices.into_iter().zip(observed)
        {
            let count = points
                .iter()
                .map(|(_, values)| values.len())
                .collect::<Vec<_>>();
            if count != expected || Some(domain.size()) != 1usize.checked_shl(degree as u32) {
                return Err(format!(
                    "FRI opening geometry differs at commitment {role} instance {instance}"
                ));
            }
            let first = points.first().ok_or("empty child opening request")?.0;
            if *zeta.get_or_insert(first) != first
                || points
                    .get(1)
                    .is_some_and(|(point, _)| domain.next_point(first) != Some(*point))
            {
                return Err(format!(
                    "FRI opening point does not match the child transcript at {role}/{instance}"
                ));
            }
            write!(report, "matrix {role} {instance} {chunk} {degree}").unwrap();
            for width in expected {
                write!(report, " {width}").unwrap();
            }
            report.push('\n');
        }
    }
    fs::write(
        Path::new(&dir).join(format!("{parent_id}-{slot}.openings")),
        report,
    )
    .map_err(|e| e.to_string())
}

pub(super) fn capture_preprocessing(
    circuit: &Circuit<FriChallenge>,
    parent: &CircuitVerifier<FriStarkConfig>,
    slot: usize,
    child: &CircuitVerifier<FriStarkConfig>,
    pins: &[FriPreprocessingPin],
) -> Result<(), String> {
    let Some(dir) = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT") else {
        return Ok(());
    };
    let parent = id(parent)?;
    let child_id = id(child)?;
    let trusted = child
        .common_data()
        .preprocessed
        .as_ref()
        .ok_or("missing child preprocessing")?;
    let commitment = postcard::to_allocvec(&trusted.commitment).map_err(|e| e.to_string())?;
    let mut report = format!(
        "child-preprocessing-v1 {parent} {slot} {child_id} {}\n",
        audit_id(&commitment)
    );
    for pin in pins {
        report.push_str("pin");
        for target in &pin.wires {
            let wire = circuit
                .expr_to_widx
                .get(target)
                .ok_or_else(|| format!("no compiled wire for preprocessing target {target:?}"))?;
            let wire = circuit
                .witness_rewrite
                .as_ref()
                .and_then(|aliases| aliases.get(wire))
                .unwrap_or(wire);
            write!(report, " {}", wire.0).unwrap();
        }
        let coefficients: &[FriVal] = pin.value.as_basis_coefficients_slice();
        for coefficient in coefficients {
            write!(report, " {}", coefficient.as_canonical_u32()).unwrap();
        }
        report.push('\n');
    }
    fs::write(
        Path::new(&dir).join(format!("{parent}-{slot}.preprocessing-links")),
        report,
    )
    .map_err(|e| e.to_string())
}
