//! Opt-in audit export of the compiled FRI circuit and its prepared verifier.
//! This exports topology and public metadata, never witnesses or proof openings.

use std::{fmt::Write as _, fs, path::Path};

use fc_boundary::encode_hex;
use p3_circuit::{Circuit, ExprId, Op, StatementField, WitnessId};
use p3_circuit_prover::CircuitVerifier;
use p3_field::{BasedVectorSpace, PrimeField32};
use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};
use sha3::{Digest, Sha3_256};

use crate::in_circuit_recursion::{FriChallenge, FriStarkConfig, FriVal, RecursionFriPolicy};

pub(super) fn audit_id(bytes: &[u8]) -> String {
    encode_hex(&Sha3_256::digest(bytes))
}

fn ids(text: &mut String, row: &[WitnessId]) {
    write!(text, " {}", row.len()).unwrap();
    for id in row {
        write!(text, " {}", id.0).unwrap();
    }
}

fn groups(text: &mut String, rows: &[Vec<WitnessId>]) {
    write!(text, " {}", rows.len()).unwrap();
    for row in rows {
        ids(text, row);
    }
}

pub(super) fn capture(
    circuit: &Circuit<FriChallenge>,
    verifier: &CircuitVerifier<FriStarkConfig>,
    policy: RecursionFriPolicy,
) -> Result<(), String> {
    let Some(dir) = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT") else {
        return Ok(());
    };
    let dir = Path::new(&dir);
    let artifact = verifier
        .encode_verifier_artifact(ArtifactLimits::default())
        .map_err(|e| format!("audit verifier export: {e:?}"))?;
    let artifact_id = audit_id(&artifact);
    let prep = verifier
        .common_data()
        .preprocessed
        .as_ref()
        .ok_or("expected a preprocessing commitment")?;
    let commitment = postcard::to_allocvec(&prep.commitment).map_err(|e| e.to_string())?;
    let prep_id = audit_id(&commitment);
    let relation = verifier.relation();
    let schema = relation.statement_layout().schema();
    if circuit.statement_schema() != Some(schema) {
        return Err("audit circuit schema differs from prepared verifier".into());
    }
    let widths: Vec<_> = schema
        .fields()
        .iter()
        .map(|field| match field {
            StatementField::Base => 1,
            StatementField::Extension { degree } => *degree,
        })
        .collect();
    let mut program = String::new();
    writeln!(
        program,
        "fri-circuit-v1 {} {} {}",
        policy.label,
        circuit.witness_count,
        schema.base_len()
    )
    .unwrap();
    let wrapper = policy
        .min_wrapper_log_height
        .map_or_else(|| "-".to_owned(), |log_height| log_height.to_string());
    writeln!(
        program,
        "policy {} {} {} {} {} {wrapper} {} {}",
        policy.label,
        policy.log_blowup,
        policy.max_log_arity,
        policy.num_queries,
        policy.pow_bits,
        policy.alu_lanes,
        u8::from(policy.optimized),
    )
    .unwrap();
    write!(program, "schema").unwrap();
    for width in widths {
        write!(program, " {width}").unwrap();
    }
    program.push('\n');
    write!(program, "public").unwrap();
    ids(&mut program, &circuit.public_rows);
    write!(program, "\nprivate").unwrap();
    ids(&mut program, &circuit.private_input_rows);
    program.push('\n');
    write!(program, "degrees").unwrap();
    for bits in relation.trace_degree_bits() {
        write!(program, " {bits}").unwrap();
    }
    program.push('\n');
    for (index, instance) in prep.instances.iter().enumerate() {
        if let Some(instance) = instance {
            writeln!(
                program,
                "preprocessed {index} {} {} {}",
                instance.matrix_index, instance.width, instance.degree_bits
            )
            .unwrap();
        }
    }
    for (index, table) in verifier.common_data().lookups.iter().enumerate() {
        writeln!(program, "lookups {index} {}", table.len()).unwrap();
    }
    if let Some(rewrites) = &circuit.witness_rewrite {
        let mut rewrites: Vec<_> = rewrites.iter().map(|(from, to)| (from.0, to.0)).collect();
        rewrites.sort_unstable();
        for (from, to) in rewrites {
            writeln!(program, "alias {from} {to}").unwrap();
        }
    }
    let mut statement_sinks = 0;
    for op in &circuit.ops {
        match op {
            Op::Const { out, val } => {
                let components: &[FriVal] = val.as_basis_coefficients_slice();
                write!(program, "const {}", out.0).unwrap();
                for value in components {
                    write!(program, " {}", value.as_canonical_u32()).unwrap();
                }
            }
            Op::Public { out, public_pos } => {
                write!(program, "input {} {public_pos}", out.0).unwrap();
            }
            Op::Alu {
                kind,
                a,
                b,
                c,
                out,
                intermediate_out,
            } => {
                write!(program, "alu {kind:?} {} {} {}", a.0, b.0, out.0).unwrap();
                ids(&mut program, c.as_slice());
                ids(&mut program, intermediate_out.as_slice());
            }
            Op::Hint {
                inputs, outputs, ..
            } => {
                write!(program, "hint").unwrap();
                ids(&mut program, inputs);
                ids(&mut program, outputs);
            }
            Op::NonPrimitiveOpWithExecutor {
                inputs,
                outputs,
                executor,
                op_id,
            } => {
                let kind = executor.op_type().as_str();
                if kind == "statement" {
                    statement_sinks += 1;
                }
                write!(program, "npo {kind} {}", op_id.0).unwrap();
                groups(&mut program, inputs);
                groups(&mut program, outputs);
            }
        }
        program.push('\n');
    }
    if statement_sinks != 1 {
        return Err(format!(
            "audit expected one Statement sink, got {statement_sinks}"
        ));
    }
    let program_id = audit_id(program.as_bytes());
    fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    super::air_export::capture(dir, &artifact_id, verifier)?;
    for (name, bytes) in [
        (format!("{artifact_id}.verifier"), artifact.as_slice()),
        (format!("{prep_id}.preprocessing"), commitment.as_slice()),
        (format!("{program_id}.program"), program.as_bytes()),
    ] {
        fs::write(dir.join(name), bytes).map_err(|e| e.to_string())?;
    }
    let record = format!(
        "{artifact_id} {prep_id} {program_id} {} {} {}\n",
        policy.label,
        schema.base_len(),
        circuit.ops.len()
    );
    fs::write(
        dir.join(format!("{artifact_id}-{program_id}.binding")),
        record,
    )
    .map_err(|e| e.to_string())
}

pub(super) fn capture_children(
    parent: &CircuitVerifier<FriStarkConfig>,
    children: [&CircuitVerifier<FriStarkConfig>; 2],
) -> Result<(), String> {
    let Some(dir) = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT") else {
        return Ok(());
    };
    let artifact_id = |verifier: &CircuitVerifier<FriStarkConfig>| {
        verifier
            .encode_verifier_artifact(ArtifactLimits::default())
            .map(|bytes| audit_id(&bytes))
            .map_err(|e| format!("audit child verifier export: {e:?}"))
    };
    let parent = artifact_id(parent)?;
    let left = artifact_id(children[0])?;
    let right = artifact_id(children[1])?;
    let edge = format!("{parent} {left} {right}\n");
    fs::write(
        Path::new(&dir).join(format!("{parent}-{left}-{right}.edge")),
        edge,
    )
    .map_err(|e| e.to_string())
}

/// Resolve composition's semantic targets through the same lowering and
/// witness rewrite used by the prepared circuit. The checker compares these
/// indices with the independent operation and Statement-sink export.
pub(super) fn capture_wiring(
    circuit: &Circuit<FriChallenge>,
    verifier: &CircuitVerifier<FriStarkConfig>,
    left: &[ExprId],
    right: &[ExprId],
    output: &[ExprId],
    links: &[[ExprId; 3]],
) -> Result<(), String> {
    let Some(dir) = std::env::var_os("FC_PCD_FRI_RELATION_EXPORT") else {
        return Ok(());
    };
    let artifact = verifier
        .encode_verifier_artifact(ArtifactLimits::default())
        .map_err(|e| format!("audit wiring verifier export: {e:?}"))?;
    let mut wiring = String::new();
    let resolve = |expr: &ExprId| {
        let id = circuit
            .expr_to_widx
            .get(expr)
            .ok_or_else(|| format!("no compiled witness for expression {expr:?}"))?;
        Ok::<_, String>(
            circuit
                .witness_rewrite
                .as_ref()
                .and_then(|map| map.get(id))
                .copied()
                .unwrap_or(*id),
        )
    };
    for (name, exprs) in [("left", left), ("right", right), ("output", output)] {
        let row = exprs.iter().map(resolve).collect::<Result<Vec<_>, _>>()?;
        write!(wiring, "{name}").unwrap();
        ids(&mut wiring, &row);
        wiring.push('\n');
    }
    let zero = resolve(&ExprId::ZERO)?;
    writeln!(wiring, "zero {}", zero.0).unwrap();
    for link in links {
        let row = link.iter().map(resolve).collect::<Result<Vec<_>, _>>()?;
        write!(wiring, "link").unwrap();
        ids(&mut wiring, &row);
        wiring.push('\n');
    }
    fs::write(
        Path::new(&dir).join(format!("{}.wiring", audit_id(&artifact))),
        wiring,
    )
    .map_err(|e| e.to_string())
}
