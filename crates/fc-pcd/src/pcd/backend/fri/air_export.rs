//! Export the verifier's symbolic AIR and lookup constraints for refinement.

use std::{collections::HashMap, fmt::Write as _, fs, path::Path, sync::Arc};

use p3_air::{
    symbolic::{
        AirLayout, BaseEntry, BaseLeaf, ExtEntry, ExtLeaf, SymbolicExpr, SymbolicExpression,
        SymbolicExpressionExt,
    },
    BaseAir,
};
use p3_batch_stark::symbolic::get_symbolic_constraints;
use p3_batch_stark::StarkGenericConfig;
use p3_circuit_prover::{CircuitProverData, CircuitVerifier};
use p3_commit::{Pcs, UnivariateStarkPcs};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};
use p3_lookup::{logup::LogUpGadget, Kind};
use p3_matrix::Matrix;
use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};

use crate::in_circuit_recursion::{FriChallenge, FriStarkConfig, FriVal};

use super::constraint_export::audit_id;

type Base = SymbolicExpression<FriVal>;
type Extension = SymbolicExpressionExt<FriVal, FriChallenge>;

#[derive(Default)]
struct Expressions {
    lines: Vec<String>,
    nodes: HashMap<String, usize>,
    base_children: HashMap<*const Base, usize>,
    extension_children: HashMap<*const Extension, usize>,
}

impl Expressions {
    fn intern(&mut self, line: String) -> usize {
        let index = self.lines.len();
        *self.nodes.entry(line.clone()).or_insert_with(|| {
            self.lines.push(line);
            index
        })
    }

    fn base_child(&mut self, value: &Arc<Base>) -> usize {
        let address = Arc::as_ptr(value);
        if let Some(&index) = self.base_children.get(&address) {
            return index;
        }
        let index = self.base(value);
        self.base_children.insert(address, index);
        index
    }

    fn extension_child(&mut self, value: &Arc<Extension>) -> usize {
        let address = Arc::as_ptr(value);
        if let Some(&index) = self.extension_children.get(&address) {
            return index;
        }
        let index = self.extension(value);
        self.extension_children.insert(address, index);
        index
    }

    fn base(&mut self, value: &Base) -> usize {
        let line = match value {
            SymbolicExpr::Leaf(leaf) => match leaf {
                BaseLeaf::Constant(value) => format!("bc {}", value.as_canonical_u32()),
                BaseLeaf::IsFirstRow => "first".into(),
                BaseLeaf::IsLastRow => "last".into(),
                BaseLeaf::IsTransition => "transition".into(),
                BaseLeaf::Variable(v) => match v.entry {
                    BaseEntry::Main { offset } => format!("main {offset} {}", v.index),
                    BaseEntry::Preprocessed { offset } => format!("prep {offset} {}", v.index),
                    BaseEntry::Periodic => format!("periodic {}", v.index),
                    BaseEntry::Public => format!("public {}", v.index),
                },
            },
            SymbolicExpr::Neg { x, .. } => format!("bneg {}", self.base_child(x)),
            SymbolicExpr::Add { x, y, .. } => {
                format!("badd {} {}", self.base_child(x), self.base_child(y))
            }
            SymbolicExpr::Sub { x, y, .. } => {
                format!("bsub {} {}", self.base_child(x), self.base_child(y))
            }
            SymbolicExpr::Mul { x, y, .. } => {
                format!("bmul {} {}", self.base_child(x), self.base_child(y))
            }
        };
        self.intern(line)
    }

    fn extension(&mut self, value: &Extension) -> usize {
        let line = match value {
            SymbolicExpr::Leaf(leaf) => match leaf {
                ExtLeaf::Base(value) => format!("lift {}", self.base(value)),
                ExtLeaf::ExtConstant(value) => {
                    let words: &[FriVal] = value.as_basis_coefficients_slice();
                    let mut line = "ec".to_owned();
                    for word in words {
                        write!(line, " {}", word.as_canonical_u32()).unwrap();
                    }
                    line
                }
                ExtLeaf::ExtVariable(v) => match v.entry {
                    ExtEntry::Permutation { offset } => format!("perm {offset} {}", v.index),
                    ExtEntry::Challenge => format!("challenge {}", v.index),
                    ExtEntry::PermutationValue => format!("terminal {}", v.index),
                },
            },
            SymbolicExpr::Neg { x, .. } => format!("eneg {}", self.extension_child(x)),
            SymbolicExpr::Add { x, y, .. } => {
                format!(
                    "eadd {} {}",
                    self.extension_child(x),
                    self.extension_child(y)
                )
            }
            SymbolicExpr::Sub { x, y, .. } => {
                format!(
                    "esub {} {}",
                    self.extension_child(x),
                    self.extension_child(y)
                )
            }
            SymbolicExpr::Mul { x, y, .. } => {
                format!(
                    "emul {} {}",
                    self.extension_child(x),
                    self.extension_child(y)
                )
            }
        };
        self.intern(line)
    }
}

fn indices(text: &mut String, values: impl IntoIterator<Item = usize>) {
    for value in values {
        write!(text, " {value}").unwrap();
    }
    text.push('\n');
}

#[derive(Default)]
struct CountTerm {
    negative: bool,
    columns: Vec<usize>,
}

impl CountTerm {
    // Collect the fixed factors and any explicit negation. Some tables also
    // encode signed counts directly in their preprocessing columns.
    fn collect(&mut self, expr: &Base) -> Result<(), String> {
        match expr {
            SymbolicExpr::Leaf(BaseLeaf::Variable(var))
                if matches!(var.entry, BaseEntry::Preprocessed { offset: 0 }) =>
            {
                self.columns.push(var.index);
                Ok(())
            }
            SymbolicExpr::Mul { x, y, .. } => {
                self.collect(x)?;
                self.collect(y)
            }
            SymbolicExpr::Neg { x, .. } => {
                self.negative = !self.negative;
                self.collect(x)
            }
            _ => Err("unsupported qualification lookup multiplicity".into()),
        }
    }
}

pub(super) fn capture(
    directory: &Path,
    artifact: &str,
    verifier: &CircuitVerifier<FriStarkConfig>,
) -> Result<(), String> {
    let common = verifier.common_data();
    let preprocessed = common.preprocessed.as_ref().ok_or("no AIR preprocessing")?;
    let tables = verifier.table_airs::<4>().map_err(|e| e.to_string())?;
    let statement = verifier
        .statement_layout()
        .table_instance()
        .ok_or("no Statement AIR")?;
    let degrees = verifier.relation().trace_degree_bits();
    if tables.len() != common.lookups.len()
        || tables.len() != preprocessed.instances.len()
        || tables.len() != degrees.len()
    {
        return Err("AIR table metadata cardinality differs".into());
    }
    let mut binding = format!("fri-air-bindings-v1 {artifact} {statement}\n");
    for (index, air) in tables.iter().enumerate() {
        let layout = AirLayout {
            preprocessed_width: preprocessed.instances[index]
                .as_ref()
                .map_or(0, |p| p.width),
            ..AirLayout::from_air(air)
        };
        let lookups = &common.lookups[index];
        let (base, extension) = get_symbolic_constraints(air, layout, lookups, &LogUpGadget);
        let mut exprs = Expressions::default();
        let base_roots = base.iter().map(|e| exprs.base(e)).collect::<Vec<_>>();
        let ext_roots = extension
            .iter()
            .map(|e| exprs.extension(e))
            .collect::<Vec<_>>();
        let mut suffix = "base".to_owned();
        indices(&mut suffix, base_roots);
        suffix.push_str("extension");
        indices(&mut suffix, ext_roots);
        for lookup in lookups.iter() {
            let bus = match &lookup.kind {
                Kind::Local => "-".to_owned(),
                Kind::Global(name) => fc_boundary::encode_hex(name.as_bytes()),
            };
            writeln!(
                suffix,
                "lookup {bus} {} {} {} {}",
                lookup.column,
                lookup.count_weight,
                lookup.elements.len(),
                u8::from(lookup.flags.is_some())
            )
            .unwrap();
            for (tuple_index, (tuple, multiplicity)) in lookup
                .elements
                .iter()
                .zip(&lookup.multiplicities)
                .enumerate()
            {
                let flag = lookup
                    .flags
                    .as_ref()
                    .map(|flags| exprs.base(&flags[tuple_index]));
                write!(
                    suffix,
                    "tuple {} {}",
                    exprs.base(multiplicity),
                    flag.map_or_else(|| "-".to_owned(), |id| id.to_string())
                )
                .unwrap();
                indices(&mut suffix, tuple.iter().map(|e| exprs.base(e)));
            }
        }
        let mut text = format!(
            "fri-air-v1 {} {} {} {}\n",
            layout.preprocessed_width,
            layout.main_width,
            layout.num_public_values,
            layout.num_periodic_columns,
        );
        for column in air.periodic_columns().iter() {
            text.push_str("period");
            indices(
                &mut text,
                column
                    .iter()
                    .map(|x: &FriVal| x.as_canonical_u32() as usize),
            );
        }
        for line in exprs.lines {
            writeln!(text, "node {line}").unwrap();
        }
        text.push_str(&suffix);
        let digest = audit_id(text.as_bytes());
        fs::write(directory.join(format!("{digest}.air")), text).map_err(|e| e.to_string())?;
        writeln!(binding, "air {index} {} {digest}", degrees[index]).unwrap();
    }
    fs::write(directory.join(format!("{artifact}.air-binding")), binding).map_err(|e| e.to_string())
}

/// Read the committed preprocessing polynomials back on the trace domain.
pub(super) fn capture_lookup_counts(
    directory: &Path,
    verifier: &CircuitVerifier<FriStarkConfig>,
    data: &CircuitProverData<FriStarkConfig>,
) -> Result<(), String> {
    let proof_data = &data.prover_data;
    let common = &proof_data.common;
    let preprocessed = common.preprocessed.as_ref().ok_or("no AIR preprocessing")?;
    let approved = verifier
        .common_data()
        .preprocessed
        .as_ref()
        .ok_or("no approved preprocessing")?;
    if approved.commitment != preprocessed.commitment {
        return Err("prover preprocessing commitment differs from verifier".into());
    }
    let committed = proof_data
        .prover_only
        .preprocessed_prover_data
        .as_ref()
        .ok_or("missing committed preprocessing data")?;
    let config = verifier.config();
    type FriPcs = <FriStarkConfig as StarkGenericConfig>::Pcs;
    type FriChallenger = <FriStarkConfig as StarkGenericConfig>::Challenger;
    let pcs = config.pcs();
    if config.is_zk() != 0 {
        return Err("qualification selector audit requires the non-hiding trace domain".into());
    }
    let artifact = verifier
        .encode_verifier_artifact(ArtifactLimits::default())
        .map_err(|err| format!("audit verifier export: {err:?}"))?;
    let artifact = audit_id(&artifact);
    let mut counts = format!("fri-lookup-counts-v1 {artifact}\n");
    let mut totals = [0u64; 2];
    for (index, lookups) in common.lookups.iter().enumerate() {
        let mut terms = Vec::new();
        for lookup in lookups.iter() {
            if !matches!(&lookup.kind, Kind::Global(name) if name == "WitnessChecks")
                || lookup.flags.is_some()
                || lookup.elements.len() != lookup.multiplicities.len()
            {
                return Err("unexpected qualification lookup count layout".into());
            }
            for expression in &lookup.multiplicities {
                let mut term = CountTerm::default();
                term.collect(expression)?;
                terms.push(term);
            }
        }
        let height = 1usize << verifier.relation().trace_degree_bits()[index];
        let mut table_totals = [0u64; 2];
        if !terms.is_empty() {
            let instance = preprocessed.instances[index]
                .as_ref()
                .ok_or("missing lookup preprocessing matrix")?;
            let domain = <FriPcs as Pcs<FriChallenge, FriChallenger>>::natural_domain_for_degree(
                pcs, height,
            );
            let matrix =
                <FriPcs as UnivariateStarkPcs<FriChallenge, FriChallenger>>::get_evaluations_on_domain_no_random(
                    pcs, committed, instance.matrix_index, domain,
                );
            if matrix.height() != height
                || matrix.width() != instance.width
                || terms
                    .iter()
                    .flat_map(|term| &term.columns)
                    .any(|&col| col >= matrix.width())
            {
                return Err(format!(
                    "lookup preprocessing geometry differs at table {index}"
                ));
            }
            for row_index in 0..height {
                let row = matrix
                    .row_slice(row_index)
                    .ok_or("missing preprocessing row")?;
                for term in &terms {
                    let value = term
                        .columns
                        .iter()
                        .fold(FriVal::ONE, |product, &col| product * row[col]);
                    let signed = if term.negative { -value } else { value };
                    let residue = signed.as_canonical_u32();
                    let negative = residue > FriVal::ORDER_U32 / 2;
                    let magnitude = if negative {
                        FriVal::ORDER_U32 - residue
                    } else {
                        residue
                    };
                    let total = &mut table_totals[usize::from(negative)];
                    *total = total
                        .checked_add(u64::from(magnitude))
                        .ok_or("lookup table count overflow")?;
                }
            }
        }
        for (total, increment) in totals.iter_mut().zip(table_totals) {
            *total = total
                .checked_add(increment)
                .ok_or("lookup trace count overflow")?;
            if *total >= u64::from(FriVal::ORDER_U32) {
                return Err("qualification lookup count exceeds the field bound".into());
            }
        }
        writeln!(
            counts,
            "table {index} {height} {} {} {}",
            terms.len(),
            table_totals[0],
            table_totals[1]
        )
        .unwrap();
    }
    if totals[0] != totals[1] {
        return Err("qualification lookup send and receive totals differ".into());
    }
    writeln!(counts, "total {} {}", totals[0], totals[1]).unwrap();
    fs::write(directory.join(format!("{artifact}.lookup-counts")), counts)
        .map_err(|err| err.to_string())
}
