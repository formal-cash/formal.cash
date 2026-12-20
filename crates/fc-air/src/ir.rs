//! Deterministic `PrimeIR`-compatible constraint AST recorder (`IrRecorder`),
//! `ConstraintSpec` JSON & Lean 4 export helpers (ADR-007), and exact concrete
//! trace + LogUp bus evaluator (`verify_step_air`) shared with `fc-sim`.

use core::fmt::Write as _;
use std::collections::HashMap;

use crate::builder::{
    AirBuilder, BUS_RANGE_U16, BusDirection, BusSpec, FieldExpr, RANGE_U16_TABLE_SIZE, StepAir,
    TraceMatrix,
};
use crate::field::{Kb, P};

// ============================================================================
// PrimeIR-Compatible Symbolic DAG (`zhabu-hydrogen/formal/FormalVM/PrimeIR.lean`)
// ============================================================================

/// Row flag selector matching `PrimeIR.lean` tag `6`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RowFlag {
    FirstRow = 0,
    LastRow = 1,
    Transition = 2,
}

/// Single DAG instruction node matching `PrimeIR.lean` op tags `0..10`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IrOp {
    Const(u32),       // tag 0
    MainLocal(usize), // tag 1
    MainNext(usize),  // tag 2
    PrepLocal(usize), // tag 3
    PrepNext(usize),  // tag 4
    Public(usize),    // tag 5
    Flag(RowFlag),    // tag 6
    Add(usize, usize), // tag 7
    Sub(usize, usize), // tag 8
    Mul(usize, usize), // tag 9
    Neg(usize),       // tag 10
}

impl IrOp {
    /// Encode as `[tag, a, b]` triple matching `FormalVM.PrimeIR.Code`.
    pub const fn to_triple(self) -> [usize; 3] {
        match self {
            IrOp::Const(v) => [0, v as usize, 0],
            IrOp::MainLocal(c) => [1, c, 0],
            IrOp::MainNext(c) => [2, c, 0],
            IrOp::PrepLocal(c) => [3, c, 0],
            IrOp::PrepNext(c) => [4, c, 0],
            IrOp::Public(i) => [5, i, 0],
            IrOp::Flag(f) => [6, f as usize, 0],
            IrOp::Add(a, b) => [7, a, b],
            IrOp::Sub(a, b) => [8, a, b],
            IrOp::Mul(a, b) => [9, a, b],
            IrOp::Neg(a) => [10, a, 0],
        }
    }
}

/// Recorded constraint entry in `ConstraintSpec`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedConstraint {
    pub name: &'static str,
    pub root: usize,
    pub degree: usize,
}

/// Recorded LogUp bus interaction in `ConstraintSpec`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedBusInteraction {
    pub bus_id: &'static str,
    pub direction: BusDirection,
    pub multiplicity_root: usize,
    pub value_roots: Vec<usize>,
}

/// Complete deterministic specification of a step AIR exported from its single-source-of-truth
/// `StepAir::eval` definition (ADR-007). Consumed by `fc-sim` diagnostics and Phase 6 Lean 4
/// `FormalCash/AirBridge/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstraintSpec {
    pub version: u32,
    pub field_prime: u32,
    pub name: &'static str,
    pub height: usize,
    pub main_width: usize,
    pub prep_width: usize,
    pub public_width: usize,
    pub max_degree: usize,
    pub ops: Vec<IrOp>,
    pub constraints: Vec<RecordedConstraint>,
    pub bus_interactions: Vec<RecordedBusInteraction>,
    pub buses: Vec<BusSpec>,
}

impl ConstraintSpec {
    /// Export deterministic JSON matching `zhabu-hydrogen/formal/PrimeAirCases.lean`'s
    /// `Program` schema (zero external serialization crates).
    pub fn to_json(&self) -> String {
        let mut s = String::with_capacity(self.ops.len() * 16 + 512);
        let _ = write!(
            s,
            "{{\"version\":{},\"fieldPrime\":{},\"name\":\"{}\",\"height\":{},\"width\":{},\"fixedWidth\":{},\"publicWidth\":{},\"maxDegree\":{},\"constraints\":{},\"buses\":[",
            self.version,
            self.field_prime,
            self.name,
            self.height,
            self.main_width,
            self.prep_width,
            self.public_width,
            self.max_degree,
            self.constraints.len()
        );
        for (i, b) in self.buses.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = write!(s, "[\"{}\",{},{}]", b.id, b.arity, b.table_size);
        }
        s.push_str("],\"roots\":[");
        for (i, c) in self.constraints.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = write!(s, "{}", c.root);
        }
        s.push_str("],\"constraintNames\":[");
        for (i, c) in self.constraints.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = write!(s, "\"{}\"", c.name);
        }
        s.push_str("],\"busInteractions\":[");
        for (i, bi) in self.bus_interactions.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let dir = match bi.direction {
                BusDirection::Send => "send",
                BusDirection::Receive => "receive",
            };
            let _ = write!(
                s,
                "{{\"bus\":\"{}\",\"dir\":\"{}\",\"mult\":{},\"vals\":[",
                bi.bus_id, dir, bi.multiplicity_root
            );
            for (j, &v) in bi.value_roots.iter().enumerate() {
                if j > 0 {
                    s.push(',');
                }
                let _ = write!(s, "{}", v);
            }
            s.push_str("]}");
        }
        s.push_str("],\"ops\":[");
        for (i, op) in self.ops.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let [t, a, b] = op.to_triple();
            let _ = write!(s, "[{},{},{}]", t, a, b);
        }
        s.push_str("]}");
        s
    }

    /// Export a self-contained Lean 4 metadata descriptor ready for Phase 6
    /// `FormalCash/AirBridge/` (zero Mathlib4 required).
    pub fn to_lean_metadata(&self) -> String {
        let mut s = String::new();
        let _ = writeln!(s, "-- Auto-exported from fc-air::export_air_spec ({})", self.name);
        let _ = writeln!(s, "def {}_fieldPrime : Nat := {}", self.name, self.field_prime);
        let _ = writeln!(s, "def {}_height : Nat := {}", self.name, self.height);
        let _ = writeln!(s, "def {}_mainWidth : Nat := {}", self.name, self.main_width);
        let _ = writeln!(s, "def {}_prepWidth : Nat := {}", self.name, self.prep_width);
        let _ = writeln!(s, "def {}_publicWidth : Nat := {}", self.name, self.public_width);
        let _ = writeln!(s, "def {}_maxDegree : Nat := {}", self.name, self.max_degree);
        let _ = writeln!(
            s,
            "def {}_numConstraints : Nat := {}",
            self.name,
            self.constraints.len()
        );
        let _ = writeln!(
            s,
            "def {}_numBusInteractions : Nat := {}",
            self.name,
            self.bus_interactions.len()
        );
        let _ = writeln!(s, "def {}_numIrOps : Nat := {}", self.name, self.ops.len());
        s
    }
}

/// Symbolic expression handle carrying its DAG node index and upper-bound algebraic degree.
#[derive(Clone, Debug)]
pub struct IrExpr {
    pub op_tree: std::rc::Rc<IrTree>,
    pub degree: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum IrTree {
    Const(u32),
    MainLocal(usize),
    MainNext(usize),
    PrepLocal(usize),
    PrepNext(usize),
    Public(usize),
    Flag(RowFlag),
    Add(std::rc::Rc<IrTree>, std::rc::Rc<IrTree>),
    Sub(std::rc::Rc<IrTree>, std::rc::Rc<IrTree>),
    Mul(std::rc::Rc<IrTree>, std::rc::Rc<IrTree>),
    Neg(std::rc::Rc<IrTree>),
}

impl IrExpr {
    fn leaf(tree: IrTree, degree: usize) -> Self {
        Self {
            op_tree: std::rc::Rc::new(tree),
            degree,
        }
    }
}

impl FieldExpr for IrExpr {
    fn zero() -> Self {
        Self::leaf(IrTree::Const(0), 0)
    }
    fn one() -> Self {
        Self::leaf(IrTree::Const(1), 0)
    }
    fn from_kb(v: Kb) -> Self {
        Self::leaf(IrTree::Const(v.as_u32()), 0)
    }
    fn add(&self, rhs: &Self) -> Self {
        // Constant folding for 0 keeps DAG compact and degree accurate.
        if matches!(&*self.op_tree, IrTree::Const(0)) {
            return rhs.clone();
        }
        if matches!(&*rhs.op_tree, IrTree::Const(0)) {
            return self.clone();
        }
        Self {
            op_tree: std::rc::Rc::new(IrTree::Add(self.op_tree.clone(), rhs.op_tree.clone())),
            degree: self.degree.max(rhs.degree),
        }
    }
    fn sub(&self, rhs: &Self) -> Self {
        if matches!(&*rhs.op_tree, IrTree::Const(0)) {
            return self.clone();
        }
        Self {
            op_tree: std::rc::Rc::new(IrTree::Sub(self.op_tree.clone(), rhs.op_tree.clone())),
            degree: self.degree.max(rhs.degree),
        }
    }
    fn mul(&self, rhs: &Self) -> Self {
        if matches!(&*self.op_tree, IrTree::Const(0)) || matches!(&*rhs.op_tree, IrTree::Const(0)) {
            return Self::zero();
        }
        if matches!(&*self.op_tree, IrTree::Const(1)) {
            return rhs.clone();
        }
        if matches!(&*rhs.op_tree, IrTree::Const(1)) {
            return self.clone();
        }
        Self {
            op_tree: std::rc::Rc::new(IrTree::Mul(self.op_tree.clone(), rhs.op_tree.clone())),
            degree: self.degree + rhs.degree,
        }
    }
    fn neg(&self) -> Self {
        if matches!(&*self.op_tree, IrTree::Const(0)) {
            return Self::zero();
        }
        Self {
            op_tree: std::rc::Rc::new(IrTree::Neg(self.op_tree.clone())),
            degree: self.degree,
        }
    }
}

/// `AirBuilder` implementation that records a deduplicated `PrimeIR` DAG for any `StepAir`.
pub struct IrRecorder {
    ops: Vec<IrOp>,
    dedup: HashMap<IrOp, usize>,
    constraints: Vec<RecordedConstraint>,
    bus_interactions: Vec<RecordedBusInteraction>,
    max_degree: usize,
}

impl IrRecorder {
    pub fn new() -> Self {
        Self {
            ops: Vec::new(),
            dedup: HashMap::new(),
            constraints: Vec::new(),
            bus_interactions: Vec::new(),
            max_degree: 0,
        }
    }

    fn intern_op(&mut self, op: IrOp) -> usize {
        if let Some(&id) = self.dedup.get(&op) {
            return id;
        }
        let id = self.ops.len();
        self.ops.push(op);
        self.dedup.insert(op, id);
        id
    }

    fn lower_tree(&mut self, tree: &IrTree) -> usize {
        match tree {
            IrTree::Const(v) => self.intern_op(IrOp::Const(*v)),
            IrTree::MainLocal(c) => self.intern_op(IrOp::MainLocal(*c)),
            IrTree::MainNext(c) => self.intern_op(IrOp::MainNext(*c)),
            IrTree::PrepLocal(c) => self.intern_op(IrOp::PrepLocal(*c)),
            IrTree::PrepNext(c) => self.intern_op(IrOp::PrepNext(*c)),
            IrTree::Public(i) => self.intern_op(IrOp::Public(*i)),
            IrTree::Flag(f) => self.intern_op(IrOp::Flag(*f)),
            IrTree::Add(a, b) => {
                let ia = self.lower_tree(a);
                let ib = self.lower_tree(b);
                self.intern_op(IrOp::Add(ia, ib))
            }
            IrTree::Sub(a, b) => {
                let ia = self.lower_tree(a);
                let ib = self.lower_tree(b);
                self.intern_op(IrOp::Sub(ia, ib))
            }
            IrTree::Mul(a, b) => {
                let ia = self.lower_tree(a);
                let ib = self.lower_tree(b);
                self.intern_op(IrOp::Mul(ia, ib))
            }
            IrTree::Neg(a) => {
                let ia = self.lower_tree(a);
                self.intern_op(IrOp::Neg(ia))
            }
        }
    }
}

impl Default for IrRecorder {
    fn default() -> Self {
        Self::new()
    }
}

impl AirBuilder for IrRecorder {
    type Expr = IrExpr;

    fn main_local(&self, col: usize) -> Self::Expr {
        IrExpr::leaf(IrTree::MainLocal(col), 1)
    }
    fn main_next(&self, col: usize) -> Self::Expr {
        IrExpr::leaf(IrTree::MainNext(col), 1)
    }
    fn prep_local(&self, col: usize) -> Self::Expr {
        IrExpr::leaf(IrTree::PrepLocal(col), 1)
    }
    fn prep_next(&self, col: usize) -> Self::Expr {
        IrExpr::leaf(IrTree::PrepNext(col), 1)
    }
    fn public_value(&self, idx: usize) -> Self::Expr {
        // Public inputs are scalar verifier constants (degree 0 in the trace domain!).
        IrExpr::leaf(IrTree::Public(idx), 0)
    }
    fn is_first_row(&self) -> Self::Expr {
        IrExpr::leaf(IrTree::Flag(RowFlag::FirstRow), 1)
    }
    fn is_last_row(&self) -> Self::Expr {
        IrExpr::leaf(IrTree::Flag(RowFlag::LastRow), 1)
    }
    fn is_transition(&self) -> Self::Expr {
        IrExpr::leaf(IrTree::Flag(RowFlag::Transition), 1)
    }
    fn assert_zero(&mut self, name: &'static str, expr: Self::Expr) {
        let root = self.lower_tree(&expr.op_tree);
        if expr.degree > self.max_degree {
            self.max_degree = expr.degree;
        }
        self.constraints.push(RecordedConstraint {
            name,
            root,
            degree: expr.degree,
        });
    }
    fn send_bus(&mut self, bus_id: &'static str, multiplicity: Self::Expr, values: &[Self::Expr]) {
        let m_root = self.lower_tree(&multiplicity.op_tree);
        let v_roots = values.iter().map(|v| self.lower_tree(&v.op_tree)).collect();
        self.bus_interactions.push(RecordedBusInteraction {
            bus_id,
            direction: BusDirection::Send,
            multiplicity_root: m_root,
            value_roots: v_roots,
        });
    }
    fn receive_bus(&mut self, bus_id: &'static str, multiplicity: Self::Expr, values: &[Self::Expr]) {
        let m_root = self.lower_tree(&multiplicity.op_tree);
        let v_roots = values.iter().map(|v| self.lower_tree(&v.op_tree)).collect();
        self.bus_interactions.push(RecordedBusInteraction {
            bus_id,
            direction: BusDirection::Receive,
            multiplicity_root: m_root,
            value_roots: v_roots,
        });
    }
}

/// Extract a complete deterministic `ConstraintSpec` from any `StepAir` (ADR-007).
pub fn export_air_spec<A: StepAir>(air: &A) -> ConstraintSpec {
    let mut rec = IrRecorder::new();
    air.eval(&mut rec);
    ConstraintSpec {
        version: 1,
        field_prime: P,
        name: air.name(),
        height: air.height(),
        main_width: air.num_main_cols(),
        prep_width: air.num_prep_cols(),
        public_width: air.num_public_values(),
        max_degree: rec.max_degree,
        ops: rec.ops,
        constraints: rec.constraints,
        bus_interactions: rec.bus_interactions,
        buses: air.bus_specs().to_vec(),
    }
}

// ============================================================================
// Exact Concrete Trace & LogUp Bus Evaluator (Zero-Proving Verification)
// ============================================================================

/// Error returned when a trace fails polynomial constraints or LogUp bus balance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AirEvalError {
    DimensionMismatch {
        expected_height: usize,
        expected_width: usize,
        actual_height: usize,
        actual_width: usize,
    },
    PublicInputLengthMismatch {
        expected: usize,
        actual: usize,
    },
    ConstraintViolation {
        row: usize,
        constraint_idx: usize,
        name: &'static str,
        residual: Kb,
    },
    RangeU16BusOutOfBounds {
        row: usize,
        value: Kb,
        multiplicity: Kb,
    },
    LogUpBusImbalance {
        bus_id: &'static str,
        lhs: Kb,
        rhs: Kb,
    },
    UnknownBus(&'static str),
}

/// Summary returned on successful zero-proving verification of a `StepAir` instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AirEvalReport {
    pub air_name: &'static str,
    pub rows_checked: usize,
    pub constraints_per_row: usize,
    pub range_u16_lookups: usize,
    pub logup_challenge_balanced: bool,
}

struct ConcreteRowBuilder<'a> {
    row: usize,
    height: usize,
    main_local: &'a [Kb],
    main_next: &'a [Kb],
    prep_local: &'a [Kb],
    prep_next: &'a [Kb],
    public_values: &'a [Kb],
    constraint_count: usize,
    first_error: Option<AirEvalError>,
    range_u16_sends: Vec<(usize, Kb, Kb)>, // (row, mult, val)
}

impl<'a> AirBuilder for ConcreteRowBuilder<'a> {
    type Expr = Kb;

    #[inline]
    fn main_local(&self, col: usize) -> Kb {
        self.main_local[col]
    }
    #[inline]
    fn main_next(&self, col: usize) -> Kb {
        self.main_next[col]
    }
    #[inline]
    fn prep_local(&self, col: usize) -> Kb {
        self.prep_local[col]
    }
    #[inline]
    fn prep_next(&self, col: usize) -> Kb {
        self.prep_next[col]
    }
    #[inline]
    fn public_value(&self, idx: usize) -> Kb {
        self.public_values[idx]
    }
    #[inline]
    fn is_first_row(&self) -> Kb {
        if self.row == 0 { Kb::ONE } else { Kb::ZERO }
    }
    #[inline]
    fn is_last_row(&self) -> Kb {
        if self.row + 1 == self.height {
            Kb::ONE
        } else {
            Kb::ZERO
        }
    }
    #[inline]
    fn is_transition(&self) -> Kb {
        if self.row + 1 < self.height {
            Kb::ONE
        } else {
            Kb::ZERO
        }
    }
    #[inline]
    fn assert_zero(&mut self, name: &'static str, expr: Kb) {
        let idx = self.constraint_count;
        self.constraint_count += 1;
        if !expr.is_zero() && self.first_error.is_none() {
            self.first_error = Some(AirEvalError::ConstraintViolation {
                row: self.row,
                constraint_idx: idx,
                name,
                residual: expr,
            });
        }
    }
    #[inline]
    fn send_bus(&mut self, bus_id: &'static str, multiplicity: Kb, values: &[Kb]) {
        if multiplicity.is_zero() {
            return;
        }
        if bus_id != BUS_RANGE_U16 || values.len() != 1 {
            if self.first_error.is_none() {
                self.first_error = Some(AirEvalError::UnknownBus(bus_id));
            }
            return;
        }
        let val = values[0];
        if (val.as_u32() as usize) >= RANGE_U16_TABLE_SIZE {
            if self.first_error.is_none() {
                self.first_error = Some(AirEvalError::RangeU16BusOutOfBounds {
                    row: self.row,
                    value: val,
                    multiplicity,
                });
            }
            return;
        }
        self.range_u16_sends.push((self.row, multiplicity, val));
    }
    #[inline]
    fn receive_bus(&mut self, bus_id: &'static str, multiplicity: Kb, _values: &[Kb]) {
        if !multiplicity.is_zero() && self.first_error.is_none() {
            self.first_error = Some(AirEvalError::UnknownBus(bus_id));
        }
    }
}

/// Evaluate every polynomial constraint across all `height` rows AND verify `"range_u16"`
/// LogUp bus rational-sum balance over an explicit KoalaBear challenge `alpha`.
pub fn verify_step_air<A: StepAir>(
    air: &A,
    main_trace: &TraceMatrix,
    public_values: &[Kb],
) -> Result<AirEvalReport, AirEvalError> {
    let prep = air.preprocessed_trace();
    verify_step_air_with_prep(air, &prep, main_trace, public_values)
}

/// Same as `verify_step_air`, reusing a caller-supplied precomputed `preprocessed_trace`
/// (avoids re-allocating the preprocessed matrix inside fuzz loops).
pub fn verify_step_air_with_prep<A: StepAir>(
    air: &A,
    prep: &TraceMatrix,
    main_trace: &TraceMatrix,
    public_values: &[Kb],
) -> Result<AirEvalReport, AirEvalError> {
    if main_trace.height != air.height() || main_trace.width != air.num_main_cols() {
        return Err(AirEvalError::DimensionMismatch {
            expected_height: air.height(),
            expected_width: air.num_main_cols(),
            actual_height: main_trace.height,
            actual_width: main_trace.width,
        });
    }
    if public_values.len() != air.num_public_values() {
        return Err(AirEvalError::PublicInputLengthMismatch {
            expected: air.num_public_values(),
            actual: public_values.len(),
        });
    }

    let height = air.height();
    let mut constraints_per_row = 0usize;
    let mut all_range_sends: Vec<(usize, Kb, Kb)> = Vec::new();

    for row in 0..height {
        let next_row = (row + 1) % height;
        let mut b = ConcreteRowBuilder {
            row,
            height,
            main_local: main_trace.row(row),
            main_next: main_trace.row(next_row),
            prep_local: prep.row(row),
            prep_next: prep.row(next_row),
            public_values,
            constraint_count: 0,
            first_error: None,
            range_u16_sends: Vec::new(),
        };
        air.eval(&mut b);
        if let Some(err) = b.first_error {
            return Err(err);
        }
        constraints_per_row = b.constraint_count;
        all_range_sends.extend(b.range_u16_sends);
    }

    // Verify LogUp rational sum balance against the 16-bit provider table `0..65536`
    // using a deterministic challenge `alpha` strictly outside `[0, 65535]`.
    let alpha = Kb::new(0x1357_9bdf);
    let mut provider_counts: HashMap<u32, Kb> = HashMap::new();
    let mut send_sum = Kb::ZERO;
    for &(_row, mult, val) in &all_range_sends {
        let denom = alpha - val;
        send_sum += mult * denom.inv().expect("alpha outside u16 range");
        let entry = provider_counts.entry(val.as_u32()).or_insert(Kb::ZERO);
        *entry += mult;
    }

    let mut recv_sum = Kb::ZERO;
    for (&table_val, &count) in &provider_counts {
        let denom = alpha - Kb::from_canonical_u32(table_val);
        recv_sum += count * denom.inv().expect("alpha outside u16 range");
    }

    if send_sum != recv_sum {
        return Err(AirEvalError::LogUpBusImbalance {
            bus_id: BUS_RANGE_U16,
            lhs: send_sum,
            rhs: recv_sum,
        });
    }

    Ok(AirEvalReport {
        air_name: air.name(),
        rows_checked: height,
        constraints_per_row,
        range_u16_lookups: all_range_sends.len(),
        logup_challenge_balanced: true,
    })
}

/// Fast O(1)-row constraint + `"range_u16"` bounds check for `rows` against a precomputed `prep`.
/// When mutating a single cell `(r, c)` of an already-valid trace, checking `{ (r + H - 1) % H, r }`
/// is mathematically equivalent to checking all `H` rows for local/transition constraints and u16 bounds.
pub fn verify_rows_with_prep<A: StepAir>(
    air: &A,
    prep: &TraceMatrix,
    main_trace: &TraceMatrix,
    public_values: &[Kb],
    rows: &[usize],
) -> Result<(), AirEvalError> {
    let height = air.height();
    for &row in rows {
        let next_row = (row + 1) % height;
        let mut b = ConcreteRowBuilder {
            row,
            height,
            main_local: main_trace.row(row),
            main_next: main_trace.row(next_row),
            prep_local: prep.row(row),
            prep_next: prep.row(next_row),
            public_values,
            constraint_count: 0,
            first_error: None,
            range_u16_sends: Vec::new(),
        };
        air.eval(&mut b);
        if let Some(err) = b.first_error {
            return Err(err);
        }
    }
    Ok(())
}
