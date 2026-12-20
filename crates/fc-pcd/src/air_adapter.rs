//! Zero-drift Plonky3 `0.9.0-rc.2` (`p3-batch-stark` + `p3-lookup::LogUpGadget`) adapter
//! for `fc-air` (`MintAir`, `TransferAir`, `PolicyAir`) + compact height-`H` `"range_u16"`
//! 2-byte LogUp decomposition provider (`RangeU16DecompAir`).
//!
//! Guarantees:
//! - `fc-air` remains 100% zero-dependency and unmodified (single source of truth for
//!   `fc-sim`, Plonky3+WHIR proving, and Phase 6 Lean 4 `PrimeIR` export).
//! - Every `assert_zero` and `send_bus("range_u16", mult, &[val])` emitted by `StepAir::eval`
//!   is proved inside the KoalaBear + Poseidon2-16 WHIR batch-STARK.
//! - Deterministic `CommonData` / `ProverData` per `StepKind` are cached via `OnceLock`, and
//!   the verifier checks against the circuit's exact deterministic preprocessed commitment root.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use fc_air::{
    AirBuilder as FcAirBuilder, BUS_RANGE_U16, FOLD_HEIGHT, FOLD_MAIN_WIDTH, FOLD_NUM_PUBLIC,
    FOLD_PREP_WIDTH, FieldExpr, FoldAir, Kb, MINT_HEIGHT, MINT_MAIN_WIDTH, MINT_NUM_PUBLIC,
    MINT_PREP_WIDTH, MintAir, POLICY_HEIGHT, POLICY_MAIN_WIDTH, POLICY_NUM_PUBLIC,
    POLICY_PREP_WIDTH, PolicyAir, StepAir, TRANSFER_HEIGHT, TRANSFER_MAIN_WIDTH,
    TRANSFER_NUM_PUBLIC, TRANSFER_PREP_WIDTH, TraceMatrix, TransferAir,
};
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_batch_stark::{
    BatchProof, CommonData, ProverData, StarkGenericConfig, StarkInstance, prove_batch,
    verify_batch,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::default_koalabear_poseidon2_16;
use p3_lookup::{Count, InteractionBuilder};
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::StarkConfig;
use serde::{Deserialize, Serialize};

use crate::whir_pcs::{
    Challenge, P2Challenger, P2Commitment, Poseidon2WhirPcs, Val, WhirSecurityParams,
    hash_poseidon2_sponge, make_poseidon2_challenger,
};

pub const BUS_RANGE_U8: &str = "fc_range_u8_v1";
pub const DOMAIN_STEP_VK_DIGEST: u32 = 0x4643_564B; // "FCVK"
pub const DOMAIN_WHIR_TRANSCRIPT_DIGEST: u32 = 0x4643_5754; // "FCWT"

pub type FcStarkConfig = StarkConfig<Poseidon2WhirPcs, Challenge, P2Challenger>;

/// Build the canonical 120-bit post-quantum KoalaBear + Poseidon2-16 WHIR `StarkConfig`.
pub fn make_fc_whir_stark_config() -> FcStarkConfig {
    let params = WhirSecurityParams::pq_120();
    StarkConfig::new(Poseidon2WhirPcs::new(params), make_poseidon2_challenger())
        .with_lookup_proof_of_work_bits(params.lookup_pow_bits)
        .with_ood_proof_of_work_bits(params.ood_pow_bits)
}

/// Discriminator identifying which non-uniform `fc-air` step circuit a proof attests to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum StepKind {
    Mint = 1,
    Transfer = 2,
    Policy = 3,
    Fold = 4,
}

impl StepKind {
    pub const fn name(self) -> &'static str {
        match self {
            StepKind::Mint => "MintAir",
            StepKind::Transfer => "TransferAir",
            StepKind::Policy => "PolicyAir",
            StepKind::Fold => "FoldAir",
        }
    }

    pub const fn height(self) -> usize {
        match self {
            StepKind::Mint => MINT_HEIGHT,
            StepKind::Transfer => TRANSFER_HEIGHT,
            StepKind::Policy => POLICY_HEIGHT,
            StepKind::Fold => FOLD_HEIGHT,
        }
    }

    pub const fn log_height(self) -> usize {
        self.height().trailing_zeros() as usize
    }

    pub const fn main_width(self) -> usize {
        match self {
            StepKind::Mint => MINT_MAIN_WIDTH,
            StepKind::Transfer => TRANSFER_MAIN_WIDTH,
            StepKind::Policy => POLICY_MAIN_WIDTH,
            StepKind::Fold => FOLD_MAIN_WIDTH,
        }
    }

    pub const fn prep_width(self) -> usize {
        match self {
            StepKind::Mint => MINT_PREP_WIDTH,
            StepKind::Transfer => TRANSFER_PREP_WIDTH,
            StepKind::Policy => POLICY_PREP_WIDTH,
            StepKind::Fold => FOLD_PREP_WIDTH,
        }
    }

    pub const fn num_public_values(self) -> usize {
        match self {
            StepKind::Mint => MINT_NUM_PUBLIC,
            StepKind::Transfer => TRANSFER_NUM_PUBLIC,
            StepKind::Policy => POLICY_NUM_PUBLIC,
            StepKind::Fold => FOLD_NUM_PUBLIC,
        }
    }

    pub fn preprocessed_matrix(self) -> RowMajorMatrix<Val> {
        let tm = match self {
            StepKind::Mint => MintAir.preprocessed_trace(),
            StepKind::Transfer => TransferAir.preprocessed_trace(),
            StepKind::Policy => PolicyAir.preprocessed_trace(),
            StepKind::Fold => FoldAir.preprocessed_trace(),
        };
        // Append one normalized `prep_is_first` column (`1` on row 0, `0` elsewhere).
        // Plonky3's built-in `is_first_row()` selector is unnormalized (`Z_H(X)/(X-1)` = `H` at row 0),
        // which is fine for `assert_zero` but mismatches `LogUpGadget::generate_permutation` (`1` at row 0)
        // when used as a LogUp multiplicity!
        let h = tm.height;
        let w = tm.width;
        let new_w = w + 1;
        let mut vals = Vec::with_capacity(h * new_w);
        for r in 0..h {
            let row = tm.row(r);
            for &v in row {
                vals.push(kb_to_val(v));
            }
            vals.push(if r == 0 { Val::ONE } else { Val::ZERO });
        }
        RowMajorMatrix::new(vals, new_w)
    }
}

#[inline]
pub fn kb_to_val(k: Kb) -> Val {
    Val::from_u32(k.as_u32())
}

#[inline]
pub fn val_to_kb(v: Val) -> Kb {
    Kb::from_canonical_u32(v.as_canonical_u32())
}

pub fn trace_to_rmm(tm: &TraceMatrix) -> RowMajorMatrix<Val> {
    let vals: Vec<Val> = tm.values.iter().copied().map(kb_to_val).collect();
    RowMajorMatrix::new(vals, tm.width)
}

// ============================================================================
// `fc_air::FieldExpr` & `fc_air::AirBuilder` -> Plonky3 `p3_air::AirBuilder` Bridge
// ============================================================================

#[derive(Clone)]
pub struct P3ExprWrap<E>(pub E);

impl<E: PrimeCharacteristicRing + Clone> FieldExpr for P3ExprWrap<E> {
    #[inline]
    fn zero() -> Self {
        Self(E::ZERO)
    }

    #[inline]
    fn one() -> Self {
        Self(E::ONE)
    }

    #[inline]
    fn from_kb(v: Kb) -> Self {
        Self(E::from_u32(v.as_u32()))
    }

    #[inline]
    fn add(&self, rhs: &Self) -> Self {
        Self(self.0.clone() + rhs.0.clone())
    }

    #[inline]
    fn sub(&self, rhs: &Self) -> Self {
        Self(self.0.clone() - rhs.0.clone())
    }

    #[inline]
    fn mul(&self, rhs: &Self) -> Self {
        Self(self.0.clone() * rhs.0.clone())
    }

    #[inline]
    fn neg(&self) -> Self {
        Self(-self.0.clone())
    }
}

struct P3BuilderBridge<'a, AB> {
    inner: &'a mut AB,
    prep_is_first_col: usize,
}

impl<'a, AB> FcAirBuilder for P3BuilderBridge<'a, AB>
where
    AB: AirBuilder<F = Val> + InteractionBuilder,
{
    type Expr = P3ExprWrap<AB::Expr>;

    #[inline]
    fn main_local(&self, col: usize) -> Self::Expr {
        P3ExprWrap(self.inner.main().current_slice()[col].clone().into())
    }

    #[inline]
    fn main_next(&self, col: usize) -> Self::Expr {
        P3ExprWrap(self.inner.main().next_slice()[col].clone().into())
    }

    #[inline]
    fn prep_local(&self, col: usize) -> Self::Expr {
        P3ExprWrap(self.inner.preprocessed().current_slice()[col].clone().into())
    }

    #[inline]
    fn prep_next(&self, col: usize) -> Self::Expr {
        P3ExprWrap(self.inner.preprocessed().next_slice()[col].clone().into())
    }

    #[inline]
    fn public_value(&self, idx: usize) -> Self::Expr {
        P3ExprWrap(self.inner.public_values()[idx].clone().into())
    }

    #[inline]
    fn is_first_row(&self) -> Self::Expr {
        P3ExprWrap(
            self.inner.preprocessed().current_slice()[self.prep_is_first_col]
                .clone()
                .into(),
        )
    }

    #[inline]
    fn is_last_row(&self) -> Self::Expr {
        P3ExprWrap(self.inner.is_last_row())
    }

    #[inline]
    fn is_transition(&self) -> Self::Expr {
        P3ExprWrap(self.inner.is_transition())
    }

    #[inline]
    fn assert_zero(&mut self, _name: &'static str, expr: Self::Expr) {
        self.inner.assert_zero(expr.0);
    }

    #[inline]
    fn send_bus(&mut self, bus_id: &'static str, multiplicity: Self::Expr, values: &[Self::Expr]) {
        let fields: Vec<AB::Expr> = values.iter().map(|v| v.0.clone()).collect();
        self.inner
            .push_interaction(bus_id, fields, Count::bounded(multiplicity.0, 1));
    }

    #[inline]
    fn receive_bus(
        &mut self,
        bus_id: &'static str,
        multiplicity: Self::Expr,
        values: &[Self::Expr],
    ) {
        let fields: Vec<AB::Expr> = values.iter().map(|v| v.0.clone()).collect();
        self.inner
            .push_interaction(bus_id, fields, Count::provided(-multiplicity.0));
    }
}

// ============================================================================
// Height-`H` `"range_u16"` 2-Byte LogUp Decomposition Provider (`RangeU16DecompAir`)
// ============================================================================

/// Compact `H`-row (`H = 512` or `1024`) range-check provider proving every value received
/// on `"range_u16"` decomposes into `lo + 256 * hi` with `lo, hi ∈ {0..255}` verified via
/// `"fc_range_u8_v1"` against the 256-entry preprocessed `[0..255]` table in rows `0..256`.
///
/// Main columns (width 4): `[lo, hi, mult_u16, mult_u8]`
/// Preprocessed columns (width 2): `[prep_u8_val, prep_u8_active]`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeU16DecompAir {
    pub height: usize,
}

impl RangeU16DecompAir {
    pub const MAIN_WIDTH: usize = 4;
    pub const PREP_WIDTH: usize = 2;

    pub fn build_preprocessed(&self) -> RowMajorMatrix<Val> {
        assert!(self.height >= 256 && self.height.is_power_of_two());
        let mut vals = vec![Val::ZERO; self.height * Self::PREP_WIDTH];
        for r in 0..256 {
            vals[r * 2] = Val::from_u32(r as u32);
            vals[r * 2 + 1] = Val::ONE;
        }
        RowMajorMatrix::new(vals, Self::PREP_WIDTH)
    }
}

/// Unified 2-instance batch AIR `[Step(kind), RangeU16Decomp { height }]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FcBatchAir {
    Step(StepKind),
    RangeU16Decomp(RangeU16DecompAir),
}

impl BaseAir<Val> for FcBatchAir {
    fn width(&self) -> usize {
        match self {
            FcBatchAir::Step(k) => k.main_width(),
            FcBatchAir::RangeU16Decomp(_) => RangeU16DecompAir::MAIN_WIDTH,
        }
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<Val>> {
        match self {
            FcBatchAir::Step(k) => Some(k.preprocessed_matrix()),
            FcBatchAir::RangeU16Decomp(r) => Some(r.build_preprocessed()),
        }
    }

    fn preprocessed_width(&self) -> usize {
        match self {
            FcBatchAir::Step(k) => k.prep_width() + 1,
            FcBatchAir::RangeU16Decomp(_) => RangeU16DecompAir::PREP_WIDTH,
        }
    }

    fn main_next_row_columns(&self) -> Vec<usize> {
        match self {
            FcBatchAir::Step(k) => (0..k.main_width()).collect(),
            FcBatchAir::RangeU16Decomp(_) => Vec::new(),
        }
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        // Neither `StepAir` nor `RangeU16DecompAir` ever reads `prep_next`!
        Vec::new()
    }

    fn num_public_values(&self) -> usize {
        match self {
            FcBatchAir::Step(k) => k.num_public_values(),
            FcBatchAir::RangeU16Decomp(_) => 0,
        }
    }
}

impl<AB> Air<AB> for FcBatchAir
where
    AB: AirBuilder<F = Val> + InteractionBuilder,
{
    fn eval(&self, builder: &mut AB) {
        match self {
            FcBatchAir::Step(kind) => {
                let mut bridge = P3BuilderBridge {
                    inner: builder,
                    prep_is_first_col: kind.prep_width(),
                };
                match kind {
                    StepKind::Mint => MintAir.eval(&mut bridge),
                    StepKind::Transfer => TransferAir.eval(&mut bridge),
                    StepKind::Policy => PolicyAir.eval(&mut bridge),
                    StepKind::Fold => FoldAir.eval(&mut bridge),
                }
            }
            FcBatchAir::RangeU16Decomp(_) => {
                let main = builder.main();
                let local = main.current_slice();
                let lo: AB::Expr = local[0].clone().into();
                let hi: AB::Expr = local[1].clone().into();
                let mult_u16: AB::Expr = local[2].clone().into();
                let mult_u8: AB::Expr = local[3].clone().into();

                let prep = builder.preprocessed();
                let prep_local = prep.current_slice();
                let prep_u8_val: AB::Expr = prep_local[0].clone().into();
                let prep_u8_active: AB::Expr = prep_local[1].clone().into();

                // Canonical zeroing of `mult_u8` on inactive table rows `256..height`.
                builder.assert_zero((AB::Expr::ONE - prep_u8_active.clone()) * mult_u8.clone());

                // 1. Prove `lo ∈ [0, 255]` and `hi ∈ [0, 255]` via `"fc_range_u8_v1"`.
                builder.push_interaction(
                    BUS_RANGE_U8,
                    [lo.clone()],
                    Count::bounded(AB::Expr::ONE, 1),
                );
                builder.push_interaction(
                    BUS_RANGE_U8,
                    [hi.clone()],
                    Count::bounded(AB::Expr::ONE, 1),
                );
                builder.push_interaction(
                    BUS_RANGE_U8,
                    [prep_u8_val],
                    Count::provided(-(prep_u8_active * mult_u8)),
                );

                // 2. Provide `lo + 256 * hi ∈ [0, 65535]` to `"range_u16"`.
                let composed_u16 = lo + AB::Expr::from_u32(256) * hi;
                builder.push_interaction(
                    BUS_RANGE_U16,
                    [composed_u16],
                    Count::provided(-mult_u16),
                );
            }
        }
    }
}

// ============================================================================
// Witness Collector for `RangeU16DecompAir`
// ============================================================================

struct RangeSendCollector<'a> {
    row: usize,
    height: usize,
    main_local: &'a [Kb],
    main_next: &'a [Kb],
    prep_local: &'a [Kb],
    prep_next: &'a [Kb],
    public_values: &'a [Kb],
    counts: &'a mut BTreeMap<u32, u64>,
    out_of_range: Option<u32>,
}

impl<'a> FcAirBuilder for RangeSendCollector<'a> {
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
    fn assert_zero(&mut self, _name: &'static str, _expr: Kb) {}
    #[inline]
    fn send_bus(&mut self, bus_id: &'static str, multiplicity: Kb, values: &[Kb]) {
        if multiplicity.is_zero() || bus_id != BUS_RANGE_U16 || values.len() != 1 {
            return;
        }
        let v = values[0].as_u32();
        if v >= 65_536 {
            self.out_of_range = Some(v);
            return;
        }
        *self.counts.entry(v).or_insert(0) += multiplicity.as_u32() as u64;
    }
    #[inline]
    fn receive_bus(&mut self, _bus_id: &'static str, _multiplicity: Kb, _values: &[Kb]) {}
}

/// Build the `H × 4` witness matrix for `RangeU16DecompAir` matching `(kind, step_trace, public_values)`.
pub fn build_range_u16_decomp_trace(
    kind: StepKind,
    step_trace: &TraceMatrix,
    public_values: &[Kb],
) -> Result<RowMajorMatrix<Val>, String> {
    let h = kind.height();
    if step_trace.height != h || step_trace.width != kind.main_width() {
        return Err("step_trace dimensions mismatch".into());
    }
    if public_values.len() != kind.num_public_values() {
        return Err("public_values length mismatch".into());
    }
    let prep = match kind {
        StepKind::Mint => MintAir.preprocessed_trace(),
        StepKind::Transfer => TransferAir.preprocessed_trace(),
        StepKind::Policy => PolicyAir.preprocessed_trace(),
        StepKind::Fold => FoldAir.preprocessed_trace(),
    };

    let mut u16_counts: BTreeMap<u32, u64> = BTreeMap::new();
    for row in 0..h {
        let next = (row + 1) % h;
        let mut col = RangeSendCollector {
            row,
            height: h,
            main_local: step_trace.row(row),
            main_next: step_trace.row(next),
            prep_local: prep.row(row),
            prep_next: prep.row(next),
            public_values,
            counts: &mut u16_counts,
            out_of_range: None,
        };
        match kind {
            StepKind::Mint => MintAir.eval(&mut col),
            StepKind::Transfer => TransferAir.eval(&mut col),
            StepKind::Policy => PolicyAir.eval(&mut col),
            StepKind::Fold => FoldAir.eval(&mut col),
        }
        if let Some(bad) = col.out_of_range {
            return Err(format!("range_u16 witness value {bad} >= 65536"));
        }
    }

    if u16_counts.len() > h {
        return Err(format!(
            "distinct range_u16 count {} exceeds table height {h}",
            u16_counts.len()
        ));
    }

    let mut vals = vec![Val::ZERO; h * RangeU16DecompAir::MAIN_WIDTH];
    let mut u8_counts = [0u64; 256];

    for (r, (&v, &cnt)) in u16_counts.iter().enumerate() {
        let lo = (v & 0xff) as usize;
        let hi = ((v >> 8) & 0xff) as usize;
        vals[r * 4] = Val::from_u32(lo as u32);
        vals[r * 4 + 1] = Val::from_u32(hi as u32);
        vals[r * 4 + 2] = Val::from_u64(cnt);
        u8_counts[lo] += 1;
        u8_counts[hi] += 1;
    }

    let unused_rows = (h - u16_counts.len()) as u64;
    u8_counts[0] += 2 * unused_rows;

    for b in 0..256 {
        vals[b * 4 + 3] = Val::from_u64(u8_counts[b]);
    }

    Ok(RowMajorMatrix::new(vals, RangeU16DecompAir::MAIN_WIDTH))
}

// ============================================================================
// Cached Circuit Keys (`PreparedCircuit`) + Proving / Verifying Entrypoints
// ============================================================================

pub struct PreparedCircuit {
    pub kind: StepKind,
    pub config: FcStarkConfig,
    pub airs: [FcBatchAir; 2],
    pub prover_data: ProverData<FcStarkConfig>,
}

impl PreparedCircuit {
    fn build(kind: StepKind) -> Self {
        let config = make_fc_whir_stark_config();
        let h = kind.height();
        let log_h = kind.log_height();
        let airs = [
            FcBatchAir::Step(kind),
            FcBatchAir::RangeU16Decomp(RangeU16DecompAir { height: h }),
        ];
        // Use degree-9 LogUp packing on PolicyAir (`2^3 + 1 = 9`, 8 quotient chunks <= blowup 16)
        // so 230 range_u16 interactions pack 8-per-column (~29 EF4 cols instead of ~58 EF4 cols!).
        let overrides = match kind {
            StepKind::Policy => vec![9, 0],
            StepKind::Mint | StepKind::Transfer | StepKind::Fold => vec![0, 0],
        };
        let prover_data = ProverData::from_airs_and_degrees_with_lookup_budgets(
            &config,
            &airs,
            &[log_h, log_h],
            &overrides,
            config.pcs().params.init_log_inv_rate,
        )
        .expect("deterministic FcBatchAir ProverData setup must succeed");
        Self {
            kind,
            config,
            airs,
            prover_data,
        }
    }

    pub fn preprocessed_commitment(&self) -> P2Commitment {
        self.prover_data
            .common
            .preprocessed
            .as_ref()
            .expect("FcBatchAir always commits preprocessed schedules")
            .commitment
    }

    pub fn common_data(&self) -> &CommonData<FcStarkConfig> {
        &self.prover_data.common
    }
}

static MINT_KEY: OnceLock<PreparedCircuit> = OnceLock::new();
static TRANSFER_KEY: OnceLock<PreparedCircuit> = OnceLock::new();
static POLICY_KEY: OnceLock<PreparedCircuit> = OnceLock::new();
static FOLD_KEY: OnceLock<PreparedCircuit> = OnceLock::new();

pub fn prepared_circuit(kind: StepKind) -> &'static PreparedCircuit {
    match kind {
        StepKind::Mint => MINT_KEY.get_or_init(|| PreparedCircuit::build(StepKind::Mint)),
        StepKind::Transfer => {
            TRANSFER_KEY.get_or_init(|| PreparedCircuit::build(StepKind::Transfer))
        }
        StepKind::Policy => POLICY_KEY.get_or_init(|| PreparedCircuit::build(StepKind::Policy)),
        StepKind::Fold => FOLD_KEY.get_or_init(|| PreparedCircuit::build(StepKind::Fold)),
    }
}

/// Deterministic 8-limb KoalaBear Poseidon2-16 verifier key digest for any `StepKind`,
/// binding its `StepKind`, dimensions, preprocessed Merkle commitment, and 120-bit WHIR params.
pub fn step_vk_digest(kind: StepKind) -> [Kb; 8] {
    let key = prepared_circuit(kind);
    let prep_comm: [Val; 8] = key.preprocessed_commitment().into();
    let params = key.config.pcs().params;
    let mut inputs = Vec::with_capacity(20);
    inputs.push(Val::from_u32(kind as u32));
    inputs.push(Val::from_u32(kind.height() as u32));
    inputs.push(Val::from_u32(kind.main_width() as u32));
    inputs.push(Val::from_u32(kind.num_public_values() as u32));
    inputs.push(Val::from_u32(params.init_log_inv_rate as u32));
    inputs.push(Val::from_u32(params.target_security_bits as u32));
    inputs.push(Val::from_u32(params.rlc_pow_bits as u32));
    inputs.push(Val::from_u32(params.query_pow_bits as u32));
    inputs.push(Val::from_u32(params.lookup_pow_bits as u32));
    inputs.push(Val::from_u32(params.ood_pow_bits as u32));
    inputs.extend_from_slice(&prep_comm);
    let perm = default_koalabear_poseidon2_16();
    let out = hash_poseidon2_sponge(&perm, DOMAIN_STEP_VK_DIGEST, &inputs);
    core::array::from_fn(|i| val_to_kb(out[i]))
}

/// Canonical `FoldAir` recursive verifier key root (`step_vk_digest(StepKind::Fold)`).
pub fn fold_vk_root() -> [Kb; 8] {
    step_vk_digest(StepKind::Fold)
}

/// Canonical `FoldAir` recursive verifier key root as raw `u32` words.
pub fn fold_vk_root_words() -> [u32; 8] {
    let d = fold_vk_root();
    core::array::from_fn(|i| d[i].as_u32())
}

/// Compute a deterministic KoalaBear Poseidon2-16 transcript digest binding serialized
/// WHIR proof commitments/openings (`proof_bytes`) and `public_values`.
/// Every 3 proof bytes pack injectively into one KoalaBear element (`< 2^24 < KOALABEAR_P`).
pub fn compute_whir_transcript_digest_from_bytes(
    proof_bytes: &[u8],
    public_values: &[Kb],
) -> [Kb; 8] {
    let num_chunks = proof_bytes.len().div_ceil(3);
    let mut vals = Vec::with_capacity(2 + num_chunks + public_values.len());
    vals.push(Val::from_u32(proof_bytes.len() as u32));
    vals.push(Val::from_u32(public_values.len() as u32));
    for chunk in proof_bytes.chunks(3) {
        let mut word = 0u32;
        for (i, &b) in chunk.iter().enumerate() {
            word |= (b as u32) << (8 * i);
        }
        vals.push(Val::from_u32(word));
    }
    for &pv in public_values {
        vals.push(kb_to_val(pv));
    }
    let perm = default_koalabear_poseidon2_16();
    let out = hash_poseidon2_sponge(&perm, DOMAIN_WHIR_TRANSCRIPT_DIGEST, &vals);
    core::array::from_fn(|i| val_to_kb(out[i]))
}

/// Compute the KoalaBear Poseidon2-16 WHIR transcript digest directly from a `BatchProof`.
pub fn compute_whir_transcript_digest(
    proof: &BatchProof<FcStarkConfig>,
    public_values: &[Kb],
) -> Result<[Kb; 8], String> {
    let bytes = postcard::to_allocvec(proof)
        .map_err(|e| format!("encode WHIR proof for transcript digest failed: {e}"))?;
    Ok(compute_whir_transcript_digest_from_bytes(&bytes, public_values))
}

/// Prove a single `StepKind` trace + public inputs using Plonky3 `p3_batch_stark` + 120-bit
/// KoalaBear Poseidon2-16 DEEP-WHIR.
pub fn prove_step_whir(
    kind: StepKind,
    step_trace: &TraceMatrix,
    public_values: &[Kb],
) -> Result<BatchProof<FcStarkConfig>, String> {
    let range_trace = build_range_u16_decomp_trace(kind, step_trace, public_values)?;
    let main_rmm = trace_to_rmm(step_trace);
    prove_step_whir_raw_matrices(kind, &main_rmm, &range_trace, public_values)
}

/// Low-level prover taking explicit `RowMajorMatrix<Val>` traces (also used by adversarial tests
/// to verify that `verify_step_whir` cryptographically rejects forged out-of-range `u16` traces!).
pub fn prove_step_whir_raw_matrices(
    kind: StepKind,
    step_rmm: &RowMajorMatrix<Val>,
    range_rmm: &RowMajorMatrix<Val>,
    public_values: &[Kb],
) -> Result<BatchProof<FcStarkConfig>, String> {
    let key = prepared_circuit(kind);
    let pvs_val: Vec<Val> = public_values.iter().copied().map(kb_to_val).collect();
    let traces = [step_rmm, range_rmm];
    let pvs = [pvs_val, Vec::new()];
    let instances = StarkInstance::new_multiple(&key.airs, &traces, &pvs);
    prove_batch(&key.config, &instances, &key.prover_data)
        .map_err(|e| format!("prove_batch({:?}) failed: {e:?}", kind))
}

/// Verify a `BatchProof<FcStarkConfig>` against `kind`'s deterministic preprocessed VK and `public_values`.
pub fn verify_step_whir(
    kind: StepKind,
    proof: &BatchProof<FcStarkConfig>,
    public_values: &[Kb],
) -> Result<(), String> {
    if public_values.len() != kind.num_public_values() {
        return Err(format!(
            "public_values length mismatch for {:?}: expected {}, got {}",
            kind,
            kind.num_public_values(),
            public_values.len()
        ));
    }
    let key = prepared_circuit(kind);
    let pvs_val: Vec<Val> = public_values.iter().copied().map(kb_to_val).collect();
    let pvs = [pvs_val, Vec::new()];
    verify_batch(&key.config, &key.airs, proof, &pvs, key.common_data())
        .map_err(|e| format!("verify_batch({:?}) failed: {e:?}", kind))
}
