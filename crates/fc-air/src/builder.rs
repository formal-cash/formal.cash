//! Generic `AirBuilder` trait, `FieldExpr` algebra, shared `"range_u16"` LogUp bus spec,
//! `TraceMatrix`, and reusable exact 64-bit / boolean / `IsZero` AIR constraint gadgets.
//!
//! Implementing every step AIR (`TransferAir`, `MintAir`, `PolicyAir`) generically over
//! `AirBuilder` guarantees **zero drift** between:
//! 1. `fc-sim` exact constraint checking + adversarial mutation fuzzing (Phase 3),
//! 2. Plonky3 `p3_air::Air<AB>` + WHIR proving (Phase 4), and
//! 3. `IrRecorder` deterministic `ConstraintSpec` (JSON/Lean) export (Phase 6).

use crate::field::Kb;

/// Shared 16-bit range-check LogUp bus identifier (domain `[0, 65535]`).
pub const BUS_RANGE_U16: &str = "range_u16";

/// Size of the shared 16-bit range-check lookup table (`2^16 = 65536`).
pub const RANGE_U16_TABLE_SIZE: usize = 65_536;

/// Direction of a LogUp bus interaction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BusDirection {
    Send,
    Receive,
}

/// Static specification of a LogUp bus used by a step AIR.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BusSpec {
    pub id: &'static str,
    pub arity: usize,
    pub table_size: usize,
    pub description: &'static str,
}

/// Standard 16-bit range-check LogUp bus specification shared across all step AIRs.
pub const RANGE_U16_BUS_SPEC: BusSpec = BusSpec {
    id: BUS_RANGE_U16,
    arity: 1,
    table_size: RANGE_U16_TABLE_SIZE,
    description: "Canonical u16 limb range check (val in 0..65536), preventing KoalaBear 31-bit wraparound",
};

/// Symbolic or concrete KoalaBear expression algebra used inside `AirBuilder`.
pub trait FieldExpr: Clone {
    fn zero() -> Self;
    fn one() -> Self;
    fn from_kb(v: Kb) -> Self;
    fn from_u32(v: u32) -> Self {
        Self::from_kb(Kb::new(v))
    }

    fn add(&self, rhs: &Self) -> Self;
    fn sub(&self, rhs: &Self) -> Self;
    fn mul(&self, rhs: &Self) -> Self;
    fn neg(&self) -> Self;

    #[inline]
    fn double(&self) -> Self {
        self.add(self)
    }

    #[inline]
    fn square(&self) -> Self {
        self.mul(self)
    }

    /// KoalaBear Poseidon2 degree-3 S-box `x^3`.
    #[inline]
    fn cube(&self) -> Self {
        let sq = self.square();
        sq.mul(self)
    }

    /// Multiply by a constant KoalaBear scalar.
    #[inline]
    fn scale(&self, c: Kb) -> Self {
        if c == Kb::ZERO {
            Self::zero()
        } else if c == Kb::ONE {
            self.clone()
        } else {
            self.mul(&Self::from_kb(c))
        }
    }
}

impl FieldExpr for Kb {
    #[inline]
    fn zero() -> Self {
        Kb::ZERO
    }
    #[inline]
    fn one() -> Self {
        Kb::ONE
    }
    #[inline]
    fn from_kb(v: Kb) -> Self {
        v
    }
    #[inline]
    fn add(&self, rhs: &Self) -> Self {
        *self + *rhs
    }
    #[inline]
    fn sub(&self, rhs: &Self) -> Self {
        *self - *rhs
    }
    #[inline]
    fn mul(&self, rhs: &Self) -> Self {
        *self * *rhs
    }
    #[inline]
    fn neg(&self) -> Self {
        -*self
    }
}

/// Minimal `AirBuilder` trait mirroring `p3_air::AirBuilder` + preprocessed columns + LogUp buses.
pub trait AirBuilder {
    type Expr: FieldExpr;

    /// Main trace column value on the current row `i`.
    fn main_local(&self, col: usize) -> Self::Expr;
    /// Main trace column value on the next row `(i + 1) % N`.
    fn main_next(&self, col: usize) -> Self::Expr;
    /// Fixed/preprocessed column value on the current row `i`.
    fn prep_local(&self, col: usize) -> Self::Expr;
    /// Fixed/preprocessed column value on the next row `(i + 1) % N`.
    fn prep_next(&self, col: usize) -> Self::Expr;
    /// Public input value at index `idx`.
    fn public_value(&self, idx: usize) -> Self::Expr;

    /// `1` on row `0`, `0` on all other rows.
    fn is_first_row(&self) -> Self::Expr;
    /// `1` on row `N - 1`, `0` on all other rows.
    fn is_last_row(&self) -> Self::Expr;
    /// `1` on rows `0..N-1`, `0` on row `N - 1`.
    fn is_transition(&self) -> Self::Expr;

    /// Constant KoalaBear expression.
    fn constant(&self, v: Kb) -> Self::Expr {
        Self::Expr::from_kb(v)
    }

    /// Emit a named polynomial constraint `expr == 0`.
    fn assert_zero(&mut self, name: &'static str, expr: Self::Expr);

    /// Emit a gated polynomial constraint `cond * expr == 0`.
    fn assert_zero_when(&mut self, name: &'static str, cond: &Self::Expr, expr: Self::Expr) {
        self.assert_zero(name, cond.mul(&expr));
    }

    /// Emit an equality constraint `lhs - rhs == 0`.
    fn assert_eq(&mut self, name: &'static str, lhs: &Self::Expr, rhs: &Self::Expr) {
        self.assert_zero(name, lhs.sub(rhs));
    }

    /// Emit a gated equality constraint `cond * (lhs - rhs) == 0`.
    fn assert_eq_when(
        &mut self,
        name: &'static str,
        cond: &Self::Expr,
        lhs: &Self::Expr,
        rhs: &Self::Expr,
    ) {
        self.assert_zero(name, cond.mul(&lhs.sub(rhs)));
    }

    /// Emit a boolean constraint `cond * x * (x - 1) == 0`.
    fn assert_bool_when(&mut self, name: &'static str, cond: &Self::Expr, x: &Self::Expr) {
        let one = Self::Expr::one();
        let xm1 = x.sub(&one);
        self.assert_zero(name, cond.mul(&x.mul(&xm1)));
    }

    /// Send a tuple `values` with `multiplicity` onto a LogUp bus.
    fn send_bus(&mut self, bus_id: &'static str, multiplicity: Self::Expr, values: &[Self::Expr]);

    /// Receive a tuple `values` with `multiplicity` from a LogUp bus.
    fn receive_bus(&mut self, bus_id: &'static str, multiplicity: Self::Expr, values: &[Self::Expr]);
}

/// Row-major dense matrix over KoalaBear (`height` must be a power of 2 >= 2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceMatrix {
    pub width: usize,
    pub height: usize,
    pub values: Vec<Kb>,
}

impl TraceMatrix {
    pub fn zeros(height: usize, width: usize) -> Self {
        assert!(height >= 2 && height.is_power_of_two(), "trace height must be a power of 2 >= 2");
        assert!(width > 0, "trace width must be > 0");
        Self {
            width,
            height,
            values: vec![Kb::ZERO; height * width],
        }
    }

    #[inline]
    pub fn get(&self, row: usize, col: usize) -> Kb {
        debug_assert!(row < self.height && col < self.width);
        self.values[row * self.width + col]
    }

    #[inline]
    pub fn set(&mut self, row: usize, col: usize, val: Kb) {
        debug_assert!(row < self.height && col < self.width);
        self.values[row * self.width + col] = val;
    }

    #[inline]
    pub fn row(&self, row: usize) -> &[Kb] {
        let start = row * self.width;
        &self.values[start..start + self.width]
    }

    #[inline]
    pub fn row_mut(&mut self, row: usize) -> &mut [Kb] {
        let start = row * self.width;
        &mut self.values[start..start + self.width]
    }
}

/// Unified interface implemented by `TransferAir`, `MintAir`, and `PolicyAir`.
pub trait StepAir {
    /// Human-readable AIR name (used in IR exports and diagnostics).
    fn name(&self) -> &'static str;
    /// Fixed power-of-2 trace height for this step AIR.
    fn height(&self) -> usize;
    /// Number of main trace columns.
    fn num_main_cols(&self) -> usize;
    /// Number of preprocessed (fixed) columns.
    fn num_prep_cols(&self) -> usize;
    /// Number of public input field elements.
    fn num_public_values(&self) -> usize;
    /// LogUp buses referenced by this AIR.
    fn bus_specs(&self) -> &'static [BusSpec] {
        &[RANGE_U16_BUS_SPEC]
    }
    /// Build the deterministic preprocessed (fixed) matrix for this AIR.
    fn preprocessed_trace(&self) -> TraceMatrix;
    /// Evaluate all polynomial constraints and LogUp bus interactions against `builder`.
    fn eval<B: AirBuilder>(&self, builder: &mut B);
}

// ============================================================================
// Reusable Low-Degree AIR Constraint Gadgets
// ============================================================================

/// Send a canonical 16-bit limb `x` onto the `"range_u16"` LogUp bus gated by `mult`.
#[inline]
pub fn send_u16_range<B: AirBuilder>(builder: &mut B, mult: &B::Expr, x: &B::Expr) {
    builder.send_bus(BUS_RANGE_U16, mult.clone(), core::slice::from_ref(x));
}

/// Prove `0 <= x < 256` using ONLY the shared `"range_u16"` bus!
/// Soundness over KoalaBear: `0 <= x < 2^16` AND `0 <= 256*x < 2^16` implies `x < 256`
/// because `256 * 65535 = 16_776_960 < P = 2_130_706_433` (zero modular wraparound!).
#[inline]
pub fn send_u8_range<B: AirBuilder>(builder: &mut B, mult: &B::Expr, x: &B::Expr) {
    send_u16_range(builder, mult, x);
    let scaled = x.scale(Kb::new(256));
    send_u16_range(builder, mult, &scaled);
}

/// Constrain `a + b = sum` over exact 64-bit unsigned integers (`a, b, sum < 2^64`, NO overflow),
/// using 4 × 16-bit limbs and 3 boolean carries `carries[0..3]`.
/// All 4 limb arrays must be range-checked via `"range_u16"`.
/// Gated by `cond` (typically `is_first_row` or `is_first_row * mode_bit`).
pub fn assert_u64_add_no_overflow<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    cond: &B::Expr,
    a: &[B::Expr; 4],
    b: &[B::Expr; 4],
    sum: &[B::Expr; 4],
    carries: &[B::Expr; 3],
) {
    let base = B::Expr::from_kb(Kb::new(65_536));
    for c in carries {
        builder.assert_bool_when(name, cond, c);
    }
    // k = 0: a[0] + b[0] == sum[0] + 65536 * c[0]
    let lhs0 = a[0].add(&b[0]);
    let rhs0 = sum[0].add(&base.mul(&carries[0]));
    builder.assert_eq_when(name, cond, &lhs0, &rhs0);

    // k = 1: a[1] + b[1] + c[0] == sum[1] + 65536 * c[1]
    let lhs1 = a[1].add(&b[1]).add(&carries[0]);
    let rhs1 = sum[1].add(&base.mul(&carries[1]));
    builder.assert_eq_when(name, cond, &lhs1, &rhs1);

    // k = 2: a[2] + b[2] + c[1] == sum[2] + 65536 * c[2]
    let lhs2 = a[2].add(&b[2]).add(&carries[1]);
    let rhs2 = sum[2].add(&base.mul(&carries[2]));
    builder.assert_eq_when(name, cond, &lhs2, &rhs2);

    // k = 3: a[3] + b[3] + c[2] == sum[3]  (top carry strictly 0!)
    let lhs3 = a[3].add(&b[3]).add(&carries[2]);
    builder.assert_eq_when(name, cond, &lhs3, &sum[3]);
}

/// Constrain `a + b + 1 = sum` over exact 64-bit unsigned integers (`a < sum`),
/// proving strict inequality `a < sum` with 3 boolean carries.
pub fn assert_u64_add_plus_one_no_overflow<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    cond: &B::Expr,
    a: &[B::Expr; 4],
    b: &[B::Expr; 4],
    sum: &[B::Expr; 4],
    carries: &[B::Expr; 3],
) {
    let base = B::Expr::from_kb(Kb::new(65_536));
    let one = B::Expr::one();
    for c in carries {
        builder.assert_bool_when(name, cond, c);
    }
    let lhs0 = a[0].add(&b[0]).add(&one);
    let rhs0 = sum[0].add(&base.mul(&carries[0]));
    builder.assert_eq_when(name, cond, &lhs0, &rhs0);

    let lhs1 = a[1].add(&b[1]).add(&carries[0]);
    let rhs1 = sum[1].add(&base.mul(&carries[1]));
    builder.assert_eq_when(name, cond, &lhs1, &rhs1);

    let lhs2 = a[2].add(&b[2]).add(&carries[1]);
    let rhs2 = sum[2].add(&base.mul(&carries[2]));
    builder.assert_eq_when(name, cond, &lhs2, &rhs2);

    let lhs3 = a[3].add(&b[3]).add(&carries[2]);
    builder.assert_eq_when(name, cond, &lhs3, &sum[3]);
}

/// Compute witness carries `[c0, c1, c2]` for `a + b + init_carry == sum` (64-bit, no overflow).
pub fn compute_u64_add_carries(a: u64, b: u64, init_carry: u64) -> Option<(u64, [Kb; 3])> {
    let total = (a as u128) + (b as u128) + (init_carry as u128);
    if total > (u64::MAX as u128) {
        return None;
    }
    let mut carries = [Kb::ZERO; 3];
    let mut c = init_carry;
    for (k, slot) in carries.iter_mut().enumerate() {
        let ak = (a >> (16 * k)) & 0xffff;
        let bk = (b >> (16 * k)) & 0xffff;
        c = (ak + bk + c) >> 16;
        *slot = Kb::from_u64(c);
    }
    Some((total as u64, carries))
}

/// Constrain exact 2-in / 2-out + burn conservation over $\mathbb{Z}$:
/// `in0 + in1 == out0 + out1 + burn`
/// using 4 × 16-bit limbs each, 4 shared `sum_limbs` (range-checked u16),
/// 4 input carries `cin ∈ {0, 1}`, and 4 output carries `cout ∈ {0, 1, 2}` with `cin[3] == cout[3]`.
/// Exact over $\mathbb{Z}$ even if `in0 + in1 >= 2^64` (up to `2^65 - 2`)!
#[allow(clippy::too_many_arguments)]
pub fn assert_conservation_2in_2out_burn<B: AirBuilder>(
    builder: &mut B,
    cond: &B::Expr,
    in0: &[B::Expr; 4],
    in1: &[B::Expr; 4],
    out0: &[B::Expr; 4],
    out1: &[B::Expr; 4],
    burn: &[B::Expr; 4],
    sum_limbs: &[B::Expr; 4],
    cin: &[B::Expr; 4],
    cout: &[B::Expr; 4],
) {
    let base = B::Expr::from_kb(Kb::new(65_536));
    let one = B::Expr::one();
    let two = B::Expr::from_kb(Kb::TWO);

    for k in 0..4 {
        // cin[k] in {0, 1}
        builder.assert_bool_when("conservation_cin_bool", cond, &cin[k]);
        // cout[k] in {0, 1, 2} -> cout * (cout - 1) * (cout - 2) == 0 (degree 3; 4 with cond)
        let cm1 = cout[k].sub(&one);
        let cm2 = cout[k].sub(&two);
        builder.assert_zero_when("conservation_cout_trit", cond, cout[k].mul(&cm1).mul(&cm2));

        let lhs_in = if k == 0 {
            in0[k].add(&in1[k])
        } else {
            in0[k].add(&in1[k]).add(&cin[k - 1])
        };
        let rhs_in = sum_limbs[k].add(&base.mul(&cin[k]));
        builder.assert_eq_when("conservation_in_limb", cond, &lhs_in, &rhs_in);

        let lhs_out = if k == 0 {
            out0[k].add(&out1[k]).add(&burn[k])
        } else {
            out0[k].add(&out1[k]).add(&burn[k]).add(&cout[k - 1])
        };
        let rhs_out = sum_limbs[k].add(&base.mul(&cout[k]));
        builder.assert_eq_when("conservation_out_limb", cond, &lhs_out, &rhs_out);
    }

    // Top carries must match so in0 + in1 == out0 + out1 + burn over Z.
    builder.assert_eq_when("conservation_top_carry", cond, &cin[3], &cout[3]);
}

/// Compute conservation witness (`sum_limbs`, `cin`, `cout`) for `in0 + in1 == out0 + out1 + burn`.
pub fn compute_conservation_witness(
    in0: u64,
    in1: u64,
    out0: u64,
    out1: u64,
    burn: u64,
) -> Option<([Kb; 4], [Kb; 4], [Kb; 4])> {
    let lhs = (in0 as u128) + (in1 as u128);
    let rhs = (out0 as u128) + (out1 as u128) + (burn as u128);
    if lhs != rhs {
        return None;
    }
    let mut sum_limbs = [Kb::ZERO; 4];
    let mut cin = [Kb::ZERO; 4];
    let mut cout = [Kb::ZERO; 4];
    let mut ci: u64 = 0;
    let mut co: u64 = 0;
    for k in 0..4 {
        let a = (in0 >> (16 * k)) & 0xffff;
        let b = (in1 >> (16 * k)) & 0xffff;
        let ti = a + b + ci;
        sum_limbs[k] = Kb::from_u64(ti & 0xffff);
        ci = ti >> 16;
        cin[k] = Kb::from_u64(ci);

        let c = (out0 >> (16 * k)) & 0xffff;
        let d = (out1 >> (16 * k)) & 0xffff;
        let e = (burn >> (16 * k)) & 0xffff;
        let to = c + d + e + co;
        debug_assert_eq!(to & 0xffff, ti & 0xffff);
        co = to >> 16;
        cout[k] = Kb::from_u64(co);
    }
    debug_assert_eq!(cin[3], cout[3]);
    Some((sum_limbs, cin, cout))
}

/// Enforce:
/// - If `active == 1`: `limbs` represents a strictly positive 64-bit integer (`sum_of_limbs != 0`),
///   and `inv_sum == (sum_of_limbs)^{-1}` (uniquely determined!).
/// - If `active == 0`: every limb is `0` AND `inv_sum == 0` (uniquely determined, zero slack!).
///
/// Soundness over KoalaBear: since each limb is `< 2^16`, `sum <= 4 * 65535 = 262_140 < P`,
/// so `sum == 0 (mod P)` iff all 4 limbs are `0`.
pub fn assert_u64_active_nonzero<B: AirBuilder>(
    builder: &mut B,
    name: &'static str,
    cond: &B::Expr,
    active: &B::Expr,
    limbs: &[B::Expr; 4],
    inv_sum: &B::Expr,
) {
    let one = B::Expr::one();
    let inactive = one.sub(active);
    let limb_sum = limbs[0].add(&limbs[1]).add(&limbs[2]).add(&limbs[3]);

    // sum * inv_sum == active
    builder.assert_eq_when(name, cond, &limb_sum.mul(inv_sum), active);
    // (1 - active) * inv_sum == 0  (eliminates slack when inactive)
    builder.assert_zero_when(name, cond, inactive.mul(inv_sum));
    // (1 - active) * limbs[k] == 0 (canonical zeroing when inactive)
    for limb in limbs {
        builder.assert_zero_when(name, cond, inactive.mul(limb));
    }
}

/// Enforce distinct 8-limb digests `a != b` whenever `active == 1` (preventing `Nodup` duplicate
/// input attacks!), with ZERO unconstrained slack cells regardless of `active`:
/// - For each lane `j`: `eq[j]` is the exact `IsZero(a[j] - b[j])` indicator and `diff_inv[j]` is
///   the exact inverse of `a[j] - b[j]` (or `0` when equal).
/// - `(8 - sum(eq[j])) * neq_inv == active` and `(1 - active) * neq_inv == 0`.
#[allow(clippy::too_many_arguments)]
pub fn assert_digest_neq_when<B: AirBuilder>(
    builder: &mut B,
    cond: &B::Expr,
    active: &B::Expr,
    a: &[B::Expr; 8],
    b: &[B::Expr; 8],
    eq: &[B::Expr; 8],
    diff_inv: &[B::Expr; 8],
    neq_inv: &B::Expr,
) {
    let one = B::Expr::one();
    let inactive = one.sub(active);

    let mut eq_sum = B::Expr::zero();
    for j in 0..8 {
        let d = a[j].sub(&b[j]);
        // eq[j] == 1 - d * diff_inv[j]
        let rhs = one.sub(&d.mul(&diff_inv[j]));
        builder.assert_eq_when("distinct_seal_iszero_def", cond, &eq[j], &rhs);
        // d * eq[j] == 0
        builder.assert_zero_when("distinct_seal_iszero_mul", cond, d.mul(&eq[j]));
        // eq[j] * diff_inv[j] == 0 (uniquely determines diff_inv[j] = 0 when d == 0)
        builder.assert_zero_when("distinct_seal_iszero_inv", cond, eq[j].mul(&diff_inv[j]));
        eq_sum = eq_sum.add(&eq[j]);
    }

    // 8 - eq_sum is non-zero iff at least one lane differs!
    let eight = B::Expr::from_kb(Kb::new(8));
    let diff_count = eight.sub(&eq_sum);
    builder.assert_eq_when(
        "distinct_seal_neq_active",
        cond,
        &diff_count.mul(neq_inv),
        active,
    );
    builder.assert_zero_when("distinct_seal_neq_inactive", cond, inactive.mul(neq_inv));
}

/// Compute witness `(eq, diff_inv, neq_inv)` for `assert_digest_neq_when`.
/// Returns `None` if `active == true` and `a == b`.
pub fn compute_digest_neq_witness(
    active: bool,
    a: &[Kb; 8],
    b: &[Kb; 8],
) -> Option<([Kb; 8], [Kb; 8], Kb)> {
    let mut eq = [Kb::ZERO; 8];
    let mut diff_inv = [Kb::ZERO; 8];
    let mut eq_count: u32 = 0;
    for j in 0..8 {
        let d = a[j] - b[j];
        if d.is_zero() {
            eq[j] = Kb::ONE;
            diff_inv[j] = Kb::ZERO;
            eq_count += 1;
        } else {
            eq[j] = Kb::ZERO;
            diff_inv[j] = d.inv().unwrap();
        }
    }
    let neq_inv = if active {
        if eq_count == 8 {
            return None;
        }
        Kb::new(8 - eq_count).inv().unwrap()
    } else {
        Kb::ZERO
    };
    Some((eq, diff_inv, neq_inv))
}
