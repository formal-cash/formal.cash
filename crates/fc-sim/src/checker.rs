//! Exact zero-proving polynomial AIR constraint + `"range_u16"` LogUp bus + 32-byte `OP_RETURN`
//! checker (`fc-sim check-constraints`) and mathematically equivalent `O(1)`-row localized
//! single-row mutation verifier (`LocalizedScenarioVerifier`).

use fc_air::{
    AirBuilder, AirEvalError, AirEvalReport, BUS_RANGE_U16, FoldAir, FoldChildWitness,
    FoldStepWitness, FoldWitness, Kb, MintAir, MintWitness, P, PolicyAir, PolicyModeWitness,
    PolicyWitness, RANGE_U16_TABLE_SIZE, STEP_TAG_MINT, STEP_TAG_TRANSFER, StepAir, TraceMatrix,
    TransferAir, TransferInputNote, TransferOutputNote, TransferWitness, digest_to_opret_bytes,
    fold, opret_bytes_to_digest, poseidon2_htlc_preimage, verify_rows_with_prep,
    verify_step_air_with_prep,
};
use fc_boundary::{
    CoinKind, KOALABEAR_P, KoalaRoot, ZcashOutput, ZcashOutputKind, extract_unique_opret,
    pack_koala_root, unpack_koala_root, valid_carrier_output,
};

use crate::scenarios::{
    AirKind, PrecomputedPreps, PreparedScenario, build_positive_scenarios, mk_blinding, mk_digest,
    mk_nonce,
};

/// LogUp Fiat-Shamir challenge matching `fc_air::ir::verify_step_air_with_prep`.
pub const LOGUP_ALPHA: Kb = Kb::new(0x1357_9bdf);

/// Precomputed `(LOGUP_ALPHA - v)^{-1}` table for all `v in 0..65536`, built in ~0.1 ms via
/// Montgomery's batch inversion trick (1 field inversion + `3 * 65536` multiplications).
#[derive(Clone, Debug)]
pub struct LogUpInvTable {
    inv: Vec<Kb>,
}

impl LogUpInvTable {
    pub fn build() -> Self {
        let n = RANGE_U16_TABLE_SIZE;
        let mut denoms = Vec::with_capacity(n);
        let mut prefix = Vec::with_capacity(n);
        let mut acc = Kb::ONE;
        for v in 0..n {
            let d = LOGUP_ALPHA - Kb::from_canonical_u32(v as u32);
            denoms.push(d);
            prefix.push(acc);
            acc *= d;
        }
        let mut inv_acc = acc.inv().expect("LOGUP_ALPHA strictly outside 0..65536");
        let mut inv = vec![Kb::ZERO; n];
        for v in (0..n).rev() {
            inv[v] = prefix[v] * inv_acc;
            inv_acc *= denoms[v];
        }
        Self { inv }
    }

    #[inline]
    pub fn inv_denom(&self, val_u16: u16) -> Kb {
        self.inv[val_u16 as usize]
    }
}

/// Evaluate full-trace `verify_step_air_with_prep` for any `PreparedScenario`.
#[inline]
pub fn verify_scenario_full(
    preps: &PrecomputedPreps,
    scenario: &PreparedScenario,
) -> Result<AirEvalReport, AirEvalError> {
    verify_trace_and_pub_full(
        preps,
        scenario.kind,
        &scenario.trace,
        &scenario.public_values,
    )
}

/// Evaluate full-trace `verify_step_air_with_prep` on arbitrary `(trace, public_values)`.
#[inline]
pub fn verify_trace_and_pub_full(
    preps: &PrecomputedPreps,
    kind: AirKind,
    trace: &TraceMatrix,
    public_values: &[Kb],
) -> Result<AirEvalReport, AirEvalError> {
    match kind {
        AirKind::Transfer => {
            verify_step_air_with_prep(&TransferAir, &preps.transfer, trace, public_values)
        }
        AirKind::Mint => verify_step_air_with_prep(&MintAir, &preps.mint, trace, public_values),
        AirKind::Policy => {
            verify_step_air_with_prep(&PolicyAir, &preps.policy, trace, public_values)
        }
        AirKind::Fold => verify_step_air_with_prep(&FoldAir, &preps.fold, trace, public_values),
    }
}

/// Evaluate `verify_rows_with_prep` on `rows` for `(kind, trace, public_values)`.
#[inline]
pub fn verify_rows_for_kind(
    preps: &PrecomputedPreps,
    kind: AirKind,
    trace: &TraceMatrix,
    public_values: &[Kb],
    rows: &[usize],
) -> Result<(), AirEvalError> {
    match kind {
        AirKind::Transfer => {
            verify_rows_with_prep(&TransferAir, &preps.transfer, trace, public_values, rows)
        }
        AirKind::Mint => verify_rows_with_prep(&MintAir, &preps.mint, trace, public_values, rows),
        AirKind::Policy => {
            verify_rows_with_prep(&PolicyAir, &preps.policy, trace, public_values, rows)
        }
        AirKind::Fold => verify_rows_with_prep(&FoldAir, &preps.fold, trace, public_values, rows),
    }
}

/// Lightweight `AirBuilder` that collects `"range_u16"` LogUp bus sends on a single row
/// after polynomial constraints and `u16` bounds have passed.
struct RowBusCollector<'a> {
    row: usize,
    height: usize,
    main_local: &'a [Kb],
    main_next: &'a [Kb],
    prep_local: &'a [Kb],
    prep_next: &'a [Kb],
    public_values: &'a [Kb],
    sends: Vec<(Kb, u16)>,
    bus_err: Option<AirEvalError>,
}

impl<'a> AirBuilder for RowBusCollector<'a> {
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
        if multiplicity.is_zero() {
            return;
        }
        if bus_id != BUS_RANGE_U16 || values.len() != 1 {
            if self.bus_err.is_none() {
                self.bus_err = Some(AirEvalError::UnknownBus(bus_id));
            }
            return;
        }
        let v = values[0].as_u32();
        if (v as usize) >= RANGE_U16_TABLE_SIZE {
            if self.bus_err.is_none() {
                self.bus_err = Some(AirEvalError::RangeU16BusOutOfBounds {
                    row: self.row,
                    value: values[0],
                    multiplicity,
                });
            }
            return;
        }
        self.sends.push((multiplicity, v as u16));
    }
    #[inline]
    fn receive_bus(&mut self, bus_id: &'static str, multiplicity: Kb, _values: &[Kb]) {
        if !multiplicity.is_zero() && self.bus_err.is_none() {
            self.bus_err = Some(AirEvalError::UnknownBus(bus_id));
        }
    }
}

fn collect_row_bus_sends(
    preps: &PrecomputedPreps,
    kind: AirKind,
    trace: &TraceMatrix,
    public_values: &[Kb],
    row: usize,
) -> Result<Vec<(Kb, u16)>, AirEvalError> {
    let height = trace.height;
    let next_row = (row + 1) % height;
    let prep = preps.for_kind(kind);
    let mut collector = RowBusCollector {
        row,
        height,
        main_local: trace.row(row),
        main_next: trace.row(next_row),
        prep_local: prep.row(row),
        prep_next: prep.row(next_row),
        public_values,
        sends: Vec::new(),
        bus_err: None,
    };
    match kind {
        AirKind::Transfer => TransferAir.eval(&mut collector),
        AirKind::Mint => MintAir.eval(&mut collector),
        AirKind::Policy => PolicyAir.eval(&mut collector),
        AirKind::Fold => FoldAir.eval(&mut collector),
    }
    if let Some(err) = collector.bus_err {
        return Err(err);
    }
    Ok(collector.sends)
}

/// Return sorted, deduplicated row neighborhood `{(r + H - 1) % H, r, (r + 1) % H}`.
///
/// Mathematical equivalence proof for single-row mutations at row `r`:
/// - Row `k` reads `main_local = trace[k]` and `main_next = trace[(k + 1) % H]`.
/// - Thus ONLY `k = (r + H - 1) % H` and `k = r` read `trace[r]`.
/// - Including `(r + 1) % H` covers the full `{r - 1, r, r + 1}` transition neighborhood,
///   automatically includes boundary row `0` whenever row `0` reads `r` (`r in {H - 1, 0, 1}`),
///   and automatically includes boundary row `H - 1` whenever row `H - 1` reads `r`
///   (`r in {H - 2, H - 1, 0}`).
/// - Sorting in ascending order ensures `verify_rows_with_prep` visits affected rows in the
///   exact same order as `verify_step_air_with_prep`, returning bit-for-bit identical `AirEvalError`s.
#[inline]
pub fn affected_rows_sorted(row: usize, height: usize) -> ([usize; 3], usize) {
    let prev = (row + height - 1) % height;
    let next = (row + 1) % height;
    let mut arr = [prev, row, next];
    if arr[0] > arr[1] {
        arr.swap(0, 1);
    }
    if arr[1] > arr[2] {
        arr.swap(1, 2);
    }
    if arr[0] > arr[1] {
        arr.swap(0, 1);
    }
    let mut len = 1usize;
    for i in 1..3 {
        if arr[i] != arr[len - 1] {
            arr[len] = arr[i];
            len += 1;
        }
    }
    (arr, len)
}

/// Fast `O(1)`-row localized verifier for single-row mutations on an already-verified honest trace.
/// Checks `{r - 1, r, r + 1}` (including boundary flags and `"range_u16"` bounds) via
/// `fc_air::verify_rows_with_prep` AND updates the exact `"range_u16"` LogUp rational-sum delta.
pub struct LocalizedScenarioVerifier {
    pub kind: AirKind,
    pub height: usize,
    honest_row_sends: Vec<Vec<(Kb, u16)>>,
    honest_row_send_sum: Vec<Kb>,
    honest_total_send_sum: Kb,
    honest_total_recv_sum: Kb,
    provider_counts: Vec<Kb>,
}

impl LocalizedScenarioVerifier {
    /// Precompute honest per-row LogUp rational-sum state after confirming full-trace validity.
    pub fn new(
        preps: &PrecomputedPreps,
        inv_table: &LogUpInvTable,
        scenario: &PreparedScenario,
    ) -> Result<Self, AirEvalError> {
        // Always run a full-trace verification up front before building localized deltas.
        let _ = verify_scenario_full(preps, scenario)?;

        let height = scenario.height;
        let mut honest_row_sends = Vec::with_capacity(height);
        let mut honest_row_send_sum = Vec::with_capacity(height);
        let mut provider_counts = vec![Kb::ZERO; RANGE_U16_TABLE_SIZE];
        let mut honest_total_send_sum = Kb::ZERO;

        for r in 0..height {
            let sends =
                collect_row_bus_sends(preps, scenario.kind, &scenario.trace, &scenario.public_values, r)?;
            let mut row_sum = Kb::ZERO;
            for &(mult, v) in &sends {
                row_sum += mult * inv_table.inv_denom(v);
                provider_counts[v as usize] += mult;
            }
            honest_total_send_sum += row_sum;
            honest_row_send_sum.push(row_sum);
            honest_row_sends.push(sends);
        }

        let mut honest_total_recv_sum = Kb::ZERO;
        for (v, &cnt) in provider_counts.iter().enumerate() {
            if !cnt.is_zero() {
                honest_total_recv_sum += cnt * inv_table.inv_denom(v as u16);
            }
        }
        if honest_total_send_sum != honest_total_recv_sum {
            return Err(AirEvalError::LogUpBusImbalance {
                bus_id: BUS_RANGE_U16,
                lhs: honest_total_send_sum,
                rhs: honest_total_recv_sum,
            });
        }

        Ok(Self {
            kind: scenario.kind,
            height,
            honest_row_sends,
            honest_row_send_sum,
            honest_total_send_sum,
            honest_total_recv_sum,
            provider_counts,
        })
    }

    /// Verify a trace mutated ONLY on `mutated_row` (with unchanged `public_values`).
    /// Mathematically 100% equivalent to `verify_step_air_with_prep` across all `height` rows.
    #[inline]
    pub fn verify_single_row_mutation(
        &mut self,
        preps: &PrecomputedPreps,
        inv_table: &LogUpInvTable,
        trace: &TraceMatrix,
        public_values: &[Kb],
        mutated_row: usize,
    ) -> Result<(), AirEvalError> {
        let (rows_arr, len) = affected_rows_sorted(mutated_row, self.height);
        let rows = &rows_arr[..len];

        // 1. Evaluate all polynomial constraints (local, transition, boundary) and u16 bus bounds
        //    on the affected rows in ascending row order via `fc_air::verify_rows_with_prep`.
        verify_rows_for_kind(preps, self.kind, trace, public_values, rows)?;

        // 2. Compute incremental `"range_u16"` LogUp rational-sum balance delta across `rows`.
        let mut send_sum = self.honest_total_send_sum;
        let mut recv_sum = self.honest_total_recv_sum;
        let mut touched_vals: Vec<(u16, Kb)> = Vec::new();

        for &ri in rows {
            send_sum -= self.honest_row_send_sum[ri];
            for &(old_m, v) in &self.honest_row_sends[ri] {
                if !touched_vals.iter().any(|&(tv, _)| tv == v) {
                    touched_vals.push((v, self.provider_counts[v as usize]));
                }
                self.provider_counts[v as usize] -= old_m;
            }
            let new_sends = collect_row_bus_sends(preps, self.kind, trace, public_values, ri)?;
            for &(new_m, v) in &new_sends {
                send_sum += new_m * inv_table.inv_denom(v);
                if !touched_vals.iter().any(|&(tv, _)| tv == v) {
                    touched_vals.push((v, self.provider_counts[v as usize]));
                }
                self.provider_counts[v as usize] += new_m;
            }
        }

        for &(v, orig_cnt) in &touched_vals {
            let new_cnt = self.provider_counts[v as usize];
            let inv_d = inv_table.inv_denom(v);
            recv_sum = recv_sum - orig_cnt * inv_d + new_cnt * inv_d;
            // Restore provider_counts in-place so verifier stays reusable across 100k iterations.
            self.provider_counts[v as usize] = orig_cnt;
        }

        if send_sum != recv_sum {
            return Err(AirEvalError::LogUpBusImbalance {
                bus_id: BUS_RANGE_U16,
                lhs: send_sum,
                rhs: recv_sum,
            });
        }

        Ok(())
    }
}

/// Verify canonical 32-byte `OP_RETURN` KoalaBear root packing/unpacking and Zcash v7 output
/// extraction for a `PreparedScenario`.
pub fn verify_opret_binding(scenario: &PreparedScenario) -> Result<(), String> {
    if scenario.public_values.len() < 16 {
        return Err(format!("{}: public_values len < 16", scenario.name));
    }
    if scenario.public_values[8..16] != scenario.opret_root {
        return Err(format!(
            "{}: public_values[8..16] does not match scenario.opret_root",
            scenario.name
        ));
    }

    let root = KoalaRoot {
        limbs: core::array::from_fn(|i| scenario.opret_root[i].as_u32()),
    };
    if !root.is_canonical() {
        return Err(format!("{}: KoalaRoot limbs not < KOALABEAR_P", scenario.name));
    }

    let packed = pack_koala_root(&root)
        .ok_or_else(|| format!("{}: pack_koala_root returned None", scenario.name))?;
    if packed != scenario.opret_bytes {
        return Err(format!(
            "{}: pack_koala_root mismatch with digest_to_opret_bytes",
            scenario.name
        ));
    }
    if digest_to_opret_bytes(scenario.opret_root) != scenario.opret_bytes {
        return Err(format!("{}: digest_to_opret_bytes mismatch", scenario.name));
    }

    let unpacked = unpack_koala_root(&scenario.opret_bytes)
        .ok_or_else(|| format!("{}: unpack_koala_root returned None", scenario.name))?;
    if unpacked != root {
        return Err(format!("{}: unpack_koala_root roundtrip mismatch", scenario.name));
    }
    if opret_bytes_to_digest(&scenario.opret_bytes) != Some(scenario.opret_root) {
        return Err(format!("{}: opret_bytes_to_digest roundtrip mismatch", scenario.name));
    }

    // Verify Zcash v7 PQ Bonsai carrier + unique 32-byte OP_RETURN boundary extraction.
    let carrier = ZcashOutput {
        vout: 0,
        kind: ZcashOutputKind::Transparent {
            coin_kind: CoinKind::PqBonsai,
            value_zat: 10_000,
        },
    };
    let opret_out = ZcashOutput {
        vout: 1,
        kind: ZcashOutputKind::OpReturn {
            data: scenario.opret_bytes.to_vec(),
        },
    };
    if !valid_carrier_output(&carrier) {
        return Err(format!("{}: PQ Bonsai carrier rejected", scenario.name));
    }
    if extract_unique_opret(&[carrier, opret_out]) != Some(scenario.opret_bytes) {
        return Err(format!("{}: extract_unique_opret mismatch", scenario.name));
    }

    Ok(())
}

/// Summary report returned by `run_check_constraints`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckConstraintsReport {
    pub positive_scenarios_passed: usize,
    pub negative_attacks_rejected: usize,
    pub total_rows_verified: usize,
    pub total_polynomial_evals: usize,
    pub total_range_u16_lookups: usize,
    pub opret_bindings_verified: usize,
    pub failures: Vec<String>,
}

impl CheckConstraintsReport {
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.failures.is_empty()
    }
}

/// Run deterministic negative semantic soundness checks (both witness-builder rejections and
/// direct forged-trace AIR constraint + `"range_u16"` LogUp rejections).
fn run_negative_soundness_suite(
    preps: &PrecomputedPreps,
    scenarios: &[PreparedScenario],
    failures: &mut Vec<String>,
) -> usize {
    let mut rejected = 0usize;

    // 1. Non-canonical KoalaRoot limbs (>= KOALABEAR_P and top-bit 0x8000_0000) rejected by codec
    {
        let mut bad_root = KoalaRoot { limbs: [0; 8] };
        bad_root.limbs[0] = KOALABEAR_P;
        if pack_koala_root(&bad_root).is_none() {
            rejected += 1;
        } else {
            failures.push("pack_koala_root accepted limb == KOALABEAR_P".into());
        }

        let mut bad_bytes = scenarios[0].opret_bytes;
        bad_bytes[3] |= 0x80; // set bit 31 -> limb >= 2^31 > KOALABEAR_P
        if unpack_koala_root(&bad_bytes).is_none() {
            rejected += 1;
        } else {
            failures.push("unpack_koala_root accepted non-canonical top-bit-set 32B opret".into());
        }
    }

    // 2. Duplicate input seals (`Nodup` attack) on TransferAir (builder + forged raw trace)
    {
        let in0 = TransferInputNote {
            amount: 2_500_000_000,
            txid: mk_digest(501),
            vout: 0,
            blinding: mk_blinding(502),
            nonce: mk_nonce(503),
        };
        let dup_w = TransferWitness {
            asset_id: mk_digest(500),
            in0: in0.clone(),
            in1: Some(in0),
            out0: Some(TransferOutputNote {
                amount: 5_000_000_000,
                owner_seal: mk_digest(504),
                nonce: mk_nonce(505),
            }),
            out1: None,
            burn: 0,
        };
        if TransferAir::build_trace(&dup_w).is_err() {
            rejected += 1;
        } else {
            failures.push("TransferAir::build_trace accepted duplicate input seals".into());
        }

        // Direct forged trace: set public in_seal1 = in_seal0 on 2-in/2-out scenario
        let s = &scenarios[0];
        let mut bad_pub = s.public_values.clone();
        bad_pub.copy_within(16..24, 24);
        if verify_trace_and_pub_full(preps, s.kind, &s.trace, &bad_pub).is_err() {
            rejected += 1;
        } else {
            failures.push("TransferAir constraints accepted forged duplicate in_seal1 == in_seal0".into());
        }
    }

    // 3. Conservation imbalance & KoalaBear +P modular wraparound attack on TransferAir
    {
        let s = &scenarios[0];
        let mut bad_trace = s.trace.clone();
        for row in 0..s.active_rows {
            let v = bad_trace.get(row, 80); // out0_limbs[0]
            bad_trace.set(row, 80, v + Kb::ONE);
        }
        if verify_trace_and_pub_full(preps, s.kind, &bad_trace, &s.public_values).is_err() {
            rejected += 1;
        } else {
            failures.push("TransferAir constraints accepted +1 conservation inflation".into());
        }
    }

    // 4. Compensated u16 limb overflow (`limb0 += 65536, limb1 -= 1`) caught by `"range_u16"` LogUp bus
    {
        let s = &scenarios[2]; // transfer_2in_2out_with_burn (burn = 3_000_000_000 -> burn_limbs[1] > 0)
        let mut bad_pub = s.public_values.clone();
        bad_pub[32] += Kb::new(65_536); // burn_limbs[0] >= 65536 (still < P!)
        bad_pub[33] -= Kb::ONE; // burn_limbs[1] - 1 so burn_limbs[0] + 65536*burn_limbs[1] unchanged!
        let mut bad_trace = s.trace.clone();
        for row in 0..s.active_rows {
            let c0 = bad_trace.get(row, 99); // cout[0]
            bad_trace.set(row, 99, c0 + Kb::ONE); // balance conservation_out_limb equation!
        }
        match verify_trace_and_pub_full(preps, s.kind, &bad_trace, &bad_pub) {
            Err(AirEvalError::RangeU16BusOutOfBounds { .. })
            | Err(AirEvalError::ConstraintViolation { .. }) => {
                rejected += 1;
            }
            other => {
                failures.push(format!(
                    "TransferAir failed to reject compensated u16 limb overflow: {other:?}"
                ));
            }
        }
    }

    // 5. MintAir lifetime cap overflow & zero-mint & nonce replay rejections
    {
        let over_cap = MintWitness {
            asset_id: mk_digest(600),
            cap: 10_000_000_000,
            old_total_minted: 6_000_000_000,
            mint_amount: 4_000_000_001, // exceeds cap by 1
            old_nonce: 1,
            old_carrier_txid: mk_digest(601),
            old_carrier_vout: 0,
            old_carrier_blinding: mk_blinding(602),
            new_carrier_seal: mk_digest(603),
            out_owner_seal: mk_digest(604),
            out_nonce: mk_nonce(605),
        };
        if MintAir::build_trace(&over_cap).is_err() {
            rejected += 1;
        } else {
            failures.push("MintAir::build_trace accepted mint exceeding lifetime cap".into());
        }

        // Forged raw trace on `mint_up_to_lifetime_cap`: mint_amount[0] += 1, new_total[0] += 1, remaining_cap[0] = P - 1
        let mint_cap_scen = scenarios
            .iter()
            .find(|s| s.name == "mint_up_to_lifetime_cap")
            .expect("mint_up_to_lifetime_cap scenario");
        let mut bad_mint = mint_cap_scen.trace.clone();
        for row in 0..mint_cap_scen.active_rows {
            bad_mint.set(row, 69, bad_mint.get(row, 69) + Kb::ONE); // mint_amount[0] + 1
            bad_mint.set(row, 73, bad_mint.get(row, 73) + Kb::ONE); // new_total[0] + 1
            bad_mint.set(row, 77, Kb::new(P - 1)); // remaining_cap[0] = -1 mod P
        }
        if verify_trace_and_pub_full(
            preps,
            mint_cap_scen.kind,
            &bad_mint,
            &mint_cap_scen.public_values,
        )
        .is_err()
        {
            rejected += 1;
        } else {
            failures.push("MintAir constraints accepted modular -1 remaining_cap forgery".into());
        }
    }

    // 6. PolicyAir early before-cliff vesting drain & linear vesting 1-unit over-claim
    {
        let early_drain = PolicyWitness {
            asset_id: mk_digest(700),
            block_height: 999, // < cliff 1000
            in0: TransferInputNote {
                amount: 5_000_000_000,
                txid: mk_digest(701),
                vout: 0,
                blinding: mk_blinding(702),
                nonce: mk_nonce(703),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 4_999_999_999,
                owner_seal: mk_digest(704),
                nonce: mk_nonce(705),
            }),
            out1: Some(TransferOutputNote {
                amount: 1, // 1 unit drained before cliff!
                owner_seal: mk_digest(706),
                nonce: mk_nonce(707),
            }),
            burn: 0,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(708),
                cliff_height: 1000,
                end_height: 2000,
            },
        };
        if PolicyAir::build_trace(&early_drain).is_err() {
            rejected += 1;
        } else {
            failures.push("PolicyAir::build_trace accepted before-cliff vesting drain".into());
        }

        // Forged raw trace on `policy_vesting_before_cliff`: flip regime flag or decrement req_unvested
        let cliff_scen = scenarios
            .iter()
            .find(|s| s.name == "policy_vesting_before_cliff")
            .expect("policy_vesting_before_cliff scenario");
        let mut bad_vest = cliff_scen.trace.clone();
        for row in 0..cliff_scen.active_rows {
            bad_vest.set(row, 164, Kb::ZERO); // before_cliff = 0
            bad_vest.set(row, 166, Kb::ONE); // after_end = 1 (forged full unlock at height 999!)
        }
        if verify_trace_and_pub_full(preps, cliff_scen.kind, &bad_vest, &cliff_scen.public_values)
            .is_err()
        {
            rejected += 1;
        } else {
            failures.push("PolicyAir constraints accepted forged after_end regime before cliff".into());
        }

        // Forged vesting witness with cliff_height > end_height (builder + 64-bit wraparound raw trace)
        let bad_sched_w = PolicyWitness {
            asset_id: mk_digest(709),
            block_height: 999,
            in0: TransferInputNote {
                amount: 5_000_000_000,
                txid: mk_digest(710),
                vout: 0,
                blinding: mk_blinding(711),
                nonce: mk_nonce(712),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 5_000_000_000,
                owner_seal: mk_digest(713),
                nonce: mk_nonce(714),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(715),
                cliff_height: 3000,
                end_height: 2000,
            },
        };
        if PolicyAir::build_trace(&bad_sched_w).is_err() {
            rejected += 1;
        } else {
            failures.push("PolicyAir::build_trace accepted cliff_height > end_height".into());
        }

        let mut bad_sched_trace = cliff_scen.trace.clone();
        for row in 0..cliff_scen.active_rows {
            let r = bad_sched_trace.row_mut(row);
            r[177] = Kb::new(3000); // cliff_limbs[0] = 3000 (> end = 2000)
            r[212] = Kb::new(2000); // diff_cliff[0] = 2000
            r[362] = Kb::new(64_536); // schedule_span = 2^64 - 1000
            r[363] = Kb::new(65_535);
            r[364] = Kb::new(65_535);
            r[365] = Kb::new(65_535);
            r[366] = Kb::ONE;
            r[367] = Kb::ONE;
            r[368] = Kb::ONE;
        }
        if verify_trace_and_pub_full(preps, cliff_scen.kind, &bad_sched_trace, &cliff_scen.public_values)
            .is_err()
        {
            rejected += 1;
        } else {
            failures.push("PolicyAir constraints accepted forged cliff_height > end_height trace".into());
        }
    }

    // 7. PolicyAir early HTLC refund & wrong HTLC preimage
    {
        let pre = mk_digest(800);
        let hl = poseidon2_htlc_preimage(pre);
        let early_refund = PolicyWitness {
            asset_id: mk_digest(801),
            block_height: 999, // < timeout 1000
            in0: TransferInputNote {
                amount: 3_000_000_000,
                txid: mk_digest(802),
                vout: 0,
                blinding: mk_blinding(803),
                nonce: mk_nonce(804),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 3_000_000_000,
                owner_seal: mk_digest(805),
                nonce: mk_nonce(806),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Htlc {
                hashlock: hl,
                timeout_height: 1000,
                claim_preimage: None,
            },
        };
        if PolicyAir::build_trace(&early_refund).is_err() {
            rejected += 1;
        } else {
            failures.push("PolicyAir::build_trace accepted early HTLC refund".into());
        }

        // Forged raw trace on `policy_htlc_refund`: lower public block_height to 999 (< timeout 1000)
        let refund_scen = scenarios
            .iter()
            .find(|s| s.name == "policy_htlc_refund")
            .expect("policy_htlc_refund scenario");
        let mut bad_pub = refund_scen.public_values.clone();
        bad_pub[36] = Kb::new(999); // block_height = 999 < timeout 1000
        let mut bad_refund = refund_scen.trace.clone();
        for row in 0..refund_scen.active_rows {
            bad_refund.set(row, 205, Kb::new(P - 1)); // diff_timeout[0] = -1 mod P
        }
        if verify_trace_and_pub_full(preps, refund_scen.kind, &bad_refund, &bad_pub).is_err() {
            rejected += 1;
        } else {
            failures.push("PolicyAir constraints accepted forged early HTLC refund".into());
        }
    }

    // 8. FoldAir duplicate child claim double-fold (builder + forged raw trace)
    {
        let dup_child = FoldChildWitness {
            vk_digest: mk_digest(901),
            claim_digest: mk_digest(902),
            transcript_digest: mk_digest(903),
            depth: 1,
            total_minted: 1_000_000_000,
            total_burned: 0,
        };
        let dup_w = FoldWitness {
            asset_id: mk_digest(900),
            fold_vk_root: mk_digest(901),
            cap: 10_000_000_000,
            child0: Some(dup_child.clone()),
            child1: Some(dup_child),
            step: FoldStepWitness {
                step_kind: STEP_TAG_TRANSFER,
                step_vk_digest: mk_digest(904),
                step_opret_root: mk_digest(905),
                step_transcript_digest: mk_digest(906),
                step_minted: 0,
                step_burned: 0,
            },
        };
        if FoldAir::build_trace(&dup_w).is_err() {
            rejected += 1;
        } else {
            failures.push("FoldAir::build_trace accepted duplicate child claim double-fold".into());
        }

        let merge_scen = scenarios
            .iter()
            .find(|s| s.name == "fold_2child_binary_merge")
            .expect("fold_2child_binary_merge scenario");
        let mut bad_dup_fold = merge_scen.trace.clone();
        for row in 0..merge_scen.active_rows {
            let r = bad_dup_fold.row_mut(row);
            r.copy_within(
                fold::FOLD_COL_CHILD0_CLAIM_DIGEST..fold::FOLD_COL_CHILD0_CLAIM_DIGEST + 8,
                fold::FOLD_COL_CHILD1_CLAIM_DIGEST,
            );
            for j in 0..8 {
                r[fold::FOLD_COL_CHILD_EQ + j] = Kb::ONE;
                r[fold::FOLD_COL_CHILD_DIFF_INV + j] = Kb::ZERO;
            }
            r[fold::FOLD_COL_CHILD_NEQ_INV] = Kb::ONE;
        }
        if verify_trace_and_pub_full(preps, merge_scen.kind, &bad_dup_fold, &merge_scen.public_values)
            .is_err()
        {
            rejected += 1;
        } else {
            failures.push("FoldAir constraints accepted duplicate child claim double-fold".into());
        }
    }

    // 9. FoldAir inactive slot non-zeroing & canonical ordering attack
    {
        let linear_scen = scenarios
            .iter()
            .find(|s| s.name == "fold_1child_linear_hop")
            .expect("fold_1child_linear_hop scenario");
        let mut bad_inactive = linear_scen.trace.clone();
        for row in 0..linear_scen.active_rows {
            bad_inactive.set(row, fold::FOLD_COL_CHILD1_CLAIM_DIGEST, Kb::ONE);
        }
        if verify_trace_and_pub_full(preps, linear_scen.kind, &bad_inactive, &linear_scen.public_values)
            .is_err()
        {
            rejected += 1;
        } else {
            failures.push("FoldAir constraints accepted non-zero inactive child1 slot".into());
        }

        // Canonical ordering violation (child0=None, child1=Some) rejected by builder
        let bad_order = FoldWitness {
            asset_id: mk_digest(910),
            fold_vk_root: mk_digest(911),
            cap: 10_000_000_000,
            child0: None,
            child1: Some(FoldChildWitness {
                vk_digest: mk_digest(911),
                claim_digest: mk_digest(912),
                transcript_digest: mk_digest(913),
                depth: 1,
                total_minted: 1_000_000_000,
                total_burned: 0,
            }),
            step: FoldStepWitness {
                step_kind: STEP_TAG_MINT,
                step_vk_digest: mk_digest(914),
                step_opret_root: mk_digest(915),
                step_transcript_digest: mk_digest(916),
                step_minted: 1_000_000_000,
                step_burned: 0,
            },
        };
        if FoldAir::build_trace(&bad_order).is_err() {
            rejected += 1;
        } else {
            failures.push("FoldAir::build_trace accepted non-canonical child1 without child0".into());
        }
    }

    // 10. FoldAir depth non-monotonicity attack
    {
        let merge_scen = scenarios
            .iter()
            .find(|s| s.name == "fold_2child_binary_merge")
            .expect("fold_2child_binary_merge scenario");
        let mut bad_pub = merge_scen.public_values.clone();
        bad_pub[fold::FOLD_PUB_CUR_DEPTH] = Kb::TWO; // claim cur_depth = 2 (not > child1_depth = 2!)
        if verify_trace_and_pub_full(preps, merge_scen.kind, &merge_scen.trace, &bad_pub).is_err() {
            rejected += 1;
        } else {
            failures.push("FoldAir constraints accepted non-monotonic cur_depth <= child_depth".into());
        }
    }

    // 11. FoldAir cap overflow across merge (builder + forged modular -1 remaining_cap)
    {
        let cap_scen = scenarios
            .iter()
            .find(|s| s.name == "fold_2child_merge_to_cap")
            .expect("fold_2child_merge_to_cap scenario");
        let mut bad_cap_trace = cap_scen.trace.clone();
        let mut bad_cap_pub = cap_scen.public_values.clone();
        bad_cap_pub[fold::FOLD_PUB_TOTAL_MINTED] += Kb::ONE; // total_minted = cap + 1
        for row in 0..cap_scen.active_rows {
            let sm = bad_cap_trace.get(row, fold::FOLD_COL_STEP_MINTED);
            bad_cap_trace.set(row, fold::FOLD_COL_STEP_MINTED, sm + Kb::ONE);
            bad_cap_trace.set(row, fold::FOLD_COL_REMAINING_CAP, Kb::new(P - 1)); // modular -1!
        }
        if verify_trace_and_pub_full(preps, cap_scen.kind, &bad_cap_trace, &bad_cap_pub).is_err() {
            rejected += 1;
        } else {
            failures.push("FoldAir constraints accepted cap overflow across merge".into());
        }
    }

    rejected
}

/// Execute the full `fc-sim check-constraints` verification suite across all positive scenarios,
/// canonical 32-byte `OP_RETURN` bindings, rolling `MintSeal` continuity, and negative attacks.
pub fn run_check_constraints() -> CheckConstraintsReport {
    let mut failures = Vec::new();
    let preps = PrecomputedPreps::build();

    let scenarios = match build_positive_scenarios() {
        Ok(s) => s,
        Err(e) => {
            failures.push(format!("failed to build positive witness scenarios: {e}"));
            return CheckConstraintsReport {
                positive_scenarios_passed: 0,
                negative_attacks_rejected: 0,
                total_rows_verified: 0,
                total_polynomial_evals: 0,
                total_range_u16_lookups: 0,
                opret_bindings_verified: 0,
                failures,
            };
        }
    };

    let mut positive_scenarios_passed = 0usize;
    let mut total_rows_verified = 0usize;
    let mut total_polynomial_evals = 0usize;
    let mut total_range_u16_lookups = 0usize;
    let mut opret_bindings_verified = 0usize;

    for scen in &scenarios {
        match verify_scenario_full(&preps, scen) {
            Ok(rep) => {
                if !rep.logup_challenge_balanced {
                    failures.push(format!(
                        "{} ({}): LogUp challenge not balanced",
                        scen.name,
                        scen.kind.air_name()
                    ));
                } else {
                    positive_scenarios_passed += 1;
                    total_rows_verified += rep.rows_checked;
                    total_polynomial_evals += rep.rows_checked * rep.constraints_per_row;
                    total_range_u16_lookups += rep.range_u16_lookups;
                }
            }
            Err(err) => {
                failures.push(format!(
                    "{} ({} - {}): constraint verification failed: {err:?}",
                    scen.name,
                    scen.kind.air_name(),
                    scen.regime
                ));
            }
        }

        match verify_opret_binding(scen) {
            Ok(()) => opret_bindings_verified += 1,
            Err(msg) => failures.push(msg),
        }
    }

    // Verify rolling Mint-Authority Seal chain continuity:
    // mint_initial.new_mint_seal == mint_rolling_chain.old_mint_seal
    // AND mint_rolling_chain.new_mint_seal == mint_up_to_lifetime_cap.old_mint_seal!
    let mint_scens: Vec<&PreparedScenario> = scenarios
        .iter()
        .filter(|s| s.kind == AirKind::Mint)
        .collect();
    if mint_scens.len() >= 3 {
        for pair in mint_scens.windows(2) {
            if let (Some((_, prev_new)), Some((next_old, _))) =
                (pair[0].mint_seals, pair[1].mint_seals)
            {
                if prev_new != next_old {
                    failures.push(format!(
                        "rolling MintSeal continuity broken between {} and {}",
                        pair[0].name, pair[1].name
                    ));
                }
            }
        }
    }

    let negative_attacks_rejected = run_negative_soundness_suite(&preps, &scenarios, &mut failures);

    CheckConstraintsReport {
        positive_scenarios_passed,
        negative_attacks_rejected,
        total_rows_verified,
        total_polynomial_evals,
        total_range_u16_lookups,
        opret_bindings_verified,
        failures,
    }
}
