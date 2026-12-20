//! 120-bit Post-Quantum KoalaBear (`F_p`, `EF4 = F_{p^4}`) + Poseidon2-16 DEEP-WHIR
//! Polynomial Commitment Scheme (`Poseidon2WhirPcs`) for `formal_cash` Path 2.
//!
//! Design properties:
//! - **100% KoalaBear + Poseidon2-16** (`P = 2^31 - 2^24 + 1 = 2_130_706_433`, width 16,
//!   rate 8, capacity 8) — ZERO SHA-256 and ZERO Keccak inside Merkle commitments or Fiat-Shamir.
//! - **SIMD-vectorized (`<Val as Field>::Packing`)** streaming Poseidon2-16 coset leaf hashing
//!   and Merkle tree construction/verification (100% safe Rust, `#![forbid(unsafe_code)]`,
//!   bit-for-bit identical to scalar `fc_air::poseidon2::poseidon2_permute` for Phase 5 `FoldAir`
//!   recursion and Phase 7 `wasm32` standalone verification).
//! - **Single combined Merkle tree per commitment round**, eliminating per-chunk Merkle path bloat.
//! - **Cryptographically linked rate-doubling WHIR/STIR rounds**:
//!   1. All folded round roots and `final_coeffs` are committed into `DuplexChallenger` first.
//!   2. 16-bit PoW grinding (`query_pow_witness`) locks all commitments before any query is sampled.
//!   3. Every round query verifies its 4-to-1 fold directly against an authenticated Merkle opening
//!      in `next_root` at `x^4` (and against `final_coeffs(x^4)` in the final round).

use p3_challenger::{CanObserve, DuplexChallenger, FieldChallenger, GrindingChallenger};
use p3_commit::{CommitmentOpening, OpenedValues, OpeningRequest, Pcs, UnivariateStarkPcs};
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::coset::TwoAdicMultiplicativeCoset;
use p3_field::extension::BinomialExtensionField;
use p3_field::{
    BasedVectorSpace, Field, PackedValue, PrimeCharacteristicRing, TwoAdicField,
};
use p3_koala_bear::{KoalaBear, Poseidon2KoalaBear, default_koalabear_poseidon2_16};
use p3_matrix::Matrix;
use p3_matrix::dense::RowMajorMatrix;
use p3_maybe_rayon::prelude::*;
use p3_symmetric::{Hash, Permutation};
use serde::{Deserialize, Serialize};

pub type Val = KoalaBear;
pub type Challenge = BinomialExtensionField<Val, 4>;
pub type PackedVal = <Val as Field>::Packing;
pub type P2Perm = Poseidon2KoalaBear<16>;
pub type P2Challenger = DuplexChallenger<Val, P2Perm, 16, 8>;
pub type P2Digest = [Val; 8];
pub type P2Commitment = Hash<Val, Val, 8>;

/// Domain tags placed in capacity lane `state[8]` of Poseidon2-16 sponges.
pub const WHIR_DOMAIN_BASE_LEAF: u32 = 0x5748_4C30; // "WHL0"
pub const WHIR_DOMAIN_EXT4_LEAF: u32 = 0x5748_4C31; // "WHL1"
pub const WHIR_DOMAIN_ROUND_COMMIT: u32 = 0x5748_434D; // "WHCM"
pub const FC_TRANSCRIPT_DOMAIN_TAG: u32 = 0x4643_5034; // "FCP4"

/// Explicit 120-bit post-quantum security parameter set for KoalaBear + Poseidon2-16 WHIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhirSecurityParams {
    /// Initial RS log2 inverse rate (`4` -> rate `1/16`, blowup `16x`).
    pub init_log_inv_rate: usize,
    /// Target proven Johnson-bound proximity + grinding security bits (`>= 120`).
    pub target_security_bits: usize,
    /// PoW bits ground before sampling DEEP RLC batching challenges `(gamma, beta)`.
    pub rlc_pow_bits: usize,
    /// PoW bits ground after committing all WHIR round roots + `final_coeffs` before query sampling.
    pub query_pow_bits: usize,
    /// PoW bits ground before sampling `p3-batch-stark` LogUp challenges `(alpha, beta)`.
    pub lookup_pow_bits: usize,
    /// PoW bits ground before sampling `p3-batch-stark` DEEP OOD point `zeta`.
    pub ood_pow_bits: usize,
    /// Stop WHIR 4-to-1 folding once `cur_vars <= max_final_vars + 2` (`<= 2^max_final_vars` final coeffs).
    pub max_final_vars: usize,
}

impl WhirSecurityParams {
    /// Default **≥ 120-bit proven Johnson-bound** (and > 220-bit conjectured capacity-bound)
    /// KoalaBear + Poseidon2-16 WHIR security profile.
    pub const fn pq_120() -> Self {
        Self {
            init_log_inv_rate: 4,
            target_security_bits: 120,
            rlc_pow_bits: 10,
            query_pow_bits: 20,
            lookup_pow_bits: 14,
            ood_pow_bits: 14,
            max_final_vars: 2,
        }
    }

    /// Number of queries at a round with `log_inv_rate` under the **proven Johnson bound**
    /// (`per_query_bits = log_inv_rate / 2.0`), after crediting `query_pow_bits`.
    #[inline]
    pub const fn queries_for_rate(&self, log_inv_rate: usize) -> usize {
        let bits_needed = self.target_security_bits.saturating_sub(self.query_pow_bits);
        ((bits_needed * 2) + log_inv_rate - 1) / log_inv_rate
    }

    /// Compute the minimum proven security level (in bits) across all soundness components:
    /// 1. Poseidon2-16 8-limb digest collision / quantum Grover preimage cap (`4 * log2(P) ≈ 123.95`),
    /// 2. LogUp rational fingerprint soundness + `lookup_pow_bits`,
    /// 3. DEEP-ALI OOD soundness + `ood_pow_bits`,
    /// 4. DEEP RLC batching soundness + `rlc_pow_bits`,
    /// 5. WHIR Johnson-bound proximity + `query_pow_bits` across every folding round.
    pub fn proven_security_bits(&self, max_log_height: usize, max_total_cols: usize) -> f64 {
        let log2_p = (2_130_706_433.0_f64).log2(); // 30.9886847...
        let ef4_bits = 4.0 * log2_p; // 123.9547388...
        let hash_cap_bits = 4.0 * log2_p; // 247.91-bit digest -> 123.95-bit collision / Grover cap

        let h = (1usize << max_log_height) as f64;
        let max_deg = 9.0_f64; // conservative upper bound on quotient degree multiple

        let logup_bits = (ef4_bits - (2.0 * h).log2() + self.lookup_pow_bits as f64).min(ef4_bits);
        let ood_bits =
            (ef4_bits - (max_deg * h).log2() + self.ood_pow_bits as f64).min(ef4_bits);
        let rlc_bits = (ef4_bits - (max_total_cols.max(1) as f64).log2()
            + self.rlc_pow_bits as f64)
            .min(ef4_bits);

        let q0 = self.queries_for_rate(self.init_log_inv_rate) as f64;
        let whir_proximity_bits =
            q0 * (self.init_log_inv_rate as f64 / 2.0) + self.query_pow_bits as f64;

        hash_cap_bits
            .min(logup_bits)
            .min(ood_bits)
            .min(rlc_bits)
            .min(whir_proximity_bits)
    }

    /// Conjectured capacity-bound (`log_inv_rate` bits/query) WHIR proximity soundness bits.
    pub const fn conjectured_proximity_bits(&self) -> usize {
        self.queries_for_rate(self.init_log_inv_rate) * self.init_log_inv_rate + self.query_pow_bits
    }
}

/// Create a fresh domain-separated KoalaBear Poseidon2-16 `DuplexChallenger`.
pub fn make_poseidon2_challenger() -> P2Challenger {
    let perm = default_koalabear_poseidon2_16();
    let mut ch = P2Challenger::new(perm);
    ch.observe(Val::from_u32(FC_TRANSCRIPT_DOMAIN_TAG));
    ch
}

// ============================================================================
// Scalar & SIMD-Packed Poseidon2-16 Sponges and Fixed-Depth Merkle Tree
// ============================================================================

/// Domain-separated scalar Poseidon2-16 sponge (rate 8, capacity 8).
#[inline]
pub fn hash_poseidon2_sponge(perm: &P2Perm, domain_tag: u32, vals: &[Val]) -> P2Digest {
    let mut state = [Val::ZERO; 16];
    state[8] = Val::from_u32(domain_tag);
    state[9] = Val::from_u32(vals.len() as u32);
    if vals.is_empty() {
        perm.permute_mut(&mut state);
    } else {
        for chunk in vals.chunks(8) {
            for (j, &v) in chunk.iter().enumerate() {
                state[j] += v;
            }
            perm.permute_mut(&mut state);
        }
    }
    core::array::from_fn(|i| state[i])
}

/// 2-to-1 Poseidon2-16 Merkle internal node compression (`TruncatedPermutation<P2Perm, 2, 8, 16>`).
#[inline]
pub fn hash_poseidon2_node(perm: &P2Perm, left: &P2Digest, right: &P2Digest) -> P2Digest {
    let mut state = [Val::ZERO; 16];
    state[..8].copy_from_slice(left);
    state[8..16].copy_from_slice(right);
    perm.permute_mut(&mut state);
    core::array::from_fn(|i| state[i])
}

/// Hash an `EF4` 4-element coset leaf (`16` base `Val` elements = 2 Poseidon2-16 permutations).
#[inline]
pub fn hash_ext4_coset_leaf(perm: &P2Perm, vals: &[Challenge; 4]) -> P2Digest {
    let mut flat = [Val::ZERO; 16];
    for (i, v) in vals.iter().enumerate() {
        let coeffs: &[Val] = BasedVectorSpace::<Val>::as_basis_coefficients_slice(v);
        flat[i * 4..i * 4 + 4].copy_from_slice(coeffs);
    }
    hash_poseidon2_sponge(perm, WHIR_DOMAIN_EXT4_LEAF, &flat)
}

/// SIMD-packed + Rayon-parallel `EF4` coset leaf hashing for `codeword` (`len = 4 * num_cosets`).
fn hash_ext4_codeword_leaves(perm: &P2Perm, codeword: &[Challenge]) -> Vec<P2Digest> {
    assert!(codeword.len() >= 4 && codeword.len() % 4 == 0);
    let num_cosets = codeword.len() / 4;
    let lanes = PackedVal::WIDTH;
    let num_batches = num_cosets.div_ceil(lanes);

    let batch_digests: Vec<[P2Digest; 16]> = (0..num_batches)
        .into_par_iter()
        .map(|batch_idx| {
            debug_assert!(lanes <= 16);
            let base = batch_idx * lanes;
            let mut state = [PackedVal::ZERO; 16];
            state[8] = PackedVal::from(Val::from_u32(WHIR_DOMAIN_EXT4_LEAF));
            state[9] = PackedVal::from(Val::from_u32(16));

            // Chunk 0: coset elements 0 and 1 (8 base field elements)
            for elem in 0..2 {
                for coeff_idx in 0..4 {
                    let slot = elem * 4 + coeff_idx;
                    state[slot] += PackedVal::from_fn(|lane| {
                        let c_idx = base + lane;
                        if c_idx < num_cosets {
                            let v = &codeword[c_idx + elem * num_cosets];
                            BasedVectorSpace::<Val>::as_basis_coefficients_slice(v)[coeff_idx]
                        } else {
                            Val::ZERO
                        }
                    });
                }
            }
            perm.permute_mut(&mut state);

            // Chunk 1: coset elements 2 and 3 (8 base field elements)
            for elem in 2..4 {
                for coeff_idx in 0..4 {
                    let slot = (elem - 2) * 4 + coeff_idx;
                    state[slot] += PackedVal::from_fn(|lane| {
                        let c_idx = base + lane;
                        if c_idx < num_cosets {
                            let v = &codeword[c_idx + elem * num_cosets];
                            BasedVectorSpace::<Val>::as_basis_coefficients_slice(v)[coeff_idx]
                        } else {
                            Val::ZERO
                        }
                    });
                }
            }
            perm.permute_mut(&mut state);

            let mut out = [[Val::ZERO; 8]; 16];
            for lane in 0..lanes {
                for j in 0..8 {
                    out[lane][j] = state[j].as_slice()[lane];
                }
            }
            out
        })
        .collect();

    let mut leaves = Vec::with_capacity(num_cosets);
    for (batch_idx, chunk) in batch_digests.iter().enumerate() {
        let base = batch_idx * lanes;
        let take = (num_cosets - base).min(lanes);
        leaves.extend_from_slice(&chunk[..take]);
    }
    leaves
}

/// Streaming SIMD-packed + Rayon-parallel multi-matrix base-field coset leaf hashing.
/// Concatenates `[cw_0[coset], cw_1[coset], ...]` without intermediate leaf buffers.
fn hash_base_matrix_coset_leaves(perm: &P2Perm, codewords: &[RowMajorMatrix<Val>]) -> Vec<P2Digest> {
    assert!(!codewords.is_empty());
    let lde_height = codewords[0].height();
    assert!(lde_height >= 4 && lde_height % 4 == 0);
    let num_cosets = lde_height / 4;
    let total_leaf_vals: usize = codewords.iter().map(|cw| 4 * cw.width()).sum();
    let lanes = PackedVal::WIDTH;
    let num_batches = num_cosets.div_ceil(lanes);

    let batch_digests: Vec<[P2Digest; 16]> = (0..num_batches)
        .into_par_iter()
        .map(|batch_idx| {
            debug_assert!(lanes <= 16);
            let base = batch_idx * lanes;
            let mut state = [PackedVal::ZERO; 16];
            state[8] = PackedVal::from(Val::from_u32(WHIR_DOMAIN_BASE_LEAF));
            state[9] = PackedVal::from(Val::from_u32(total_leaf_vals as u32));

            let mut rate_pos = 0usize;
            for cw in codewords {
                let w = cw.width();
                let vals = &cw.values;
                for k in 0..4 {
                    let row_offset = k * num_cosets;
                    for c in 0..w {
                        state[rate_pos] += PackedVal::from_fn(|lane| {
                            let idx = base + lane;
                            if idx < num_cosets {
                                vals[(idx + row_offset) * w + c]
                            } else {
                                Val::ZERO
                            }
                        });
                        rate_pos += 1;
                        if rate_pos == 8 {
                            perm.permute_mut(&mut state);
                            rate_pos = 0;
                        }
                    }
                }
            }
            if rate_pos > 0 || total_leaf_vals == 0 {
                perm.permute_mut(&mut state);
            }

            let mut out = [[Val::ZERO; 8]; 16];
            for lane in 0..lanes {
                for j in 0..8 {
                    out[lane][j] = state[j].as_slice()[lane];
                }
            }
            out
        })
        .collect();

    let mut leaves = Vec::with_capacity(num_cosets);
    for (batch_idx, chunk) in batch_digests.iter().enumerate() {
        let base = batch_idx * lanes;
        let take = (num_cosets - base).min(lanes);
        leaves.extend_from_slice(&chunk[..take]);
    }
    leaves
}

/// Streaming SIMD-packed multi-matrix coset leaf hashing on the verifier side
/// across `openings` (`LANES` opened queries hashed simultaneously!).
fn hash_opened_round_cosets_simd(
    perm: &P2Perm,
    openings: &[WhirStarkRound0Opening],
    round_idx: usize,
    widths: &[usize],
) -> Vec<P2Digest> {
    let num_q = openings.len();
    let total_leaf_vals: usize = widths.iter().map(|&w| 4 * w).sum();
    let lanes = PackedVal::WIDTH;
    let num_batches = num_q.div_ceil(lanes);
    let mut out = Vec::with_capacity(num_q);

    for batch_idx in 0..num_batches {
        let base = batch_idx * lanes;
        let take = (num_q - base).min(lanes);
        let mut state = [PackedVal::ZERO; 16];
        state[8] = PackedVal::from(Val::from_u32(WHIR_DOMAIN_BASE_LEAF));
        state[9] = PackedVal::from(Val::from_u32(total_leaf_vals as u32));

        let mut rate_pos = 0usize;
        for (m, &w) in widths.iter().enumerate() {
            for k in 0..4 {
                for c in 0..w {
                    state[rate_pos] += PackedVal::from_fn(|lane| {
                        if lane < take {
                            openings[base + lane].round_matrix_cosets[round_idx][m][k][c]
                        } else {
                            Val::ZERO
                        }
                    });
                    rate_pos += 1;
                    if rate_pos == 8 {
                        perm.permute_mut(&mut state);
                        rate_pos = 0;
                    }
                }
            }
        }
        if rate_pos > 0 || total_leaf_vals == 0 {
            perm.permute_mut(&mut state);
        }

        for lane in 0..take {
            out.push(core::array::from_fn(|j| state[j].as_slice()[lane]));
        }
    }
    out
}

/// Commit a round's `(widths, log_sizes, tree_root)` into a single `P2Commitment`.
pub fn hash_round_commitment(
    perm: &P2Perm,
    widths: &[usize],
    log_sizes: &[usize],
    tree_root: &P2Digest,
) -> P2Commitment {
    let mut pre = Vec::with_capacity(1 + widths.len() * 2 + 8);
    pre.push(Val::from_u32(widths.len() as u32));
    for (&w, &l) in widths.iter().zip(log_sizes.iter()) {
        pre.push(Val::from_u32(w as u32));
        pre.push(Val::from_u32(l as u32));
    }
    pre.extend_from_slice(tree_root);
    P2Commitment::from(hash_poseidon2_sponge(perm, WHIR_DOMAIN_ROUND_COMMIT, &pre))
}

/// Fixed-depth binary Merkle tree over `P2Digest = [KoalaBear; 8]`.
#[derive(Clone, Debug)]
pub struct Poseidon2MerkleTree {
    pub depth: usize,
    /// 1-indexed binary heap (`nodes[1]` = root, `nodes[n..2*n]` = leaves).
    nodes: Vec<P2Digest>,
}

impl Poseidon2MerkleTree {
    pub fn from_leaf_digests(perm: &P2Perm, leaves: &[P2Digest]) -> Self {
        assert!(leaves.len().is_power_of_two() && !leaves.is_empty());
        let n = leaves.len();
        let depth = n.trailing_zeros() as usize;
        let mut nodes = vec![[Val::ZERO; 8]; 2 * n];
        nodes[n..2 * n].copy_from_slice(leaves);

        let lanes = PackedVal::WIDTH;
        for level in (0..depth).rev() {
            let level_len = 1usize << level;
            let (parents_prefix, rest) = nodes.split_at_mut(level_len * 2);
            let parents = &mut parents_prefix[level_len..level_len * 2];
            let children = &rest[..level_len * 2];

            if level_len >= lanes * 4 {
                let num_batches = level_len.div_ceil(lanes);
                let computed: Vec<[P2Digest; 16]> = (0..num_batches)
                    .into_par_iter()
                    .map(|b| {
                        let base = b * lanes;
                        let mut state = [PackedVal::ZERO; 16];
                        for j in 0..8 {
                            state[j] = PackedVal::from_fn(|lane| {
                                let i = base + lane;
                                if i < level_len { children[2 * i][j] } else { Val::ZERO }
                            });
                            state[8 + j] = PackedVal::from_fn(|lane| {
                                let i = base + lane;
                                if i < level_len { children[2 * i + 1][j] } else { Val::ZERO }
                            });
                        }
                        perm.permute_mut(&mut state);
                        let mut out = [[Val::ZERO; 8]; 16];
                        for lane in 0..lanes {
                            for j in 0..8 {
                                out[lane][j] = state[j].as_slice()[lane];
                            }
                        }
                        out
                    })
                    .collect();
                for (b, chunk) in computed.iter().enumerate() {
                    let base = b * lanes;
                    let take = (level_len - base).min(lanes);
                    parents[base..base + take].copy_from_slice(&chunk[..take]);
                }
            } else {
                for i in 0..level_len {
                    parents[i] = hash_poseidon2_node(perm, &children[2 * i], &children[2 * i + 1]);
                }
            }
        }
        Self { depth, nodes }
    }

    #[inline]
    pub fn root(&self) -> P2Digest {
        self.nodes[1]
    }

    pub fn open(&self, mut idx: usize) -> Vec<P2Digest> {
        let n = 1usize << self.depth;
        debug_assert!(idx < n);
        idx += n;
        let mut path = Vec::with_capacity(self.depth);
        for _ in 0..self.depth {
            path.push(self.nodes[idx ^ 1]);
            idx >>= 1;
        }
        path
    }

    /// Verify a fixed-depth Merkle path (`path.len() == expected_depth` strictly enforced!).
    #[inline]
    pub fn verify(
        perm: &P2Perm,
        root: &P2Digest,
        expected_depth: usize,
        mut idx: usize,
        leaf_digest: P2Digest,
        path: &[P2Digest],
    ) -> bool {
        if path.len() != expected_depth || idx >= (1usize << expected_depth) {
            return false;
        }
        let mut cur = leaf_digest;
        for sib in path {
            cur = if (idx & 1) == 0 {
                hash_poseidon2_node(perm, &cur, sib)
            } else {
                hash_poseidon2_node(perm, sib, &cur)
            };
            idx >>= 1;
        }
        &cur == root
    }
}

// ============================================================================
// RS Encoding, Monomial Conversion, Synthetic Division & 4-to-1 WHIR Folding
// ============================================================================

fn rs_encode_matrix_base(mat: &RowMajorMatrix<Val>, log_inv_rate: usize) -> RowMajorMatrix<Val> {
    let n = mat.height();
    let w = mat.width();
    let domain_len = n << log_inv_rate;
    let mut padded = vec![Val::ZERO; domain_len * w];
    padded[..n * w].copy_from_slice(&mat.values);
    let dft = Radix2DitParallel::<Val>::default();
    dft.dft_batch(RowMajorMatrix::new(padded, w))
        .to_row_major_matrix()
}

fn rs_encode_ext4(coeffs: &[Challenge], log_inv_rate: usize) -> Vec<Challenge> {
    let n = coeffs.len();
    let domain_len = n << log_inv_rate;
    let mut cols = vec![Val::ZERO; domain_len * 4];
    for (i, c) in coeffs.iter().enumerate() {
        let b: &[Val] = BasedVectorSpace::<Val>::as_basis_coefficients_slice(c);
        cols[i * 4..i * 4 + 4].copy_from_slice(b);
    }
    let dft = Radix2DitParallel::<Val>::default();
    let evals = dft
        .dft_batch(RowMajorMatrix::new(cols, 4))
        .to_row_major_matrix()
        .values;
    (0..domain_len)
        .map(|i| Challenge::from_basis_coefficients_slice(&evals[i * 4..i * 4 + 4]).unwrap())
        .collect()
}

fn evals_on_domain_to_monomial(
    domain: TwoAdicMultiplicativeCoset<Val>,
    evals: RowMajorMatrix<Val>,
) -> RowMajorMatrix<Val> {
    let n = evals.height();
    let w = evals.width();
    let dft = Radix2DitParallel::<Val>::default();
    let mut coeffs = dft.idft_batch(evals).to_row_major_matrix();
    let shift = domain.shift();
    if shift != Val::ONE {
        let shift_inv = shift.inverse();
        let mut s = Val::ONE;
        for r in 0..n {
            let row = &mut coeffs.values[r * w..(r + 1) * w];
            for v in row.iter_mut() {
                *v *= s;
            }
            s *= shift_inv;
        }
    }
    coeffs
}

fn eval_monomial_matrix_at_point(coeffs: &RowMajorMatrix<Val>, z: Challenge) -> Vec<Challenge> {
    let n = coeffs.height();
    let w = coeffs.width();
    let mut acc = vec![Challenge::ZERO; w];
    for r in (0..n).rev() {
        let row = &coeffs.values[r * w..(r + 1) * w];
        for c in 0..w {
            acc[c] = acc[c] * z + Challenge::from(row[c]);
        }
    }
    acc
}

fn synthetic_div_linear(poly: &[Challenge], z: Challenge) -> (Vec<Challenge>, Challenge) {
    let n = poly.len();
    let mut q = vec![Challenge::ZERO; n];
    let mut acc = poly[n - 1];
    for i in (0..n - 1).rev() {
        q[i] = acc;
        acc = acc * z + poly[i];
    }
    (q, acc)
}

fn fold_coeffs_4(coeffs: &[Challenge], alpha: Challenge) -> Vec<Challenge> {
    assert!(coeffs.len() >= 4 && coeffs.len() % 4 == 0);
    let next_n = coeffs.len() / 4;
    let a2 = alpha * alpha;
    let a3 = a2 * alpha;
    (0..next_n)
        .map(|j| {
            coeffs[4 * j]
                + alpha * coeffs[4 * j + 1]
                + a2 * coeffs[4 * j + 2]
                + a3 * coeffs[4 * j + 3]
        })
        .collect()
}

/// Fold a 4-element coset `[f(x), f(w*x), f(w^2*x), f(w^3*x)]` at challenge `alpha` -> `f_next(x^4)`.
#[inline]
pub fn fold_coset_4(vals: &[Challenge; 4], x_inv: Val, alpha: Challenge) -> Challenge {
    let w = Val::two_adic_generator(2);
    let w_inv = w.inverse();
    let w2 = w * w;
    let inv4 = Val::from_u32(4).inverse();

    let s0 = vals[0] + vals[2];
    let d0 = vals[0] - vals[2];
    let s1 = vals[1] + vals[3];
    let d1 = vals[1] - vals[3];

    let inv4_c = Challenge::from(inv4);
    let x_inv2 = x_inv * x_inv;
    let c0 = (s0 + s1) * inv4_c;
    let c2 = (s0 - s1) * inv4_c * Challenge::from(x_inv2);
    let c1 = (d0 + d1 * Challenge::from(w_inv)) * inv4_c * Challenge::from(x_inv);
    let c3 = (d0 + d1 * Challenge::from(w2 * w_inv)) * inv4_c * Challenge::from(x_inv2 * x_inv);

    c0 + alpha * (c1 + alpha * (c2 + alpha * c3))
}

#[inline]
fn next_coset_and_lane(coset_idx: usize, next_num_cosets: usize) -> (usize, usize) {
    let next_len = next_num_cosets * 4;
    let target_pos = (2 * coset_idx) % next_len;
    (target_pos % next_num_cosets, target_pos / next_num_cosets)
}

// ============================================================================
// Wire-Serializable Proof Structs & `Poseidon2WhirPcs`
// ============================================================================

#[derive(Clone, Debug)]
pub struct WhirPcsProverData {
    pub tree_root: P2Digest,
    pub widths: Vec<usize>,
    pub log_sizes: Vec<usize>,
    coeffs_list: Vec<RowMajorMatrix<Val>>,
    codewords: Vec<RowMajorMatrix<Val>>,
    tree: Poseidon2MerkleTree,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhirStarkRound0Opening {
    pub coset_idx: usize,
    /// Per-round (`r`), per-matrix (`m`) 4 coset rows `[row_0, row_1, row_2, row_3]`.
    pub round_matrix_cosets: Vec<Vec<[Vec<Val>; 4]>>,
    /// One Poseidon2-16 Merkle path per commitment round `r`.
    pub round_merkle_paths: Vec<Vec<P2Digest>>,
    /// Authenticated coset leaf in `next_root` (`tree_1`) containing `folded_eval` at `next_lane`!
    pub next_leaf_vals: [Challenge; 4],
    /// Poseidon2-16 Merkle path authenticating `next_leaf_vals` against `round0_next_root`.
    pub next_merkle_path: Vec<P2Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhirLinkedQueryOpening {
    pub coset_idx: usize,
    pub leaf_vals: [Challenge; 4],
    pub merkle_path: Vec<P2Digest>,
    /// Authenticated coset leaf in `next_root` verifying `fold_coset_4(leaf_vals) == next_leaf_vals[lane]`.
    pub next_leaf_vals: [Challenge; 4],
    pub next_merkle_path: Vec<P2Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhirFinalQueryOpening {
    pub coset_idx: usize,
    pub leaf_vals: [Challenge; 4],
    pub merkle_path: Vec<P2Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhirFoldRoundProof {
    pub next_root: P2Digest,
    pub openings: Vec<WhirLinkedQueryOpening>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WhirStarkProof {
    pub rlc_pow_witness: Val,
    pub query_pow_witness: Val,
    /// One combined Poseidon2-16 Merkle root per commitment round.
    pub round_tree_roots: Vec<P2Digest>,
    pub round0_next_root: P2Digest,
    pub round0_openings: Vec<WhirStarkRound0Opening>,
    pub rounds: Vec<WhirFoldRoundProof>,
    pub final_coeffs: Vec<Challenge>,
    pub final_openings: Vec<WhirFinalQueryOpening>,
}

#[derive(Clone, Debug)]
pub struct Poseidon2WhirPcs {
    pub params: WhirSecurityParams,
    perm: P2Perm,
}

impl Poseidon2WhirPcs {
    pub fn pq_120() -> Self {
        Self::new(WhirSecurityParams::pq_120())
    }

    pub fn new(params: WhirSecurityParams) -> Self {
        Self {
            params,
            perm: default_koalabear_poseidon2_16(),
        }
    }

    fn commit_monomial_and_codewords(
        &self,
        coeffs_list: Vec<RowMajorMatrix<Val>>,
        codewords: Vec<RowMajorMatrix<Val>>,
    ) -> Result<(P2Commitment, WhirPcsProverData), String> {
        if coeffs_list.is_empty() || coeffs_list.len() != codewords.len() {
            return Err("Poseidon2WhirPcs: empty or mismatched matrices".into());
        }
        let expected_lde_h = codewords[0].height();
        let mut widths = Vec::with_capacity(codewords.len());
        let mut log_sizes = Vec::with_capacity(codewords.len());
        for (coeffs, cw) in coeffs_list.iter().zip(codewords.iter()) {
            if cw.height() != expected_lde_h {
                return Err("Poseidon2WhirPcs: non-uniform LDE height within round".into());
            }
            widths.push(cw.width());
            log_sizes.push(coeffs.height().trailing_zeros() as usize);
        }

        let leaves = hash_base_matrix_coset_leaves(&self.perm, &codewords);
        let tree = Poseidon2MerkleTree::from_leaf_digests(&self.perm, &leaves);
        let tree_root = tree.root();
        let comm = hash_round_commitment(&self.perm, &widths, &log_sizes, &tree_root);
        Ok((
            comm,
            WhirPcsProverData {
                tree_root,
                widths,
                log_sizes,
                coeffs_list,
                codewords,
                tree,
            },
        ))
    }
}

impl<Challenger> Pcs<Challenge, Challenger> for Poseidon2WhirPcs
where
    Challenger: FieldChallenger<Val> + GrindingChallenger<Witness = Val>,
{
    type Domain = TwoAdicMultiplicativeCoset<Val>;
    type Commitment = P2Commitment;
    type ProverData = WhirPcsProverData;
    type Proof = WhirStarkProof;
    type Error = String;
    type ProverError = String;

    fn natural_domain_for_degree(&self, degree: usize) -> Self::Domain {
        let log_n = degree.next_power_of_two().trailing_zeros() as usize;
        TwoAdicMultiplicativeCoset::new(Val::ONE, log_n).unwrap()
    }

    fn commit(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
    ) -> Result<(Self::Commitment, Self::ProverData), Self::ProverError> {
        let mut coeffs_list = Vec::new();
        let mut codewords = Vec::new();
        for (domain, evals) in evaluations {
            let coeffs = evals_on_domain_to_monomial(domain, evals);
            let cw = rs_encode_matrix_base(&coeffs, self.params.init_log_inv_rate);
            coeffs_list.push(coeffs);
            codewords.push(cw);
        }
        self.commit_monomial_and_codewords(coeffs_list, codewords)
    }

    fn open(
        &self,
        commitment_data_with_opening_points: Vec<OpeningRequest<'_, Self::ProverData, Challenge>>,
        challenger: &mut Challenger,
    ) -> Result<(OpenedValues<Challenge>, Self::Proof), Self::ProverError> {
        let mut num_vars_opt: Option<usize> = None;
        let mut max_width = 0usize;
        let mut opened_values: OpenedValues<Challenge> =
            Vec::with_capacity(commitment_data_with_opening_points.len());
        let mut round_tree_roots = Vec::with_capacity(commitment_data_with_opening_points.len());

        for req in &commitment_data_with_opening_points {
            let pd = req.prover_data;
            if pd.coeffs_list.len() != req.points.len() {
                return Err("Poseidon2WhirPcs::open matrix/points count mismatch".into());
            }
            round_tree_roots.push(pd.tree_root);
            let mut round_vals = Vec::with_capacity(pd.coeffs_list.len());
            for (m, pts) in req.points.iter().enumerate() {
                let log_n = pd.log_sizes[m];
                match num_vars_opt {
                    None => num_vars_opt = Some(log_n),
                    Some(prev) if prev != log_n => {
                        return Err(format!(
                            "Poseidon2WhirPcs requires uniform log_size ({prev} vs {log_n})"
                        ));
                    }
                    _ => {}
                }
                max_width = max_width.max(pd.widths[m]);
                let mut mat_vals = Vec::with_capacity(pts.len());
                for &z in pts {
                    mat_vals.push(eval_monomial_matrix_at_point(&pd.coeffs_list[m], z));
                }
                round_vals.push(mat_vals);
            }
            opened_values.push(round_vals);
        }

        let num_vars =
            num_vars_opt.ok_or_else(|| "Poseidon2WhirPcs::open empty request".to_string())?;
        if num_vars < 4 {
            return Err(format!("Poseidon2WhirPcs requires log_n >= 4, got {num_vars}"));
        }
        let n = 1usize << num_vars;

        // 1. Grind RLC PoW, sample `(gamma, beta)`, and observe all round Merkle roots + OOD values.
        for round_vals in &opened_values {
            for mat_vals in round_vals {
                for pt_vals in mat_vals {
                    for &v in pt_vals {
                        challenger.observe_algebra_element(v);
                    }
                }
            }
        }
        for root in &round_tree_roots {
            challenger.observe_slice(root);
        }
        let rlc_pow_witness = challenger.grind(self.params.rlc_pow_bits);
        let gamma: Challenge = challenger.sample_algebra_element();
        let beta: Challenge = challenger.sample_algebra_element();

        let mut gamma_pows = Vec::with_capacity(max_width.max(1));
        let mut gp = Challenge::ONE;
        for _ in 0..max_width.max(1) {
            gamma_pows.push(gp);
            gp *= gamma;
        }

        // 2. Build DEEP quotient polynomial Q(X) = sum_{r,m,p} beta^idx * (F_{r,m}(X) - y) / (X - z).
        let mut q_coeffs = vec![Challenge::ZERO; n];
        let mut beta_pow = Challenge::ONE;
        let mut y_rlcs: Vec<Vec<Vec<Challenge>>> =
            Vec::with_capacity(commitment_data_with_opening_points.len());

        for (r, req) in commitment_data_with_opening_points.iter().enumerate() {
            let pd = req.prover_data;
            let mut rv = Vec::with_capacity(req.points.len());
            for (m, pts) in req.points.iter().enumerate() {
                if pts.is_empty() {
                    rv.push(Vec::new());
                    continue;
                }
                let coeffs = &pd.coeffs_list[m];
                let w = coeffs.width();
                let mut f_rlc = vec![Challenge::ZERO; n];
                for row_idx in 0..n {
                    let row = &coeffs.values[row_idx * w..(row_idx + 1) * w];
                    let mut acc = Challenge::ZERO;
                    for c in 0..w {
                        acc += gamma_pows[c] * Challenge::from(row[c]);
                    }
                    f_rlc[row_idx] = acc;
                }
                let mut mv = Vec::with_capacity(pts.len());
                for (p, &z) in pts.iter().enumerate() {
                    let (q_term, y_check) = synthetic_div_linear(&f_rlc, z);
                    let mut y_rlc = Challenge::ZERO;
                    for (c, &v) in opened_values[r][m][p].iter().enumerate() {
                        y_rlc += gamma_pows[c] * v;
                    }
                    debug_assert_eq!(y_check, y_rlc);
                    mv.push(y_rlc);
                    for i in 0..n {
                        q_coeffs[i] += beta_pow * q_term[i];
                    }
                    beta_pow *= beta;
                }
                rv.push(mv);
            }
            y_rlcs.push(rv);
        }

        // 3. Commit-Fold Phase: commit ALL rate-doubling WHIR folded trees + `final_coeffs` FIRST!
        struct FoldedLayer {
            log_inv_rate: usize,
            vars: usize,
            alpha: Challenge,
            codeword: Vec<Challenge>,
            tree: Poseidon2MerkleTree,
        }

        let alpha0: Challenge = challenger.sample_algebra_element();
        let mut cur_coeffs = fold_coeffs_4(&q_coeffs, alpha0);
        let mut cur_log_rate = self.params.init_log_inv_rate + 1;
        let mut cur_vars = num_vars - 2;
        let cw1 = rs_encode_ext4(&cur_coeffs, cur_log_rate);
        let leaves1 = hash_ext4_codeword_leaves(&self.perm, &cw1);
        let tree1 = Poseidon2MerkleTree::from_leaf_digests(&self.perm, &leaves1);
        let round0_next_root = tree1.root();
        challenger.observe_slice(&round0_next_root);

        let mut cur_codeword = cw1;
        let mut cur_tree = tree1;
        let mut middle_layers: Vec<FoldedLayer> = Vec::new();
        let mut next_roots_after_middle: Vec<P2Digest> = Vec::new();

        while cur_vars > self.params.max_final_vars + 2 {
            let alpha: Challenge = challenger.sample_algebra_element();
            let next_coeffs = fold_coeffs_4(&cur_coeffs, alpha);
            let next_log_rate = cur_log_rate + 1;
            let next_vars = cur_vars - 2;
            let next_cw = rs_encode_ext4(&next_coeffs, next_log_rate);
            let next_leaves = hash_ext4_codeword_leaves(&self.perm, &next_cw);
            let next_tree = Poseidon2MerkleTree::from_leaf_digests(&self.perm, &next_leaves);
            let next_root = next_tree.root();
            challenger.observe_slice(&next_root);

            middle_layers.push(FoldedLayer {
                log_inv_rate: cur_log_rate,
                vars: cur_vars,
                alpha,
                codeword: cur_codeword,
                tree: cur_tree,
            });
            next_roots_after_middle.push(next_root);

            cur_coeffs = next_coeffs;
            cur_codeword = next_cw;
            cur_tree = next_tree;
            cur_log_rate = next_log_rate;
            cur_vars = next_vars;
        }

        let final_alpha: Challenge = challenger.sample_algebra_element();
        let final_coeffs = fold_coeffs_4(&cur_coeffs, final_alpha);
        for &c in &final_coeffs {
            challenger.observe_algebra_element(c);
        }

        // 4. Query PoW Grinding Phase (freezes every root + `final_coeffs` before sampling queries!).
        let query_pow_witness = challenger.grind(self.params.query_pow_bits);

        // 5. Query Phase — Round 0 (linked into `tree_1`, which is either `middle_layers[0].tree` or `cur_tree`).
        let (tree1_ref, cw1_ref) = if let Some(first) = middle_layers.first() {
            (&first.tree, &first.codeword)
        } else {
            (&cur_tree, &cur_codeword)
        };
        let domain_log0 = num_vars + self.params.init_log_inv_rate;
        let coset_bits0 = domain_log0 - 2;
        let num_cosets0 = 1usize << coset_bits0;
        let next_num_cosets0 = cw1_ref.len() / 4;
        let g0 = Val::two_adic_generator(domain_log0);
        let g_inv0 = g0.inverse();
        let w4 = Val::two_adic_generator(2);
        let w4_pows = [Val::ONE, w4, w4 * w4, w4 * w4 * w4];
        let num_q0 = self.params.queries_for_rate(self.params.init_log_inv_rate);
        let mut round0_openings = Vec::with_capacity(num_q0);

        for _ in 0..num_q0 {
            let idx = challenger.sample_bits(coset_bits0);
            let x0 = g0.exp_u64(idx as u64);
            let xs = [
                Challenge::from(x0 * w4_pows[0]),
                Challenge::from(x0 * w4_pows[1]),
                Challenge::from(x0 * w4_pows[2]),
                Challenge::from(x0 * w4_pows[3]),
            ];
            let mut round_matrix_cosets =
                Vec::with_capacity(commitment_data_with_opening_points.len());
            let mut round_merkle_paths =
                Vec::with_capacity(commitment_data_with_opening_points.len());
            let mut q_leaf = [Challenge::ZERO; 4];
            let mut bp = Challenge::ONE;

            for (r, req) in commitment_data_with_opening_points.iter().enumerate() {
                let pd = req.prover_data;
                let mut mat_cosets = Vec::with_capacity(pd.codewords.len());
                for (m, cw) in pd.codewords.iter().enumerate() {
                    let w = cw.width();
                    let r0 = cw.values[idx * w..(idx + 1) * w].to_vec();
                    let r1 =
                        cw.values[(idx + num_cosets0) * w..(idx + num_cosets0 + 1) * w].to_vec();
                    let r2 = cw.values
                        [(idx + 2 * num_cosets0) * w..(idx + 2 * num_cosets0 + 1) * w]
                        .to_vec();
                    let r3 = cw.values
                        [(idx + 3 * num_cosets0) * w..(idx + 3 * num_cosets0 + 1) * w]
                        .to_vec();
                    let mut f_vals = [Challenge::ZERO; 4];
                    for (k, row) in [&r0, &r1, &r2, &r3].iter().enumerate() {
                        for c in 0..w {
                            f_vals[k] += gamma_pows[c] * Challenge::from(row[c]);
                        }
                    }
                    for (p, &z) in req.points[m].iter().enumerate() {
                        let y = y_rlcs[r][m][p];
                        for k in 0..4 {
                            let denom = xs[k] - z;
                            if denom == Challenge::ZERO {
                                return Err("OOD point collided with LDE domain".into());
                            }
                            q_leaf[k] += bp * (f_vals[k] - y) * denom.inverse();
                        }
                        bp *= beta;
                    }
                    mat_cosets.push([r0, r1, r2, r3]);
                }
                round_matrix_cosets.push(mat_cosets);
                round_merkle_paths.push(pd.tree.open(idx));
            }

            let folded_eval = fold_coset_4(&q_leaf, g_inv0.exp_u64(idx as u64), alpha0);
            let (next_cidx, next_lane) = next_coset_and_lane(idx, next_num_cosets0);
            let next_leaf_vals = [
                cw1_ref[next_cidx],
                cw1_ref[next_cidx + next_num_cosets0],
                cw1_ref[next_cidx + 2 * next_num_cosets0],
                cw1_ref[next_cidx + 3 * next_num_cosets0],
            ];
            debug_assert_eq!(folded_eval, next_leaf_vals[next_lane]);
            let next_merkle_path = tree1_ref.open(next_cidx);

            round0_openings.push(WhirStarkRound0Opening {
                coset_idx: idx,
                round_matrix_cosets,
                round_merkle_paths,
                next_leaf_vals,
                next_merkle_path,
            });
        }

        // 6. Query Phase — Middle WHIR rounds (each linked into its successor tree).
        let mut rounds = Vec::with_capacity(middle_layers.len());
        for (s, layer) in middle_layers.iter().enumerate() {
            let (next_tree_ref, next_cw_ref) = if s + 1 < middle_layers.len() {
                (&middle_layers[s + 1].tree, &middle_layers[s + 1].codeword)
            } else {
                (&cur_tree, &cur_codeword)
            };
            let domain_log = layer.vars + layer.log_inv_rate;
            let coset_bits = domain_log - 2;
            let num_cosets = 1usize << coset_bits;
            let next_num_cosets = next_cw_ref.len() / 4;
            let g_inv = Val::two_adic_generator(domain_log).inverse();
            let num_q = self.params.queries_for_rate(layer.log_inv_rate);
            let mut openings = Vec::with_capacity(num_q);

            for _ in 0..num_q {
                let idx = challenger.sample_bits(coset_bits);
                let leaf_vals = [
                    layer.codeword[idx],
                    layer.codeword[idx + num_cosets],
                    layer.codeword[idx + 2 * num_cosets],
                    layer.codeword[idx + 3 * num_cosets],
                ];
                let folded = fold_coset_4(&leaf_vals, g_inv.exp_u64(idx as u64), layer.alpha);
                let (next_cidx, next_lane) = next_coset_and_lane(idx, next_num_cosets);
                let next_leaf_vals = [
                    next_cw_ref[next_cidx],
                    next_cw_ref[next_cidx + next_num_cosets],
                    next_cw_ref[next_cidx + 2 * next_num_cosets],
                    next_cw_ref[next_cidx + 3 * next_num_cosets],
                ];
                debug_assert_eq!(folded, next_leaf_vals[next_lane]);
                openings.push(WhirLinkedQueryOpening {
                    coset_idx: idx,
                    leaf_vals,
                    merkle_path: layer.tree.open(idx),
                    next_leaf_vals,
                    next_merkle_path: next_tree_ref.open(next_cidx),
                });
            }

            rounds.push(WhirFoldRoundProof {
                next_root: next_roots_after_middle[s],
                openings,
            });
        }

        // 7. Query Phase — Final WHIR round (verified directly against `final_coeffs`).
        let final_domain_log = cur_vars + cur_log_rate;
        let final_coset_bits = final_domain_log - 2;
        let final_num_cosets = 1usize << final_coset_bits;
        let final_q = self.params.queries_for_rate(cur_log_rate);
        let mut final_openings = Vec::with_capacity(final_q);

        for _ in 0..final_q {
            let idx = challenger.sample_bits(final_coset_bits);
            let leaf_vals = [
                cur_codeword[idx],
                cur_codeword[idx + final_num_cosets],
                cur_codeword[idx + 2 * final_num_cosets],
                cur_codeword[idx + 3 * final_num_cosets],
            ];
            final_openings.push(WhirFinalQueryOpening {
                coset_idx: idx,
                leaf_vals,
                merkle_path: cur_tree.open(idx),
            });
        }

        Ok((
            opened_values,
            WhirStarkProof {
                rlc_pow_witness,
                query_pow_witness,
                round_tree_roots,
                round0_next_root,
                round0_openings,
                rounds,
                final_coeffs,
                final_openings,
            },
        ))
    }

    fn verify(
        &self,
        rounds_claims: Vec<CommitmentOpening<Challenge, Self::Commitment, Self::Domain>>,
        proof: &Self::Proof,
        challenger: &mut Challenger,
    ) -> Result<(), Self::Error> {
        if proof.round_tree_roots.len() != rounds_claims.len() {
            return Err("Poseidon2WhirPcs::verify round count mismatch".into());
        }

        let mut num_vars_opt: Option<usize> = None;
        let mut max_width = 0usize;
        let mut round_widths: Vec<Vec<usize>> = Vec::with_capacity(rounds_claims.len());

        for (r, claim) in rounds_claims.iter().enumerate() {
            let mut widths = Vec::with_capacity(claim.matrices.len());
            let mut log_sizes = Vec::with_capacity(claim.matrices.len());
            for (m, mat) in claim.matrices.iter().enumerate() {
                let log_n = mat.domain.size().trailing_zeros() as usize;
                match num_vars_opt {
                    None => num_vars_opt = Some(log_n),
                    Some(prev) if prev != log_n => {
                        return Err(format!("round {r} matrix {m} log_size mismatch"));
                    }
                    _ => {}
                }
                let w = mat
                    .points
                    .first()
                    .map(|p| p.values.len())
                    .ok_or_else(|| format!("round {r} matrix {m} has no opening points"))?;
                for pt in &mat.points {
                    if pt.values.len() != w {
                        return Err(format!("round {r} matrix {m} inconsistent column width"));
                    }
                }
                max_width = max_width.max(w);
                widths.push(w);
                log_sizes.push(log_n);
            }
            let expected_comm = hash_round_commitment(
                &self.perm,
                &widths,
                &log_sizes,
                &proof.round_tree_roots[r],
            );
            if claim.commitment != expected_comm {
                return Err(format!("round {r} Poseidon2 commitment root mismatch"));
            }
            round_widths.push(widths);
        }

        let num_vars =
            num_vars_opt.ok_or_else(|| "Poseidon2WhirPcs::verify empty claims".to_string())?;
        if num_vars < 4 {
            return Err("Poseidon2WhirPcs::verify num_vars < 4".into());
        }

        // 1. Replay OOD evaluations + round roots + RLC PoW + `(gamma, beta)`.
        for claim in &rounds_claims {
            for mat in &claim.matrices {
                for pt in &mat.points {
                    for &v in &pt.values {
                        challenger.observe_algebra_element(v);
                    }
                }
            }
        }
        for root in &proof.round_tree_roots {
            challenger.observe_slice(root);
        }
        if self.params.rlc_pow_bits == 0 && proof.rlc_pow_witness != Val::ZERO {
            return Err("non-zero rlc_pow_witness with 0 pow_bits".into());
        }
        if !challenger.check_witness(self.params.rlc_pow_bits, proof.rlc_pow_witness) {
            return Err("WHIR RLC proof-of-work verification failed".into());
        }
        let gamma: Challenge = challenger.sample_algebra_element();
        let beta: Challenge = challenger.sample_algebra_element();

        let mut gamma_pows = Vec::with_capacity(max_width.max(1));
        let mut gp = Challenge::ONE;
        for _ in 0..max_width.max(1) {
            gamma_pows.push(gp);
            gp *= gamma;
        }

        // 2. Replay Commit-Fold transcript & verify exact folding schedule shape.
        let alpha0: Challenge = challenger.sample_algebra_element();
        challenger.observe_slice(&proof.round0_next_root);

        let mut cur_vars = num_vars - 2;
        let mut expected_middle_rounds = 0usize;
        {
            let mut v = cur_vars;
            while v > self.params.max_final_vars + 2 {
                expected_middle_rounds += 1;
                v -= 2;
            }
        }
        if proof.rounds.len() != expected_middle_rounds {
            return Err(format!(
                "WHIR fold round count mismatch: expected {expected_middle_rounds}, got {}",
                proof.rounds.len()
            ));
        }

        let mut middle_alphas = Vec::with_capacity(proof.rounds.len());
        for round in &proof.rounds {
            let alpha: Challenge = challenger.sample_algebra_element();
            challenger.observe_slice(&round.next_root);
            middle_alphas.push(alpha);
            cur_vars -= 2;
        }

        let final_alpha: Challenge = challenger.sample_algebra_element();
        let expected_final_len = 1usize << (cur_vars - 2);
        if proof.final_coeffs.len() != expected_final_len {
            return Err("WHIR final polynomial length mismatch".into());
        }
        for &c in &proof.final_coeffs {
            challenger.observe_algebra_element(c);
        }

        // 3. Verify WHIR Query PoW witness.
        if self.params.query_pow_bits == 0 && proof.query_pow_witness != Val::ZERO {
            return Err("non-zero query_pow_witness with 0 pow_bits".into());
        }
        if !challenger.check_witness(self.params.query_pow_bits, proof.query_pow_witness) {
            return Err("WHIR query proof-of-work verification failed".into());
        }

        // 4. Verify Round 0 queries (SIMD-batched leaf sponge + Merkle paths + DEEP fold + link into `round0_next_root`).
        let domain_log0 = num_vars + self.params.init_log_inv_rate;
        let coset_bits0 = domain_log0 - 2;
        let next_coset_bits0 = (num_vars - 2) + (self.params.init_log_inv_rate + 1) - 2;
        let next_num_cosets0 = 1usize << next_coset_bits0;
        let expected_q0 = self.params.queries_for_rate(self.params.init_log_inv_rate);
        if proof.round0_openings.len() != expected_q0 {
            return Err("WHIR round 0 query count mismatch".into());
        }

        // Structural validation of Round 0 coset shapes before SIMD leaf hashing.
        for op in &proof.round0_openings {
            if op.round_matrix_cosets.len() != rounds_claims.len()
                || op.round_merkle_paths.len() != rounds_claims.len()
            {
                return Err("WHIR round 0 opening round count mismatch".into());
            }
            for (r, widths) in round_widths.iter().enumerate() {
                if op.round_matrix_cosets[r].len() != widths.len() {
                    return Err("WHIR round 0 matrix count mismatch".into());
                }
                for (m, &w) in widths.iter().enumerate() {
                    for k in 0..4 {
                        if op.round_matrix_cosets[r][m][k].len() != w {
                            return Err("WHIR round 0 coset width mismatch".into());
                        }
                    }
                }
            }
        }

        let round_leaf_digests: Vec<Vec<P2Digest>> = (0..rounds_claims.len())
            .into_par_iter()
            .map(|r| {
                hash_opened_round_cosets_simd(&self.perm, &proof.round0_openings, r, &round_widths[r])
            })
            .collect();

        // Precompute `y_rlc` for all `(r, m, p)` OOD claims once (instead of repeating per query!).
        let y_rlcs: Vec<Vec<Vec<Challenge>>> = rounds_claims
            .iter()
            .map(|claim| {
                claim
                    .matrices
                    .iter()
                    .map(|mat| {
                        mat.points
                            .iter()
                            .map(|pt| {
                                let mut y = Challenge::ZERO;
                                for (c, &v) in pt.values.iter().enumerate() {
                                    y += gamma_pows[c] * v;
                                }
                                y
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();

        let g0 = Val::two_adic_generator(domain_log0);
        let g_inv0 = g0.inverse();
        let w4 = Val::two_adic_generator(2);
        let w4_pows = [Val::ONE, w4, w4 * w4, w4 * w4 * w4];

        let expected_q0_indices: Vec<usize> = (0..proof.round0_openings.len())
            .map(|_| challenger.sample_bits(coset_bits0))
            .collect();

        proof
            .round0_openings
            .par_iter()
            .enumerate()
            .try_for_each(|(q_idx, op)| -> Result<(), String> {
                let expected_idx = expected_q0_indices[q_idx];
                if op.coset_idx != expected_idx {
                    return Err("WHIR round 0 query index mismatch".into());
                }
                for (r, root) in proof.round_tree_roots.iter().enumerate() {
                    if !Poseidon2MerkleTree::verify(
                        &self.perm,
                        root,
                        coset_bits0,
                        op.coset_idx,
                        round_leaf_digests[r][q_idx],
                        &op.round_merkle_paths[r],
                    ) {
                        return Err(format!("WHIR round 0 commitment {r} Merkle verify failed"));
                    }
                }

                let x0 = g0.exp_u64(op.coset_idx as u64);
                let xs = [
                    Challenge::from(x0 * w4_pows[0]),
                    Challenge::from(x0 * w4_pows[1]),
                    Challenge::from(x0 * w4_pows[2]),
                    Challenge::from(x0 * w4_pows[3]),
                ];
                // Deduplicate distinct OOD points (typically only `zeta` and `zeta_next`) so we invert
                // `(xs[k] - pt)` only 2 times per query instead of once per `(round, matrix, point)`!
                let mut distinct_pts: Vec<Challenge> = Vec::with_capacity(4);
                let mut distinct_inv: Vec<[Challenge; 4]> = Vec::with_capacity(4);
                for claim in &rounds_claims {
                    for mat in &claim.matrices {
                        for pt in &mat.points {
                            if !distinct_pts.contains(&pt.point) {
                                let mut invs = [Challenge::ZERO; 4];
                                for k in 0..4 {
                                    let denom = xs[k] - pt.point;
                                    if denom == Challenge::ZERO {
                                        return Err("OOD point collided with LDE domain".into());
                                    }
                                    invs[k] = denom.inverse();
                                }
                                distinct_pts.push(pt.point);
                                distinct_inv.push(invs);
                            }
                        }
                    }
                }

                let mut q_leaf = [Challenge::ZERO; 4];
                let mut bp = Challenge::ONE;

                for (r, claim) in rounds_claims.iter().enumerate() {
                    for (m, mat) in claim.matrices.iter().enumerate() {
                        let w = round_widths[r][m];
                        let coset = &op.round_matrix_cosets[r][m];
                        let mut f_vals = [Challenge::ZERO; 4];
                        for k in 0..4 {
                            for c in 0..w {
                                f_vals[k] += gamma_pows[c] * coset[k][c];
                            }
                        }
                        for (p, pt) in mat.points.iter().enumerate() {
                            let y = y_rlcs[r][m][p];
                            let pt_idx = distinct_pts
                                .iter()
                                .position(|&dp| dp == pt.point)
                                .expect("precomputed");
                            let invs = &distinct_inv[pt_idx];
                            for k in 0..4 {
                                q_leaf[k] += bp * (f_vals[k] - y) * invs[k];
                            }
                            bp *= beta;
                        }
                    }
                }

                let folded = fold_coset_4(&q_leaf, g_inv0.exp_u64(op.coset_idx as u64), alpha0);
                let (next_cidx, next_lane) = next_coset_and_lane(op.coset_idx, next_num_cosets0);
                let next_digest = hash_ext4_coset_leaf(&self.perm, &op.next_leaf_vals);
                if !Poseidon2MerkleTree::verify(
                    &self.perm,
                    &proof.round0_next_root,
                    next_coset_bits0,
                    next_cidx,
                    next_digest,
                    &op.next_merkle_path,
                ) {
                    return Err("WHIR round 0 -> round 1 link Merkle verify failed".into());
                }
                if folded != op.next_leaf_vals[next_lane] {
                    return Err("WHIR round 0 DEEP 4-to-1 fold link mismatch".into());
                }
                Ok(())
            })?;

        // 5. Verify Middle WHIR rounds (each linked into `round.next_root`).
        let mut cur_root = proof.round0_next_root;
        let mut step_vars = num_vars - 2;
        let mut step_log_rate = self.params.init_log_inv_rate + 1;

        for (s, round) in proof.rounds.iter().enumerate() {
            let domain_log = step_vars + step_log_rate;
            let coset_bits = domain_log - 2;
            let next_coset_bits = (step_vars - 2) + (step_log_rate + 1) - 2;
            let next_num_cosets = 1usize << next_coset_bits;
            let expected_q = self.params.queries_for_rate(step_log_rate);
            if round.openings.len() != expected_q {
                return Err(format!("WHIR fold round {s} query count mismatch"));
            }
            let g_inv = Val::two_adic_generator(domain_log).inverse();
            let alpha = middle_alphas[s];

            for op in &round.openings {
                let expected_idx = challenger.sample_bits(coset_bits);
                if op.coset_idx != expected_idx {
                    return Err(format!("WHIR fold round {s} query index mismatch"));
                }
                let leaf_digest = hash_ext4_coset_leaf(&self.perm, &op.leaf_vals);
                if !Poseidon2MerkleTree::verify(
                    &self.perm,
                    &cur_root,
                    coset_bits,
                    op.coset_idx,
                    leaf_digest,
                    &op.merkle_path,
                ) {
                    return Err(format!("WHIR fold round {s} Merkle verify failed"));
                }
                let folded = fold_coset_4(&op.leaf_vals, g_inv.exp_u64(op.coset_idx as u64), alpha);
                let (next_cidx, next_lane) = next_coset_and_lane(op.coset_idx, next_num_cosets);
                let next_digest = hash_ext4_coset_leaf(&self.perm, &op.next_leaf_vals);
                if !Poseidon2MerkleTree::verify(
                    &self.perm,
                    &round.next_root,
                    next_coset_bits,
                    next_cidx,
                    next_digest,
                    &op.next_merkle_path,
                ) {
                    return Err(format!("WHIR fold round {s} next_root link Merkle verify failed"));
                }
                if folded != op.next_leaf_vals[next_lane] {
                    return Err(format!("WHIR fold round {s} 4-to-1 fold link mismatch"));
                }
            }

            cur_root = round.next_root;
            step_vars -= 2;
            step_log_rate += 1;
        }

        // 6. Verify Final WHIR round directly against `final_coeffs`.
        let final_domain_log = step_vars + step_log_rate;
        let final_coset_bits = final_domain_log - 2;
        let expected_final_q = self.params.queries_for_rate(step_log_rate);
        if proof.final_openings.len() != expected_final_q {
            return Err("WHIR final query count mismatch".into());
        }
        let g = Val::two_adic_generator(final_domain_log);
        let g_inv = g.inverse();

        for op in &proof.final_openings {
            let expected_idx = challenger.sample_bits(final_coset_bits);
            if op.coset_idx != expected_idx {
                return Err("WHIR final query index mismatch".into());
            }
            let leaf_digest = hash_ext4_coset_leaf(&self.perm, &op.leaf_vals);
            if !Poseidon2MerkleTree::verify(
                &self.perm,
                &cur_root,
                final_coset_bits,
                op.coset_idx,
                leaf_digest,
                &op.merkle_path,
            ) {
                return Err("WHIR final Merkle verify failed".into());
            }
            let x = g.exp_u64(op.coset_idx as u64);
            let folded = fold_coset_4(&op.leaf_vals, g_inv.exp_u64(op.coset_idx as u64), final_alpha);
            let x2 = x * x;
            let x4 = Challenge::from(x2 * x2);
            let mut eval_final = Challenge::ZERO;
            let mut pow = Challenge::ONE;
            for &c in &proof.final_coeffs {
                eval_final += c * pow;
                pow *= x4;
            }
            if folded != eval_final {
                return Err("WHIR final polynomial evaluation mismatch".into());
            }
        }

        Ok(())
    }
}

impl<Challenger> UnivariateStarkPcs<Challenge, Challenger> for Poseidon2WhirPcs
where
    Challenger: FieldChallenger<Val> + GrindingChallenger<Witness = Val>,
{
    type EvaluationsOnDomain<'a> = RowMajorMatrix<Val>;

    const ZK: bool = false;

    fn log_max_trace_height(&self) -> usize {
        24 - self.params.init_log_inv_rate
    }

    fn log_min_trace_height(&self) -> usize {
        4
    }

    fn get_quotient_ldes(
        &self,
        evaluations: impl IntoIterator<Item = (Self::Domain, RowMajorMatrix<Val>)>,
        _num_chunks: usize,
    ) -> Result<Vec<RowMajorMatrix<Val>>, Self::ProverError> {
        let mut ldes = Vec::new();
        for (sub_domain, sub_evals) in evaluations {
            let coeffs = evals_on_domain_to_monomial(sub_domain, sub_evals);
            ldes.push(rs_encode_matrix_base(&coeffs, self.params.init_log_inv_rate));
        }
        Ok(ldes)
    }

    fn commit_ldes(
        &self,
        ldes: Vec<RowMajorMatrix<Val>>,
    ) -> Result<(Self::Commitment, Self::ProverData), Self::ProverError> {
        let dft = Radix2DitParallel::<Val>::default();
        let mut coeffs_list = Vec::with_capacity(ldes.len());
        for lde in &ldes {
            let w = lde.width();
            let n = lde.height() >> self.params.init_log_inv_rate;
            let full_coeffs = dft.idft_batch(lde.clone()).to_row_major_matrix();
            coeffs_list.push(RowMajorMatrix::new(
                full_coeffs.values[..n * w].to_vec(),
                w,
            ));
        }
        self.commit_monomial_and_codewords(coeffs_list, ldes)
    }

    fn get_evaluations_on_domain<'a>(
        &self,
        prover_data: &'a Self::ProverData,
        idx: usize,
        domain: Self::Domain,
    ) -> Self::EvaluationsOnDomain<'a> {
        let coeffs = &prover_data.coeffs_list[idx];
        let w = coeffs.width();
        let target_n = domain.size();
        let mut padded = vec![Val::ZERO; target_n * w];
        let copy_rows = coeffs.height().min(target_n);
        padded[..copy_rows * w].copy_from_slice(&coeffs.values[..copy_rows * w]);
        let dft = Radix2DitParallel::<Val>::default();
        dft.coset_dft_batch(RowMajorMatrix::new(padded, w), domain.shift())
            .to_row_major_matrix()
    }
}
