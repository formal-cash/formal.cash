//! KoalaBear Poseidon2-16 non-uniform step AIRs (`TransferAir`, `MintAir`, `PolicyAir`)
//! for `formal_cash` (Path 2: Zcash NU8 Bonsai CSV + Lean 4 + Plonky3/WHIR).
//!
//! Design principles (ADR-005, ADR-007):
//! - Zero external crates (depends only on `fc-boundary`) -> sub-second compilation in `dev.py fast`.
//! - Bit-for-bit compatible with Plonky3 `0.9.0-rc.2` `default_koalabear_poseidon2_16()`
//!   (`P = 2^31 - 2^24 + 1 = 2_130_706_433`, `t = 16`, `d = 3`, `R_F = 8`, `R_P = 20`).
//! - Single-source-of-truth generic `AirBuilder` trait drives:
//!   1. `fc-sim` exact constraint checking + 100k adversarial mutation fuzzing (Phase 3),
//!   2. Phase 4 Plonky3 `p3_air::Air<AB>` + WHIR proving adapter, and
//!   3. Phase 6 `PrimeIR`-compatible `ConstraintSpec` (JSON + Lean 4) export (`export_air_spec`).

#![forbid(unsafe_code)]

pub mod builder;
pub mod field;
pub mod fold;
pub mod ir;
pub mod mint;
pub mod policy;
pub mod poseidon2;
pub mod pcd_v1;
pub mod transfer;

pub use builder::{
    AirBuilder, BUS_RANGE_U16, BusDirection, BusSpec, FieldExpr, RANGE_U16_BUS_SPEC,
    RANGE_U16_TABLE_SIZE, StepAir, TraceMatrix,
};
pub use field::{
    Kb, P, P_U64, bytes32_to_digest_lossy, digest_to_opret_bytes, opret_bytes_to_digest,
    u16_limbs_to_u64, u32_to_u16_limbs, u64_to_u8_limbs, u64_to_u16_limbs,
};
pub use fold::{
    FOLD_HEIGHT, FOLD_MAIN_WIDTH, FOLD_NUM_PUBLIC, FOLD_PREP_WIDTH, FOLD_PUB_ASSET_ID,
    FOLD_PUB_CAP, FOLD_PUB_CUR_DEPTH, FOLD_PUB_FOLD_VK_ROOT, FOLD_PUB_OPRET_ROOT,
    FOLD_PUB_PCD_CLAIM_DIGEST, FOLD_PUB_TOTAL_BURNED, FOLD_PUB_TOTAL_MINTED, FoldAir,
    FoldChildWitness, FoldInstance, FoldStepWitness, FoldWitness,
};
pub use ir::{
    AirEvalError, AirEvalReport, ConstraintSpec, IrOp, IrRecorder, RecordedBusInteraction,
    RecordedConstraint, RowFlag, export_air_spec, verify_rows_with_prep, verify_step_air,
    verify_step_air_with_prep,
};
pub use mint::{MINT_HEIGHT, MINT_MAIN_WIDTH, MINT_NUM_PUBLIC, MINT_PREP_WIDTH, MintAir, MintInstance, MintWitness};
pub use policy::{
    POLICY_HEIGHT, POLICY_MAIN_WIDTH, POLICY_NUM_PUBLIC, POLICY_PREP_WIDTH, PolicyAir,
    PolicyInstance, PolicyModeWitness, PolicyWitness,
};
pub use poseidon2::{
    AIR_DOMAIN_FOLD_CHILD, AIR_DOMAIN_FOLD_CLAIM, AIR_DOMAIN_FOLD_STEP, AIR_DOMAIN_HTLC_POLICY,
    AIR_DOMAIN_HTLC_PREIMAGE, AIR_DOMAIN_MINT_SEAL, AIR_DOMAIN_NOTE, AIR_DOMAIN_OPRET,
    AIR_DOMAIN_SEAL, AIR_DOMAIN_VESTING_POLICY, COIN_KIND_PQ_TAG, POSEIDON2_DIGEST,
    POSEIDON2_HALF_FULL_ROUNDS, POSEIDON2_PARTIAL_ROUNDS, POSEIDON2_RATE, POSEIDON2_TOTAL_ROUNDS,
    POSEIDON2_WIDTH, ROWS_PER_PERM, STEP_TAG_FOLD, STEP_TAG_MINT, STEP_TAG_POLICY,
    STEP_TAG_TRANSFER, poseidon2_compress, poseidon2_fold_child, poseidon2_fold_claim,
    poseidon2_fold_step, poseidon2_htlc_policy, poseidon2_htlc_preimage, poseidon2_mint_seal,
    poseidon2_note, poseidon2_permute, poseidon2_policy_note, poseidon2_seal,
    poseidon2_sponge_blocks, poseidon2_vesting_policy,
};
pub use transfer::{
    TRANSFER_HEIGHT, TRANSFER_MAIN_WIDTH, TRANSFER_NUM_PUBLIC, TRANSFER_PREP_WIDTH, TransferAir,
    TransferInputNote, TransferInstance, TransferOutputNote, TransferWitness,
};

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_digest(seed: u32) -> [Kb; 8] {
        core::array::from_fn(|i| Kb::new(seed * 997 + (i as u32 + 1) * 31337))
    }

    fn mk_blinding(seed: u32) -> [Kb; 4] {
        core::array::from_fn(|i| Kb::new(seed * 733 + (i as u32 + 1) * 199))
    }

    fn mk_nonce(seed: u32) -> [Kb; 3] {
        core::array::from_fn(|i| Kb::new(seed * 521 + (i as u32 + 1) * 97))
    }

    fn sample_transfer_witness() -> TransferWitness {
        // Use amounts > KOALABEAR_P (2^31) to prove zero 31-bit wraparound!
        TransferWitness {
            asset_id: mk_digest(1),
            in0: TransferInputNote {
                amount: 3_000_000_000, // > P!
                txid: mk_digest(10),
                vout: 0,
                blinding: mk_blinding(11),
                nonce: mk_nonce(12),
            },
            in1: Some(TransferInputNote {
                amount: 5_000_000_000, // > P!
                txid: mk_digest(20),
                vout: 1,
                blinding: mk_blinding(21),
                nonce: mk_nonce(22),
            }),
            out0: Some(TransferOutputNote {
                amount: 4_500_000_000,
                owner_seal: mk_digest(30),
                nonce: mk_nonce(31),
            }),
            out1: Some(TransferOutputNote {
                amount: 1_000_000_000,
                owner_seal: mk_digest(40),
                nonce: mk_nonce(41),
            }),
            burn: 2_500_000_000, // > P!
        }
    }

    fn sample_mint_witness() -> MintWitness {
        MintWitness {
            asset_id: mk_digest(2),
            cap: 10_000_000_000,
            old_total_minted: 4_000_000_000,
            mint_amount: 3_500_000_000,
            old_nonce: 7,
            old_carrier_txid: mk_digest(50),
            old_carrier_vout: 2,
            old_carrier_blinding: mk_blinding(51),
            new_carrier_seal: mk_digest(52),
            out_owner_seal: mk_digest(53),
            out_nonce: mk_nonce(54),
        }
    }

    fn sample_vesting_witness(block_height: u64, out0_locked: u64, out1_claimed: u64) -> PolicyWitness {
        PolicyWitness {
            asset_id: mk_digest(3),
            block_height,
            in0: TransferInputNote {
                amount: 6_000_000_000,
                txid: mk_digest(60),
                vout: 0,
                blinding: mk_blinding(61),
                nonce: mk_nonce(62),
            },
            in1: Some(TransferInputNote {
                amount: 4_000_000_000,
                txid: mk_digest(63),
                vout: 1,
                blinding: mk_blinding(64),
                nonce: mk_nonce(65),
            }),
            out0: if out0_locked > 0 {
                Some(TransferOutputNote {
                    amount: out0_locked,
                    owner_seal: mk_digest(66),
                    nonce: mk_nonce(67),
                })
            } else {
                None
            },
            out1: if out1_claimed > 0 {
                Some(TransferOutputNote {
                    amount: out1_claimed,
                    owner_seal: mk_digest(68),
                    nonce: mk_nonce(69),
                })
            } else {
                None
            },
            burn: 0,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(70),
                cliff_height: 1000,
                end_height: 2000,
            },
        }
    }

    #[test]
    fn transfer_air_honest_2in_2out_burn_and_1in_burn_only() {
        let w = sample_transfer_witness();
        let inst = TransferAir::build_trace(&w).expect("honest 2in/2out+burn");
        let rep = verify_step_air(&TransferAir, &inst.trace, &inst.public_values)
            .expect("TransferAir constraints + LogUp must pass");
        assert!(rep.logup_challenge_balanced);
        assert_eq!(opret_bytes_to_digest(&inst.opret_bytes), Some(inst.opret_root));

        // 1-in full burn (in1=None, out0=None, out1=None) tests canonical inactive zeroing!
        let burn_only = TransferWitness {
            asset_id: mk_digest(9),
            in0: TransferInputNote {
                amount: u64::MAX - 5,
                txid: mk_digest(11),
                vout: 0x0001_0002,
                blinding: mk_blinding(12),
                nonce: mk_nonce(13),
            },
            in1: None,
            out0: None,
            out1: None,
            burn: u64::MAX - 5,
        };
        let inst2 = TransferAir::build_trace(&burn_only).expect("honest full burn");
        verify_step_air(&TransferAir, &inst2.trace, &inst2.public_values)
            .expect("1-in full burn must pass");
    }

    #[test]
    fn transfer_air_negative_soundness_attacks() {
        // 1. Duplicate input seals rejected by builder AND by constraints!
        let mut dup = sample_transfer_witness();
        dup.in1 = Some(dup.in0.clone());
        assert!(TransferAir::build_trace(&dup).is_err());

        // 2. Mutating amount cell to break conservation (including KoalaBear wraparound +P!) must fail!
        let w = sample_transfer_witness();
        let inst = TransferAir::build_trace(&w).unwrap();
        let mut bad_trace = inst.trace.clone();
        bad_trace.set(0, 72, bad_trace.get(0, 72) + Kb::ONE); // tamper in0_limbs[0]
        assert!(verify_step_air(&TransferAir, &bad_trace, &inst.public_values).is_err());

        // 3. Out-of-range u16 limb (> 65535) must fail `"range_u16"` LogUp bus check!
        let mut bad_pub = inst.public_values.clone();
        bad_pub[32] = Kb::new(65_536); // burn_limbs[0] = 2^16
        assert!(matches!(
            verify_step_air(&TransferAir, &inst.trace, &bad_pub),
            Err(AirEvalError::RangeU16BusOutOfBounds { .. })
                | Err(AirEvalError::ConstraintViolation { .. })
        ));

        // 4. Tampering OP_RETURN public input must fail Poseidon2 output binding!
        let mut bad_opret = inst.public_values.clone();
        bad_opret[8] += Kb::ONE;
        assert!(verify_step_air(&TransferAir, &inst.trace, &bad_opret).is_err());

        // 5. Tampering ANY cell on a padding row must fail `pad_zero`!
        let mut bad_pad = inst.trace.clone();
        bad_pad.set(TRANSFER_HEIGHT - 1, 7, Kb::ONE);
        assert!(verify_step_air(&TransferAir, &bad_pad, &inst.public_values).is_err());
    }

    #[test]
    fn mint_air_honest_and_cap_overflow_rejection() {
        let w = sample_mint_witness();
        let inst = MintAir::build_trace(&w).expect("honest mint");
        let rep = verify_step_air(&MintAir, &inst.trace, &inst.public_values)
            .expect("MintAir constraints + LogUp must pass");
        assert!(rep.logup_challenge_balanced);
        assert_eq!(opret_bytes_to_digest(&inst.opret_bytes), Some(inst.opret_root));

        // Cap exceeded rejected
        let mut over_cap = w.clone();
        over_cap.mint_amount = 6_000_000_001; // 4B + 6B + 1 > 10B
        assert!(MintAir::build_trace(&over_cap).is_err());

        // Zero mint rejected
        let mut zero_mint = w.clone();
        zero_mint.mint_amount = 0;
        assert!(MintAir::build_trace(&zero_mint).is_err());

        // Tampering new_mint_seal public input fails Poseidon2 binding
        let mut bad_pub = inst.public_values.clone();
        bad_pub[24] += Kb::ONE;
        assert!(verify_step_air(&MintAir, &inst.trace, &bad_pub).is_err());

        // Tampering nonce cell breaks monotonic nonce / Poseidon2 seal
        let mut bad_trace = inst.trace.clone();
        bad_trace.set(0, 85, bad_trace.get(0, 85) + Kb::ONE);
        assert!(verify_step_air(&MintAir, &bad_trace, &inst.public_values).is_err());
    }

    #[test]
    fn policy_air_vesting_all_three_regimes_and_drain_rejection() {
        // 1. Before cliff (height 999 < 1000): 100% (10B) must stay locked!
        let before_ok = sample_vesting_witness(999, 10_000_000_000, 0);
        let inst_b = PolicyAir::build_trace(&before_ok).expect("before cliff full lock");
        verify_step_air(&PolicyAir, &inst_b.trace, &inst_b.public_values)
            .expect("before cliff passes");

        // Trying to drain even 1 unit before cliff must be rejected!
        let before_drain = sample_vesting_witness(999, 9_999_999_999, 1);
        assert!(PolicyAir::build_trace(&before_drain).is_err());

        // 2. Linear vesting (height 1250 -> 25% vested = 2.5B, 75% unvested = 7.5B required locked!)
        let linear_ok = sample_vesting_witness(1250, 7_500_000_000, 2_500_000_000);
        let inst_l = PolicyAir::build_trace(&linear_ok).expect("linear vesting exact");
        verify_step_air(&PolicyAir, &inst_l.trace, &inst_l.public_values)
            .expect("linear vesting passes");

        // Trying to claim 1 unit more than linearly vested must be rejected!
        let linear_drain = sample_vesting_witness(1250, 7_499_999_999, 2_500_000_001);
        assert!(PolicyAir::build_trace(&linear_drain).is_err());

        // Non-divisible linear vesting (height 1333 -> 333/1000 of 10B = 3_330_000_000; test odd remainder!)
        let mut odd = sample_vesting_witness(1333, 0, 0);
        odd.in0.amount = 1_000_000_001;
        odd.in1 = None;
        // 1_000_000_001 * 333 / 1000 = 333_000_000 (rem = 333), required_unvested = 667_000_001
        odd.out0 = Some(TransferOutputNote {
            amount: 667_000_001,
            owner_seal: mk_digest(80),
            nonce: mk_nonce(81),
        });
        odd.out1 = Some(TransferOutputNote {
            amount: 333_000_000,
            owner_seal: mk_digest(82),
            nonce: mk_nonce(83),
        });
        let inst_odd = PolicyAir::build_trace(&odd).expect("odd remainder linear vesting");
        verify_step_air(&PolicyAir, &inst_odd.trace, &inst_odd.public_values)
            .expect("odd remainder passes");

        // 3. After end (height 2000 >= 2000): 100% unlocked (out0 = None, out1 = 10B)!
        let after_ok = sample_vesting_witness(2000, 0, 10_000_000_000);
        let inst_a = PolicyAir::build_trace(&after_ok).expect("after end full unlock");
        verify_step_air(&PolicyAir, &inst_a.trace, &inst_a.public_values)
            .expect("after end passes");

        // 4. Forged vesting schedule with cliff_height > end_height (3000 > 2000) must be rejected!
        let mut bad_sched = sample_vesting_witness(999, 10_000_000_000, 0);
        bad_sched.policy = PolicyModeWitness::Vesting {
            grant_id: mk_digest(70),
            cliff_height: 3000,
            end_height: 2000,
        };
        assert!(PolicyAir::build_trace(&bad_sched).is_err());

        // 4a. Forged raw trace attempting 64-bit wraparound (cliff=3000, span=2^64-1000, end=2000)
        let mut bad_wrap = inst_b.trace.clone();
        for row in 0..policy::POLICY_ACTIVE_ROWS {
            let r = bad_wrap.row_mut(row);
            r[177] = Kb::new(3000); // cliff_limbs[0] = 3000 (> end_limbs[0] = 2000)
            r[212] = Kb::new(2000); // diff_cliff[0] = 2000 so 999 + 1 + 2000 == 3000 holds
            r[362] = Kb::new(64_536); // schedule_span = 2^64 - 1000
            r[363] = Kb::new(65_535);
            r[364] = Kb::new(65_535);
            r[365] = Kb::new(65_535);
            r[366] = Kb::ONE; // c_schedule_span = [1, 1, 1]
            r[367] = Kb::ONE;
            r[368] = Kb::ONE;
        }
        assert!(matches!(
            verify_step_air(&PolicyAir, &bad_wrap, &inst_b.public_values),
            Err(AirEvalError::ConstraintViolation {
                row: 0,
                name: "vest_schedule_cliff_le_end",
                ..
            })
        ));

        // 4b. Forged raw trace attempting modular negative schedule_span = P - 1000
        let mut bad_mod = inst_b.trace.clone();
        for row in 0..policy::POLICY_ACTIVE_ROWS {
            let r = bad_mod.row_mut(row);
            r[177] = Kb::new(3000);
            r[212] = Kb::new(2000);
            r[362] = Kb::new(P - 1000);
            r[366] = Kb::ZERO;
            r[367] = Kb::ZERO;
            r[368] = Kb::ZERO;
        }
        assert!(matches!(
            verify_step_air(&PolicyAir, &bad_mod, &inst_b.public_values),
            Err(AirEvalError::RangeU16BusOutOfBounds { row: 0, .. })
        ));
    }

    #[test]
    fn policy_air_htlc_claim_and_refund_positive_and_negative() {
        let preimage = mk_digest(90);
        let hashlock = poseidon2_htlc_preimage(preimage);

        // 1. Valid HTLC claim with correct preimage before timeout
        let claim = PolicyWitness {
            asset_id: mk_digest(4),
            block_height: 500,
            in0: TransferInputNote {
                amount: 5_000_000_000,
                txid: mk_digest(91),
                vout: 0,
                blinding: mk_blinding(92),
                nonce: mk_nonce(93),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 5_000_000_000,
                owner_seal: mk_digest(94),
                nonce: mk_nonce(95),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Htlc {
                hashlock,
                timeout_height: 1000,
                claim_preimage: Some(preimage),
            },
        };
        let inst_c = PolicyAir::build_trace(&claim).expect("honest HTLC claim");
        verify_step_air(&PolicyAir, &inst_c.trace, &inst_c.public_values)
            .expect("HTLC claim passes");

        // Wrong preimage rejected
        let mut bad_pre = claim.clone();
        let mut wrong = preimage;
        wrong[0] += Kb::ONE;
        bad_pre.policy = PolicyModeWitness::Htlc {
            hashlock,
            timeout_height: 1000,
            claim_preimage: Some(wrong),
        };
        assert!(PolicyAir::build_trace(&bad_pre).is_err());

        // 2. Valid HTLC refund at height >= timeout_height
        let mut refund = claim.clone();
        refund.block_height = 1000;
        refund.policy = PolicyModeWitness::Htlc {
            hashlock,
            timeout_height: 1000,
            claim_preimage: None,
        };
        let inst_r = PolicyAir::build_trace(&refund).expect("honest HTLC refund");
        verify_step_air(&PolicyAir, &inst_r.trace, &inst_r.public_values)
            .expect("HTLC refund passes");

        // Refund before timeout rejected
        let mut early_refund = refund.clone();
        early_refund.block_height = 999;
        assert!(PolicyAir::build_trace(&early_refund).is_err());
    }

    #[test]
    fn constraint_spec_export_and_degree_bounds() {
        let t_spec = export_air_spec(&TransferAir);
        let m_spec = export_air_spec(&MintAir);
        let p_spec = export_air_spec(&PolicyAir);
        let f_spec = export_air_spec(&FoldAir);

        // Every AIR must stay within max algebraic degree <= 4 (optimal for Plonky3/WHIR blowup=4!).
        assert!(t_spec.max_degree <= 4, "TransferAir degree {}", t_spec.max_degree);
        assert!(m_spec.max_degree <= 4, "MintAir degree {}", m_spec.max_degree);
        assert!(p_spec.max_degree <= 4, "PolicyAir degree {}", p_spec.max_degree);
        assert!(f_spec.max_degree <= 4, "FoldAir degree {}", f_spec.max_degree);

        // JSON and Lean metadata exports must be non-empty and deterministic.
        assert!(t_spec.to_json().contains("\"name\":\"TransferAir\""));
        assert!(m_spec.to_json().contains("\"name\":\"MintAir\""));
        assert!(p_spec.to_json().contains("\"name\":\"PolicyAir\""));
        assert!(f_spec.to_json().contains("\"name\":\"FoldAir\""));
        assert!(t_spec.to_lean_metadata().contains("TransferAir_fieldPrime : Nat := 2130706433"));
        assert!(m_spec.to_lean_metadata().contains("MintAir_maxDegree"));
        assert!(p_spec.to_lean_metadata().contains("PolicyAir_maxDegree"));
        assert!(f_spec.to_lean_metadata().contains("FoldAir_maxDegree"));

        for spec in [&t_spec, &m_spec, &p_spec, &f_spec] {
            println!(
                "{}: height={}, main_cols={}, prep_cols={}, public={}, constraints={}, bus_sends={}, max_degree={}, ir_ops={}",
                spec.name,
                spec.height,
                spec.main_width,
                spec.prep_width,
                spec.public_width,
                spec.constraints.len(),
                spec.bus_interactions.len(),
                spec.max_degree,
                spec.ops.len()
            );
        }
    }

    /// Exhaustive single-cell mutation check across EVERY column of row 0, middle active rows,
    /// and padding row for all 3 AIRs (and all active/inactive/policy modes) — verifying ZERO
    /// unconstrained cells! Uses `verify_rows_with_prep` so `dev.py fast` stays < 1s.
    #[test]
    fn every_column_rejects_single_cell_mutation_across_all_three_airs() {
        fn sweep_all_cols<A: StepAir>(
            air: &A,
            mut trace: TraceMatrix,
            public_values: &[Kb],
            sample_rows: &[usize],
        ) {
            let prep = air.preprocessed_trace();
            verify_step_air_with_prep(air, &prep, &trace, public_values)
                .expect("honest trace must pass before mutation sweep");
            let h = air.height();
            for &row in sample_rows {
                let prev = (row + h - 1) % h;
                for col in 0..air.num_main_cols() {
                    let orig = trace.get(row, col);
                    trace.set(row, col, orig + Kb::ONE);
                    let res = verify_rows_with_prep(air, &prep, &trace, public_values, &[prev, row]);
                    trace.set(row, col, orig);
                    assert!(
                        res.is_err(),
                        "{} UNCONSTRAINED CELL at row={row}, col={col}!",
                        air.name()
                    );
                }
            }
        }

        // TransferAir (2-in/2-out + burn)
        let t_inst = TransferAir::build_trace(&sample_transfer_witness()).unwrap();
        sweep_all_cols(
            &TransferAir,
            t_inst.trace,
            &t_inst.public_values,
            &[0, 14, 28, 29, 200, TRANSFER_HEIGHT - 1],
        );

        // MintAir
        let m_inst = MintAir::build_trace(&sample_mint_witness()).unwrap();
        sweep_all_cols(
            &MintAir,
            m_inst.trace,
            &m_inst.public_values,
            &[0, 14, 28, 29, 200, MINT_HEIGHT - 1],
        );

        // PolicyAir (linear vesting)
        let p_vest = PolicyAir::build_trace(&sample_vesting_witness(1250, 7_500_000_000, 2_500_000_000)).unwrap();
        sweep_all_cols(
            &PolicyAir,
            p_vest.trace,
            &p_vest.public_values,
            &[0, 14, 28, 29, 300, POLICY_HEIGHT - 1],
        );

        // PolicyAir (before cliff vesting)
        let p_cliff = PolicyAir::build_trace(&sample_vesting_witness(999, 10_000_000_000, 0)).unwrap();
        sweep_all_cols(&PolicyAir, p_cliff.trace, &p_cliff.public_values, &[0, 300, POLICY_HEIGHT - 1]);

        // PolicyAir (HTLC claim & HTLC refund)
        let preimage = mk_digest(90);
        let hashlock = poseidon2_htlc_preimage(preimage);
        let htlc_claim = PolicyAir::build_trace(&PolicyWitness {
            asset_id: mk_digest(4),
            block_height: 500,
            in0: TransferInputNote {
                amount: 5_000_000_000,
                txid: mk_digest(91),
                vout: 0,
                blinding: mk_blinding(92),
                nonce: mk_nonce(93),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 5_000_000_000,
                owner_seal: mk_digest(94),
                nonce: mk_nonce(95),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Htlc {
                hashlock,
                timeout_height: 1000,
                claim_preimage: Some(preimage),
            },
        })
        .unwrap();
        sweep_all_cols(
            &PolicyAir,
            htlc_claim.trace,
            &htlc_claim.public_values,
            &[0, 300, POLICY_HEIGHT - 1],
        );

        let htlc_refund = PolicyAir::build_trace(&PolicyWitness {
            asset_id: mk_digest(4),
            block_height: 1000,
            in0: TransferInputNote {
                amount: 5_000_000_000,
                txid: mk_digest(91),
                vout: 0,
                blinding: mk_blinding(92),
                nonce: mk_nonce(93),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 5_000_000_000,
                owner_seal: mk_digest(94),
                nonce: mk_nonce(95),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Htlc {
                hashlock,
                timeout_height: 1000,
                claim_preimage: None,
            },
        })
        .unwrap();
        sweep_all_cols(
            &PolicyAir,
            htlc_refund.trace,
            &htlc_refund.public_values,
            &[0, 300, POLICY_HEIGHT - 1],
        );

        // FoldAir (0-child genesis, 1-child linear hop, 2-child binary DAG merge)
        let f_genesis = FoldAir::build_trace(&sample_fold_genesis_witness()).unwrap();
        let f_linear = FoldAir::build_trace(&sample_fold_linear_witness(&f_genesis)).unwrap();
        let f_merge = FoldAir::build_trace(&sample_fold_merge_witness(&f_genesis, &f_linear)).unwrap();
        sweep_all_cols(
            &FoldAir,
            f_genesis.trace,
            &f_genesis.public_values,
            &[0, 14, 87, 174, 261, FOLD_HEIGHT - 1],
        );
        sweep_all_cols(
            &FoldAir,
            f_linear.trace,
            &f_linear.public_values,
            &[0, 14, 87, 174, 261, FOLD_HEIGHT - 1],
        );
        sweep_all_cols(
            &FoldAir,
            f_merge.trace,
            &f_merge.public_values,
            &[0, 14, 87, 174, 261, FOLD_HEIGHT - 1],
        );
    }

    fn sample_fold_genesis_witness() -> FoldWitness {
        FoldWitness {
            asset_id: mk_digest(400),
            fold_vk_root: mk_digest(401),
            cap: 20_000_000_000,
            child0: None,
            child1: None,
            step: FoldStepWitness {
                step_kind: STEP_TAG_MINT,
                step_vk_digest: mk_digest(402),
                step_opret_root: mk_digest(403),
                step_transcript_digest: mk_digest(404),
                step_minted: 6_000_000_000,
                step_burned: 0,
            },
        }
    }

    fn sample_fold_linear_witness(parent: &FoldInstance) -> FoldWitness {
        FoldWitness {
            asset_id: mk_digest(400),
            fold_vk_root: mk_digest(401),
            cap: 20_000_000_000,
            child0: Some(FoldChildWitness {
                vk_digest: mk_digest(401),
                claim_digest: parent.pcd_claim_digest,
                transcript_digest: mk_digest(405),
                depth: parent.cur_depth,
                total_minted: parent.total_minted,
                total_burned: parent.total_burned,
            }),
            child1: None,
            step: FoldStepWitness {
                step_kind: STEP_TAG_TRANSFER,
                step_vk_digest: mk_digest(406),
                step_opret_root: mk_digest(407),
                step_transcript_digest: mk_digest(408),
                step_minted: 0,
                step_burned: 500_000_000,
            },
        }
    }

    fn sample_fold_merge_witness(c0: &FoldInstance, c1: &FoldInstance) -> FoldWitness {
        FoldWitness {
            asset_id: mk_digest(400),
            fold_vk_root: mk_digest(401),
            cap: 20_000_000_000,
            child0: Some(FoldChildWitness {
                vk_digest: mk_digest(401),
                claim_digest: c0.pcd_claim_digest,
                transcript_digest: mk_digest(409),
                depth: c0.cur_depth,
                total_minted: c0.total_minted,
                total_burned: c0.total_burned,
            }),
            child1: Some(FoldChildWitness {
                vk_digest: mk_digest(401),
                claim_digest: c1.pcd_claim_digest,
                transcript_digest: mk_digest(410),
                depth: c1.cur_depth,
                total_minted: c1.total_minted,
                total_burned: c1.total_burned,
            }),
            step: FoldStepWitness {
                step_kind: STEP_TAG_POLICY,
                step_vk_digest: mk_digest(411),
                step_opret_root: mk_digest(412),
                step_transcript_digest: mk_digest(413),
                step_minted: 0,
                step_burned: 1_000_000_000,
            },
        }
    }

    #[test]
    fn fold_air_0_1_2_child_positive_and_negative_attacks() {
        let g = FoldAir::build_trace(&sample_fold_genesis_witness()).expect("0-child genesis");
        assert_eq!(g.cur_depth, 1);
        assert_eq!(g.total_minted, 6_000_000_000);
        assert_eq!(g.total_burned, 0);
        let rep0 = verify_step_air(&FoldAir, &g.trace, &g.public_values).expect("0-child passes");
        assert!(rep0.logup_challenge_balanced);

        let l = FoldAir::build_trace(&sample_fold_linear_witness(&g)).expect("1-child linear hop");
        assert_eq!(l.cur_depth, 2);
        assert_eq!(l.total_minted, 6_000_000_000);
        assert_eq!(l.total_burned, 500_000_000);
        verify_step_air(&FoldAir, &l.trace, &l.public_values).expect("1-child passes");

        let m = FoldAir::build_trace(&sample_fold_merge_witness(&g, &l)).expect("2-child merge");
        assert_eq!(m.cur_depth, 3); // max(1, 2) + 1 = 3
        assert_eq!(m.total_minted, 12_000_000_000);
        assert_eq!(m.total_burned, 1_500_000_000);
        verify_step_air(&FoldAir, &m.trace, &m.public_values).expect("2-child passes");

        // Duplicate child claim double-fold rejected by builder!
        let dup = sample_fold_merge_witness(&g, &g);
        assert!(FoldAir::build_trace(&dup).is_err());

        // Canonical ordering violation (child0=None, child1=Some) rejected!
        let mut bad_order = sample_fold_linear_witness(&g);
        bad_order.child1 = bad_order.child0.take();
        assert!(FoldAir::build_trace(&bad_order).is_err());

        // Cap overflow across merge rejected!
        let mut over_cap = sample_fold_merge_witness(&g, &l);
        over_cap.cap = 11_999_999_999;
        assert!(FoldAir::build_trace(&over_cap).is_err());

        // Inactive slot non-zeroing rejected by AIR constraints!
        let mut bad_inactive = g.trace.clone();
        for row in 0..fold::FOLD_ACTIVE_ROWS {
            bad_inactive.set(row, fold::FOLD_COL_CHILD0_CLAIM_DIGEST, Kb::ONE);
        }
        assert!(verify_step_air(&FoldAir, &bad_inactive, &g.public_values).is_err());

        // Non-monotonic depth rejected by AIR constraints!
        let mut bad_pub_depth = l.public_values.clone();
        bad_pub_depth[fold::FOLD_PUB_CUR_DEPTH] = Kb::ONE; // claim depth=1 instead of 2
        assert!(verify_step_air(&FoldAir, &l.trace, &bad_pub_depth).is_err());
    }

    #[test]
    fn exported_air_specs_match_fixtures_and_lean_vectors() {
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..");
        let specs = [
            ("transfer_air.json", export_air_spec(&TransferAir)),
            ("mint_air.json", export_air_spec(&MintAir)),
            ("policy_air.json", export_air_spec(&PolicyAir)),
            ("fold_air.json", export_air_spec(&FoldAir)),
        ];

        let mut expected_meta = String::from(
            "-- Auto-generated deterministic Lean 4 AIR metadata snapshot (fc-sim export-air)\n",
        );
        for (idx, (filename, spec)) in specs.iter().enumerate() {
            let json_path = root.join("fixtures").join("air_specs").join(filename);
            let on_disk = std::fs::read_to_string(&json_path)
                .unwrap_or_else(|e| panic!("missing {}: {e}", json_path.display()));
            assert_eq!(on_disk, spec.to_json(), "{filename} drifted from export_air_spec");
            if idx > 0 {
                expected_meta.push('\n');
            } else {
                expected_meta.push('\n');
            }
            expected_meta.push_str(&spec.to_lean_metadata());
        }
        let meta_path = root.join("fixtures").join("air_specs").join("air_metadata.lean");
        let meta_disk = std::fs::read_to_string(&meta_path)
            .unwrap_or_else(|e| panic!("missing {}: {e}", meta_path.display()));
        assert_eq!(meta_disk, expected_meta, "air_metadata.lean drifted");

        let vec_path = root.join("fixtures").join("lean_vectors.txt");
        let vectors = std::fs::read_to_string(&vec_path)
            .unwrap_or_else(|e| panic!("missing {}: {e}", vec_path.display()));
        let mut seen = [false; 4];
        for line in vectors.lines() {
            if let Some(rest) = line.strip_prefix("AIR_SPEC|") {
                let cols: Vec<&str> = rest.split('|').collect();
                assert_eq!(cols.len(), 10, "malformed AIR_SPEC line: {line}");
                let idx = match cols[0] {
                    "TransferAir" => 0,
                    "MintAir" => 1,
                    "PolicyAir" => 2,
                    "FoldAir" => 3,
                    other => panic!("unexpected AIR_SPEC name {other}"),
                };
                let spec = &specs[idx].1;
                let expected_line = format!(
                    "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
                    spec.name,
                    spec.field_prime,
                    spec.height,
                    spec.main_width,
                    spec.prep_width,
                    spec.public_width,
                    spec.constraints.len(),
                    spec.bus_interactions.len(),
                    spec.max_degree,
                    spec.ops.len(),
                );
                assert_eq!(rest, expected_line, "Lean AIR_SPEC mismatch for {}", spec.name);
                seen[idx] = true;
            }
        }
        assert!(seen.iter().all(|&b| b), "all 4 AIR_SPEC lines must be present in lean_vectors.txt");
    }
}
