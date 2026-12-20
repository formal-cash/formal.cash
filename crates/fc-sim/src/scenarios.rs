//! Honest witness generator suite covering all step AIRs (`TransferAir`, `MintAir`, `PolicyAir`)
//! and every execution regime required by Phase 3 (`plan.md` Task 3.2).

use fc_air::{
    FOLD_HEIGHT, FOLD_MAIN_WIDTH, FoldAir, FoldChildWitness, FoldStepWitness, FoldWitness, Kb,
    MINT_HEIGHT, MINT_MAIN_WIDTH, MintAir, MintWitness, POLICY_HEIGHT, POLICY_MAIN_WIDTH,
    PolicyAir, PolicyModeWitness, PolicyWitness, STEP_TAG_MINT, STEP_TAG_POLICY,
    STEP_TAG_TRANSFER, StepAir, TRANSFER_HEIGHT, TRANSFER_MAIN_WIDTH, TraceMatrix, TransferAir,
    TransferInputNote, TransferOutputNote, TransferWitness, fold::FOLD_ACTIVE_ROWS,
    mint::MINT_ACTIVE_ROWS, policy::POLICY_ACTIVE_ROWS, poseidon2_htlc_preimage, poseidon2_seal,
    transfer::TRANSFER_ACTIVE_ROWS, u32_to_u16_limbs,
};
use fc_boundary::Hash32;

/// Precompute the fixed preprocessed trace matrix for any `StepAir` once outside simulation/fuzz loops.
#[inline]
pub fn precompute_preprocessed<A: StepAir>(air: &A) -> TraceMatrix {
    air.preprocessed_trace()
}

/// Precomputed preprocessed trace matrices shared across all scenarios and fuzz iterations.
#[derive(Clone, Debug)]
pub struct PrecomputedPreps {
    pub transfer: TraceMatrix,
    pub mint: TraceMatrix,
    pub policy: TraceMatrix,
    pub fold: TraceMatrix,
}

impl PrecomputedPreps {
    pub fn build() -> Self {
        Self {
            transfer: precompute_preprocessed(&TransferAir),
            mint: precompute_preprocessed(&MintAir),
            policy: precompute_preprocessed(&PolicyAir),
            fold: precompute_preprocessed(&FoldAir),
        }
    }

    #[inline]
    pub fn for_kind(&self, kind: AirKind) -> &TraceMatrix {
        match kind {
            AirKind::Transfer => &self.transfer,
            AirKind::Mint => &self.mint,
            AirKind::Policy => &self.policy,
            AirKind::Fold => &self.fold,
        }
    }
}

/// Discriminator for the four Phase 3/5 KoalaBear Poseidon2 step AIRs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AirKind {
    Transfer,
    Mint,
    Policy,
    Fold,
}

impl AirKind {
    #[inline]
    pub const fn air_name(self) -> &'static str {
        match self {
            AirKind::Transfer => "TransferAir",
            AirKind::Mint => "MintAir",
            AirKind::Policy => "PolicyAir",
            AirKind::Fold => "FoldAir",
        }
    }
}

/// A pre-built honest witness trace, public inputs, and 32-byte `OP_RETURN` payload for one scenario.
#[derive(Clone, Debug)]
pub struct PreparedScenario {
    pub name: &'static str,
    pub regime: &'static str,
    pub kind: AirKind,
    pub trace: TraceMatrix,
    pub public_values: Vec<Kb>,
    pub opret_root: [Kb; 8],
    pub opret_bytes: Hash32,
    pub active_rows: usize,
    pub height: usize,
    pub main_width: usize,
    /// Present on `MintAir` scenarios to verify rolling `MintSeal` continuity across chain steps.
    pub mint_seals: Option<([Kb; 8], [Kb; 8])>,
}

#[inline]
pub(crate) fn mk_digest(seed: u32) -> [Kb; 8] {
    core::array::from_fn(|i| {
        Kb::new(seed.wrapping_mul(1_000_003).wrapping_add((i as u32 + 1) * 73_129))
    })
}

#[inline]
pub(crate) fn mk_blinding(seed: u32) -> [Kb; 4] {
    core::array::from_fn(|i| Kb::new(seed.wrapping_mul(65_537).wrapping_add((i as u32 + 1) * 997)))
}

#[inline]
pub(crate) fn mk_nonce(seed: u32) -> [Kb; 3] {
    core::array::from_fn(|i| Kb::new(seed.wrapping_mul(31_337).wrapping_add((i as u32 + 1) * 521)))
}

/// Build the full deterministic positive witness suite (18 scenarios across all 4 AIRs & regimes).
pub fn build_positive_scenarios() -> Result<Vec<PreparedScenario>, &'static str> {
    let mut out = Vec::with_capacity(18);

    // ========================================================================
    // 1. TransferAir Scenarios
    // ========================================================================

    // 1a. 2-in / 2-out normal spend (burn = 0, amounts > KOALABEAR_P)
    {
        let w = TransferWitness {
            asset_id: mk_digest(101),
            in0: TransferInputNote {
                amount: 3_200_000_000, // > KOALABEAR_P (2_130_706_433)
                txid: mk_digest(102),
                vout: 0,
                blinding: mk_blinding(103),
                nonce: mk_nonce(104),
            },
            in1: Some(TransferInputNote {
                amount: 4_800_000_000, // > KOALABEAR_P
                txid: mk_digest(105),
                vout: 1,
                blinding: mk_blinding(106),
                nonce: mk_nonce(107),
            }),
            out0: Some(TransferOutputNote {
                amount: 5_100_000_000,
                owner_seal: mk_digest(108),
                nonce: mk_nonce(109),
            }),
            out1: Some(TransferOutputNote {
                amount: 2_900_000_000,
                owner_seal: mk_digest(110),
                nonce: mk_nonce(111),
            }),
            burn: 0,
        };
        let inst = TransferAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "transfer_2in_2out_normal",
            regime: "2-in/2-out normal spend",
            kind: AirKind::Transfer,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: TRANSFER_ACTIVE_ROWS,
            height: TRANSFER_HEIGHT,
            main_width: TRANSFER_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 1b. 1-in / 1-out spend (canonical inactive slot zeroing on in1 & out1)
    {
        let w = TransferWitness {
            asset_id: mk_digest(120),
            in0: TransferInputNote {
                amount: 2_750_000_123, // > KOALABEAR_P
                txid: mk_digest(121),
                vout: 3,
                blinding: mk_blinding(122),
                nonce: mk_nonce(123),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 2_750_000_123,
                owner_seal: mk_digest(124),
                nonce: mk_nonce(125),
            }),
            out1: None,
            burn: 0,
        };
        let inst = TransferAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "transfer_1in_1out",
            regime: "1-in/1-out spend",
            kind: AirKind::Transfer,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: TRANSFER_ACTIVE_ROWS,
            height: TRANSFER_HEIGHT,
            main_width: TRANSFER_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 1c. 2-in / 2-out spend with partial burn
    {
        let w = TransferWitness {
            asset_id: mk_digest(130),
            in0: TransferInputNote {
                amount: 6_000_000_000,
                txid: mk_digest(131),
                vout: 0,
                blinding: mk_blinding(132),
                nonce: mk_nonce(133),
            },
            in1: Some(TransferInputNote {
                amount: 3_500_000_000,
                txid: mk_digest(134),
                vout: 2,
                blinding: mk_blinding(135),
                nonce: mk_nonce(136),
            }),
            out0: Some(TransferOutputNote {
                amount: 4_000_000_000,
                owner_seal: mk_digest(137),
                nonce: mk_nonce(138),
            }),
            out1: Some(TransferOutputNote {
                amount: 2_500_000_000,
                owner_seal: mk_digest(139),
                nonce: mk_nonce(140),
            }),
            burn: 3_000_000_000, // > KOALABEAR_P
        };
        let inst = TransferAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "transfer_2in_2out_with_burn",
            regime: "spend with partial burn",
            kind: AirKind::Transfer,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: TRANSFER_ACTIVE_ROWS,
            height: TRANSFER_HEIGHT,
            main_width: TRANSFER_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 1d. 1-in full burn (all outputs inactive)
    {
        let w = TransferWitness {
            asset_id: mk_digest(145),
            in0: TransferInputNote {
                amount: 9_999_999_999,
                txid: mk_digest(146),
                vout: 0x0002_0005,
                blinding: mk_blinding(147),
                nonce: mk_nonce(148),
            },
            in1: None,
            out0: None,
            out1: None,
            burn: 9_999_999_999,
        };
        let inst = TransferAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "transfer_1in_full_burn",
            regime: "1-in full burn",
            kind: AirKind::Transfer,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: TRANSFER_ACTIVE_ROWS,
            height: TRANSFER_HEIGHT,
            main_width: TRANSFER_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 1e. Extreme u64 limb carry stress (`in0 + in1 > 2^64`, top carry cin[3] == cout[3] == 1, cout trit == 2)
    {
        let in0_amt: u64 = u64::MAX - 17; // 0xffff_ffff_ffff_ffee
        let in1_amt: u64 = u64::MAX - 29; // 0xffff_ffff_ffff_ffe2
        // Total = 2 * (2^64 - 1) - 46 = 2^65 - 48
        // Split across out0, out1, and burn so every 16-bit limb generates cout == 2!
        let out0_amt: u64 = 0x7fff_ffff_ffff_ffff;
        let out1_amt: u64 = 0x7fff_ffff_ffff_ffff;
        let burn_amt: u64 = (in0_amt as u128 + in1_amt as u128 - out0_amt as u128 - out1_amt as u128)
            as u64; // 0xffff_ffff_ffff_ffd2
        let w = TransferWitness {
            asset_id: mk_digest(150),
            in0: TransferInputNote {
                amount: in0_amt,
                txid: mk_digest(151),
                vout: u32::MAX,
                blinding: mk_blinding(152),
                nonce: mk_nonce(153),
            },
            in1: Some(TransferInputNote {
                amount: in1_amt,
                txid: mk_digest(154),
                vout: u32::MAX - 1,
                blinding: mk_blinding(155),
                nonce: mk_nonce(156),
            }),
            out0: Some(TransferOutputNote {
                amount: out0_amt,
                owner_seal: mk_digest(157),
                nonce: mk_nonce(158),
            }),
            out1: Some(TransferOutputNote {
                amount: out1_amt,
                owner_seal: mk_digest(159),
                nonce: mk_nonce(160),
            }),
            burn: burn_amt,
        };
        let inst = TransferAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "transfer_u64_limb_carry_stress",
            regime: "amounts > KOALABEAR_P & 65-bit u16 limb carry stress",
            kind: AirKind::Transfer,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: TRANSFER_ACTIVE_ROWS,
            height: TRANSFER_HEIGHT,
            main_width: TRANSFER_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // ========================================================================
    // 2. MintAir Scenarios (Genesis -> Rolling Step -> Lifetime Cap)
    // ========================================================================

    let mint_asset = mk_digest(200);
    let mint_cap: u64 = 20_000_000_000; // > 9 * KOALABEAR_P
    let step1_txid = mk_digest(210);
    let step1_vout: u32 = 0;
    let step1_blinding = mk_blinding(211);
    let step1_carrier_seal = poseidon2_seal(
        step1_txid,
        u32_to_u16_limbs(step1_vout),
        step1_blinding,
    );
    let step2_txid = mk_digest(220);
    let step2_vout: u32 = 1;
    let step2_blinding = mk_blinding(221);
    let step2_carrier_seal = poseidon2_seal(
        step2_txid,
        u32_to_u16_limbs(step2_vout),
        step2_blinding,
    );

    // 2a. Initial mint (old_total_minted == 0, old_nonce == 0)
    {
        let w = MintWitness {
            asset_id: mint_asset,
            cap: mint_cap,
            old_total_minted: 0,
            mint_amount: 5_000_000_000, // > KOALABEAR_P
            old_nonce: 0,
            old_carrier_txid: mk_digest(201),
            old_carrier_vout: 0,
            old_carrier_blinding: mk_blinding(202),
            new_carrier_seal: step1_carrier_seal,
            out_owner_seal: mk_digest(203),
            out_nonce: mk_nonce(204),
        };
        let inst = MintAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "mint_initial",
            regime: "initial mint from genesis",
            kind: AirKind::Mint,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: MINT_ACTIVE_ROWS,
            height: MINT_HEIGHT,
            main_width: MINT_MAIN_WIDTH,
            mint_seals: Some((inst.old_mint_seal, inst.new_mint_seal)),
        });
    }

    // 2b. Rolling mint chain step (chained directly from mint_initial's new_mint_seal)
    {
        let w = MintWitness {
            asset_id: mint_asset,
            cap: mint_cap,
            old_total_minted: 5_000_000_000,
            mint_amount: 7_500_000_000,
            old_nonce: 1,
            old_carrier_txid: step1_txid,
            old_carrier_vout: step1_vout,
            old_carrier_blinding: step1_blinding,
            new_carrier_seal: step2_carrier_seal,
            out_owner_seal: mk_digest(215),
            out_nonce: mk_nonce(216),
        };
        let inst = MintAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "mint_rolling_chain",
            regime: "rolling mint chain step",
            kind: AirKind::Mint,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: MINT_ACTIVE_ROWS,
            height: MINT_HEIGHT,
            main_width: MINT_MAIN_WIDTH,
            mint_seals: Some((inst.old_mint_seal, inst.new_mint_seal)),
        });
    }

    // 2c. Mint right up to lifetime cap (`new_total == cap`, `remaining_cap == 0`, chained from step 2)
    {
        let w = MintWitness {
            asset_id: mint_asset,
            cap: mint_cap,
            old_total_minted: 12_500_000_000,
            mint_amount: 7_500_000_000, // 12.5B + 7.5B == 20B == cap!
            old_nonce: 2,
            old_carrier_txid: step2_txid,
            old_carrier_vout: step2_vout,
            old_carrier_blinding: step2_blinding,
            new_carrier_seal: mk_digest(230),
            out_owner_seal: mk_digest(231),
            out_nonce: mk_nonce(232),
        };
        let inst = MintAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "mint_up_to_lifetime_cap",
            regime: "mint right up to lifetime cap",
            kind: AirKind::Mint,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: MINT_ACTIVE_ROWS,
            height: MINT_HEIGHT,
            main_width: MINT_MAIN_WIDTH,
            mint_seals: Some((inst.old_mint_seal, inst.new_mint_seal)),
        });
    }

    // ========================================================================
    // 3. PolicyAir Scenarios (Vesting 3 Regimes + HTLC Claim & Refund)
    // ========================================================================

    // 3a. Vesting before cliff (block_height < cliff_height: 100% aggregated inputs stay locked)
    {
        let w = PolicyWitness {
            asset_id: mk_digest(300),
            block_height: 999,
            in0: TransferInputNote {
                amount: 6_000_000_000, // > KOALABEAR_P
                txid: mk_digest(301),
                vout: 0,
                blinding: mk_blinding(302),
                nonce: mk_nonce(303),
            },
            in1: Some(TransferInputNote {
                amount: 4_000_000_000, // > KOALABEAR_P
                txid: mk_digest(304),
                vout: 1,
                blinding: mk_blinding(305),
                nonce: mk_nonce(306),
            }),
            out0: Some(TransferOutputNote {
                amount: 10_000_000_000, // full aggregated unvested balance locked in out0
                owner_seal: mk_digest(307),
                nonce: mk_nonce(308),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(309),
                cliff_height: 1000,
                end_height: 2000,
            },
        };
        let inst = PolicyAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "policy_vesting_before_cliff",
            regime: "vesting before cliff",
            kind: AirKind::Policy,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: POLICY_ACTIVE_ROWS,
            height: POLICY_HEIGHT,
            main_width: POLICY_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 3b. Vesting linear with non-zero remainder (`rem > 0`, 128-bit base-256 Euclidean division)
    {
        // total_in = 10_000_000_007 (> 4 * KOALABEAR_P), cliff = 1000, end = 2000 (duration = 1000)
        // block_height = 1333 -> elapsed = 333
        // 10_000_000_007 * 333 = 3_330_000_002_331 = 3_330_000_002 * 1000 + 331 (rem = 331 > 0!)
        // required_unvested = 10_000_000_007 - 3_330_000_002 = 6_670_000_005
        let w = PolicyWitness {
            asset_id: mk_digest(310),
            block_height: 1333,
            in0: TransferInputNote {
                amount: 6_000_000_003,
                txid: mk_digest(311),
                vout: 0,
                blinding: mk_blinding(312),
                nonce: mk_nonce(313),
            },
            in1: Some(TransferInputNote {
                amount: 4_000_000_004,
                txid: mk_digest(314),
                vout: 1,
                blinding: mk_blinding(315),
                nonce: mk_nonce(316),
            }),
            out0: Some(TransferOutputNote {
                amount: 6_670_000_005, // exact required_unvested
                owner_seal: mk_digest(317),
                nonce: mk_nonce(318),
            }),
            out1: Some(TransferOutputNote {
                amount: 3_330_000_002, // exact vested quotient
                owner_seal: mk_digest(319),
                nonce: mk_nonce(320),
            }),
            burn: 0,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(321),
                cliff_height: 1000,
                end_height: 2000,
            },
        };
        let inst = PolicyAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "policy_vesting_linear_remainder",
            regime: "vesting linear (with non-zero remainder)",
            kind: AirKind::Policy,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: POLICY_ACTIVE_ROWS,
            height: POLICY_HEIGHT,
            main_width: POLICY_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 3c. Vesting linear with conservative over-locking (`excess_locked > 0`)
    {
        // total_in = 8_000_000_000, cliff = 1000, end = 1800 (duration = 800), height = 1200 (elapsed = 200)
        // vested = 2_000_000_000, required_unvested = 6_000_000_000, out0 locks 6_500_000_000 (excess = 500M)
        let w = PolicyWitness {
            asset_id: mk_digest(325),
            block_height: 1200,
            in0: TransferInputNote {
                amount: 8_000_000_000,
                txid: mk_digest(326),
                vout: 0,
                blinding: mk_blinding(327),
                nonce: mk_nonce(328),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 6_500_000_000,
                owner_seal: mk_digest(329),
                nonce: mk_nonce(330),
            }),
            out1: Some(TransferOutputNote {
                amount: 1_500_000_000,
                owner_seal: mk_digest(331),
                nonce: mk_nonce(332),
            }),
            burn: 0,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(333),
                cliff_height: 1000,
                end_height: 1800,
            },
        };
        let inst = PolicyAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "policy_vesting_linear_overlocked",
            regime: "vesting linear (excess locked)",
            kind: AirKind::Policy,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: POLICY_ACTIVE_ROWS,
            height: POLICY_HEIGHT,
            main_width: POLICY_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 3d. Vesting after end (block_height >= end_height: 100% unlocked in out1)
    {
        let w = PolicyWitness {
            asset_id: mk_digest(340),
            block_height: 2250,
            in0: TransferInputNote {
                amount: 9_500_000_000,
                txid: mk_digest(341),
                vout: 2,
                blinding: mk_blinding(342),
                nonce: mk_nonce(343),
            },
            in1: None,
            out0: None, // zero locked continuation needed after end_height
            out1: Some(TransferOutputNote {
                amount: 9_000_000_000,
                owner_seal: mk_digest(344),
                nonce: mk_nonce(345),
            }),
            burn: 500_000_000,
            policy: PolicyModeWitness::Vesting {
                grant_id: mk_digest(346),
                cliff_height: 1000,
                end_height: 2000,
            },
        };
        let inst = PolicyAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "policy_vesting_after_end",
            regime: "vesting after end",
            kind: AirKind::Policy,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: POLICY_ACTIVE_ROWS,
            height: POLICY_HEIGHT,
            main_width: POLICY_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 3e. HTLC claim (valid preimage before timeout)
    let htlc_preimage = mk_digest(350);
    let htlc_hashlock = poseidon2_htlc_preimage(htlc_preimage);
    {
        let w = PolicyWitness {
            asset_id: mk_digest(351),
            block_height: 450,
            in0: TransferInputNote {
                amount: 5_250_000_000, // > KOALABEAR_P
                txid: mk_digest(352),
                vout: 0,
                blinding: mk_blinding(353),
                nonce: mk_nonce(354),
            },
            in1: None,
            out0: Some(TransferOutputNote {
                amount: 5_250_000_000,
                owner_seal: mk_digest(355),
                nonce: mk_nonce(356),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Htlc {
                hashlock: htlc_hashlock,
                timeout_height: 1000,
                claim_preimage: Some(htlc_preimage),
            },
        };
        let inst = PolicyAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "policy_htlc_claim",
            regime: "HTLC claim (preimage)",
            kind: AirKind::Policy,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: POLICY_ACTIVE_ROWS,
            height: POLICY_HEIGHT,
            main_width: POLICY_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // 3f. HTLC refund (post-timeout, claim_preimage = None)
    {
        let w = PolicyWitness {
            asset_id: mk_digest(360),
            block_height: 1000, // exact timeout boundary (block_height >= timeout_height)
            in0: TransferInputNote {
                amount: 4_100_000_000, // > KOALABEAR_P
                txid: mk_digest(361),
                vout: 1,
                blinding: mk_blinding(362),
                nonce: mk_nonce(363),
            },
            in1: Some(TransferInputNote {
                amount: 2_400_000_000, // > KOALABEAR_P
                txid: mk_digest(364),
                vout: 0,
                blinding: mk_blinding(365),
                nonce: mk_nonce(366),
            }),
            out0: Some(TransferOutputNote {
                amount: 6_500_000_000,
                owner_seal: mk_digest(367),
                nonce: mk_nonce(368),
            }),
            out1: None,
            burn: 0,
            policy: PolicyModeWitness::Htlc {
                hashlock: htlc_hashlock,
                timeout_height: 1000,
                claim_preimage: None,
            },
        };
        let inst = PolicyAir::build_trace(&w)?;
        out.push(PreparedScenario {
            name: "policy_htlc_refund",
            regime: "HTLC refund (post-timeout)",
            kind: AirKind::Policy,
            trace: inst.trace,
            public_values: inst.public_values,
            opret_root: inst.opret_root,
            opret_bytes: inst.opret_bytes,
            active_rows: POLICY_ACTIVE_ROWS,
            height: POLICY_HEIGHT,
            main_width: POLICY_MAIN_WIDTH,
            mint_seals: None,
        });
    }

    // ========================================================================
    // 4. FoldAir Scenarios (0-child genesis, 1-child linear hop, 2-child merge)
    // ========================================================================

    let fold_asset = mk_digest(400);
    let fold_vk_root = mk_digest(401);
    let fold_cap: u64 = 25_000_000_000;

    // 4a. 0-child genesis mint base case (depth = 1)
    let fold_g_a = FoldAir::build_trace(&FoldWitness {
        asset_id: fold_asset,
        fold_vk_root,
        cap: fold_cap,
        child0: None,
        child1: None,
        step: FoldStepWitness {
            step_kind: STEP_TAG_MINT,
            step_vk_digest: mk_digest(402),
            step_opret_root: mk_digest(403),
            step_transcript_digest: mk_digest(404),
            step_minted: 6_000_000_000, // > KOALABEAR_P
            step_burned: 0,
        },
    })?;
    out.push(PreparedScenario {
        name: "fold_0child_genesis",
        regime: "FoldAir 0-child genesis mint (depth=1)",
        kind: AirKind::Fold,
        trace: fold_g_a.trace.clone(),
        public_values: fold_g_a.public_values.clone(),
        opret_root: fold_g_a.opret_root,
        opret_bytes: fold_g_a.opret_bytes,
        active_rows: FOLD_ACTIVE_ROWS,
        height: FOLD_HEIGHT,
        main_width: FOLD_MAIN_WIDTH,
        mint_seals: None,
    });

    // Independent branch genesis for 2-child merge
    let fold_g_b = FoldAir::build_trace(&FoldWitness {
        asset_id: fold_asset,
        fold_vk_root,
        cap: fold_cap,
        child0: None,
        child1: None,
        step: FoldStepWitness {
            step_kind: STEP_TAG_MINT,
            step_vk_digest: mk_digest(402),
            step_opret_root: mk_digest(405),
            step_transcript_digest: mk_digest(406),
            step_minted: 4_500_000_000,
            step_burned: 0,
        },
    })?;

    // 4b. 1-child linear chain hop (depth = 2)
    let fold_l1 = FoldAir::build_trace(&FoldWitness {
        asset_id: fold_asset,
        fold_vk_root,
        cap: fold_cap,
        child0: Some(FoldChildWitness {
            vk_digest: fold_vk_root,
            claim_digest: fold_g_a.pcd_claim_digest,
            transcript_digest: mk_digest(407),
            depth: fold_g_a.cur_depth,
            total_minted: fold_g_a.total_minted,
            total_burned: fold_g_a.total_burned,
        }),
        child1: None,
        step: FoldStepWitness {
            step_kind: STEP_TAG_TRANSFER,
            step_vk_digest: mk_digest(408),
            step_opret_root: mk_digest(409),
            step_transcript_digest: mk_digest(410),
            step_minted: 0,
            step_burned: 2_500_000_000, // > KOALABEAR_P
        },
    })?;
    out.push(PreparedScenario {
        name: "fold_1child_linear_hop",
        regime: "FoldAir 1-child linear hop (depth=2)",
        kind: AirKind::Fold,
        trace: fold_l1.trace.clone(),
        public_values: fold_l1.public_values.clone(),
        opret_root: fold_l1.opret_root,
        opret_bytes: fold_l1.opret_bytes,
        active_rows: FOLD_ACTIVE_ROWS,
        height: FOLD_HEIGHT,
        main_width: FOLD_MAIN_WIDTH,
        mint_seals: None,
    });

    // 4c. 2-child binary DAG merge (`child1_depth > child0_depth` -> choose_c1 = 1, depth = 3)
    let fold_merge_right_deeper = FoldAir::build_trace(&FoldWitness {
        asset_id: fold_asset,
        fold_vk_root,
        cap: fold_cap,
        child0: Some(FoldChildWitness {
            vk_digest: fold_vk_root,
            claim_digest: fold_g_b.pcd_claim_digest,
            transcript_digest: mk_digest(411),
            depth: fold_g_b.cur_depth, // 1
            total_minted: fold_g_b.total_minted,
            total_burned: fold_g_b.total_burned,
        }),
        child1: Some(FoldChildWitness {
            vk_digest: fold_vk_root,
            claim_digest: fold_l1.pcd_claim_digest,
            transcript_digest: mk_digest(412),
            depth: fold_l1.cur_depth, // 2 > 1
            total_minted: fold_l1.total_minted,
            total_burned: fold_l1.total_burned,
        }),
        step: FoldStepWitness {
            step_kind: STEP_TAG_POLICY,
            step_vk_digest: mk_digest(413),
            step_opret_root: mk_digest(414),
            step_transcript_digest: mk_digest(415),
            step_minted: 0,
            step_burned: 1_000_000_000,
        },
    })?;
    out.push(PreparedScenario {
        name: "fold_2child_binary_merge",
        regime: "FoldAir 2-child binary DAG merge (c1_depth > c0_depth, depth=3)",
        kind: AirKind::Fold,
        trace: fold_merge_right_deeper.trace.clone(),
        public_values: fold_merge_right_deeper.public_values.clone(),
        opret_root: fold_merge_right_deeper.opret_root,
        opret_bytes: fold_merge_right_deeper.opret_bytes,
        active_rows: FOLD_ACTIVE_ROWS,
        height: FOLD_HEIGHT,
        main_width: FOLD_MAIN_WIDTH,
        mint_seals: None,
    });

    // 4d. 2-child binary DAG merge (`child0_depth >= child1_depth` + rolling mint up to cap, depth = 4)
    let fold_merge_left_deeper = FoldAir::build_trace(&FoldWitness {
        asset_id: fold_asset,
        fold_vk_root,
        cap: fold_cap,
        child0: Some(FoldChildWitness {
            vk_digest: fold_vk_root,
            claim_digest: fold_merge_right_deeper.pcd_claim_digest,
            transcript_digest: mk_digest(416),
            depth: fold_merge_right_deeper.cur_depth, // 3
            total_minted: fold_merge_right_deeper.total_minted, // 10.5B
            total_burned: fold_merge_right_deeper.total_burned, // 3.5B
        }),
        child1: Some(FoldChildWitness {
            vk_digest: fold_vk_root,
            claim_digest: fold_g_a.pcd_claim_digest,
            transcript_digest: mk_digest(417),
            depth: fold_g_a.cur_depth, // 1 <= 3
            total_minted: fold_g_a.total_minted, // 6B
            total_burned: fold_g_a.total_burned, // 0
        }),
        step: FoldStepWitness {
            step_kind: STEP_TAG_MINT,
            step_vk_digest: mk_digest(402),
            step_opret_root: mk_digest(418),
            step_transcript_digest: mk_digest(419),
            step_minted: 8_500_000_000, // 10.5B + 6B + 8.5B == 25B == cap!
            step_burned: 0,
        },
    })?;
    out.push(PreparedScenario {
        name: "fold_2child_merge_to_cap",
        regime: "FoldAir 2-child merge (c0_depth >= c1_depth, up to cap, depth=4)",
        kind: AirKind::Fold,
        trace: fold_merge_left_deeper.trace,
        public_values: fold_merge_left_deeper.public_values,
        opret_root: fold_merge_left_deeper.opret_root,
        opret_bytes: fold_merge_left_deeper.opret_bytes,
        active_rows: FOLD_ACTIVE_ROWS,
        height: FOLD_HEIGHT,
        main_width: FOLD_MAIN_WIDTH,
        mint_seals: None,
    });

    Ok(out)
}
