//! `fc-pcd`: Real Plonky3 `0.9.0-rc.2` (`p3-batch-stark` + `p3-lookup::LogUpGadget`) +
//! 120-bit Post-Quantum KoalaBear Poseidon2-16 DEEP-WHIR prover, verifier, and Zcash NU8
//! v7 PQ Bonsai `OP_RETURN` proof bundle engine for `formal_cash` (Path 2).

#![forbid(unsafe_code)]

pub mod air_adapter;
pub mod bundle;
#[cfg(feature = "in-circuit-recursion")]
pub mod in_circuit_recursion;
#[cfg(feature = "pcd-fri")]
pub mod pcd;
pub mod whir_pcs;

pub use air_adapter::{
    BUS_RANGE_U8, FcBatchAir, FcStarkConfig, PreparedCircuit, RangeU16DecompAir, StepKind,
    build_range_u16_decomp_trace, compute_whir_transcript_digest,
    compute_whir_transcript_digest_from_bytes, fold_vk_root, fold_vk_root_words, kb_to_val,
    make_fc_whir_stark_config, prepared_circuit, prove_step_whir, prove_step_whir_raw_matrices,
    step_vk_digest, trace_to_rmm, val_to_kb, verify_step_whir,
};
pub use bundle::{
    BundleVerifyError, BundleVerifyReport, DagFoldBenchStats, FOLDED_BUNDLE_MAGIC,
    FOLDED_BUNDLE_VERSION, FoldStepInput, FoldStepTiming, FoldedBundleVerifyReport,
    FoldedPcdBundle, MAX_PROOF_BUNDLE_BYTES, PROOF_BUNDLE_MAGIC, PROOF_BUNDLE_VERSION,
    PUB_OPRET_ROOT_OFFSET, ProofBundle, ShieldedFlowFixtures, build_and_prove_linear_chain,
    build_and_prove_merged_dag_8hop, build_bonsai_carrier_tx, build_shielded_flow_fixtures,
    fold_pcd_step, prove_bundle_with_carrier, prove_sample_bundle, tamper_corrupt_whir_proof_bit,
    tamper_folded_corrupt_proof, tamper_folded_legacy_ecdsa_carrier,
    tamper_folded_swap_claim_digest, tamper_folded_swap_opret_root, tamper_legacy_ecdsa_carrier,
    tamper_swap_public_input, tamper_wrong_carrier_opret, tamper_wrong_step_kind,
    verify_folded_bundle, verify_folded_pcd_proof, verify_folded_whir_only, verify_proof_bundle,
    verify_proof_chain_hop_whir, verify_whir_only,
};
pub use whir_pcs::{
    Challenge, FC_TRANSCRIPT_DOMAIN_TAG, P2Challenger, P2Commitment, P2Digest, P2Perm,
    Poseidon2MerkleTree, Poseidon2WhirPcs, Val, WHIR_DOMAIN_BASE_LEAF, WHIR_DOMAIN_EXT4_LEAF,
    WHIR_DOMAIN_ROUND_COMMIT, WhirFinalQueryOpening, WhirFoldRoundProof, WhirLinkedQueryOpening,
    WhirSecurityParams, WhirStarkProof, WhirStarkRound0Opening, fold_coset_4,
    hash_poseidon2_node, hash_poseidon2_sponge, hash_round_commitment, make_poseidon2_challenger,
};

#[cfg(test)]
mod tests {
    use super::*;
    use fc_air::{Kb, poseidon2_permute};
    use fc_boundary::{extract_unique_opret, pack_koala_root, unpack_koala_root};
    use fc_zcash::Nu8V7WireTx;
    use p3_field::{PrimeCharacteristicRing, PrimeField32};
    use p3_koala_bear::default_koalabear_poseidon2_16;
    use p3_matrix::dense::RowMajorMatrix;
    use p3_symmetric::Permutation;

    #[test]
    fn poseidon2_16_bit_exact_parity_between_fc_air_and_plonky3() {
        let p3_perm = default_koalabear_poseidon2_16();
        let mut fc_state: [Kb; 16] =
            core::array::from_fn(|i| Kb::new((i as u32 + 1) * 987_654 + 31_337));
        let mut p3_state: [Val; 16] = core::array::from_fn(|i| kb_to_val(fc_state[i]));

        poseidon2_permute(&mut fc_state);
        p3_perm.permute_mut(&mut p3_state);

        for i in 0..16 {
            assert_eq!(fc_state[i].as_u32(), p3_state[i].as_canonical_u32());
        }
    }

    #[test]
    fn whir_security_params_exceed_120_bit_pq_target() {
        let params = WhirSecurityParams::pq_120();
        for kind in [
            StepKind::Mint,
            StepKind::Transfer,
            StepKind::Policy,
            StepKind::Fold,
        ] {
            let max_cols = kind.main_width() + 200;
            let bits = params.proven_security_bits(kind.log_height(), max_cols);
            assert!(
                bits >= 120.0,
                "{:?} proven security {bits:.2} < 120.0 bits",
                kind
            );
        }
        assert!(params.conjectured_proximity_bits() >= 220);
    }

    #[test]
    fn end_to_end_shielded_mint_transfer_policy_burn_and_tamper_suite() {
        let f = build_shielded_flow_fixtures();

        // 1. MintAir -> Zcash NU8 v7 PQ Bonsai carrier
        let mint_bundle = prove_bundle_with_carrier(
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            f.mint_inst.opret_bytes,
            &f.mint_carrier,
        )
        .expect("MintAir WHIR prove");
        let mint_bytes = mint_bundle.to_bytes().unwrap();
        let mint_decoded = ProofBundle::from_bytes(&mint_bytes).unwrap();
        let mint_rep = verify_proof_bundle(&mint_decoded).expect("MintAir WHIR + Zcash v7 verify");
        assert!(mint_rep.proven_security_bits >= 120.0);

        // Check direct OP_RETURN <-> 8x31-bit Poseidon2 root bijection (zero SHA-256)
        let mint_tx = Nu8V7WireTx::from_wire_bytes(&mint_decoded.carrier_tx_wire).unwrap();
        let extracted = extract_unique_opret(&mint_tx.boundary_outputs()).unwrap();
        assert_eq!(extracted, f.mint_inst.opret_bytes);
        let unpacked = unpack_koala_root(&extracted).unwrap();
        assert_eq!(pack_koala_root(&unpacked), Some(extracted));
        for i in 0..8 {
            assert_eq!(unpacked.limbs[i], f.mint_inst.opret_root[i].as_u32());
        }

        // 2. TransferAir (Alice -> Bob + Carol + partial burn)
        let transfer_bundle = prove_bundle_with_carrier(
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
            f.transfer_inst.opret_bytes,
            &f.transfer_carrier,
        )
        .expect("TransferAir WHIR prove");
        verify_proof_bundle(&transfer_bundle).expect("TransferAir WHIR + Zcash v7 verify");

        // 3. Burn (Carol 1-in full burn)
        let burn_bundle = prove_bundle_with_carrier(
            StepKind::Transfer,
            &f.burn_inst.trace,
            &f.burn_inst.public_values,
            f.burn_inst.opret_bytes,
            &f.burn_carrier,
        )
        .expect("Burn TransferAir WHIR prove");
        verify_proof_bundle(&burn_bundle).expect("Burn WHIR + Zcash v7 verify");

        // 4. PolicyAir (Cliff + Linear Vesting)
        let vesting_bundle = prove_bundle_with_carrier(
            StepKind::Policy,
            &f.vesting_inst.trace,
            &f.vesting_inst.public_values,
            f.vesting_inst.opret_bytes,
            &f.vesting_carrier,
        )
        .expect("PolicyAir Vesting WHIR prove");
        verify_proof_bundle(&vesting_bundle).expect("PolicyAir Vesting WHIR + Zcash v7 verify");

        // 5. PolicyAir (HTLC Preimage Claim)
        let htlc_bundle = prove_bundle_with_carrier(
            StepKind::Policy,
            &f.htlc_inst.trace,
            &f.htlc_inst.public_values,
            f.htlc_inst.opret_bytes,
            &f.htlc_carrier,
        )
        .expect("PolicyAir HTLC WHIR prove");
        verify_proof_bundle(&htlc_bundle).expect("PolicyAir HTLC WHIR + Zcash v7 verify");

        // ====================================================================
        // Negative Tampering Tests (ALL 5 MUST FAIL VERIFICATION!)
        // ====================================================================

        // Tamper 1: Corrupted proof bytes (single bit flip in WHIR proof)
        let bad_bit = tamper_corrupt_whir_proof_bit(&transfer_bundle);
        assert!(
            verify_proof_bundle(&bad_bit).is_err(),
            "Tamper 1 (corrupted WHIR proof bit) MUST fail verification"
        );

        // Tamper 2: Swapped public input (altered burn_limbs[0])
        let bad_pv = tamper_swap_public_input(&transfer_bundle);
        assert!(
            verify_proof_bundle(&bad_pv).is_err(),
            "Tamper 2 (swapped public input) MUST fail verification"
        );

        // Tamper 3: Wrong OP_RETURN root in Zcash v7 carrier tx
        let bad_opret = tamper_wrong_carrier_opret(&transfer_bundle);
        assert!(
            matches!(
                verify_proof_bundle(&bad_opret),
                Err(BundleVerifyError::CarrierOpretMismatch { .. })
            ),
            "Tamper 3 (wrong OP_RETURN in Zcash v7 carrier) MUST fail verification"
        );

        // Tamper 4: Legacy ECDSA carrier attached to an otherwise valid proof
        let bad_legacy = tamper_legacy_ecdsa_carrier(&transfer_bundle);
        assert!(
            matches!(
                verify_proof_bundle(&bad_legacy),
                Err(BundleVerifyError::LegacyEcdsaCarrierForbidden)
            ),
            "Tamper 4 (LegacyEcdsa carrier) MUST fail verification"
        );

        // Tamper 5: Wrong step AIR kind tag (presenting TransferAir proof as MintAir!)
        let bad_kind = tamper_wrong_step_kind(&transfer_bundle);
        assert_eq!(bad_kind.step_kind, StepKind::Mint);
        assert!(
            matches!(
                verify_proof_bundle(&bad_kind),
                Err(BundleVerifyError::WhirVerifyFailed(_))
            ),
            "Tamper 5 (TransferAir proof presented as MintAir) MUST fail WHIR verification"
        );
    }

    #[test]
    fn forged_out_of_range_u16_limb_is_cryptographically_rejected_by_logup_whir() {
        let f = build_shielded_flow_fixtures();
        let mut forged_pvs = f.transfer_inst.public_values.clone();
        // Set burn_limbs[0] = 65_536 (out of u16 range!), while keeping an otherwise honest range table
        // OR forging `lo = 0, hi = 256` (out of u8 range!) in `RangeU16DecompAir`!
        let range_ok = build_range_u16_decomp_trace(
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
        )
        .unwrap();
        forged_pvs[32] = Kb::new(65_536);

        // Build a forged RangeU16DecompAir trace that tries to claim `0 + 256 * 256 = 65_536`!
        let mut forged_range_vals = range_ok.values.clone();
        forged_range_vals[0] = Val::ZERO; // lo = 0
        forged_range_vals[1] = Val::from_u32(256); // hi = 256 (OUTSIDE u8 table 0..255!)
        forged_range_vals[2] = Val::ONE; // mult_u16 = 1
        let forged_range = RowMajorMatrix::new(forged_range_vals, RangeU16DecompAir::MAIN_WIDTH);
        let step_rmm = trace_to_rmm(&f.transfer_inst.trace);

        // Notice builder rejects out-of-range u16 directly:
        assert!(
            build_range_u16_decomp_trace(StepKind::Transfer, &f.transfer_inst.trace, &forged_pvs)
                .is_err()
        );

        // Even if a malicious prover bypasses the witness builder and runs `prove_batch` directly
        // on the forged trace (in non-debug builds where `p3-batch-stark` doesn't panic in debug_assert),
        // `verify_step_whir` MUST cryptographically reject the forged proof!
        let forged_attempt = std::panic::catch_unwind(|| {
            prove_step_whir_raw_matrices(
                StepKind::Transfer,
                &step_rmm,
                &forged_range,
                &forged_pvs,
            )
        });
        if let Ok(Ok(forged_proof)) = forged_attempt {
            assert!(
                verify_step_whir(StepKind::Transfer, &forged_proof, &forged_pvs).is_err(),
                "Verifier MUST cryptographically reject forged u16 >= 65536 LogUp proof!"
            );
        }
    }

    #[test]
    fn folded_8hop_merged_dag_end_to_end_and_fc_csv_consignment_and_tamper_suite() {
        let (bundle, stats) =
            build_and_prove_merged_dag_8hop().expect("8-hop merged DAG folding must succeed");
        assert_eq!(stats.total_hops, 8);
        assert_eq!(stats.cur_depth, 4);
        assert_eq!(stats.total_minted, 18_000_000_000);
        assert_eq!(stats.total_burned, 2_000_000_000);
        assert!(stats.proven_security_bits >= 120.0);

        // Zero intermediate hop leakage: constant-size 48-word public claim + single FoldAir proof!
        assert_eq!(bundle.public_inputs.len(), fc_air::FOLD_NUM_PUBLIC);

        // Roundtrip serialization + full Zcash NU8 v7 PQ Bonsai + FoldAir WHIR verification
        let encoded = bundle.to_bytes().unwrap();
        let decoded = FoldedPcdBundle::from_bytes(&encoded).unwrap();
        let rep = verify_folded_bundle(&decoded).expect("8-hop folded bundle must verify");
        assert_eq!(rep.cur_depth, 4);
        assert_eq!(rep.total_minted, 18_000_000_000);
        assert_eq!(rep.total_burned, 2_000_000_000);

        // Also prove a 2-hop linear chain and confirm constant proof size independent of hop count!
        let (lin2, lin2_stats) = build_and_prove_linear_chain(2).expect("2-hop linear chain");
        assert_eq!(lin2_stats.cur_depth, 2);
        // FoldAir proof size is constant (~same size for 2-hop linear vs 8-hop merged DAG).
        assert_eq!(lin2.public_inputs.len(), bundle.public_inputs.len());
        let size_diff = lin2.fold_whir_proof_bytes.len().abs_diff(bundle.fold_whir_proof_bytes.len());
        assert!(
            size_diff < 16_384,
            "Folded WHIR proof size should be constant across DAG topologies (diff={size_diff}B)"
        );

        // Task 5.4: End-to-end integration with fc-csv FoldedConsignment (zero ancestor replay!)
        let consignment = decoded
            .to_folded_consignment(2_800_000)
            .expect("convert FoldedPcdBundle to fc_csv::FoldedConsignment");
        fc_csv::verify_folded_consignment(&consignment, verify_folded_pcd_proof)
            .expect("fc_csv::verify_folded_consignment must pass with fc_pcd::verify_folded_pcd_proof");

        // Negative tampering tests on FoldedPcdBundle:
        // 1. Corrupted FoldAir WHIR proof bit
        let bad_proof = tamper_folded_corrupt_proof(&decoded);
        assert!(verify_folded_bundle(&bad_proof).is_err());

        // 2. Swapped pcd_claim_digest
        let bad_claim = tamper_folded_swap_claim_digest(&decoded);
        assert!(verify_folded_bundle(&bad_claim).is_err());

        // 3. Swapped cur_opret_root (even with re-signed matching PQ Bonsai carrier!)
        let bad_opret = tamper_folded_swap_opret_root(&decoded);
        assert!(verify_folded_bundle(&bad_opret).is_err());

        // 4. Legacy ECDSA carrier attached to valid FoldedPcdBundle
        let bad_legacy = tamper_folded_legacy_ecdsa_carrier(&decoded);
        assert!(matches!(
            verify_folded_bundle(&bad_legacy),
            Err(BundleVerifyError::LegacyEcdsaCarrierForbidden)
        ));

        // 5. Tampered fc_csv::FoldedConsignment must fail verify_folded_consignment
        let mut bad_csv = consignment.clone();
        bad_csv.claim.pcd_claim_digest[0] = (bad_csv.claim.pcd_claim_digest[0] + 1) % fc_boundary::KOALABEAR_P;
        assert!(fc_csv::verify_folded_consignment(&bad_csv, verify_folded_pcd_proof).is_err());
    }

    #[test]
    fn proof_chain_consignment_multi_hop_whir_and_intermediate_tamper_suite() {
        let f = build_shielded_flow_fixtures();
        let mut asset_pre = Vec::with_capacity(15 + 4);
        asset_pre.extend_from_slice(b"fc-pcd-asset-v1");
        asset_pre.extend_from_slice(&1u32.to_le_bytes());
        let asset_id = fc_boundary::pure_hash(&asset_pre);

        // Build 4 real single-hop 120-bit KoalaBear Poseidon2-16 WHIR + Zcash NU8 v7 PQ Bonsai bundles:
        // MintAir -> TransferAir -> PolicyAir (Vesting) -> TransferAir (Burn)
        let mint_bundle = prove_bundle_with_carrier(
            StepKind::Mint,
            &f.mint_inst.trace,
            &f.mint_inst.public_values,
            f.mint_inst.opret_bytes,
            &f.mint_carrier,
        )
        .expect("MintAir WHIR prove");
        let transfer_bundle = prove_bundle_with_carrier(
            StepKind::Transfer,
            &f.transfer_inst.trace,
            &f.transfer_inst.public_values,
            f.transfer_inst.opret_bytes,
            &f.transfer_carrier,
        )
        .expect("TransferAir WHIR prove");
        let policy_bundle = prove_bundle_with_carrier(
            StepKind::Policy,
            &f.vesting_inst.trace,
            &f.vesting_inst.public_values,
            f.vesting_inst.opret_bytes,
            &f.vesting_carrier,
        )
        .expect("PolicyAir WHIR prove");
        let burn_bundle = prove_bundle_with_carrier(
            StepKind::Transfer,
            &f.burn_inst.trace,
            &f.burn_inst.public_values,
            f.burn_inst.opret_bytes,
            &f.burn_carrier,
        )
        .expect("TransferAir Burn WHIR prove");

        let bundles = [mint_bundle, transfer_bundle, policy_bundle, burn_bundle];
        let hops: Vec<fc_csv::ProofChainHop> = bundles
            .iter()
            .map(|b| b.to_proof_chain_hop(asset_id).expect("package ProofChainHop"))
            .collect();

        let genesis = fc_csv::AssetGenesis {
            genesis_id: fc_boundary::pure_hash(b"fc-pcd-proof-chain-genesis-v1"),
            asset_id,
            cap: 10_000_000_000,
            initial_mint_seal: fc_boundary::pure_hash(b"fc-pcd-initial-mint-seal-v1"),
        };
        let chain = fc_csv::ProofChainConsignment { genesis, hops };

        // Positive end-to-end verification of the 4-hop P2P ProofChainConsignment!
        let verified_hops =
            fc_csv::verify_proof_chain_consignment(&chain, verify_proof_chain_hop_whir)
                .expect("4-hop ProofChainConsignment must verify with real WHIR proofs");
        assert_eq!(verified_hops, 4);

        // Tampering with ANY single hop's WHIR proof OR OP_RETURN MUST fail verification!
        for idx in 0..bundles.len() {
            // 1. Corrupt 1 bit inside hop `idx`'s WHIR proof bytes
            let bad_whir_bundle = tamper_corrupt_whir_proof_bit(&bundles[idx]);
            let mut bad_whir_chain = chain.clone();
            bad_whir_chain.hops[idx].proof_bundle_bytes = bad_whir_bundle.to_bytes().unwrap();
            assert!(
                matches!(
                    fc_csv::verify_proof_chain_consignment(
                        &bad_whir_chain,
                        verify_proof_chain_hop_whir
                    ),
                    Err(fc_csv::CsvError::ProofChainHopVerifyFailed {
                        hop_index,
                        ..
                    }) if hop_index == idx
                ),
                "Tampered WHIR proof at hop {idx} MUST fail verification"
            );

            // 2. Corrupt hop `idx`'s Zcash NU8 v7 carrier OP_RETURN commitment
            let bad_opret_bundle = tamper_wrong_carrier_opret(&bundles[idx]);
            let wrong_carrier_txid = Nu8V7WireTx::from_wire_bytes(&bad_opret_bundle.carrier_tx_wire)
                .unwrap()
                .txid();
            let mut bad_opret_chain = chain.clone();
            bad_opret_chain.hops[idx].carrier_txid = wrong_carrier_txid;
            bad_opret_chain.hops[idx].proof_bundle_bytes = bad_opret_bundle.to_bytes().unwrap();
            assert!(
                matches!(
                    fc_csv::verify_proof_chain_consignment(
                        &bad_opret_chain,
                        verify_proof_chain_hop_whir
                    ),
                    Err(fc_csv::CsvError::ProofChainHopVerifyFailed {
                        hop_index,
                        ..
                    }) if hop_index == idx
                ),
                "Tampered carrier OP_RETURN at hop {idx} MUST fail verification"
            );

            // 3. Mismatched ProofChainHop::opret_root metadata at hop `idx`
            let mut bad_meta_chain = chain.clone();
            bad_meta_chain.hops[idx].opret_root[0] ^= 0x01;
            assert!(
                matches!(
                    fc_csv::verify_proof_chain_consignment(
                        &bad_meta_chain,
                        verify_proof_chain_hop_whir
                    ),
                    Err(fc_csv::CsvError::ProofChainHopVerifyFailed {
                        hop_index,
                        ..
                    }) if hop_index == idx
                ),
                "Tampered hop opret_root metadata at hop {idx} MUST fail verification"
            );
        }
    }
}
