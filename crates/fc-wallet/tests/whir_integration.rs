//! Full Plonky3 + 120-bit KoalaBear Poseidon2-16 WHIR integration tests for `fc-wallet`:
//! exercises the exact C-ABI mobile FFI entrypoints (`fc_verify_bundle`, `fc_verify_folded_bundle`)
//! on real single-hop and recursive folded WHIR proofs, plus the end-to-end `run_full_lifecycle_demo`.

use fc_pcd::{
    build_and_prove_linear_chain, prove_sample_bundle, tamper_corrupt_whir_proof_bit,
    tamper_folded_corrupt_proof, tamper_folded_legacy_ecdsa_carrier, tamper_legacy_ecdsa_carrier,
};
use fc_wallet::ffi::{
    FC_FFI_ERR_INVALID, FC_FFI_OK, fc_verify_bundle, fc_verify_folded_bundle,
};
use fc_wallet::run_full_lifecycle_demo;

#[test]
fn c_abi_ffi_verifies_real_whir_single_and_folded_bundles_and_demo_succeeds() {
    // 1. Single-hop MintAir ProofBundle across C-ABI `fc_verify_bundle`
    let mint = prove_sample_bundle("mint").expect("prove sample mint bundle");
    let mint_bytes = mint.to_bytes().unwrap();
    let rc_ok = unsafe { fc_verify_bundle(mint_bytes.as_ptr(), mint_bytes.len()) };
    assert_eq!(rc_ok, FC_FFI_OK);

    for bad in [
        tamper_corrupt_whir_proof_bit(&mint),
        tamper_legacy_ecdsa_carrier(&mint),
    ] {
        let bad_bytes = bad.to_bytes().unwrap();
        let rc_bad = unsafe { fc_verify_bundle(bad_bytes.as_ptr(), bad_bytes.len()) };
        assert_eq!(rc_bad, FC_FFI_ERR_INVALID);
    }

    // 2. Recursive 2-hop FoldedPcdBundle across C-ABI `fc_verify_folded_bundle`
    let (folded, _) = build_and_prove_linear_chain(2).expect("2-hop folded chain");
    let folded_bytes = folded.to_bytes().unwrap();
    let mut depth: u64 = 0;
    let mut minted: u64 = 0;
    let mut burned: u64 = 0;
    let rc_fold = unsafe {
        fc_verify_folded_bundle(
            folded_bytes.as_ptr(),
            folded_bytes.len(),
            &mut depth,
            &mut minted,
            &mut burned,
        )
    };
    assert_eq!(rc_fold, FC_FFI_OK);
    assert_eq!(depth, 2);
    assert_eq!(minted, 50_000_000_000);
    assert_eq!(burned, 100_000_000);

    for bad_fold in [
        tamper_folded_corrupt_proof(&folded),
        tamper_folded_legacy_ecdsa_carrier(&folded),
    ] {
        let bad_bytes = bad_fold.to_bytes().unwrap();
        let rc_bad = unsafe {
            fc_verify_folded_bundle(
                bad_bytes.as_ptr(),
                bad_bytes.len(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
            )
        };
        assert_eq!(rc_bad, FC_FFI_ERR_INVALID);
    }

    // 3. Full end-to-end wallet lifecycle + encrypted backup recovery demo
    let rep = run_full_lifecycle_demo().expect("full lifecycle demo must pass");
    assert!(rep.quarantined_plain_spend_blocked);
    assert_eq!(rep.total_minted, 10_000_000_000);
    assert_eq!(rep.total_burned, 2_500_000_000);
    assert_eq!(
        rep.active_liquid_balance + rep.active_locked_vesting_balance + rep.total_burned,
        rep.total_minted
    );
    assert_eq!(rep.step_bundles_verified, 5);
    assert_eq!(rep.folded_dag_depth, 4);
    assert!(rep.proven_security_bits >= 120.0);
}
