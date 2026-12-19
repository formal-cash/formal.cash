//! Consignment DAG, rolling mint seal, and ZIP 333 quarantine stubs (Phase 0).

/// Placeholder Phase 0 check delegating to `fc-boundary`.
pub fn verify_carrier_opret_stub(opret: &[u8]) -> bool {
    fc_boundary::is_valid_opret_len(opret)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase0_csv_boundary_smoke() {
        assert!(verify_carrier_opret_stub(&[1u8; 32]));
        assert!(!verify_carrier_opret_stub(&[1u8; 16]));
    }
}
