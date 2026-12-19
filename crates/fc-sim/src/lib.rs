//! Zero-proving AIR witness & constraint simulator stubs (Phase 0).

/// Placeholder Phase 0 constraint check stub.
pub fn run_check_constraints_stub() -> usize {
    0
}

/// Placeholder Phase 0 witness-mutation fuzz stub.
pub fn run_fuzz_stub() -> usize {
    0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase0_sim_stubs() {
        assert_eq!(run_check_constraints_stub(), 0);
        assert_eq!(run_fuzz_stub(), 0);
    }
}
