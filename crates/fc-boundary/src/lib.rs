#![no_std]

//! Pure `no_std` Aeneas-friendly boundary codec & parser stubs (Phase 0).

/// Placeholder Phase 0 helper verifying a fixed 32-byte `OP_RETURN` slice length.
pub fn is_valid_opret_len(bytes: &[u8]) -> bool {
    bytes.len() == 32
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phase0_opret_len_check() {
        assert!(is_valid_opret_len(&[0u8; 32]));
        assert!(!is_valid_opret_len(&[0u8; 31]));
    }
}
