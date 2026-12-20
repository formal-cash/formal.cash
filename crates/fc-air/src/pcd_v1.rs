//! Arithmetic layout for the restricted PCD v1 monetary relation.
//! Amounts occupy eight little-endian byte limbs. The surrounding relation
//! range-checks the limbs and proves the note and settlement encodings.

pub const AMOUNT_BYTES: usize = 8;
pub const RADIX: u32 = 256;

/// Checked two-to-one addition, reusable by the circuit and the fixture witness builder.
pub fn addition_carries(
    left: [u8; AMOUNT_BYTES],
    right: [u8; AMOUNT_BYTES],
) -> Option<[bool; AMOUNT_BYTES]> {
    let mut carry = false;
    let carries = std::array::from_fn(|i| {
        carry = u32::from(left[i]) + u32::from(right[i]) + u32::from(carry) >= RADIX;
        carry
    });
    (!carry).then_some(carries)
}

/// Coefficients of the integer identity enforced at each addition limb:
/// `left + right + carry_in = result + 256 * carry_out`.
pub const fn addition_limb(
    left: u32,
    right: u32,
    result: u32,
    carry_in: bool,
    carry_out: bool,
) -> bool {
    left < RADIX
        && right < RADIX
        && result < RADIX
        && left + right + carry_in as u32 == result + RADIX * carry_out as u32
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pcd_v1_byte_carries_preserve_full_width_amounts() {
        let left = u64::MAX - 1;
        let right = 1u64;
        let carries = addition_carries(left.to_le_bytes(), right.to_le_bytes()).unwrap();
        for i in 0..AMOUNT_BYTES {
            assert!(addition_limb(
                u32::from(left.to_le_bytes()[i]),
                u32::from(right.to_le_bytes()[i]),
                255,
                i > 0 && carries[i - 1],
                carries[i],
            ));
        }
        assert_eq!(
            addition_carries(u64::MAX.to_le_bytes(), right.to_le_bytes()),
            None
        );
    }
}
