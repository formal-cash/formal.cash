//! KoalaBear 31-bit prime field (`P = 2^31 - 2^24 + 1 = 2_130_706_433 = 0x7f00_0001`),
//! matching `fc_boundary::KOALABEAR_P` and Plonky3 `0.9.0-rc.2` (`p3-koala-bear`).

use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use fc_boundary::{Hash32, KOALABEAR_P, KoalaRoot, pack_koala_root, unpack_koala_root};

/// KoalaBear prime modulus `P = 2^31 - 2^24 + 1 = 2_130_706_433`.
pub const P: u32 = KOALABEAR_P;
/// KoalaBear prime modulus as `u64`.
pub const P_U64: u64 = P as u64;

/// Element of the KoalaBear prime field $\mathbb{F}_P$.
/// Invariant: `self.0 < P`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Kb(u32);

impl Kb {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
    pub const TWO: Self = Self(2);
    pub const THREE: Self = Self(3);
    pub const FOUR: Self = Self(4);

    /// Construct a canonical KoalaBear element from `u32` (reduces mod `P`).
    #[inline]
    pub const fn new(v: u32) -> Self {
        Self(v % P)
    }

    /// Construct a canonical KoalaBear element from `u64` (reduces mod `P`).
    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self((v % P_U64) as u32)
    }

    /// Construct a canonical KoalaBear element from a signed `i64`.
    #[inline]
    pub const fn from_i64(v: i64) -> Self {
        let p = P as i64;
        let m = ((v % p) + p) % p;
        Self(m as u32)
    }

    /// Construct from a value already known to be `< P`.
    #[inline]
    pub const fn from_canonical_u32(v: u32) -> Self {
        debug_assert!(v < P);
        Self(v)
    }

    /// Return the canonical `u32` representative in `[0, P)`.
    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }

    /// Return `true` iff this element is `0`.
    #[inline]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn add_const(self, rhs: Self) -> Self {
        let s = (self.0 as u64) + (rhs.0 as u64);
        Self(if s >= P_U64 {
            (s - P_U64) as u32
        } else {
            s as u32
        })
    }

    #[inline]
    pub const fn sub_const(self, rhs: Self) -> Self {
        let a = self.0 as u64;
        let b = rhs.0 as u64;
        Self(if a >= b {
            (a - b) as u32
        } else {
            (a + P_U64 - b) as u32
        })
    }

    #[inline]
    pub const fn neg_const(self) -> Self {
        if self.0 == 0 {
            Self::ZERO
        } else {
            Self(P - self.0)
        }
    }

    #[inline]
    pub const fn mul_const(self, rhs: Self) -> Self {
        let prod = (self.0 as u64) * (rhs.0 as u64);
        Self((prod % P_U64) as u32)
    }

    #[inline]
    pub const fn double(self) -> Self {
        self.add_const(self)
    }

    #[inline]
    pub const fn square(self) -> Self {
        self.mul_const(self)
    }

    /// KoalaBear Poseidon2 S-box `x^3` (`gcd(3, P - 1) = 1`).
    #[inline]
    pub const fn cube(self) -> Self {
        self.square().mul_const(self)
    }

    /// Exponentiation by squaring `self^exp`.
    pub const fn pow(mut self, mut exp: u32) -> Self {
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul_const(self);
            }
            self = self.mul_const(self);
            exp >>= 1;
        }
        acc
    }

    /// Multiplicative inverse in $\mathbb{F}_P$, returning `None` for `0`.
    #[inline]
    pub const fn inv(self) -> Option<Self> {
        if self.0 == 0 {
            None
        } else {
            Some(self.pow(P - 2))
        }
    }

    /// Multiplicative inverse, returning `0` for `0` (standard `IsZero` witness helper).
    #[inline]
    pub const fn inv_or_zero(self) -> Self {
        match self.inv() {
            Some(v) => v,
            None => Self::ZERO,
        }
    }

    /// Exact field element for `1 / 2^k (mod P)`.
    pub const fn inv_two_pow(k: u32) -> Self {
        let inv2 = Self((P + 1) / 2);
        inv2.pow(k)
    }
}

impl Add for Kb {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}

impl AddAssign for Kb {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        *self = self.add_const(rhs);
    }
}

impl Sub for Kb {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}

impl SubAssign for Kb {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        *self = self.sub_const(rhs);
    }
}

impl Mul for Kb {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.mul_const(rhs)
    }
}

impl MulAssign for Kb {
    #[inline]
    fn mul_assign(&mut self, rhs: Self) {
        *self = self.mul_const(rhs);
    }
}

impl Neg for Kb {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        self.neg_const()
    }
}

// ============================================================================
// Limb & OP_RETURN Packing Helpers
// ============================================================================

/// Decompose a `u64` into 4 canonical 16-bit little-endian KoalaBear limbs.
#[inline]
pub const fn u64_to_u16_limbs(v: u64) -> [Kb; 4] {
    [
        Kb::from_canonical_u32((v & 0xffff) as u32),
        Kb::from_canonical_u32(((v >> 16) & 0xffff) as u32),
        Kb::from_canonical_u32(((v >> 32) & 0xffff) as u32),
        Kb::from_canonical_u32(((v >> 48) & 0xffff) as u32),
    ]
}

/// Recompose 4 canonical 16-bit limbs back to `u64`, returning `None` if any limb >= 2^16.
#[inline]
pub fn u16_limbs_to_u64(limbs: &[Kb; 4]) -> Option<u64> {
    let mut acc: u64 = 0;
    for (i, &limb) in limbs.iter().enumerate() {
        let v = limb.as_u32();
        if v >= 65_536 {
            return None;
        }
        acc |= (v as u64) << (16 * i);
    }
    Some(acc)
}

/// Decompose a `u32` into 2 canonical 16-bit little-endian KoalaBear limbs.
#[inline]
pub const fn u32_to_u16_limbs(v: u32) -> [Kb; 2] {
    [
        Kb::from_canonical_u32(v & 0xffff),
        Kb::from_canonical_u32((v >> 16) & 0xffff),
    ]
}

/// Decompose a `u64` into 8 canonical 8-bit little-endian KoalaBear limbs.
#[inline]
pub const fn u64_to_u8_limbs(v: u64) -> [Kb; 8] {
    [
        Kb::from_canonical_u32((v & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 8) & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 16) & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 24) & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 32) & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 40) & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 48) & 0xff) as u32),
        Kb::from_canonical_u32(((v >> 56) & 0xff) as u32),
    ]
}

/// Pack an 8-limb KoalaBear Poseidon2 digest directly into an opaque 32-byte Zcash `OP_RETURN`
/// using `fc_boundary::pack_koala_root`.
pub fn digest_to_opret_bytes(digest: [Kb; 8]) -> Hash32 {
    let root = KoalaRoot {
        limbs: [
            digest[0].as_u32(),
            digest[1].as_u32(),
            digest[2].as_u32(),
            digest[3].as_u32(),
            digest[4].as_u32(),
            digest[5].as_u32(),
            digest[6].as_u32(),
            digest[7].as_u32(),
        ],
    };
    pack_koala_root(&root).expect("Kb limbs are strictly canonical (< KOALABEAR_P)")
}

/// Unpack an opaque 32-byte Zcash `OP_RETURN` back into 8 canonical KoalaBear limbs
/// using `fc_boundary::unpack_koala_root`.
pub fn opret_bytes_to_digest(bytes: &Hash32) -> Option<[Kb; 8]> {
    let root = unpack_koala_root(bytes)?;
    Some([
        Kb::from_canonical_u32(root.limbs[0]),
        Kb::from_canonical_u32(root.limbs[1]),
        Kb::from_canonical_u32(root.limbs[2]),
        Kb::from_canonical_u32(root.limbs[3]),
        Kb::from_canonical_u32(root.limbs[4]),
        Kb::from_canonical_u32(root.limbs[5]),
        Kb::from_canonical_u32(root.limbs[6]),
        Kb::from_canonical_u32(root.limbs[7]),
    ])
}

/// Deterministically map arbitrary 32 bytes into 8 canonical KoalaBear limbs
/// (each limb takes 30 bits via reduction mod `P` for test fixtures / domain inputs).
pub fn bytes32_to_digest_lossy(bytes: &Hash32) -> [Kb; 8] {
    let mut out = [Kb::ZERO; 8];
    for i in 0..8 {
        let base = i * 4;
        let raw = u32::from_le_bytes([
            bytes[base],
            bytes[base + 1],
            bytes[base + 2],
            bytes[base + 3],
        ]);
        out[i] = Kb::new(raw);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn field_axioms_and_inverses() {
        assert_eq!(P, 2_130_706_433);
        assert_eq!(Kb::new(P), Kb::ZERO);
        assert_eq!(Kb::new(P - 1) + Kb::ONE, Kb::ZERO);
        assert_eq!(Kb::ZERO - Kb::ONE, Kb::new(P - 1));
        assert_eq!(Kb::ZERO.inv(), None);

        for &x in &[1u32, 2, 3, 7, 65_536, 123_456_789, P - 1] {
            let a = Kb::new(x);
            let inv = a.inv().unwrap();
            assert_eq!(a * inv, Kb::ONE);
            assert_eq!(a.cube(), a * a * a);
        }

        assert_eq!(Kb::inv_two_pow(1) * Kb::TWO, Kb::ONE);
        assert_eq!(Kb::inv_two_pow(8) * Kb::new(256), Kb::ONE);
        assert_eq!(Kb::inv_two_pow(24) * Kb::new(1 << 24), Kb::ONE);
    }

    #[test]
    fn opret_pack_unpack_roundtrip() {
        let digest = [
            Kb::new(0),
            Kb::new(1),
            Kb::new(42),
            Kb::new(65_535),
            Kb::new(1_000_000),
            Kb::new(P - 1),
            Kb::new(0x1234_5678),
            Kb::new(0x7eff_ffff),
        ];
        let bytes = digest_to_opret_bytes(digest);
        let unpacked = opret_bytes_to_digest(&bytes).expect("canonical");
        assert_eq!(unpacked, digest);

        // Non-canonical top-bit-set byte array must be rejected.
        let mut bad = bytes;
        bad[3] |= 0x80;
        assert!(opret_bytes_to_digest(&bad).is_none());
    }

    #[test]
    fn u64_limb_roundtrip() {
        for &v in &[0u64, 1, 65_535, 65_536, P_U64, u64::MAX] {
            let limbs = u64_to_u16_limbs(v);
            assert_eq!(u16_limbs_to_u64(&limbs), Some(v));
        }
    }
}
