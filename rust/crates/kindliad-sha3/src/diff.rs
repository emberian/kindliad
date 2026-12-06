//! Exact ASERT difficulty math and 256-bit cumulative work matching `Kindliad/Chain/Difficulty.lean`
//! (`SpecMode::Kindliad`) and `clang/block.c` (`SpecMode::KindeliaC`).

use core::cmp::Ordering;

use crate::{hash_numb, Hash, SpecMode};

/// Little-endian 256-bit unsigned integer (`0[0]` is least-significant 64-bit limb).
///
/// Matches `Hash.toNatLE` in `Kindliad/Bytes.lean` (`limb 0 + limb 1 * 2^64 + limb 2 * 2^128 + limb 3 * 2^192`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct U256(pub [u64; 4]);

impl U256 {
    pub const ZERO: Self = Self([0, 0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0, 0]);
    pub const MAX: Self = Self([u64::MAX, u64::MAX, u64::MAX, u64::MAX]);

    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self([v, 0, 0, 0])
    }

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self([v as u64, (v >> 64) as u64, 0, 0])
    }

    /// Interpret a 32-byte `Hash` as a little-endian 256-bit integer (`Hash.toNatLE`).
    #[inline]
    pub fn from_hash_le(h: Hash) -> Self {
        Self([
            hash_numb(h, 0),
            hash_numb(h, 1),
            hash_numb(h, 2),
            hash_numb(h, 3),
        ])
    }

    /// Low 128 bits (`mod 2^128`), matching `clang/chain.c` `u128` truncation.
    #[inline]
    pub const fn as_u128_wrapping(self) -> u128 {
        (self.0[0] as u128) | ((self.0[1] as u128) << 64)
    }

    /// Saturating conversion to `u128`.
    #[inline]
    pub const fn to_u128_saturating(self) -> u128 {
        if self.0[2] != 0 || self.0[3] != 0 {
            u128::MAX
        } else {
            self.as_u128_wrapping()
        }
    }

    /// Checked 256-bit addition.
    #[inline]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        if carry != 0 {
            None
        } else {
            Some(Self(out))
        }
    }

    /// Wrapping 256-bit addition (`mod 2^256`).
    #[inline]
    pub fn wrapping_add(self, rhs: Self) -> Self {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let sum = (self.0[i] as u128) + (rhs.0[i] as u128) + carry;
            out[i] = sum as u64;
            carry = sum >> 64;
        }
        Self(out)
    }

    /// Saturating 256-bit addition.
    #[inline]
    pub fn saturating_add(self, rhs: Self) -> Self {
        self.checked_add(rhs).unwrap_or(Self::MAX)
    }

    /// Shift `mant` (`<= 2047 < 2^11`) left by `shift` bits, saturating at `U256::MAX` if `>= 2^256`.
    #[inline]
    pub fn shl_mantissa(mant: u64, shift: u32) -> Self {
        if shift >= 256 {
            return if mant == 0 { Self::ZERO } else { Self::MAX };
        }
        let word_shift = (shift / 64) as usize;
        let bit_shift = shift % 64;
        let mut out = [0u64; 4];
        let lo = mant << bit_shift;
        let hi = if bit_shift == 0 {
            0
        } else {
            mant >> (64 - bit_shift)
        };
        out[word_shift] = lo;
        if hi != 0 {
            if word_shift + 1 < 4 {
                out[word_shift + 1] = hi;
            } else {
                return Self::MAX;
            }
        }
        Self(out)
    }
}

impl PartialOrd for U256 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for U256 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        for i in (0..4).rev() {
            match self.0[i].cmp(&other.0[i]) {
                Ordering::Equal => continue,
                ord => return ord,
            }
        }
        Ordering::Equal
    }
}

impl From<u64> for U256 {
    #[inline]
    fn from(v: u64) -> Self {
        Self::from_u64(v)
    }
}

impl From<u128> for U256 {
    #[inline]
    fn from(v: u128) -> Self {
        Self::from_u128(v)
    }
}

/// Difficulty representation: `difficulty = max(1, floor(mant * 2^expo))`, where `mant in 1024..=2047`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Diff {
    pub mant: u64,
    pub expo: i128,
}

/// Difficulty of the block at `height` whose parent's timestamp is `parent_time`
/// (for height 0, `parent_time = start`), on network `(start, level)` under [`SpecMode::Kindliad`].
#[inline]
pub fn diff_at(start: u64, level: u32, height: u64, parent_time: u64) -> Diff {
    diff_at_with_mode(start, level, height, parent_time, SpecMode::Kindliad)
}

/// Mode-aware ASERT difficulty calculation:
/// - [`SpecMode::Kindliad`]: exact `i128` `x = height - (parent_time - start)` with zero `i64`
///   wraparound (`Kindliad/Chain/Difficulty.lean` `asertDiff`).
/// - [`SpecMode::KindeliaC`]: signed `i64` `x` wrapping arithmetic matching `clang/block.c` `diff_at`.
#[inline]
pub fn diff_at_with_mode(
    start: u64,
    level: u32,
    height: u64,
    parent_time: u64,
    mode: SpecMode,
) -> Diff {
    match mode {
        SpecMode::Kindliad | SpecMode::Rollup => {
            let x: i128 = (height as i128) - ((parent_time as i128) - (start as i128));
            let q = x.div_euclid(1024);
            let r = x.rem_euclid(1024);
            Diff {
                mant: (1024 + r) as u64,
                expo: (level as i128) + q - 10,
            }
        }
        SpecMode::KindeliaC => {
            let x = (height as i64).wrapping_sub((parent_time as i64).wrapping_sub(start as i64));
            let q = x.div_euclid(1024);
            let r = x.rem_euclid(1024);
            Diff {
                mant: (1024 + r) as u64,
                expo: ((level as i64).wrapping_add(q).wrapping_sub(10)) as i128,
            }
        }
    }
}

/// Exact unclamped 256-bit ASERT difficulty work (`SpecMode::Kindliad`, `asertOfX` in Lean).
///
/// Never clamps at `2^127`; exact for all difficulties `< 2^256` (`expo <= 245`).
#[inline]
pub fn diff_work_u256(d: Diff) -> U256 {
    if d.expo >= 0 {
        if d.expo >= 256 {
            U256::MAX
        } else {
            U256::shl_mantissa(d.mant, d.expo as u32)
        }
    } else {
        let shift = -d.expo;
        let n = if shift < 64 {
            d.mant >> (shift as u32)
        } else {
            0
        };
        U256::from_u64(if n != 0 { n } else { 1 })
    }
}

/// `clang/block.c` `diff_work`: difficulty clamped to `[1, 2^127]` in `u128`.
#[inline]
pub fn diff_work_c(d: Diff) -> u128 {
    if d.expo >= 0 {
        if d.expo > 116 {
            1u128 << 127
        } else {
            (d.mant as u128) << (d.expo as u32)
        }
    } else {
        let shift = -d.expo;
        let n = if shift < 64 {
            d.mant >> (shift as u32)
        } else {
            0
        };
        if n != 0 {
            n as u128
        } else {
            1
        }
    }
}

/// Difficulty as a `u128` work value (clamped to `[1, 2^127]`, matching `block.c` `diff_work`).
///
/// For wide unclamped 256-bit consensus work in [`SpecMode::Kindliad`], use [`diff_work_u256`]
/// or [`diff_work_with_mode`].
#[inline]
pub fn diff_work(d: Diff) -> u128 {
    diff_work_c(d)
}

/// Mode-aware per-block work contribution as a [`U256`].
#[inline]
pub fn diff_work_with_mode(d: Diff, mode: SpecMode) -> U256 {
    match mode {
        SpecMode::Kindliad | SpecMode::Rollup => diff_work_u256(d),
        SpecMode::KindeliaC => U256::from_u128(diff_work_c(d)),
    }
}

/// Accumulate a child block's work onto `prev_work` according to `mode`:
/// - [`SpecMode::Kindliad`]: wide unclamped 256-bit addition (`U256`, zero `2^127` clamp and zero `u128` wraparound).
/// - [`SpecMode::KindeliaC`]: `u128` wrapping addition of `2^127`-clamped work (`clang/chain.c:454`).
#[inline]
pub fn accumulate_work(prev_work: U256, d: Diff, mode: SpecMode) -> U256 {
    match mode {
        SpecMode::Kindliad | SpecMode::Rollup => prev_work.saturating_add(diff_work_u256(d)),
        SpecMode::KindeliaC => {
            let sum_u128 = prev_work.as_u128_wrapping().wrapping_add(diff_work_c(d));
            U256::from_u128(sum_u128)
        }
    }
}

/// Exact integer check: whether `hash.toNatLE * difficulty < 2^256`.
#[inline]
pub fn diff_meets(d: Diff, hash: Hash) -> bool {
    let mult: u64 = if d.expo >= 0 {
        d.mant
    } else {
        diff_work_c(d) as u64
    };
    let bits: i128 = if d.expo >= 0 { 256 - d.expo } else { 256 };

    let mut limb = [0u64; 5];
    let mut carry: u128 = 0;
    for i in 0..4 {
        carry += (hash_numb(hash, i) as u128) * (mult as u128);
        limb[i] = carry as u64;
        carry >>= 64;
    }
    limb[4] = carry as u64;

    for i in 0..5i128 {
        let low = 64 * i;
        let over = if bits <= low {
            limb[i as usize]
        } else if bits >= low + 64 {
            0
        } else {
            limb[i as usize] >> ((bits - low) as u32)
        };
        if over != 0 {
            return false;
        }
    }
    true
}

/// Conservative upper bound on the most-significant 64-bit limb (`hash_numb(h, 3)`)
/// for any hash satisfying `diff_meets(d, h)`.
///
/// Used as a 1-instruction pre-filter inside SIMD PoW scanning; every passing
/// candidate is still verified with exact [`diff_meets`].
#[inline]
pub fn diff_limb3_upper_bound(d: Diff) -> u64 {
    let mult: u128 = if d.expo >= 0 {
        d.mant as u128
    } else {
        diff_work_c(d)
    };
    let bits: i128 = if d.expo >= 0 { 256 - d.expo } else { 256 };
    if bits <= 192 {
        return 0;
    }
    // We need limb[3] * mult < 2^(bits - 192).
    // Since bits <= 256, shift = (bits - 192) in 1..=64.
    let shift = (bits - 192) as u32;
    let bound_num: u128 = 1u128 << shift;
    // Max possible limb3 is floor((bound_num - 1) / mult).
    let max_l3 = (bound_num - 1) / mult;
    if max_l3 >= u64::MAX as u128 {
        u64::MAX
    } else {
        max_l3 as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn d5_wide_u256_unclamped_work_vs_kindelia_c_u128_clamp_and_wrap() {
        assert_eq!(SpecMode::default(), SpecMode::Kindliad);

        let start = 1_700_000_000u64;
        // At level = 127, height = 0, parent_time = start:
        // mant = 1024, expo = 127 - 10 = 117 => exact difficulty = 1024 * 2^117 = 2^127.
        let d0 = diff_at(start, 127, 0, start);
        let d1 = diff_at(start, 127, 1, start + 1);
        assert_eq!(d0.mant, 1024);
        assert_eq!(d0.expo, 117);
        assert_eq!(d1, d0);

        // SpecMode::Kindliad: w(1) = 2^127, w(2) = 2^128 > w(1) (strictly increases!).
        let w1_k = accumulate_work(U256::ZERO, d0, SpecMode::Kindliad);
        let w2_k = accumulate_work(w1_k, d1, SpecMode::Kindliad);
        assert_eq!(w1_k, U256([0, 1u64 << 63, 0, 0]));
        assert_eq!(w2_k, U256([0, 0, 1, 0]));
        assert!(w2_k > w1_k, "Kindliad 256-bit cumulative work must strictly increase");

        // SpecMode::KindeliaC: w(1) = 2^127, w(2) = (2^127 + 2^127) mod 2^128 == 0!
        let w1_c = accumulate_work(U256::ZERO, d0, SpecMode::KindeliaC);
        let w2_c = accumulate_work(w1_c, d1, SpecMode::KindeliaC);
        assert_eq!(w1_c, U256::from_u128(1u128 << 127));
        assert_eq!(w2_c, U256::ZERO, "KindeliaC u128 cumulative work wraps to 0 at 2 * 2^127");
        assert!(w2_c < w1_c);

        // Above 2^127 (e.g. level = 130 => difficulty = 2^130):
        // Kindliad represents 2^130 and 2^131 exactly without clamping, while KindeliaC stalls at 2^127.
        let d_high = diff_at(start, 130, 0, start);
        assert_eq!(diff_work_with_mode(d_high, SpecMode::Kindliad), U256([0, 0, 4, 0]));
        assert_eq!(
            diff_work_with_mode(d_high, SpecMode::KindeliaC),
            U256::from_u128(1u128 << 127)
        );
        let wh1 = accumulate_work(U256::ZERO, d_high, SpecMode::Kindliad);
        let wh2 = accumulate_work(wh1, d_high, SpecMode::Kindliad);
        assert_eq!(wh2, U256([0, 0, 8, 0]));
        assert!(wh2 > wh1);

        // Adversarial extreme parent_time (>= 2^63) where signed i64 wraps in KindeliaC but i128 stays monotone in Kindliad:
        let far_future = start + (1u64 << 63) + 5000;
        let d_k = diff_at_with_mode(start, 21, 1, far_future, SpecMode::Kindliad);
        let d_c = diff_at_with_mode(start, 21, 1, far_future, SpecMode::KindeliaC);
        assert!(d_k.expo < 0, "far-future parent_time must reduce difficulty in Kindliad");
        assert_eq!(diff_work_u256(d_k), U256::ONE);
        assert!(d_c.expo > 1_000_000, "signed i64 wraps negative delta into huge positive exponent in C");
    }

    #[test]
    fn u256_le_ordering_matches_hash_to_nat_le() {
        let mut h_small = [0u8; 32];
        let mut h_large = [0u8; 32];
        // h_small has 0xFF at byte 0 (LSB), 0x00 at byte 31 (MSB) => value = 255
        h_small[0] = 0xFF;
        // h_large has 0x00 at byte 0 (LSB), 0x01 at byte 31 (MSB) => value = 2^248
        h_large[31] = 0x01;
        assert!(
            U256::from_hash_le(h_small) < U256::from_hash_le(h_large),
            "LE 256-bit order must weight byte 31 above byte 0"
        );
    }
}
