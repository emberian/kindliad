//! `x86_64` runtime-dispatched AVX-512 (8-way `vpternlogq` + `vprolq` in `zmm0..zmm31`) and
//! AVX2 (4-way `__m256i`) Keccak-f[1600], sparse-Round-0 / trimmed-Round-23 WOTS chaining,
//! 32-part key derivation, and precomputed-invariant PoW kernels.

#![cfg(target_arch = "x86_64")]

use core::arch::x86_64::{
    __m256i, _mm256_add_epi64, _mm256_andnot_si256, _mm256_castsi256_pd, _mm256_cmpgt_epi64,
    _mm256_loadu_si256, _mm256_movemask_pd, _mm256_or_si256, _mm256_set1_epi64x,
    _mm256_set_epi64x, _mm256_slli_epi64, _mm256_srli_epi64, _mm256_storeu_si256,
    _mm256_xor_si256,
};

use crate::scalar::{PowPrecomp, KECCAK_RC};

#[inline]
pub fn has_avx512() -> bool {
    std::arch::is_x86_feature_detected!("avx512f")
        && std::arch::is_x86_feature_detected!("avx512vl")
}

#[inline]
pub fn has_avx2() -> bool {
    std::arch::is_x86_feature_detected!("avx2")
}

macro_rules! rotl_avx2 {
    ($x:expr, $r:literal) => {{
        let v: __m256i = $x;
        _mm256_or_si256(
            _mm256_slli_epi64::<$r>(v),
            _mm256_srli_epi64::<{ 64 - $r }>(v),
        )
    }};
}

macro_rules! avx2_chi5 {
    ($b0:expr, $b1:expr, $b2:expr, $b3:expr, $b4:expr) => {{
        let x0 = $b0;
        let x1 = $b1;
        let x2 = $b2;
        let x3 = $b3;
        let x4 = $b4;
        (
            _mm256_xor_si256(x0, _mm256_andnot_si256(x1, x2)),
            _mm256_xor_si256(x1, _mm256_andnot_si256(x2, x3)),
            _mm256_xor_si256(x2, _mm256_andnot_si256(x3, x4)),
            _mm256_xor_si256(x3, _mm256_andnot_si256(x4, x0)),
            _mm256_xor_si256(x4, _mm256_andnot_si256(x0, x1)),
        )
    }};
}

macro_rules! avx2_round_mid {
    ($a:ident, $rc:expr) => {{
        let c0 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256($a[0], $a[5]), _mm256_xor_si256($a[10], $a[15])),
            $a[20],
        );
        let c1 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256($a[1], $a[6]), _mm256_xor_si256($a[11], $a[16])),
            $a[21],
        );
        let c2 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256($a[2], $a[7]), _mm256_xor_si256($a[12], $a[17])),
            $a[22],
        );
        let c3 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256($a[3], $a[8]), _mm256_xor_si256($a[13], $a[18])),
            $a[23],
        );
        let c4 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256($a[4], $a[9]), _mm256_xor_si256($a[14], $a[19])),
            $a[24],
        );

        let d0 = _mm256_xor_si256(c4, rotl_avx2!(c1, 1));
        let d1 = _mm256_xor_si256(c0, rotl_avx2!(c2, 1));
        let d2 = _mm256_xor_si256(c1, rotl_avx2!(c3, 1));
        let d3 = _mm256_xor_si256(c2, rotl_avx2!(c4, 1));
        let d4 = _mm256_xor_si256(c3, rotl_avx2!(c0, 1));

        let b0 = _mm256_xor_si256($a[0], d0);
        let b1 = rotl_avx2!(_mm256_xor_si256($a[6], d1), 44);
        let b2 = rotl_avx2!(_mm256_xor_si256($a[12], d2), 43);
        let b3 = rotl_avx2!(_mm256_xor_si256($a[18], d3), 21);
        let b4 = rotl_avx2!(_mm256_xor_si256($a[24], d4), 14);

        let b5 = rotl_avx2!(_mm256_xor_si256($a[3], d3), 28);
        let b6 = rotl_avx2!(_mm256_xor_si256($a[9], d4), 20);
        let b7 = rotl_avx2!(_mm256_xor_si256($a[10], d0), 3);
        let b8 = rotl_avx2!(_mm256_xor_si256($a[16], d1), 45);
        let b9 = rotl_avx2!(_mm256_xor_si256($a[22], d2), 61);

        let b10 = rotl_avx2!(_mm256_xor_si256($a[1], d1), 1);
        let b11 = rotl_avx2!(_mm256_xor_si256($a[7], d2), 6);
        let b12 = rotl_avx2!(_mm256_xor_si256($a[13], d3), 25);
        let b13 = rotl_avx2!(_mm256_xor_si256($a[19], d4), 8);
        let b14 = rotl_avx2!(_mm256_xor_si256($a[20], d0), 18);

        let b15 = rotl_avx2!(_mm256_xor_si256($a[4], d4), 27);
        let b16 = rotl_avx2!(_mm256_xor_si256($a[5], d0), 36);
        let b17 = rotl_avx2!(_mm256_xor_si256($a[11], d1), 10);
        let b18 = rotl_avx2!(_mm256_xor_si256($a[17], d2), 15);
        let b19 = rotl_avx2!(_mm256_xor_si256($a[23], d3), 56);

        let b20 = rotl_avx2!(_mm256_xor_si256($a[2], d2), 62);
        let b21 = rotl_avx2!(_mm256_xor_si256($a[8], d3), 55);
        let b22 = rotl_avx2!(_mm256_xor_si256($a[14], d4), 39);
        let b23 = rotl_avx2!(_mm256_xor_si256($a[15], d0), 41);
        let b24 = rotl_avx2!(_mm256_xor_si256($a[21], d1), 2);

        let (r0, r1, r2, r3, r4) = avx2_chi5!(b0, b1, b2, b3, b4);
        $a[0] = _mm256_xor_si256(r0, _mm256_set1_epi64x($rc as i64));
        $a[1] = r1;
        $a[2] = r2;
        $a[3] = r3;
        $a[4] = r4;

        let (r5, r6, r7, r8, r9) = avx2_chi5!(b5, b6, b7, b8, b9);
        $a[5] = r5;
        $a[6] = r6;
        $a[7] = r7;
        $a[8] = r8;
        $a[9] = r9;

        let (r10, r11, r12, r13, r14) = avx2_chi5!(b10, b11, b12, b13, b14);
        $a[10] = r10;
        $a[11] = r11;
        $a[12] = r12;
        $a[13] = r13;
        $a[14] = r14;

        let (r15, r16, r17, r18, r19) = avx2_chi5!(b15, b16, b17, b18, b19);
        $a[15] = r15;
        $a[16] = r16;
        $a[17] = r17;
        $a[18] = r18;
        $a[19] = r19;

        let (r20, r21, r22, r23, r24) = avx2_chi5!(b20, b21, b22, b23, b24);
        $a[20] = r20;
        $a[21] = r21;
        $a[22] = r22;
        $a[23] = r23;
        $a[24] = r24;
    }};
}

// ============================================================================
// 4-way AVX2 Keccak-f[1600], WOTS chaining, 32-part derivation, and PoW
// ============================================================================

/// 4-way AVX2 Keccak-f[1600] over `[[u64; 4]; 25]`.
#[target_feature(enable = "avx2")]
pub unsafe fn keccak_f1600_4x_avx2(state: &mut [[u64; 4]; 25]) {
    let mut a = [_mm256_set1_epi64x(0); 25];
    for i in 0..25 {
        a[i] = _mm256_loadu_si256(state[i].as_ptr().cast::<__m256i>());
    }
    for &rc in &KECCAK_RC {
        avx2_round_mid!(a, rc);
    }
    for i in 0..25 {
        _mm256_storeu_si256(state[i].as_mut_ptr().cast::<__m256i>(), a[i]);
    }
}

/// 4-way AVX2 `Keccak-p[1600, 12]` (`RC[12..24]`, TurboSHAKE256) over `[[u64; 4]; 25]`.
#[target_feature(enable = "avx2")]
pub unsafe fn keccak_p1600_12_4x_avx2(state: &mut [[u64; 4]; 25]) {
    let mut a = [_mm256_set1_epi64x(0); 25];
    for i in 0..25 {
        a[i] = _mm256_loadu_si256(state[i].as_ptr().cast::<__m256i>());
    }
    for &rc in &KECCAK_RC[12..] {
        avx2_round_mid!(a, rc);
    }
    for i in 0..25 {
        _mm256_storeu_si256(state[i].as_mut_ptr().cast::<__m256i>(), a[i]);
    }
}

/// Fused 4-way AVX2 32-byte SHA3-256 chain `H^steps` keeping `[a0..a3]` in `__m256i` registers
/// across iterations with sparse Round 0 (19 zero lanes skipped) and `a0..a3`-only Round 23.
#[target_feature(enable = "avx2")]
pub unsafe fn sha3_chain_4x_avx2(quad_words: &mut [[u64; 4]; 4], steps: u32) {
    if steps == 0 {
        return;
    }
    let mut w0 = _mm256_loadu_si256(quad_words[0].as_ptr().cast::<__m256i>());
    let mut w1 = _mm256_loadu_si256(quad_words[1].as_ptr().cast::<__m256i>());
    let mut w2 = _mm256_loadu_si256(quad_words[2].as_ptr().cast::<__m256i>());
    let mut w3 = _mm256_loadu_si256(quad_words[3].as_ptr().cast::<__m256i>());

    let pad06 = _mm256_set1_epi64x(0x06);
    let pad0c = _mm256_set1_epi64x(0x0c);
    let pad80 = _mm256_set1_epi64x(i64::MIN);
    let rc0 = _mm256_set1_epi64x(KECCAK_RC[0] as i64);
    let rc23 = _mm256_set1_epi64x(KECCAK_RC[23] as i64);

    let mut a = [_mm256_set1_epi64x(0); 25];

    for _ in 0..steps {
        // Sparse Round 0: c0 = w0, c1 = w1 ^ pad80, c2 = w2, c3 = w3, c4 = 0x06
        let c1 = _mm256_xor_si256(w1, pad80);
        let d0 = _mm256_xor_si256(pad06, rotl_avx2!(c1, 1));
        let d1 = _mm256_xor_si256(w0, rotl_avx2!(w2, 1));
        let d2 = _mm256_xor_si256(c1, rotl_avx2!(w3, 1));
        let d3 = _mm256_xor_si256(w2, pad0c);
        let d4 = _mm256_xor_si256(w3, rotl_avx2!(w0, 1));

        let b0 = _mm256_xor_si256(w0, d0);
        let b1 = rotl_avx2!(d1, 44);
        let b2 = rotl_avx2!(d2, 43);
        let b3 = rotl_avx2!(d3, 21);
        let b4 = rotl_avx2!(d4, 14);
        let (r0, r1, r2, r3, r4) = avx2_chi5!(b0, b1, b2, b3, b4);
        a[0] = _mm256_xor_si256(r0, rc0);
        a[1] = r1;
        a[2] = r2;
        a[3] = r3;
        a[4] = r4;

        let b5 = rotl_avx2!(_mm256_xor_si256(w3, d3), 28);
        let b6 = rotl_avx2!(d4, 20);
        let b7 = rotl_avx2!(d0, 3);
        let b8 = rotl_avx2!(_mm256_xor_si256(pad80, d1), 45);
        let b9 = rotl_avx2!(d2, 61);
        let (r5, r6, r7, r8, r9) = avx2_chi5!(b5, b6, b7, b8, b9);
        a[5] = r5;
        a[6] = r6;
        a[7] = r7;
        a[8] = r8;
        a[9] = r9;

        let b10 = rotl_avx2!(_mm256_xor_si256(w1, d1), 1);
        let b11 = rotl_avx2!(d2, 6);
        let b12 = rotl_avx2!(d3, 25);
        let b13 = rotl_avx2!(d4, 8);
        let b14 = rotl_avx2!(d0, 18);
        let (r10, r11, r12, r13, r14) = avx2_chi5!(b10, b11, b12, b13, b14);
        a[10] = r10;
        a[11] = r11;
        a[12] = r12;
        a[13] = r13;
        a[14] = r14;

        let b15 = rotl_avx2!(_mm256_xor_si256(pad06, d4), 27);
        let b16 = rotl_avx2!(d0, 36);
        let b17 = rotl_avx2!(d1, 10);
        let b18 = rotl_avx2!(d2, 15);
        let b19 = rotl_avx2!(d3, 56);
        let (r15, r16, r17, r18, r19) = avx2_chi5!(b15, b16, b17, b18, b19);
        a[15] = r15;
        a[16] = r16;
        a[17] = r17;
        a[18] = r18;
        a[19] = r19;

        let b20 = rotl_avx2!(_mm256_xor_si256(w2, d2), 62);
        let b21 = rotl_avx2!(d3, 55);
        let b22 = rotl_avx2!(d4, 39);
        let b23 = rotl_avx2!(d0, 41);
        let b24 = rotl_avx2!(d1, 2);
        let (r20, r21, r22, r23, r24) = avx2_chi5!(b20, b21, b22, b23, b24);
        a[20] = r20;
        a[21] = r21;
        a[22] = r22;
        a[23] = r23;
        a[24] = r24;

        for &rc in &KECCAK_RC[1..23] {
            avx2_round_mid!(a, rc);
        }

        // Trimmed Round 23: only w0..w3 survive!
        let c0 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[0], a[5]), _mm256_xor_si256(a[10], a[15])),
            a[20],
        );
        let c1 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[1], a[6]), _mm256_xor_si256(a[11], a[16])),
            a[21],
        );
        let c2 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[2], a[7]), _mm256_xor_si256(a[12], a[17])),
            a[22],
        );
        let c3 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[3], a[8]), _mm256_xor_si256(a[13], a[18])),
            a[23],
        );
        let c4 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[4], a[9]), _mm256_xor_si256(a[14], a[19])),
            a[24],
        );

        let d0 = _mm256_xor_si256(c4, rotl_avx2!(c1, 1));
        let d1 = _mm256_xor_si256(c0, rotl_avx2!(c2, 1));
        let d2 = _mm256_xor_si256(c1, rotl_avx2!(c3, 1));
        let d3 = _mm256_xor_si256(c2, rotl_avx2!(c4, 1));
        let d4 = _mm256_xor_si256(c3, rotl_avx2!(c0, 1));

        let b0 = _mm256_xor_si256(a[0], d0);
        let b1 = rotl_avx2!(_mm256_xor_si256(a[6], d1), 44);
        let b2 = rotl_avx2!(_mm256_xor_si256(a[12], d2), 43);
        let b3 = rotl_avx2!(_mm256_xor_si256(a[18], d3), 21);
        let b4 = rotl_avx2!(_mm256_xor_si256(a[24], d4), 14);

        w0 = _mm256_xor_si256(_mm256_xor_si256(b0, _mm256_andnot_si256(b1, b2)), rc23);
        w1 = _mm256_xor_si256(b1, _mm256_andnot_si256(b2, b3));
        w2 = _mm256_xor_si256(b2, _mm256_andnot_si256(b3, b4));
        w3 = _mm256_xor_si256(b3, _mm256_andnot_si256(b4, b0));
    }

    _mm256_storeu_si256(quad_words[0].as_mut_ptr().cast::<__m256i>(), w0);
    _mm256_storeu_si256(quad_words[1].as_mut_ptr().cast::<__m256i>(), w1);
    _mm256_storeu_si256(quad_words[2].as_mut_ptr().cast::<__m256i>(), w2);
    _mm256_storeu_si256(quad_words[3].as_mut_ptr().cast::<__m256i>(), w3);
}

/// Derive all 32 WOTS chain starting secrets `H(secret[32] || byte i)` in 8 batches of 4-way AVX2
/// using sparse Round 0 and `a0..a3`-only Round 23.
#[target_feature(enable = "avx2")]
pub unsafe fn sha3_parts_32_avx2(sw: &[u64; 4]) -> [[u64; 4]; 32] {
    let mut out = [[0u64; 4]; 32];
    let s0 = _mm256_set1_epi64x(sw[0] as i64);
    let s1 = _mm256_set1_epi64x(sw[1] as i64);
    let s2 = _mm256_set1_epi64x(sw[2] as i64);
    let s3 = _mm256_set1_epi64x(sw[3] as i64);
    let pad80 = _mm256_set1_epi64x(i64::MIN);
    let rc0 = _mm256_set1_epi64x(KECCAK_RC[0] as i64);
    let rc23 = _mm256_set1_epi64x(KECCAK_RC[23] as i64);

    let c1 = _mm256_xor_si256(s1, pad80);
    let d1 = _mm256_xor_si256(s0, rotl_avx2!(s2, 1));
    let d2 = _mm256_xor_si256(c1, rotl_avx2!(s3, 1));
    let d4 = _mm256_xor_si256(s3, rotl_avx2!(s0, 1));
    let c1_rot1 = rotl_avx2!(c1, 1);

    let mut a = [_mm256_set1_epi64x(0); 25];
    let mut buf = [[0u64; 4]; 4];

    for group in 0..8usize {
        let base = ((group * 4) as u64) | (0x06u64 << 8);
        let w4 = _mm256_set_epi64x(
            (base + 3) as i64,
            (base + 2) as i64,
            (base + 1) as i64,
            base as i64,
        );

        let d0 = _mm256_xor_si256(w4, c1_rot1);
        let d3 = _mm256_xor_si256(s2, rotl_avx2!(w4, 1));

        let b0 = _mm256_xor_si256(s0, d0);
        let b1 = rotl_avx2!(d1, 44);
        let b2 = rotl_avx2!(d2, 43);
        let b3 = rotl_avx2!(d3, 21);
        let b4 = rotl_avx2!(d4, 14);
        let (r0, r1, r2, r3, r4) = avx2_chi5!(b0, b1, b2, b3, b4);
        a[0] = _mm256_xor_si256(r0, rc0);
        a[1] = r1;
        a[2] = r2;
        a[3] = r3;
        a[4] = r4;

        let b5 = rotl_avx2!(_mm256_xor_si256(s3, d3), 28);
        let b6 = rotl_avx2!(d4, 20);
        let b7 = rotl_avx2!(d0, 3);
        let b8 = rotl_avx2!(_mm256_xor_si256(pad80, d1), 45);
        let b9 = rotl_avx2!(d2, 61);
        let (r5, r6, r7, r8, r9) = avx2_chi5!(b5, b6, b7, b8, b9);
        a[5] = r5;
        a[6] = r6;
        a[7] = r7;
        a[8] = r8;
        a[9] = r9;

        let b10 = rotl_avx2!(_mm256_xor_si256(s1, d1), 1);
        let b11 = rotl_avx2!(d2, 6);
        let b12 = rotl_avx2!(d3, 25);
        let b13 = rotl_avx2!(d4, 8);
        let b14 = rotl_avx2!(d0, 18);
        let (r10, r11, r12, r13, r14) = avx2_chi5!(b10, b11, b12, b13, b14);
        a[10] = r10;
        a[11] = r11;
        a[12] = r12;
        a[13] = r13;
        a[14] = r14;

        let b15 = rotl_avx2!(_mm256_xor_si256(w4, d4), 27);
        let b16 = rotl_avx2!(d0, 36);
        let b17 = rotl_avx2!(d1, 10);
        let b18 = rotl_avx2!(d2, 15);
        let b19 = rotl_avx2!(d3, 56);
        let (r15, r16, r17, r18, r19) = avx2_chi5!(b15, b16, b17, b18, b19);
        a[15] = r15;
        a[16] = r16;
        a[17] = r17;
        a[18] = r18;
        a[19] = r19;

        let b20 = rotl_avx2!(_mm256_xor_si256(s2, d2), 62);
        let b21 = rotl_avx2!(d3, 55);
        let b22 = rotl_avx2!(d4, 39);
        let b23 = rotl_avx2!(d0, 41);
        let b24 = rotl_avx2!(d1, 2);
        let (r20, r21, r22, r23, r24) = avx2_chi5!(b20, b21, b22, b23, b24);
        a[20] = r20;
        a[21] = r21;
        a[22] = r22;
        a[23] = r23;
        a[24] = r24;

        for &rc in &KECCAK_RC[1..23] {
            avx2_round_mid!(a, rc);
        }

        let c0_f = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[0], a[5]), _mm256_xor_si256(a[10], a[15])),
            a[20],
        );
        let c1_f = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[1], a[6]), _mm256_xor_si256(a[11], a[16])),
            a[21],
        );
        let c2_f = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[2], a[7]), _mm256_xor_si256(a[12], a[17])),
            a[22],
        );
        let c3_f = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[3], a[8]), _mm256_xor_si256(a[13], a[18])),
            a[23],
        );
        let c4_f = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[4], a[9]), _mm256_xor_si256(a[14], a[19])),
            a[24],
        );

        let d0_f = _mm256_xor_si256(c4_f, rotl_avx2!(c1_f, 1));
        let d1_f = _mm256_xor_si256(c0_f, rotl_avx2!(c2_f, 1));
        let d2_f = _mm256_xor_si256(c1_f, rotl_avx2!(c3_f, 1));
        let d3_f = _mm256_xor_si256(c2_f, rotl_avx2!(c4_f, 1));
        let d4_f = _mm256_xor_si256(c3_f, rotl_avx2!(c0_f, 1));

        let b0_f = _mm256_xor_si256(a[0], d0_f);
        let b1_f = rotl_avx2!(_mm256_xor_si256(a[6], d1_f), 44);
        let b2_f = rotl_avx2!(_mm256_xor_si256(a[12], d2_f), 43);
        let b3_f = rotl_avx2!(_mm256_xor_si256(a[18], d3_f), 21);
        let b4_f = rotl_avx2!(_mm256_xor_si256(a[24], d4_f), 14);

        let o0 = _mm256_xor_si256(_mm256_xor_si256(b0_f, _mm256_andnot_si256(b1_f, b2_f)), rc23);
        let o1 = _mm256_xor_si256(b1_f, _mm256_andnot_si256(b2_f, b3_f));
        let o2 = _mm256_xor_si256(b2_f, _mm256_andnot_si256(b3_f, b4_f));
        let o3 = _mm256_xor_si256(b3_f, _mm256_andnot_si256(b4_f, b0_f));

        _mm256_storeu_si256(buf[0].as_mut_ptr().cast::<__m256i>(), o0);
        _mm256_storeu_si256(buf[1].as_mut_ptr().cast::<__m256i>(), o1);
        _mm256_storeu_si256(buf[2].as_mut_ptr().cast::<__m256i>(), o2);
        _mm256_storeu_si256(buf[3].as_mut_ptr().cast::<__m256i>(), o3);
        for k in 0..4 {
            out[group * 4 + k] = [buf[0][k], buf[1][k], buf[2][k], buf[3][k]];
        }
    }
    out
}

/// 4-way AVX2 PoW scanner with precomputed Round-0 core invariants and `a3`-only Round 23.
#[target_feature(enable = "avx2")]
pub unsafe fn mine_pow_4x_avx2(
    core_words: &[u64; 4],
    start_nonce: u64,
    quads: u64,
    upper_limb3_max: u64,
) -> Option<u64> {
    if quads == 0 {
        return None;
    }
    let p = PowPrecomp::from_core(core_words);
    let vc2 = _mm256_set1_epi64x(p.c2 as i64);
    let vc3 = _mm256_set1_epi64x(p.c3 as i64);
    let vd4 = _mm256_set1_epi64x(p.d4 as i64);
    let vk_d0 = _mm256_set1_epi64x(p.k_d0 as i64);
    let vk_d0_06 = _mm256_set1_epi64x(p.k_d0_06 as i64);
    let vk_b0 = _mm256_set1_epi64x(p.k_b0 as i64);
    let vk_a0 = _mm256_set1_epi64x(p.k_a0 as i64);

    let kb1 = _mm256_set1_epi64x(p.kb1 as i64);
    let kb2 = _mm256_set1_epi64x(p.kb2 as i64);
    let kb4 = _mm256_set1_epi64x(p.kb4 as i64);
    let kb6 = _mm256_set1_epi64x(p.kb6 as i64);
    let kb8 = _mm256_set1_epi64x(p.kb8 as i64);
    let kb9 = _mm256_set1_epi64x(p.kb9 as i64);
    let kb10 = _mm256_set1_epi64x(p.kb10 as i64);
    let kb11 = _mm256_set1_epi64x(p.kb11 as i64);
    let kb13 = _mm256_set1_epi64x(p.kb13 as i64);
    let kb17 = _mm256_set1_epi64x(p.kb17 as i64);
    let kb18 = _mm256_set1_epi64x(p.kb18 as i64);
    let kb20 = _mm256_set1_epi64x(p.kb20 as i64);
    let kb22 = _mm256_set1_epi64x(p.kb22 as i64);
    let kb24 = _mm256_set1_epi64x(p.kb24 as i64);

    let sign_flip = _mm256_set1_epi64x(i64::MIN);
    let lim_biased = _mm256_xor_si256(_mm256_set1_epi64x(upper_limb3_max as i64), sign_flip);
    let step4 = _mm256_set1_epi64x(4);
    let mut v_nonce = _mm256_set_epi64x(
        start_nonce.wrapping_add(3) as i64,
        start_nonce.wrapping_add(2) as i64,
        start_nonce.wrapping_add(1) as i64,
        start_nonce as i64,
    );

    let mut a = [_mm256_set1_epi64x(0); 25];

    for i in 0..quads {
        let d3 = _mm256_xor_si256(vc2, rotl_avx2!(v_nonce, 1));
        let d0 = _mm256_xor_si256(v_nonce, vk_d0);

        let b0 = _mm256_xor_si256(v_nonce, vk_b0);
        let b3 = rotl_avx2!(d3, 21);
        a[0] = _mm256_xor_si256(v_nonce, vk_a0);
        a[1] = _mm256_xor_si256(kb1, _mm256_andnot_si256(kb2, b3));
        a[2] = _mm256_xor_si256(kb2, _mm256_andnot_si256(b3, kb4));
        a[3] = _mm256_xor_si256(b3, _mm256_andnot_si256(kb4, b0));
        a[4] = _mm256_xor_si256(kb4, _mm256_andnot_si256(b0, kb1));

        let b5 = rotl_avx2!(_mm256_xor_si256(vc3, d3), 28);
        let b7 = rotl_avx2!(d0, 3);
        let (r5, r6, r7, r8, r9) = avx2_chi5!(b5, kb6, b7, kb8, kb9);
        a[5] = r5;
        a[6] = r6;
        a[7] = r7;
        a[8] = r8;
        a[9] = r9;

        let b12 = rotl_avx2!(d3, 25);
        let b14 = rotl_avx2!(d0, 18);
        let (r10, r11, r12, r13, r14) = avx2_chi5!(kb10, kb11, b12, kb13, b14);
        a[10] = r10;
        a[11] = r11;
        a[12] = r12;
        a[13] = r13;
        a[14] = r14;

        let b15 = rotl_avx2!(_mm256_xor_si256(v_nonce, vd4), 27);
        let b16 = rotl_avx2!(_mm256_xor_si256(v_nonce, vk_d0_06), 36);
        let b19 = rotl_avx2!(d3, 56);
        let (r15, r16, r17, r18, r19) = avx2_chi5!(b15, b16, kb17, kb18, b19);
        a[15] = r15;
        a[16] = r16;
        a[17] = r17;
        a[18] = r18;
        a[19] = r19;

        let b21 = rotl_avx2!(d3, 55);
        let b23 = rotl_avx2!(d0, 41);
        let (r20, r21, r22, r23, r24) = avx2_chi5!(kb20, b21, kb22, b23, kb24);
        a[20] = r20;
        a[21] = r21;
        a[22] = r22;
        a[23] = r23;
        a[24] = r24;

        for &rc in &KECCAK_RC[1..23] {
            avx2_round_mid!(a, rc);
        }

        // Trimmed Round 23 computing ONLY a3!
        let c0 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[0], a[5]), _mm256_xor_si256(a[10], a[15])),
            a[20],
        );
        let c1 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[1], a[6]), _mm256_xor_si256(a[11], a[16])),
            a[21],
        );
        let c2 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[2], a[7]), _mm256_xor_si256(a[12], a[17])),
            a[22],
        );
        let c3 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[3], a[8]), _mm256_xor_si256(a[13], a[18])),
            a[23],
        );
        let c4 = _mm256_xor_si256(
            _mm256_xor_si256(_mm256_xor_si256(a[4], a[9]), _mm256_xor_si256(a[14], a[19])),
            a[24],
        );

        let d0_f = _mm256_xor_si256(c4, rotl_avx2!(c1, 1));
        let d3_f = _mm256_xor_si256(c2, rotl_avx2!(c4, 1));
        let d4_f = _mm256_xor_si256(c3, rotl_avx2!(c0, 1));

        let b0_f = _mm256_xor_si256(a[0], d0_f);
        let b3_f = rotl_avx2!(_mm256_xor_si256(a[18], d3_f), 21);
        let b4_f = rotl_avx2!(_mm256_xor_si256(a[24], d4_f), 14);
        let out_a3 = _mm256_xor_si256(b3_f, _mm256_andnot_si256(b4_f, b0_f));

        let gt = _mm256_cmpgt_epi64(_mm256_xor_si256(out_a3, sign_flip), lim_biased);
        let gt_mask = _mm256_movemask_pd(_mm256_castsi256_pd(gt)) as u32;
        let hit_mask = (!gt_mask) & 0xF;
        if hit_mask != 0 {
            let lane = hit_mask.trailing_zeros() as u64;
            return Some(start_nonce.wrapping_add(i * 4 + lane));
        }

        v_nonce = _mm256_add_epi64(v_nonce, step4);
    }
    None
}

// ============================================================================
// Zero-spill 8-way AVX-512 (`zmm0..zmm31` `vpternlogq` + `vprolq`) kernels
// ============================================================================

macro_rules! avx512_full_round_body {
    () => {
        concat!(
            "vmovdqa64 zmm25, zmm0\n",
            "vpternlogq zmm25, zmm5, zmm10, 0x96\n",
            "vpternlogq zmm25, zmm15, zmm20, 0x96\n",
            "vmovdqa64 zmm26, zmm1\n",
            "vpternlogq zmm26, zmm6, zmm11, 0x96\n",
            "vpternlogq zmm26, zmm16, zmm21, 0x96\n",
            "vmovdqa64 zmm27, zmm2\n",
            "vpternlogq zmm27, zmm7, zmm12, 0x96\n",
            "vpternlogq zmm27, zmm17, zmm22, 0x96\n",
            "vmovdqa64 zmm28, zmm3\n",
            "vpternlogq zmm28, zmm8, zmm13, 0x96\n",
            "vpternlogq zmm28, zmm18, zmm23, 0x96\n",
            "vmovdqa64 zmm29, zmm4\n",
            "vpternlogq zmm29, zmm9, zmm14, 0x96\n",
            "vpternlogq zmm29, zmm19, zmm24, 0x96\n",

            "vprolq zmm30, zmm26, 1\n",
            "vpxorq zmm30, zmm30, zmm29\n",
            "vpxorq zmm0,  zmm0,  zmm30\n",
            "vpxorq zmm5,  zmm5,  zmm30\n",
            "vpxorq zmm10, zmm10, zmm30\n",
            "vpxorq zmm15, zmm15, zmm30\n",
            "vpxorq zmm20, zmm20, zmm30\n",

            "vprolq zmm31, zmm27, 1\n",
            "vpxorq zmm31, zmm31, zmm25\n",
            "vpxorq zmm1,  zmm1,  zmm31\n",
            "vpxorq zmm6,  zmm6,  zmm31\n",
            "vpxorq zmm11, zmm11, zmm31\n",
            "vpxorq zmm16, zmm16, zmm31\n",
            "vpxorq zmm21, zmm21, zmm31\n",

            "vprolq zmm30, zmm28, 1\n",
            "vpxorq zmm30, zmm30, zmm26\n",
            "vpxorq zmm2,  zmm2,  zmm30\n",
            "vpxorq zmm7,  zmm7,  zmm30\n",
            "vpxorq zmm12, zmm12, zmm30\n",
            "vpxorq zmm17, zmm17, zmm30\n",
            "vpxorq zmm22, zmm22, zmm30\n",

            "vprolq zmm31, zmm29, 1\n",
            "vpxorq zmm31, zmm31, zmm27\n",
            "vpxorq zmm3,  zmm3,  zmm31\n",
            "vpxorq zmm8,  zmm8,  zmm31\n",
            "vpxorq zmm13, zmm13, zmm31\n",
            "vpxorq zmm18, zmm18, zmm31\n",
            "vpxorq zmm23, zmm23, zmm31\n",

            "vprolq zmm30, zmm25, 1\n",
            "vpxorq zmm30, zmm30, zmm28\n",
            "vpxorq zmm4,  zmm4,  zmm30\n",
            "vpxorq zmm9,  zmm9,  zmm30\n",
            "vpxorq zmm14, zmm14, zmm30\n",
            "vpxorq zmm19, zmm19, zmm30\n",
            "vpxorq zmm24, zmm24, zmm30\n",

            "vprolq zmm25, zmm1,  1\n",
            "vprolq zmm1,  zmm6,  44\n",
            "vprolq zmm6,  zmm9,  20\n",
            "vprolq zmm9,  zmm22, 61\n",
            "vprolq zmm22, zmm14, 39\n",
            "vprolq zmm14, zmm20, 18\n",
            "vprolq zmm20, zmm2,  62\n",
            "vprolq zmm2,  zmm12, 43\n",
            "vprolq zmm12, zmm13, 25\n",
            "vprolq zmm13, zmm19, 8\n",
            "vprolq zmm19, zmm23, 56\n",
            "vprolq zmm23, zmm15, 41\n",
            "vprolq zmm15, zmm4,  27\n",
            "vprolq zmm4,  zmm24, 14\n",
            "vprolq zmm24, zmm21, 2\n",
            "vprolq zmm21, zmm8,  55\n",
            "vprolq zmm8,  zmm16, 45\n",
            "vprolq zmm16, zmm5,  36\n",
            "vprolq zmm5,  zmm3,  28\n",
            "vprolq zmm3,  zmm18, 21\n",
            "vprolq zmm18, zmm17, 15\n",
            "vprolq zmm17, zmm11, 10\n",
            "vprolq zmm11, zmm7,  6\n",
            "vprolq zmm7,  zmm10, 3\n",
            "vmovdqa64 zmm10, zmm25\n",

            "vmovdqa64 zmm25, zmm0\n",
            "vmovdqa64 zmm26, zmm1\n",
            "vpternlogq zmm0, zmm1, zmm2, 0xd2\n",
            "vpternlogq zmm1, zmm2, zmm3, 0xd2\n",
            "vpternlogq zmm2, zmm3, zmm4, 0xd2\n",
            "vpternlogq zmm3, zmm4, zmm25, 0xd2\n",
            "vpternlogq zmm4, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm5\n",
            "vmovdqa64 zmm26, zmm6\n",
            "vpternlogq zmm5, zmm6, zmm7, 0xd2\n",
            "vpternlogq zmm6, zmm7, zmm8, 0xd2\n",
            "vpternlogq zmm7, zmm8, zmm9, 0xd2\n",
            "vpternlogq zmm8, zmm9, zmm25, 0xd2\n",
            "vpternlogq zmm9, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm10\n",
            "vmovdqa64 zmm26, zmm11\n",
            "vpternlogq zmm10, zmm11, zmm12, 0xd2\n",
            "vpternlogq zmm11, zmm12, zmm13, 0xd2\n",
            "vpternlogq zmm12, zmm13, zmm14, 0xd2\n",
            "vpternlogq zmm13, zmm14, zmm25, 0xd2\n",
            "vpternlogq zmm14, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm15\n",
            "vmovdqa64 zmm26, zmm16\n",
            "vpternlogq zmm15, zmm16, zmm17, 0xd2\n",
            "vpternlogq zmm16, zmm17, zmm18, 0xd2\n",
            "vpternlogq zmm17, zmm18, zmm19, 0xd2\n",
            "vpternlogq zmm18, zmm19, zmm25, 0xd2\n",
            "vpternlogq zmm19, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm20\n",
            "vmovdqa64 zmm26, zmm21\n",
            "vpternlogq zmm20, zmm21, zmm22, 0xd2\n",
            "vpternlogq zmm21, zmm22, zmm23, 0xd2\n",
            "vpternlogq zmm22, zmm23, zmm24, 0xd2\n",
            "vpternlogq zmm23, zmm24, zmm25, 0xd2\n",
            "vpternlogq zmm24, zmm25, zmm26, 0xd2\n",

            "vpbroadcastq zmm25, qword ptr [{rc}]\n",
            "vpxorq zmm0, zmm0, zmm25\n",
            "add {rc}, 8\n",
        )
    };
}

macro_rules! avx512_sparse_round0_from_zmm28_w4 {
    () => {
        concat!(
            // zmm0..zmm3 = a0..a3, zmm28 = w4 (0x06 or idx|(0x06<<8)), zmm29 = pad80 (0x80<<56)
            "vpxorq zmm26, zmm1,  zmm29\n", // c1 = a1 ^ pad80
            "vprolq zmm30, zmm26, 1\n",
            "vpxorq zmm30, zmm30, zmm28\n", // d0 -> zmm30
            "vprolq zmm31, zmm2,  1\n",
            "vpxorq zmm31, zmm31, zmm0\n",  // d1 -> zmm31
            "vprolq zmm25, zmm3,  1\n",
            "vpxorq zmm25, zmm25, zmm26\n", // d2 -> zmm25
            "vprolq zmm27, zmm28, 1\n",
            "vpxorq zmm27, zmm27, zmm2\n",  // d3 -> zmm27
            "vprolq zmm26, zmm0,  1\n",
            "vpxorq zmm26, zmm26, zmm3\n",  // d4 -> zmm26

            // Non-zero lanes (a0, a1, a2, a3, w4=zmm28, pad80=zmm29) before overwriting zmm1..zmm3!
            "vpxorq zmm0,  zmm0,  zmm30\n",
            "vpxorq zmm10, zmm1,  zmm31\n",
            "vprolq zmm10, zmm10, 1\n",
            "vpxorq zmm20, zmm2,  zmm25\n",
            "vprolq zmm20, zmm20, 62\n",
            "vpxorq zmm5,  zmm3,  zmm27\n",
            "vprolq zmm5,  zmm5,  28\n",
            "vpxorq zmm15, zmm28, zmm26\n",
            "vprolq zmm15, zmm15, 27\n",
            "vpxorq zmm8,  zmm29, zmm31\n",
            "vprolq zmm8,  zmm8,  45\n",

            // 19 zero-input lanes: pure 1-instruction vprolq (zero vpxorq!)
            "vprolq zmm1,  zmm31, 44\n",
            "vprolq zmm2,  zmm25, 43\n",
            "vprolq zmm3,  zmm27, 21\n",
            "vprolq zmm4,  zmm26, 14\n",
            "vprolq zmm6,  zmm26, 20\n",
            "vprolq zmm7,  zmm30, 3\n",
            "vprolq zmm9,  zmm25, 61\n",
            "vprolq zmm11, zmm25, 6\n",
            "vprolq zmm12, zmm27, 25\n",
            "vprolq zmm13, zmm26, 8\n",
            "vprolq zmm14, zmm30, 18\n",
            "vprolq zmm16, zmm30, 36\n",
            "vprolq zmm17, zmm31, 10\n",
            "vprolq zmm18, zmm25, 15\n",
            "vprolq zmm19, zmm27, 56\n",
            "vprolq zmm21, zmm27, 55\n",
            "vprolq zmm22, zmm26, 39\n",
            "vprolq zmm23, zmm30, 41\n",
            "vprolq zmm24, zmm31, 2\n",

            // Chi + Iota(rc[0])
            "vmovdqa64 zmm25, zmm0\n",
            "vmovdqa64 zmm26, zmm1\n",
            "vpternlogq zmm0, zmm1, zmm2, 0xd2\n",
            "vpternlogq zmm1, zmm2, zmm3, 0xd2\n",
            "vpternlogq zmm2, zmm3, zmm4, 0xd2\n",
            "vpternlogq zmm3, zmm4, zmm25, 0xd2\n",
            "vpternlogq zmm4, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm5\n",
            "vmovdqa64 zmm26, zmm6\n",
            "vpternlogq zmm5, zmm6, zmm7, 0xd2\n",
            "vpternlogq zmm6, zmm7, zmm8, 0xd2\n",
            "vpternlogq zmm7, zmm8, zmm9, 0xd2\n",
            "vpternlogq zmm8, zmm9, zmm25, 0xd2\n",
            "vpternlogq zmm9, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm10\n",
            "vmovdqa64 zmm26, zmm11\n",
            "vpternlogq zmm10, zmm11, zmm12, 0xd2\n",
            "vpternlogq zmm11, zmm12, zmm13, 0xd2\n",
            "vpternlogq zmm12, zmm13, zmm14, 0xd2\n",
            "vpternlogq zmm13, zmm14, zmm25, 0xd2\n",
            "vpternlogq zmm14, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm15\n",
            "vmovdqa64 zmm26, zmm16\n",
            "vpternlogq zmm15, zmm16, zmm17, 0xd2\n",
            "vpternlogq zmm16, zmm17, zmm18, 0xd2\n",
            "vpternlogq zmm17, zmm18, zmm19, 0xd2\n",
            "vpternlogq zmm18, zmm19, zmm25, 0xd2\n",
            "vpternlogq zmm19, zmm25, zmm26, 0xd2\n",

            "vmovdqa64 zmm25, zmm20\n",
            "vmovdqa64 zmm26, zmm21\n",
            "vpternlogq zmm20, zmm21, zmm22, 0xd2\n",
            "vpternlogq zmm21, zmm22, zmm23, 0xd2\n",
            "vpternlogq zmm22, zmm23, zmm24, 0xd2\n",
            "vpternlogq zmm23, zmm24, zmm25, 0xd2\n",
            "vpternlogq zmm24, zmm25, zmm26, 0xd2\n",

            "vpbroadcastq zmm25, qword ptr [{rc}]\n",
            "vpxorq zmm0, zmm0, zmm25\n",
            "add {rc}, 8\n",
        )
    };
}

macro_rules! avx512_round23_trim4 {
    () => {
        concat!(
            "vmovdqa64 zmm25, zmm0\n",
            "vpternlogq zmm25, zmm5, zmm10, 0x96\n",
            "vpternlogq zmm25, zmm15, zmm20, 0x96\n",
            "vmovdqa64 zmm26, zmm1\n",
            "vpternlogq zmm26, zmm6, zmm11, 0x96\n",
            "vpternlogq zmm26, zmm16, zmm21, 0x96\n",
            "vmovdqa64 zmm27, zmm2\n",
            "vpternlogq zmm27, zmm7, zmm12, 0x96\n",
            "vpternlogq zmm27, zmm17, zmm22, 0x96\n",
            "vmovdqa64 zmm28, zmm3\n",
            "vpternlogq zmm28, zmm8, zmm13, 0x96\n",
            "vpternlogq zmm28, zmm18, zmm23, 0x96\n",
            "vmovdqa64 zmm29, zmm4\n",
            "vpternlogq zmm29, zmm9, zmm14, 0x96\n",
            "vpternlogq zmm29, zmm19, zmm24, 0x96\n",

            "vprolq zmm30, zmm26, 1\n",
            "vpxorq zmm30, zmm30, zmm29\n", // d0
            "vprolq zmm31, zmm27, 1\n",
            "vpxorq zmm31, zmm31, zmm25\n", // d1
            "vprolq zmm25, zmm25, 1\n",
            "vpxorq zmm25, zmm25, zmm28\n", // d4
            "vprolq zmm28, zmm28, 1\n",
            "vpxorq zmm28, zmm28, zmm26\n", // d2
            "vprolq zmm29, zmm29, 1\n",
            "vpxorq zmm29, zmm29, zmm27\n", // d3

            "vpxorq zmm0,  zmm0,  zmm30\n",
            "vpxorq zmm6,  zmm6,  zmm31\n",
            "vprolq zmm1,  zmm6,  44\n",
            "vpxorq zmm12, zmm12, zmm28\n",
            "vprolq zmm2,  zmm12, 43\n",
            "vpxorq zmm18, zmm18, zmm29\n",
            "vprolq zmm3,  zmm18, 21\n",
            "vpxorq zmm24, zmm24, zmm25\n",
            "vprolq zmm4,  zmm24, 14\n",

            "vmovdqa64 zmm25, zmm0\n",
            "vpternlogq zmm0, zmm1, zmm2, 0xd2\n",
            "vpternlogq zmm1, zmm2, zmm3, 0xd2\n",
            "vpternlogq zmm2, zmm3, zmm4, 0xd2\n",
            "vpternlogq zmm3, zmm4, zmm25, 0xd2\n",

            "vpbroadcastq zmm25, qword ptr [{rc}]\n",
            "vpxorq zmm0, zmm0, zmm25\n",
        )
    };
}

/// Zero-spill 8-way AVX-512 `Keccak-p[1600, 24 - START]` (`vpternlogq` + `vprolq`) in `zmm0..zmm31`.
#[target_feature(enable = "avx512f,avx512vl")]
unsafe fn keccak_p1600_8x_avx512_rounds<const START: usize>(state: &mut [[u64; 8]; 25]) {
    let st_ptr = state.as_mut_ptr().cast::<u8>();
    let rc_ptr = KECCAK_RC[START..].as_ptr();
    let rounds: usize = 24 - START;

    core::arch::asm!(
        "vmovdqu64 zmm0,  zmmword ptr [{st} + 0]",
        "vmovdqu64 zmm1,  zmmword ptr [{st} + 64]",
        "vmovdqu64 zmm2,  zmmword ptr [{st} + 128]",
        "vmovdqu64 zmm3,  zmmword ptr [{st} + 192]",
        "vmovdqu64 zmm4,  zmmword ptr [{st} + 256]",
        "vmovdqu64 zmm5,  zmmword ptr [{st} + 320]",
        "vmovdqu64 zmm6,  zmmword ptr [{st} + 384]",
        "vmovdqu64 zmm7,  zmmword ptr [{st} + 448]",
        "vmovdqu64 zmm8,  zmmword ptr [{st} + 512]",
        "vmovdqu64 zmm9,  zmmword ptr [{st} + 576]",
        "vmovdqu64 zmm10, zmmword ptr [{st} + 640]",
        "vmovdqu64 zmm11, zmmword ptr [{st} + 704]",
        "vmovdqu64 zmm12, zmmword ptr [{st} + 768]",
        "vmovdqu64 zmm13, zmmword ptr [{st} + 832]",
        "vmovdqu64 zmm14, zmmword ptr [{st} + 896]",
        "vmovdqu64 zmm15, zmmword ptr [{st} + 960]",
        "vmovdqu64 zmm16, zmmword ptr [{st} + 1024]",
        "vmovdqu64 zmm17, zmmword ptr [{st} + 1088]",
        "vmovdqu64 zmm18, zmmword ptr [{st} + 1152]",
        "vmovdqu64 zmm19, zmmword ptr [{st} + 1216]",
        "vmovdqu64 zmm20, zmmword ptr [{st} + 1280]",
        "vmovdqu64 zmm21, zmmword ptr [{st} + 1344]",
        "vmovdqu64 zmm22, zmmword ptr [{st} + 1408]",
        "vmovdqu64 zmm23, zmmword ptr [{st} + 1472]",
        "vmovdqu64 zmm24, zmmword ptr [{st} + 1536]",

        "2:",
        avx512_full_round_body!(),
        "dec {rnd}",
        "jnz 2b",

        "vmovdqu64 zmmword ptr [{st} + 0],    zmm0",
        "vmovdqu64 zmmword ptr [{st} + 64],   zmm1",
        "vmovdqu64 zmmword ptr [{st} + 128],  zmm2",
        "vmovdqu64 zmmword ptr [{st} + 192],  zmm3",
        "vmovdqu64 zmmword ptr [{st} + 256],  zmm4",
        "vmovdqu64 zmmword ptr [{st} + 320],  zmm5",
        "vmovdqu64 zmmword ptr [{st} + 384],  zmm6",
        "vmovdqu64 zmmword ptr [{st} + 448],  zmm7",
        "vmovdqu64 zmmword ptr [{st} + 512],  zmm8",
        "vmovdqu64 zmmword ptr [{st} + 576],  zmm9",
        "vmovdqu64 zmmword ptr [{st} + 640],  zmm10",
        "vmovdqu64 zmmword ptr [{st} + 704],  zmm11",
        "vmovdqu64 zmmword ptr [{st} + 768],  zmm12",
        "vmovdqu64 zmmword ptr [{st} + 832],  zmm13",
        "vmovdqu64 zmmword ptr [{st} + 896],  zmm14",
        "vmovdqu64 zmmword ptr [{st} + 960],  zmm15",
        "vmovdqu64 zmmword ptr [{st} + 1024], zmm16",
        "vmovdqu64 zmmword ptr [{st} + 1088], zmm17",
        "vmovdqu64 zmmword ptr [{st} + 1152], zmm18",
        "vmovdqu64 zmmword ptr [{st} + 1216], zmm19",
        "vmovdqu64 zmmword ptr [{st} + 1280], zmm20",
        "vmovdqu64 zmmword ptr [{st} + 1344], zmm21",
        "vmovdqu64 zmmword ptr [{st} + 1408], zmm22",
        "vmovdqu64 zmmword ptr [{st} + 1472], zmm23",
        "vmovdqu64 zmmword ptr [{st} + 1536], zmm24",
        "vzeroupper",

        st = in(reg) st_ptr,
        rc = inout(reg) rc_ptr => _,
        rnd = inout(reg) rounds => _,
        out("zmm0") _, out("zmm1") _, out("zmm2") _, out("zmm3") _,
        out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _,
        out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _,
        out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _,
        out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
        out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
        out("zmm24") _, out("zmm25") _, out("zmm26") _, out("zmm27") _,
        out("zmm28") _, out("zmm29") _, out("zmm30") _, out("zmm31") _,
        options(nostack),
    );
}

/// Zero-spill 8-way AVX-512 Keccak-f[1600] (24 rounds) in `zmm0..zmm31`.
#[target_feature(enable = "avx512f,avx512vl")]
pub unsafe fn keccak_f1600_8x_avx512(state: &mut [[u64; 8]; 25]) {
    keccak_p1600_8x_avx512_rounds::<0>(state);
}

/// Zero-spill 8-way AVX-512 `Keccak-p[1600, 12]` (`RC[12..24]`, TurboSHAKE256) in `zmm0..zmm31`.
#[target_feature(enable = "avx512f,avx512vl")]
pub unsafe fn keccak_p1600_12_8x_avx512(state: &mut [[u64; 8]; 25]) {
    keccak_p1600_8x_avx512_rounds::<12>(state);
}

/// Fused zero-spill 8-way AVX-512 32-byte SHA3-256 chain `H^steps` in `zmm0..zmm31`.
///
/// Keeps `zmm0..zmm3` in registers across all `steps` iterations with sparse Round 0
/// (zero memory loads/stores, 19 zero lanes via pure `vprolq`) and `a0..a3`-only Round 23.
#[target_feature(enable = "avx512f,avx512vl")]
pub unsafe fn sha3_chain_8x_avx512(cur: &mut [[u64; 8]; 4], steps: u32) {
    if steps == 0 {
        return;
    }
    let ptr = cur.as_mut_ptr().cast::<u8>();
    let rc_base = KECCAK_RC.as_ptr();
    let pad06: u64 = 0x06;
    let pad80: u64 = 0x8000_0000_0000_0000;
    let steps_u64 = steps as u64;

    core::arch::asm!(
        "vmovdqu64 zmm0, zmmword ptr [{p} + 0]",
        "vmovdqu64 zmm1, zmmword ptr [{p} + 64]",
        "vmovdqu64 zmm2, zmmword ptr [{p} + 128]",
        "vmovdqu64 zmm3, zmmword ptr [{p} + 192]",

        "4:",
        "mov {rc}, {rc0}",
        "vpbroadcastq zmm28, {p06}",
        "vpbroadcastq zmm29, {p80}",
        avx512_sparse_round0_from_zmm28_w4!(),

        "mov {rnd:e}, 22",
        "2:",
        avx512_full_round_body!(),
        "dec {rnd:e}",
        "jnz 2b",

        avx512_round23_trim4!(),

        "dec {steps}",
        "jnz 4b",

        "vmovdqu64 zmmword ptr [{p} + 0],   zmm0",
        "vmovdqu64 zmmword ptr [{p} + 64],  zmm1",
        "vmovdqu64 zmmword ptr [{p} + 128], zmm2",
        "vmovdqu64 zmmword ptr [{p} + 192], zmm3",
        "vzeroupper",

        p = in(reg) ptr,
        rc0 = in(reg) rc_base,
        rc = out(reg) _,
        rnd = out(reg) _,
        p06 = in(reg) pad06,
        p80 = in(reg) pad80,
        steps = inout(reg) steps_u64 => _,
        out("zmm0") _, out("zmm1") _, out("zmm2") _, out("zmm3") _,
        out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _,
        out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _,
        out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _,
        out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
        out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
        out("zmm24") _, out("zmm25") _, out("zmm26") _, out("zmm27") _,
        out("zmm28") _, out("zmm29") _, out("zmm30") _, out("zmm31") _,
        options(nostack),
    );
}

/// Derive all 32 WOTS chain starting secrets `H(secret[32] || byte i)` in 4 zero-spill 8-way
/// AVX-512 passes using sparse Round 0 and `a0..a3`-only Round 23.
#[target_feature(enable = "avx512f,avx512vl")]
pub unsafe fn sha3_parts_32_avx512(sw: &[u64; 4]) -> [[u64; 4]; 32] {
    let mut out = [[0u64; 4]; 32];
    let mut buf = [[0u64; 8]; 4];
    let rc_base = KECCAK_RC.as_ptr();
    let pad80: u64 = 0x8000_0000_0000_0000;

    for group in 0..4usize {
        let base = ((group * 8) as u64) | (0x06u64 << 8);
        let w4_lanes: [u64; 8] = core::array::from_fn(|k| base + k as u64);

        core::arch::asm!(
            "vpbroadcastq zmm0,  qword ptr [{sw} + 0]",
            "vpbroadcastq zmm1,  qword ptr [{sw} + 8]",
            "vpbroadcastq zmm2,  qword ptr [{sw} + 16]",
            "vpbroadcastq zmm3,  qword ptr [{sw} + 24]",
            "vmovdqu64    zmm28, zmmword ptr [{w4p}]",
            "vpbroadcastq zmm29, {p80}",
            "mov {rc}, {rc0}",

            avx512_sparse_round0_from_zmm28_w4!(),

            "mov {rnd:e}, 22",
            "2:",
            avx512_full_round_body!(),
            "dec {rnd:e}",
            "jnz 2b",

            avx512_round23_trim4!(),

            "vmovdqu64 zmmword ptr [{bp} + 0],   zmm0",
            "vmovdqu64 zmmword ptr [{bp} + 64],  zmm1",
            "vmovdqu64 zmmword ptr [{bp} + 128], zmm2",
            "vmovdqu64 zmmword ptr [{bp} + 192], zmm3",
            "vzeroupper",

            sw = in(reg) sw.as_ptr(),
            w4p = in(reg) w4_lanes.as_ptr(),
            bp = in(reg) buf.as_mut_ptr().cast::<u8>(),
            rc0 = in(reg) rc_base,
            rc = out(reg) _,
            rnd = out(reg) _,
            p80 = in(reg) pad80,
            out("zmm0") _, out("zmm1") _, out("zmm2") _, out("zmm3") _,
            out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _,
            out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _,
            out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _,
            out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
            out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
            out("zmm24") _, out("zmm25") _, out("zmm26") _, out("zmm27") _,
            out("zmm28") _, out("zmm29") _, out("zmm30") _, out("zmm31") _,
            options(nostack),
        );

        for k in 0..8 {
            out[group * 8 + k] = [buf[0][k], buf[1][k], buf[2][k], buf[3][k]];
        }
    }
    out
}

/// Fused zero-spill 8-way AVX-512 PoW scanner in `zmm0..zmm31` (`vpternlogq` + `vprolq` + `vpcmpuq`).
///
/// Precomputes Round-0 `core` invariants (`c0..c3`, `d1`, `d2`, `d4`, and all 14 constant `b_j`s)
/// once before scanning, executes `a3`-only Round 23 (17 ops instead of 70), and tests all 8
/// lanes in a single `vpcmpuq k1, zmm3, zmm_lim, 2` instruction.
#[target_feature(enable = "avx512f,avx512vl")]
pub unsafe fn mine_pow_8x_avx512(
    core_words: &[u64; 4],
    start_nonce: u64,
    octets: u64,
    upper_limb3_max: u64,
) -> Option<u64> {
    if octets == 0 {
        return None;
    }
    let pre = PowPrecomp::from_core(core_words);
    let mut nonces: [u64; 8] = core::array::from_fn(|k| start_nonce.wrapping_add(k as u64));
    let rc_base = KECCAK_RC.as_ptr().add(1); // Round 1..=22 constants
    let eight: u64 = 8;
    let mut rem = octets;
    let mut hit_mask: u32 = 0;

    core::arch::asm!(
        "4:",
        // --- Precomputed-invariant Round 0 for 8 consecutive nonces ---
        "vmovdqu64    zmm31, zmmword ptr [{np}]",
        "vpbroadcastq zmm27, qword ptr [{pre} + 0]",   // c2
        "vprolq       zmm28, zmm31, 1",
        "vpxorq       zmm27, zmm27, zmm28",            // d3 = c2 ^ ROTL(nonce, 1)
        "vpbroadcastq zmm28, qword ptr [{pre} + 24]",  // k_d0
        "vpxorq       zmm28, zmm31, zmm28",            // d0 = nonce ^ k_d0

        // Dynamic b_j lanes from d3 (zmm27) and d0 (zmm28) and nonce (zmm31)
        "vprolq       zmm3,  zmm27, 21",               // b3
        "vpbroadcastq zmm5,  qword ptr [{pre} + 8]",   // c3
        "vpxorq       zmm5,  zmm5,  zmm27",
        "vprolq       zmm5,  zmm5,  28",               // b5
        "vprolq       zmm12, zmm27, 25",               // b12
        "vprolq       zmm19, zmm27, 56",               // b19
        "vprolq       zmm21, zmm27, 55",               // b21

        "vprolq       zmm7,  zmm28, 3",                // b7
        "vprolq       zmm14, zmm28, 18",               // b14
        "vprolq       zmm23, zmm28, 41",               // b23

        "vpbroadcastq zmm15, qword ptr [{pre} + 16]",  // d4
        "vpxorq       zmm15, zmm31, zmm15",
        "vprolq       zmm15, zmm15, 27",               // b15

        "vpbroadcastq zmm16, qword ptr [{pre} + 32]",  // k_d0_06
        "vpxorq       zmm16, zmm31, zmm16",
        "vprolq       zmm16, zmm16, 36",               // b16

        "vpbroadcastq zmm25, qword ptr [{pre} + 40]",  // k_b0
        "vpxorq       zmm25, zmm31, zmm25",            // b0 -> zmm25
        "vpbroadcastq zmm0,  qword ptr [{pre} + 48]",  // k_a0
        "vpxorq       zmm0,  zmm31, zmm0",             // a0^{(1)} directly in zmm0!

        // Load 14 precomputed constant kb_* lanes & execute Chi Rows 0..4
        "vpbroadcastq zmm1,  qword ptr [{pre} + 56]",  // kb1
        "vpbroadcastq zmm2,  qword ptr [{pre} + 64]",  // kb2
        "vpbroadcastq zmm4,  qword ptr [{pre} + 72]",  // kb4
        "vmovdqa64    zmm26, zmm1",
        "vpternlogq   zmm1,  zmm2,  zmm3,  0xd2",
        "vpternlogq   zmm2,  zmm3,  zmm4,  0xd2",
        "vpternlogq   zmm3,  zmm4,  zmm25, 0xd2",
        "vpternlogq   zmm4,  zmm25, zmm26, 0xd2",

        "vpbroadcastq zmm6,  qword ptr [{pre} + 80]",  // kb6
        "vpbroadcastq zmm8,  qword ptr [{pre} + 88]",  // kb8
        "vpbroadcastq zmm9,  qword ptr [{pre} + 96]",  // kb9
        "vmovdqa64    zmm25, zmm5",
        "vmovdqa64    zmm26, zmm6",
        "vpternlogq   zmm5,  zmm6,  zmm7,  0xd2",
        "vpternlogq   zmm6,  zmm7,  zmm8,  0xd2",
        "vpternlogq   zmm7,  zmm8,  zmm9,  0xd2",
        "vpternlogq   zmm8,  zmm9,  zmm25, 0xd2",
        "vpternlogq   zmm9,  zmm25, zmm26, 0xd2",

        "vpbroadcastq zmm10, qword ptr [{pre} + 104]", // kb10
        "vpbroadcastq zmm11, qword ptr [{pre} + 112]", // kb11
        "vpbroadcastq zmm13, qword ptr [{pre} + 120]", // kb13
        "vmovdqa64    zmm25, zmm10",
        "vmovdqa64    zmm26, zmm11",
        "vpternlogq   zmm10, zmm11, zmm12, 0xd2",
        "vpternlogq   zmm11, zmm12, zmm13, 0xd2",
        "vpternlogq   zmm12, zmm13, zmm14, 0xd2",
        "vpternlogq   zmm13, zmm14, zmm25, 0xd2",
        "vpternlogq   zmm14, zmm25, zmm26, 0xd2",

        "vpbroadcastq zmm17, qword ptr [{pre} + 128]", // kb17
        "vpbroadcastq zmm18, qword ptr [{pre} + 136]", // kb18
        "vmovdqa64    zmm25, zmm15",
        "vmovdqa64    zmm26, zmm16",
        "vpternlogq   zmm15, zmm16, zmm17, 0xd2",
        "vpternlogq   zmm16, zmm17, zmm18, 0xd2",
        "vpternlogq   zmm17, zmm18, zmm19, 0xd2",
        "vpternlogq   zmm18, zmm19, zmm25, 0xd2",
        "vpternlogq   zmm19, zmm25, zmm26, 0xd2",

        "vpbroadcastq zmm20, qword ptr [{pre} + 144]", // kb20
        "vpbroadcastq zmm22, qword ptr [{pre} + 152]", // kb22
        "vpbroadcastq zmm24, qword ptr [{pre} + 160]", // kb24
        "vmovdqa64    zmm25, zmm20",
        "vmovdqa64    zmm26, zmm21",
        "vpternlogq   zmm20, zmm21, zmm22, 0xd2",
        "vpternlogq   zmm21, zmm22, zmm23, 0xd2",
        "vpternlogq   zmm22, zmm23, zmm24, 0xd2",
        "vpternlogq   zmm23, zmm24, zmm25, 0xd2",
        "vpternlogq   zmm24, zmm25, zmm26, 0xd2",

        // --- Middle Rounds 1..=22 ---
        "mov {rc}, {rc1}",
        "mov {rnd:e}, 22",
        "2:",
        avx512_full_round_body!(),
        "dec {rnd:e}",
        "jnz 2b",

        // --- Trimmed Round 23 computing ONLY limb 3 (zmm3)! ---
        "vmovdqa64  zmm25, zmm0",
        "vpternlogq zmm25, zmm5, zmm10, 0x96",
        "vpternlogq zmm25, zmm15, zmm20, 0x96",
        "vmovdqa64  zmm26, zmm1",
        "vpternlogq zmm26, zmm6, zmm11, 0x96",
        "vpternlogq zmm26, zmm16, zmm21, 0x96",
        "vmovdqa64  zmm27, zmm2",
        "vpternlogq zmm27, zmm7, zmm12, 0x96",
        "vpternlogq zmm27, zmm17, zmm22, 0x96",
        "vmovdqa64  zmm28, zmm3",
        "vpternlogq zmm28, zmm8, zmm13, 0x96",
        "vpternlogq zmm28, zmm18, zmm23, 0x96",
        "vmovdqa64  zmm29, zmm4",
        "vpternlogq zmm29, zmm9, zmm14, 0x96",
        "vpternlogq zmm29, zmm19, zmm24, 0x96",

        "vprolq zmm30, zmm26, 1",
        "vpxorq zmm30, zmm30, zmm29", // d0
        "vprolq zmm31, zmm29, 1",
        "vpxorq zmm31, zmm31, zmm27", // d3
        "vprolq zmm25, zmm25, 1",
        "vpxorq zmm25, zmm25, zmm28", // d4

        "vpxorq zmm0,  zmm0,  zmm30", // b0
        "vpxorq zmm18, zmm18, zmm31",
        "vprolq zmm3,  zmm18, 21",    // b3
        "vpxorq zmm24, zmm24, zmm25",
        "vprolq zmm4,  zmm24, 14",    // b4
        "vpternlogq zmm3, zmm4, zmm0, 0xd2", // a3 = b3 ^ (!b4 & b0)

        // Test all 8 lanes against upper_limb3_max in 1 instruction (imm8 = 2 => unsigned <=)
        "vpbroadcastq zmm25, {lim}",
        "vpcmpuq      k1, zmm3, zmm25, 2",
        "kmovw        {mask:e}, k1",
        "test         {mask:e}, {mask:e}",
        "jnz          3f",

        // Advance all 8 nonces by 8
        "vmovdqu64    zmm26, zmmword ptr [{np}]",
        "vpbroadcastq zmm27, {eight}",
        "vpaddq       zmm26, zmm26, zmm27",
        "vmovdqu64    zmmword ptr [{np}], zmm26",

        "dec {rem}",
        "jnz 4b",

        "3:",
        "vzeroupper",

        pre = in(reg) &pre as *const PowPrecomp,
        np = in(reg) nonces.as_mut_ptr(),
        rc1 = in(reg) rc_base,
        rc = out(reg) _,
        rnd = out(reg) _,
        lim = in(reg) upper_limb3_max,
        eight = in(reg) eight,
        rem = inout(reg) rem,
        mask = inout(reg) hit_mask,
        out("k1") _,
        out("zmm0") _, out("zmm1") _, out("zmm2") _, out("zmm3") _,
        out("zmm4") _, out("zmm5") _, out("zmm6") _, out("zmm7") _,
        out("zmm8") _, out("zmm9") _, out("zmm10") _, out("zmm11") _,
        out("zmm12") _, out("zmm13") _, out("zmm14") _, out("zmm15") _,
        out("zmm16") _, out("zmm17") _, out("zmm18") _, out("zmm19") _,
        out("zmm20") _, out("zmm21") _, out("zmm22") _, out("zmm23") _,
        out("zmm24") _, out("zmm25") _, out("zmm26") _, out("zmm27") _,
        out("zmm28") _, out("zmm29") _, out("zmm30") _, out("zmm31") _,
        options(nostack),
    );

    if hit_mask != 0 {
        let done_octets = octets - rem;
        let lane = hit_mask.trailing_zeros() as u64;
        Some(start_nonce.wrapping_add(done_octets * 8 + lane))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::sha3_chain_scalar;
    use crate::{hash_from, hash_numb, hash_with, sha3_256, sign_part};

    #[test]
    fn x86_64_specialized_chain_parts_and_pow_parity() {
        let secret = sha3_256(b"x86-parts-parity-seed");
        let sw = [
            hash_numb(secret, 0),
            hash_numb(secret, 1),
            hash_numb(secret, 2),
            hash_numb(secret, 3),
        ];

        let mut ref8 = [[0u64; 4]; 8];
        for k in 0..8 {
            ref8[k] = [k as u64 * 23 + 7, 0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff00, 42];
        }
        let mut expected8 = ref8;
        for r in &mut expected8 {
            sha3_chain_scalar(r, 19);
        }

        let core = sha3_256(b"x86-pow-parity-core");
        let cw = [
            hash_numb(core, 0),
            hash_numb(core, 1),
            hash_numb(core, 2),
            hash_numb(core, 3),
        ];
        let bound = u64::MAX >> 10;

        if has_avx2() {
            let parts = unsafe { sha3_parts_32_avx2(&sw) };
            for i in 0..32u8 {
                assert_eq!(hash_from(&parts[i as usize]), sign_part(secret, i));
            }

            let mut w4: [[u64; 4]; 4] =
                core::array::from_fn(|j| core::array::from_fn(|k| ref8[k][j]));
            unsafe {
                sha3_chain_4x_avx2(&mut w4, 19);
            }
            for k in 0..4 {
                assert_eq!([w4[0][k], w4[1][k], w4[2][k], w4[3][k]], expected8[k]);
            }

            let hit4 = unsafe { mine_pow_4x_avx2(&cw, 5, 5000, bound) }.expect("avx2 pow hit");
            assert!(hash_numb(hash_with(core, hit4), 3) <= bound);
            for earlier in 5..hit4 {
                assert!(hash_numb(hash_with(core, earlier), 3) > bound);
            }
            // Test boundary upper_limb3_max == u64::MAX and == 0
            assert_eq!(unsafe { mine_pow_4x_avx2(&cw, 99, 4, u64::MAX) }, Some(99));
            assert_eq!(unsafe { mine_pow_4x_avx2(&cw, 0, 10, 0) }, None);
        }

        if has_avx512() {
            let parts = unsafe { sha3_parts_32_avx512(&sw) };
            for i in 0..32u8 {
                assert_eq!(hash_from(&parts[i as usize]), sign_part(secret, i));
            }

            let mut w8: [[u64; 8]; 4] =
                core::array::from_fn(|j| core::array::from_fn(|k| ref8[k][j]));
            unsafe {
                sha3_chain_8x_avx512(&mut w8, 19);
            }
            for k in 0..8 {
                assert_eq!([w8[0][k], w8[1][k], w8[2][k], w8[3][k]], expected8[k]);
            }

            let hit8 = unsafe { mine_pow_8x_avx512(&cw, 5, 2500, bound) }.expect("avx512 pow hit");
            assert!(hash_numb(hash_with(core, hit8), 3) <= bound);
            for earlier in 5..hit8 {
                assert!(hash_numb(hash_with(core, earlier), 3) > bound);
            }
            assert_eq!(unsafe { mine_pow_8x_avx512(&cw, 99, 4, u64::MAX) }, Some(99));
            assert_eq!(unsafe { mine_pow_8x_avx512(&cw, 0, 10, 0) }, None);
        }
    }
}
