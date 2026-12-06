//! `x86_64` runtime-dispatched AVX-512 (8-way `vpternlogq` + `vprolq`) and AVX2 (4-way `__m256i`)
//! Keccak-f[1600] kernels.

#![cfg(target_arch = "x86_64")]

use core::arch::x86_64::{
    __m256i, _mm256_andnot_si256, _mm256_loadu_si256, _mm256_or_si256, _mm256_set1_epi64x,
    _mm256_slli_epi64, _mm256_srli_epi64, _mm256_storeu_si256, _mm256_xor_si256,
};

use crate::scalar::KECCAK_RC;

#[inline]
pub fn has_avx512() -> bool {
    std::arch::is_x86_feature_detected!("avx512f")
        && std::arch::is_x86_feature_detected!("avx512vl")
}

#[inline]
pub fn has_avx2() -> bool {
    std::arch::is_x86_feature_detected!("avx2")
}

#[inline]
#[target_feature(enable = "avx2")]
unsafe fn rotl_avx2<const R: i32>(x: __m256i) -> __m256i {
    _mm256_or_si256(_mm256_slli_epi64::<R>(x), _mm256_srli_epi64::<{ 64 - R }>(x))
}

/// 4-way AVX2 Keccak-f[1600] over `[[u64; 4]; 25]`.
#[target_feature(enable = "avx2")]
pub unsafe fn keccak_f1600_4x_avx2(state: &mut [[u64; 4]; 25]) {
    let mut a = [_mm256_set1_epi64x(0); 25];
    for i in 0..25 {
        a[i] = _mm256_loadu_si256(state[i].as_ptr().cast::<__m256i>());
    }

    for &rc in &KECCAK_RC {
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

        let d0 = _mm256_xor_si256(c4, rotl_avx2::<1>(c1));
        let d1 = _mm256_xor_si256(c0, rotl_avx2::<1>(c2));
        let d2 = _mm256_xor_si256(c1, rotl_avx2::<1>(c3));
        let d3 = _mm256_xor_si256(c2, rotl_avx2::<1>(c4));
        let d4 = _mm256_xor_si256(c3, rotl_avx2::<1>(c0));

        let b0 = _mm256_xor_si256(a[0], d0);
        let b10 = rotl_avx2::<1>(_mm256_xor_si256(a[1], d1));
        let b1 = rotl_avx2::<44>(_mm256_xor_si256(a[6], d1));
        let b6 = rotl_avx2::<20>(_mm256_xor_si256(a[9], d4));
        let b9 = rotl_avx2::<61>(_mm256_xor_si256(a[22], d2));
        let b22 = rotl_avx2::<39>(_mm256_xor_si256(a[14], d4));
        let b14 = rotl_avx2::<18>(_mm256_xor_si256(a[20], d0));
        let b20 = rotl_avx2::<62>(_mm256_xor_si256(a[2], d2));
        let b2 = rotl_avx2::<43>(_mm256_xor_si256(a[12], d2));
        let b12 = rotl_avx2::<25>(_mm256_xor_si256(a[13], d3));
        let b13 = rotl_avx2::<8>(_mm256_xor_si256(a[19], d4));
        let b19 = rotl_avx2::<56>(_mm256_xor_si256(a[23], d3));
        let b23 = rotl_avx2::<41>(_mm256_xor_si256(a[15], d0));
        let b15 = rotl_avx2::<27>(_mm256_xor_si256(a[4], d4));
        let b4 = rotl_avx2::<14>(_mm256_xor_si256(a[24], d4));
        let b24 = rotl_avx2::<2>(_mm256_xor_si256(a[21], d1));
        let b21 = rotl_avx2::<55>(_mm256_xor_si256(a[8], d3));
        let b8 = rotl_avx2::<45>(_mm256_xor_si256(a[16], d1));
        let b16 = rotl_avx2::<36>(_mm256_xor_si256(a[5], d0));
        let b5 = rotl_avx2::<28>(_mm256_xor_si256(a[3], d3));
        let b3 = rotl_avx2::<21>(_mm256_xor_si256(a[18], d3));
        let b18 = rotl_avx2::<15>(_mm256_xor_si256(a[17], d2));
        let b17 = rotl_avx2::<10>(_mm256_xor_si256(a[11], d1));
        let b11 = rotl_avx2::<6>(_mm256_xor_si256(a[7], d2));
        let b7 = rotl_avx2::<3>(_mm256_xor_si256(a[10], d0));

        let b = [
            b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
            b19, b20, b21, b22, b23, b24,
        ];
        for row in 0..5 {
            let o = row * 5;
            for col in 0..5 {
                let x = b[o + col];
                let y = b[o + (col + 1) % 5];
                let z = b[o + (col + 2) % 5];
                a[o + col] = _mm256_xor_si256(x, _mm256_andnot_si256(y, z));
            }
        }
        a[0] = _mm256_xor_si256(a[0], _mm256_set1_epi64x(rc as i64));
    }

    for i in 0..25 {
        _mm256_storeu_si256(state[i].as_mut_ptr().cast::<__m256i>(), a[i]);
    }
}

/// Zero-spill 8-way AVX-512 Keccak-f[1600] (`vpternlogq` + `vprolq`) in `zmm0..zmm31`.
#[target_feature(enable = "avx512f,avx512vl")]
pub unsafe fn keccak_f1600_8x_avx512(state: &mut [[u64; 8]; 25]) {
    let st_ptr = state.as_mut_ptr().cast::<u8>();
    let rc_ptr = KECCAK_RC.as_ptr();
    let rounds: usize = 24;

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
        "vmovdqa64 zmm25, zmm0",
        "vpternlogq zmm25, zmm5, zmm10, 0x96",
        "vpternlogq zmm25, zmm15, zmm20, 0x96",
        "vmovdqa64 zmm26, zmm1",
        "vpternlogq zmm26, zmm6, zmm11, 0x96",
        "vpternlogq zmm26, zmm16, zmm21, 0x96",
        "vmovdqa64 zmm27, zmm2",
        "vpternlogq zmm27, zmm7, zmm12, 0x96",
        "vpternlogq zmm27, zmm17, zmm22, 0x96",
        "vmovdqa64 zmm28, zmm3",
        "vpternlogq zmm28, zmm8, zmm13, 0x96",
        "vpternlogq zmm28, zmm18, zmm23, 0x96",
        "vmovdqa64 zmm29, zmm4",
        "vpternlogq zmm29, zmm9, zmm14, 0x96",
        "vpternlogq zmm29, zmm19, zmm24, 0x96",

        "vprolq zmm30, zmm26, 1",
        "vpxorq zmm30, zmm30, zmm29",
        "vpxorq zmm0,  zmm0,  zmm30",
        "vpxorq zmm5,  zmm5,  zmm30",
        "vpxorq zmm10, zmm10, zmm30",
        "vpxorq zmm15, zmm15, zmm30",
        "vpxorq zmm20, zmm20, zmm30",

        "vprolq zmm31, zmm27, 1",
        "vpxorq zmm31, zmm31, zmm25",
        "vpxorq zmm1,  zmm1,  zmm31",
        "vpxorq zmm6,  zmm6,  zmm31",
        "vpxorq zmm11, zmm11, zmm31",
        "vpxorq zmm16, zmm16, zmm31",
        "vpxorq zmm21, zmm21, zmm31",

        "vprolq zmm30, zmm28, 1",
        "vpxorq zmm30, zmm30, zmm26",
        "vpxorq zmm2,  zmm2,  zmm30",
        "vpxorq zmm7,  zmm7,  zmm30",
        "vpxorq zmm12, zmm12, zmm30",
        "vpxorq zmm17, zmm17, zmm30",
        "vpxorq zmm22, zmm22, zmm30",

        "vprolq zmm31, zmm29, 1",
        "vpxorq zmm31, zmm31, zmm27",
        "vpxorq zmm3,  zmm3,  zmm31",
        "vpxorq zmm8,  zmm8,  zmm31",
        "vpxorq zmm13, zmm13, zmm31",
        "vpxorq zmm18, zmm18, zmm31",
        "vpxorq zmm23, zmm23, zmm31",

        "vprolq zmm30, zmm25, 1",
        "vpxorq zmm30, zmm30, zmm28",
        "vpxorq zmm4,  zmm4,  zmm30",
        "vpxorq zmm9,  zmm9,  zmm30",
        "vpxorq zmm14, zmm14, zmm30",
        "vpxorq zmm19, zmm19, zmm30",
        "vpxorq zmm24, zmm24, zmm30",

        "vprolq zmm25, zmm1,  1",
        "vprolq zmm1,  zmm6,  44",
        "vprolq zmm6,  zmm9,  20",
        "vprolq zmm9,  zmm22, 61",
        "vprolq zmm22, zmm14, 39",
        "vprolq zmm14, zmm20, 18",
        "vprolq zmm20, zmm2,  62",
        "vprolq zmm2,  zmm12, 43",
        "vprolq zmm12, zmm13, 25",
        "vprolq zmm13, zmm19, 8",
        "vprolq zmm19, zmm23, 56",
        "vprolq zmm23, zmm15, 41",
        "vprolq zmm15, zmm4,  27",
        "vprolq zmm4,  zmm24, 14",
        "vprolq zmm24, zmm21, 2",
        "vprolq zmm21, zmm8,  55",
        "vprolq zmm8,  zmm16, 45",
        "vprolq zmm16, zmm5,  36",
        "vprolq zmm5,  zmm3,  28",
        "vprolq zmm3,  zmm18, 21",
        "vprolq zmm18, zmm17, 15",
        "vprolq zmm17, zmm11, 10",
        "vprolq zmm11, zmm7,  6",
        "vprolq zmm7,  zmm10, 3",
        "vmovdqa64 zmm10, zmm25",

        "vmovdqa64 zmm25, zmm0",
        "vmovdqa64 zmm26, zmm1",
        "vpternlogq zmm0, zmm1, zmm2, 0xd2",
        "vpternlogq zmm1, zmm2, zmm3, 0xd2",
        "vpternlogq zmm2, zmm3, zmm4, 0xd2",
        "vpternlogq zmm3, zmm4, zmm25, 0xd2",
        "vpternlogq zmm4, zmm25, zmm26, 0xd2",

        "vmovdqa64 zmm25, zmm5",
        "vmovdqa64 zmm26, zmm6",
        "vpternlogq zmm5, zmm6, zmm7, 0xd2",
        "vpternlogq zmm6, zmm7, zmm8, 0xd2",
        "vpternlogq zmm7, zmm8, zmm9, 0xd2",
        "vpternlogq zmm8, zmm9, zmm25, 0xd2",
        "vpternlogq zmm9, zmm25, zmm26, 0xd2",

        "vmovdqa64 zmm25, zmm10",
        "vmovdqa64 zmm26, zmm11",
        "vpternlogq zmm10, zmm11, zmm12, 0xd2",
        "vpternlogq zmm11, zmm12, zmm13, 0xd2",
        "vpternlogq zmm12, zmm13, zmm14, 0xd2",
        "vpternlogq zmm13, zmm14, zmm25, 0xd2",
        "vpternlogq zmm14, zmm25, zmm26, 0xd2",

        "vmovdqa64 zmm25, zmm15",
        "vmovdqa64 zmm26, zmm16",
        "vpternlogq zmm15, zmm16, zmm17, 0xd2",
        "vpternlogq zmm16, zmm17, zmm18, 0xd2",
        "vpternlogq zmm17, zmm18, zmm19, 0xd2",
        "vpternlogq zmm18, zmm19, zmm25, 0xd2",
        "vpternlogq zmm19, zmm25, zmm26, 0xd2",

        "vmovdqa64 zmm25, zmm20",
        "vmovdqa64 zmm26, zmm21",
        "vpternlogq zmm20, zmm21, zmm22, 0xd2",
        "vpternlogq zmm21, zmm22, zmm23, 0xd2",
        "vpternlogq zmm22, zmm23, zmm24, 0xd2",
        "vpternlogq zmm23, zmm24, zmm25, 0xd2",
        "vpternlogq zmm24, zmm25, zmm26, 0xd2",

        "vpbroadcastq zmm25, qword ptr [{rc}]",
        "vpxorq zmm0, zmm0, zmm25",
        "add {rc}, 8",
        "dec rcx",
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
        inout("rcx") rounds => _,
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
