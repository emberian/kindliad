//! Apple Silicon / ARM64 (`aarch64`) hardware `FEAT_SHA3` NEON Keccak-f[1600] kernels.
//!
//! Uses ARMv8.2-A `FEAT_SHA3` (`veor3q_u64`, `vrax1q_u64`, `vxarq_u64`, `vbcaxq_u64`) for
//! register-resident 2-way (128-bit = 2 x u64) and lockstep 4-way / 8-way Keccak-f[1600],
//! plus fused in-register 32-byte chaining and 40-byte PoW kernels that eliminate all
//! intermediate stack traffic between Keccak invocations.

#![cfg(target_arch = "aarch64")]

use core::arch::aarch64::{
    uint64x2_t, vbcaxq_u64, vdupq_n_u64, veor3q_u64, veorq_u64, vld1q_u64, vrax1q_u64, vst1q_u64,
    vxarq_u64,
};
use core::arch::global_asm;

use crate::scalar::{KECCAK_RC, SHA3_256_RATE};

#[inline]
pub fn has_feat_sha3() -> bool {
    std::arch::is_aarch64_feature_detected!("sha3")
}

/// One full 24-round 2-way Keccak-f[1600] permutation using `core::arch::aarch64` `FEAT_SHA3`
/// intrinsics (`veor3q_u64`, `vrax1q_u64`, `vxarq_u64`, `vbcaxq_u64`).
///
/// All 25 2-way state vectors are held in NEON registers `v0..v24`.
#[inline]
#[target_feature(enable = "neon,sha3")]
unsafe fn keccak_f1600_2x_intrinsics(a: &mut [uint64x2_t; 25]) {
    let mut a0 = a[0];
    let mut a1 = a[1];
    let mut a2 = a[2];
    let mut a3 = a[3];
    let mut a4 = a[4];
    let mut a5 = a[5];
    let mut a6 = a[6];
    let mut a7 = a[7];
    let mut a8 = a[8];
    let mut a9 = a[9];
    let mut a10 = a[10];
    let mut a11 = a[11];
    let mut a12 = a[12];
    let mut a13 = a[13];
    let mut a14 = a[14];
    let mut a15 = a[15];
    let mut a16 = a[16];
    let mut a17 = a[17];
    let mut a18 = a[18];
    let mut a19 = a[19];
    let mut a20 = a[20];
    let mut a21 = a[21];
    let mut a22 = a[22];
    let mut a23 = a[23];
    let mut a24 = a[24];

    for &rc in &KECCAK_RC {
        // Theta column parities C[0..4] via 2x EOR3 per column
        let c0 = veor3q_u64(veor3q_u64(a0, a5, a10), a15, a20);
        let c1 = veor3q_u64(veor3q_u64(a1, a6, a11), a16, a21);
        let c2 = veor3q_u64(veor3q_u64(a2, a7, a12), a17, a22);
        let c3 = veor3q_u64(veor3q_u64(a3, a8, a13), a18, a23);
        let c4 = veor3q_u64(veor3q_u64(a4, a9, a14), a19, a24);

        // Theta D[0..4] via RAX1: Rn ^ ROTL(Rm, 1)
        let d0 = vrax1q_u64(c4, c1);
        let d1 = vrax1q_u64(c0, c2);
        let d2 = vrax1q_u64(c1, c3);
        let d3 = vrax1q_u64(c2, c4);
        let d4 = vrax1q_u64(c3, c0);

        // Fused Theta-XOR + Rho + Pi via EOR + 24x XAR (ROR(x ^ y, imm))
        let b0 = veorq_u64(a0, d0);
        let b10 = vxarq_u64::<63>(a1, d1);
        let b1 = vxarq_u64::<20>(a6, d1);
        let b6 = vxarq_u64::<44>(a9, d4);
        let b9 = vxarq_u64::<3>(a22, d2);
        let b22 = vxarq_u64::<25>(a14, d4);
        let b14 = vxarq_u64::<46>(a20, d0);
        let b20 = vxarq_u64::<2>(a2, d2);
        let b2 = vxarq_u64::<21>(a12, d2);
        let b12 = vxarq_u64::<39>(a13, d3);
        let b13 = vxarq_u64::<56>(a19, d4);
        let b19 = vxarq_u64::<8>(a23, d3);
        let b23 = vxarq_u64::<23>(a15, d0);
        let b15 = vxarq_u64::<37>(a4, d4);
        let b4 = vxarq_u64::<50>(a24, d4);
        let b24 = vxarq_u64::<62>(a21, d1);
        let b21 = vxarq_u64::<9>(a8, d3);
        let b8 = vxarq_u64::<19>(a16, d1);
        let b16 = vxarq_u64::<28>(a5, d0);
        let b5 = vxarq_u64::<36>(a3, d3);
        let b3 = vxarq_u64::<43>(a18, d3);
        let b18 = vxarq_u64::<49>(a17, d2);
        let b17 = vxarq_u64::<54>(a11, d1);
        let b11 = vxarq_u64::<58>(a7, d2);
        let b7 = vxarq_u64::<61>(a10, d0);

        // Chi via BCAX(a, c, b) = a ^ (c & !b), plus Iota
        a0 = veorq_u64(vbcaxq_u64(b0, b2, b1), vdupq_n_u64(rc));
        a1 = vbcaxq_u64(b1, b3, b2);
        a2 = vbcaxq_u64(b2, b4, b3);
        a3 = vbcaxq_u64(b3, b0, b4);
        a4 = vbcaxq_u64(b4, b1, b0);

        a5 = vbcaxq_u64(b5, b7, b6);
        a6 = vbcaxq_u64(b6, b8, b7);
        a7 = vbcaxq_u64(b7, b9, b8);
        a8 = vbcaxq_u64(b8, b5, b9);
        a9 = vbcaxq_u64(b9, b6, b5);

        a10 = vbcaxq_u64(b10, b12, b11);
        a11 = vbcaxq_u64(b11, b13, b12);
        a12 = vbcaxq_u64(b12, b14, b13);
        a13 = vbcaxq_u64(b13, b10, b14);
        a14 = vbcaxq_u64(b14, b11, b10);

        a15 = vbcaxq_u64(b15, b17, b16);
        a16 = vbcaxq_u64(b16, b18, b17);
        a17 = vbcaxq_u64(b17, b19, b18);
        a18 = vbcaxq_u64(b18, b15, b19);
        a19 = vbcaxq_u64(b19, b16, b15);

        a20 = vbcaxq_u64(b20, b22, b21);
        a21 = vbcaxq_u64(b21, b23, b22);
        a22 = vbcaxq_u64(b22, b24, b23);
        a23 = vbcaxq_u64(b23, b20, b24);
        a24 = vbcaxq_u64(b24, b21, b20);
    }

    a[0] = a0;
    a[1] = a1;
    a[2] = a2;
    a[3] = a3;
    a[4] = a4;
    a[5] = a5;
    a[6] = a6;
    a[7] = a7;
    a[8] = a8;
    a[9] = a9;
    a[10] = a10;
    a[11] = a11;
    a[12] = a12;
    a[13] = a13;
    a[14] = a14;
    a[15] = a15;
    a[16] = a16;
    a[17] = a17;
    a[18] = a18;
    a[19] = a19;
    a[20] = a20;
    a[21] = a21;
    a[22] = a22;
    a[23] = a23;
    a[24] = a24;
}

/// Zero-spill register-resident 2-way `FEAT_SHA3` `Keccak-p[1600, 24 - START]` over strided `u64` rows.
///
/// `base_ptr` points to 25 16-byte pairs spaced `STRIDE` bytes apart (16 for 2-way, 32 for 4-way, 64 for 8-way).
#[target_feature(enable = "neon,sha3")]
unsafe fn keccak_p1600_2x_strided_asm<const STRIDE: usize, const START: usize>(base_ptr: *mut u8) {
    let rc_ptr = KECCAK_RC[START..].as_ptr();
    let rounds: usize = 24 - START;
    if STRIDE == 32 {
        core::arch::asm!(
            "ldr q0,  [{st}, #0]",
            "ldr q1,  [{st}, #32]",
            "ldr q2,  [{st}, #64]",
            "ldr q3,  [{st}, #96]",
            "ldr q4,  [{st}, #128]",
            "ldr q5,  [{st}, #160]",
            "ldr q6,  [{st}, #192]",
            "ldr q7,  [{st}, #224]",
            "ldr q8,  [{st}, #256]",
            "ldr q9,  [{st}, #288]",
            "ldr q10, [{st}, #320]",
            "ldr q11, [{st}, #352]",
            "ldr q12, [{st}, #384]",
            "ldr q13, [{st}, #416]",
            "ldr q14, [{st}, #448]",
            "ldr q15, [{st}, #480]",
            "ldr q16, [{st}, #512]",
            "ldr q17, [{st}, #544]",
            "ldr q18, [{st}, #576]",
            "ldr q19, [{st}, #608]",
            "ldr q20, [{st}, #640]",
            "ldr q21, [{st}, #672]",
            "ldr q22, [{st}, #704]",
            "ldr q23, [{st}, #736]",
            "ldr q24, [{st}, #768]",

            "2:",
            "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
            "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
            "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
            "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
            "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
            "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
            "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
            "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
            "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
            "eor3 v29.16b, v29.16b, v19.16b, v24.16b",

            "rax1 v30.2d, v29.2d, v26.2d",
            "rax1 v31.2d, v25.2d, v27.2d",
            "rax1 v25.2d, v28.2d, v25.2d",
            "rax1 v28.2d, v26.2d, v28.2d",
            "rax1 v27.2d, v27.2d, v29.2d",

            "eor  v0.16b, v0.16b, v30.16b",
            "xar  v26.2d, v1.2d,  v31.2d, #63",
            "xar  v1.2d,  v6.2d,  v31.2d, #20",
            "xar  v6.2d,  v9.2d,  v25.2d, #44",
            "xar  v9.2d,  v22.2d, v28.2d, #3",
            "xar  v22.2d, v14.2d, v25.2d, #25",
            "xar  v14.2d, v20.2d, v30.2d, #46",
            "xar  v20.2d, v2.2d,  v28.2d, #2",
            "xar  v2.2d,  v12.2d, v28.2d, #21",
            "xar  v12.2d, v13.2d, v27.2d, #39",
            "xar  v13.2d, v19.2d, v25.2d, #56",
            "xar  v19.2d, v23.2d, v27.2d, #8",
            "xar  v23.2d, v15.2d, v30.2d, #23",
            "xar  v15.2d, v4.2d,  v25.2d, #37",
            "xar  v4.2d,  v24.2d, v25.2d, #50",
            "xar  v24.2d, v21.2d, v31.2d, #62",
            "xar  v21.2d, v8.2d,  v27.2d, #9",
            "xar  v8.2d,  v16.2d, v31.2d, #19",
            "xar  v16.2d, v5.2d,  v30.2d, #28",
            "xar  v5.2d,  v3.2d,  v27.2d, #36",
            "xar  v3.2d,  v18.2d, v27.2d, #43",
            "xar  v18.2d, v17.2d, v28.2d, #49",
            "xar  v17.2d, v11.2d, v31.2d, #54",
            "xar  v11.2d, v7.2d,  v28.2d, #58",
            "xar  v7.2d,  v10.2d, v30.2d, #61",
            "mov  v10.16b, v26.16b",

            "mov  v25.16b, v0.16b",
            "mov  v26.16b, v1.16b",
            "bcax v0.16b,  v0.16b, v2.16b,  v1.16b",
            "bcax v1.16b,  v1.16b, v3.16b,  v2.16b",
            "bcax v2.16b,  v2.16b, v4.16b,  v3.16b",
            "bcax v3.16b,  v3.16b, v25.16b, v4.16b",
            "bcax v4.16b,  v4.16b, v26.16b, v25.16b",

            "mov  v25.16b, v5.16b",
            "mov  v26.16b, v6.16b",
            "bcax v5.16b,  v5.16b, v7.16b,  v6.16b",
            "bcax v6.16b,  v6.16b, v8.16b,  v7.16b",
            "bcax v7.16b,  v7.16b, v9.16b,  v8.16b",
            "bcax v8.16b,  v8.16b, v25.16b, v9.16b",
            "bcax v9.16b,  v9.16b, v26.16b, v25.16b",

            "mov  v25.16b, v10.16b",
            "mov  v26.16b, v11.16b",
            "bcax v10.16b, v10.16b, v12.16b, v11.16b",
            "bcax v11.16b, v11.16b, v13.16b, v12.16b",
            "bcax v12.16b, v12.16b, v14.16b, v13.16b",
            "bcax v13.16b, v13.16b, v25.16b, v14.16b",
            "bcax v14.16b, v14.16b, v26.16b, v25.16b",

            "mov  v25.16b, v15.16b",
            "mov  v26.16b, v16.16b",
            "bcax v15.16b, v15.16b, v17.16b, v16.16b",
            "bcax v16.16b, v16.16b, v18.16b, v17.16b",
            "bcax v17.16b, v17.16b, v19.16b, v18.16b",
            "bcax v18.16b, v18.16b, v25.16b, v19.16b",
            "bcax v19.16b, v19.16b, v26.16b, v25.16b",

            "mov  v25.16b, v20.16b",
            "mov  v26.16b, v21.16b",
            "bcax v20.16b, v20.16b, v22.16b, v21.16b",
            "bcax v21.16b, v21.16b, v23.16b, v22.16b",
            "bcax v22.16b, v22.16b, v24.16b, v23.16b",
            "bcax v23.16b, v23.16b, v25.16b, v24.16b",
            "bcax v24.16b, v24.16b, v26.16b, v25.16b",

            "ld1r {{v25.2d}}, [{rc}], #8",
            "eor  v0.16b, v0.16b, v25.16b",

            "subs {cnt}, {cnt}, #1",
            "b.ne 2b",

            "str q0,  [{st}, #0]",
            "str q1,  [{st}, #32]",
            "str q2,  [{st}, #64]",
            "str q3,  [{st}, #96]",
            "str q4,  [{st}, #128]",
            "str q5,  [{st}, #160]",
            "str q6,  [{st}, #192]",
            "str q7,  [{st}, #224]",
            "str q8,  [{st}, #256]",
            "str q9,  [{st}, #288]",
            "str q10, [{st}, #320]",
            "str q11, [{st}, #352]",
            "str q12, [{st}, #384]",
            "str q13, [{st}, #416]",
            "str q14, [{st}, #448]",
            "str q15, [{st}, #480]",
            "str q16, [{st}, #512]",
            "str q17, [{st}, #544]",
            "str q18, [{st}, #576]",
            "str q19, [{st}, #608]",
            "str q20, [{st}, #640]",
            "str q21, [{st}, #672]",
            "str q22, [{st}, #704]",
            "str q23, [{st}, #736]",
            "str q24, [{st}, #768]",

            st = in(reg) base_ptr,
            rc = inout(reg) rc_ptr => _,
            cnt = inout(reg) rounds => _,
            out("v0") _, out("v1") _, out("v2") _, out("v3") _,
            out("v4") _, out("v5") _, out("v6") _, out("v7") _,
            out("v8") _, out("v9") _, out("v10") _, out("v11") _,
            out("v12") _, out("v13") _, out("v14") _, out("v15") _,
            out("v16") _, out("v17") _, out("v18") _, out("v19") _,
            out("v20") _, out("v21") _, out("v22") _, out("v23") _,
            out("v24") _, out("v25") _, out("v26") _, out("v27") _,
            out("v28") _, out("v29") _, out("v30") _, out("v31") _,
            options(nostack),
        );
    } else {
        // STRIDE == 64 (8-way state array)
        core::arch::asm!(
            "ldr q0,  [{st}, #0]",
            "ldr q1,  [{st}, #64]",
            "ldr q2,  [{st}, #128]",
            "ldr q3,  [{st}, #192]",
            "ldr q4,  [{st}, #256]",
            "ldr q5,  [{st}, #320]",
            "ldr q6,  [{st}, #384]",
            "ldr q7,  [{st}, #448]",
            "ldr q8,  [{st}, #512]",
            "ldr q9,  [{st}, #576]",
            "ldr q10, [{st}, #640]",
            "ldr q11, [{st}, #704]",
            "ldr q12, [{st}, #768]",
            "ldr q13, [{st}, #832]",
            "ldr q14, [{st}, #896]",
            "ldr q15, [{st}, #960]",
            "ldr q16, [{st}, #1024]",
            "ldr q17, [{st}, #1088]",
            "ldr q18, [{st}, #1152]",
            "ldr q19, [{st}, #1216]",
            "ldr q20, [{st}, #1280]",
            "ldr q21, [{st}, #1344]",
            "ldr q22, [{st}, #1408]",
            "ldr q23, [{st}, #1472]",
            "ldr q24, [{st}, #1536]",

            "2:",
            "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
            "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
            "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
            "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
            "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
            "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
            "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
            "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
            "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
            "eor3 v29.16b, v29.16b, v19.16b, v24.16b",

            "rax1 v30.2d, v29.2d, v26.2d",
            "rax1 v31.2d, v25.2d, v27.2d",
            "rax1 v25.2d, v28.2d, v25.2d",
            "rax1 v28.2d, v26.2d, v28.2d",
            "rax1 v27.2d, v27.2d, v29.2d",

            "eor  v0.16b, v0.16b, v30.16b",
            "xar  v26.2d, v1.2d,  v31.2d, #63",
            "xar  v1.2d,  v6.2d,  v31.2d, #20",
            "xar  v6.2d,  v9.2d,  v25.2d, #44",
            "xar  v9.2d,  v22.2d, v28.2d, #3",
            "xar  v22.2d, v14.2d, v25.2d, #25",
            "xar  v14.2d, v20.2d, v30.2d, #46",
            "xar  v20.2d, v2.2d,  v28.2d, #2",
            "xar  v2.2d,  v12.2d, v28.2d, #21",
            "xar  v12.2d, v13.2d, v27.2d, #39",
            "xar  v13.2d, v19.2d, v25.2d, #56",
            "xar  v19.2d, v23.2d, v27.2d, #8",
            "xar  v23.2d, v15.2d, v30.2d, #23",
            "xar  v15.2d, v4.2d,  v25.2d, #37",
            "xar  v4.2d,  v24.2d, v25.2d, #50",
            "xar  v24.2d, v21.2d, v31.2d, #62",
            "xar  v21.2d, v8.2d,  v27.2d, #9",
            "xar  v8.2d,  v16.2d, v31.2d, #19",
            "xar  v16.2d, v5.2d,  v30.2d, #28",
            "xar  v5.2d,  v3.2d,  v27.2d, #36",
            "xar  v3.2d,  v18.2d, v27.2d, #43",
            "xar  v18.2d, v17.2d, v28.2d, #49",
            "xar  v17.2d, v11.2d, v31.2d, #54",
            "xar  v11.2d, v7.2d,  v28.2d, #58",
            "xar  v7.2d,  v10.2d, v30.2d, #61",
            "mov  v10.16b, v26.16b",

            "mov  v25.16b, v0.16b",
            "mov  v26.16b, v1.16b",
            "bcax v0.16b,  v0.16b, v2.16b,  v1.16b",
            "bcax v1.16b,  v1.16b, v3.16b,  v2.16b",
            "bcax v2.16b,  v2.16b, v4.16b,  v3.16b",
            "bcax v3.16b,  v3.16b, v25.16b, v4.16b",
            "bcax v4.16b,  v4.16b, v26.16b, v25.16b",

            "mov  v25.16b, v5.16b",
            "mov  v26.16b, v6.16b",
            "bcax v5.16b,  v5.16b, v7.16b,  v6.16b",
            "bcax v6.16b,  v6.16b, v8.16b,  v7.16b",
            "bcax v7.16b,  v7.16b, v9.16b,  v8.16b",
            "bcax v8.16b,  v8.16b, v25.16b, v9.16b",
            "bcax v9.16b,  v9.16b, v26.16b, v25.16b",

            "mov  v25.16b, v10.16b",
            "mov  v26.16b, v11.16b",
            "bcax v10.16b, v10.16b, v12.16b, v11.16b",
            "bcax v11.16b, v11.16b, v13.16b, v12.16b",
            "bcax v12.16b, v12.16b, v14.16b, v13.16b",
            "bcax v13.16b, v13.16b, v25.16b, v14.16b",
            "bcax v14.16b, v14.16b, v26.16b, v25.16b",

            "mov  v25.16b, v15.16b",
            "mov  v26.16b, v16.16b",
            "bcax v15.16b, v15.16b, v17.16b, v16.16b",
            "bcax v16.16b, v16.16b, v18.16b, v17.16b",
            "bcax v17.16b, v17.16b, v19.16b, v18.16b",
            "bcax v18.16b, v18.16b, v25.16b, v19.16b",
            "bcax v19.16b, v19.16b, v26.16b, v25.16b",

            "mov  v25.16b, v20.16b",
            "mov  v26.16b, v21.16b",
            "bcax v20.16b, v20.16b, v22.16b, v21.16b",
            "bcax v21.16b, v21.16b, v23.16b, v22.16b",
            "bcax v22.16b, v22.16b, v24.16b, v23.16b",
            "bcax v23.16b, v23.16b, v25.16b, v24.16b",
            "bcax v24.16b, v24.16b, v26.16b, v25.16b",

            "ld1r {{v25.2d}}, [{rc}], #8",
            "eor  v0.16b, v0.16b, v25.16b",

            "subs {cnt}, {cnt}, #1",
            "b.ne 2b",

            "str q0,  [{st}, #0]",
            "str q1,  [{st}, #64]",
            "str q2,  [{st}, #128]",
            "str q3,  [{st}, #192]",
            "str q4,  [{st}, #256]",
            "str q5,  [{st}, #320]",
            "str q6,  [{st}, #384]",
            "str q7,  [{st}, #448]",
            "str q8,  [{st}, #512]",
            "str q9,  [{st}, #576]",
            "str q10, [{st}, #640]",
            "str q11, [{st}, #704]",
            "str q12, [{st}, #768]",
            "str q13, [{st}, #832]",
            "str q14, [{st}, #896]",
            "str q15, [{st}, #960]",
            "str q16, [{st}, #1024]",
            "str q17, [{st}, #1088]",
            "str q18, [{st}, #1152]",
            "str q19, [{st}, #1216]",
            "str q20, [{st}, #1280]",
            "str q21, [{st}, #1344]",
            "str q22, [{st}, #1408]",
            "str q23, [{st}, #1472]",
            "str q24, [{st}, #1536]",

            st = in(reg) base_ptr,
            rc = inout(reg) rc_ptr => _,
            cnt = inout(reg) rounds => _,
            out("v0") _, out("v1") _, out("v2") _, out("v3") _,
            out("v4") _, out("v5") _, out("v6") _, out("v7") _,
            out("v8") _, out("v9") _, out("v10") _, out("v11") _,
            out("v12") _, out("v13") _, out("v14") _, out("v15") _,
            out("v16") _, out("v17") _, out("v18") _, out("v19") _,
            out("v20") _, out("v21") _, out("v22") _, out("v23") _,
            out("v24") _, out("v25") _, out("v26") _, out("v27") _,
            out("v28") _, out("v29") _, out("v30") _, out("v31") _,
            options(nostack),
        );
    }
}

/// Zero-spill single-sponge `Keccak-p[1600, 24 - START]` executed in lane 0 of `v0..v24` using `FEAT_SHA3`.
#[target_feature(enable = "neon,sha3")]
unsafe fn keccak_p1600_1x_sha3_rounds<const START: usize>(state: &mut [u64; 25]) {
    let st_ptr = state.as_mut_ptr().cast::<u8>();
    let rc_ptr = KECCAK_RC[START..].as_ptr();
    let rounds: usize = 24 - START;
    core::arch::asm!(
        "ldr d0,  [{st}, #0]",
        "ldr d1,  [{st}, #8]",
        "ldr d2,  [{st}, #16]",
        "ldr d3,  [{st}, #24]",
        "ldr d4,  [{st}, #32]",
        "ldr d5,  [{st}, #40]",
        "ldr d6,  [{st}, #48]",
        "ldr d7,  [{st}, #56]",
        "ldr d8,  [{st}, #64]",
        "ldr d9,  [{st}, #72]",
        "ldr d10, [{st}, #80]",
        "ldr d11, [{st}, #88]",
        "ldr d12, [{st}, #96]",
        "ldr d13, [{st}, #104]",
        "ldr d14, [{st}, #112]",
        "ldr d15, [{st}, #120]",
        "ldr d16, [{st}, #128]",
        "ldr d17, [{st}, #136]",
        "ldr d18, [{st}, #144]",
        "ldr d19, [{st}, #152]",
        "ldr d20, [{st}, #160]",
        "ldr d21, [{st}, #168]",
        "ldr d22, [{st}, #176]",
        "ldr d23, [{st}, #184]",
        "ldr d24, [{st}, #192]",

        "2:",
        "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
        "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
        "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
        "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
        "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
        "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
        "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
        "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
        "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
        "eor3 v29.16b, v29.16b, v19.16b, v24.16b",

        "rax1 v30.2d, v29.2d, v26.2d",
        "rax1 v31.2d, v25.2d, v27.2d",
        "rax1 v25.2d, v28.2d, v25.2d",
        "rax1 v28.2d, v26.2d, v28.2d",
        "rax1 v27.2d, v27.2d, v29.2d",

        "eor  v0.16b, v0.16b, v30.16b",
        "xar  v26.2d, v1.2d,  v31.2d, #63",
        "xar  v1.2d,  v6.2d,  v31.2d, #20",
        "xar  v6.2d,  v9.2d,  v25.2d, #44",
        "xar  v9.2d,  v22.2d, v28.2d, #3",
        "xar  v22.2d, v14.2d, v25.2d, #25",
        "xar  v14.2d, v20.2d, v30.2d, #46",
        "xar  v20.2d, v2.2d,  v28.2d, #2",
        "xar  v2.2d,  v12.2d, v28.2d, #21",
        "xar  v12.2d, v13.2d, v27.2d, #39",
        "xar  v13.2d, v19.2d, v25.2d, #56",
        "xar  v19.2d, v23.2d, v27.2d, #8",
        "xar  v23.2d, v15.2d, v30.2d, #23",
        "xar  v15.2d, v4.2d,  v25.2d, #37",
        "xar  v4.2d,  v24.2d, v25.2d, #50",
        "xar  v24.2d, v21.2d, v31.2d, #62",
        "xar  v21.2d, v8.2d,  v27.2d, #9",
        "xar  v8.2d,  v16.2d, v31.2d, #19",
        "xar  v16.2d, v5.2d,  v30.2d, #28",
        "xar  v5.2d,  v3.2d,  v27.2d, #36",
        "xar  v3.2d,  v18.2d, v27.2d, #43",
        "xar  v18.2d, v17.2d, v28.2d, #49",
        "xar  v17.2d, v11.2d, v31.2d, #54",
        "xar  v11.2d, v7.2d,  v28.2d, #58",
        "xar  v7.2d,  v10.2d, v30.2d, #61",
        "mov  v10.16b, v26.16b",

        "mov  v25.16b, v0.16b",
        "mov  v26.16b, v1.16b",
        "bcax v0.16b,  v0.16b, v2.16b,  v1.16b",
        "bcax v1.16b,  v1.16b, v3.16b,  v2.16b",
        "bcax v2.16b,  v2.16b, v4.16b,  v3.16b",
        "bcax v3.16b,  v3.16b, v25.16b, v4.16b",
        "bcax v4.16b,  v4.16b, v26.16b, v25.16b",

        "mov  v25.16b, v5.16b",
        "mov  v26.16b, v6.16b",
        "bcax v5.16b,  v5.16b, v7.16b,  v6.16b",
        "bcax v6.16b,  v6.16b, v8.16b,  v7.16b",
        "bcax v7.16b,  v7.16b, v9.16b,  v8.16b",
        "bcax v8.16b,  v8.16b, v25.16b, v9.16b",
        "bcax v9.16b,  v9.16b, v26.16b, v25.16b",

        "mov  v25.16b, v10.16b",
        "mov  v26.16b, v11.16b",
        "bcax v10.16b, v10.16b, v12.16b, v11.16b",
        "bcax v11.16b, v11.16b, v13.16b, v12.16b",
        "bcax v12.16b, v12.16b, v14.16b, v13.16b",
        "bcax v13.16b, v13.16b, v25.16b, v14.16b",
        "bcax v14.16b, v14.16b, v26.16b, v25.16b",

        "mov  v25.16b, v15.16b",
        "mov  v26.16b, v16.16b",
        "bcax v15.16b, v15.16b, v17.16b, v16.16b",
        "bcax v16.16b, v16.16b, v18.16b, v17.16b",
        "bcax v17.16b, v17.16b, v19.16b, v18.16b",
        "bcax v18.16b, v18.16b, v25.16b, v19.16b",
        "bcax v19.16b, v19.16b, v26.16b, v25.16b",

        "mov  v25.16b, v20.16b",
        "mov  v26.16b, v21.16b",
        "bcax v20.16b, v20.16b, v22.16b, v21.16b",
        "bcax v21.16b, v21.16b, v23.16b, v22.16b",
        "bcax v22.16b, v22.16b, v24.16b, v23.16b",
        "bcax v23.16b, v23.16b, v25.16b, v24.16b",
        "bcax v24.16b, v24.16b, v26.16b, v25.16b",

        "ldr d25, [{rc}], #8",
        "eor v0.16b, v0.16b, v25.16b",

        "subs {cnt}, {cnt}, #1",
        "b.ne 2b",

        "str d0,  [{st}, #0]",
        "str d1,  [{st}, #8]",
        "str d2,  [{st}, #16]",
        "str d3,  [{st}, #24]",
        "str d4,  [{st}, #32]",
        "str d5,  [{st}, #40]",
        "str d6,  [{st}, #48]",
        "str d7,  [{st}, #56]",
        "str d8,  [{st}, #64]",
        "str d9,  [{st}, #72]",
        "str d10, [{st}, #80]",
        "str d11, [{st}, #88]",
        "str d12, [{st}, #96]",
        "str d13, [{st}, #104]",
        "str d14, [{st}, #112]",
        "str d15, [{st}, #120]",
        "str d16, [{st}, #128]",
        "str d17, [{st}, #136]",
        "str d18, [{st}, #144]",
        "str d19, [{st}, #152]",
        "str d20, [{st}, #160]",
        "str d21, [{st}, #168]",
        "str d22, [{st}, #176]",
        "str d23, [{st}, #184]",
        "str d24, [{st}, #192]",

        st = in(reg) st_ptr,
        rc = inout(reg) rc_ptr => _,
        cnt = inout(reg) rounds => _,
        out("v0") _, out("v1") _, out("v2") _, out("v3") _,
        out("v4") _, out("v5") _, out("v6") _, out("v7") _,
        out("v8") _, out("v9") _, out("v10") _, out("v11") _,
        out("v12") _, out("v13") _, out("v14") _, out("v15") _,
        out("v16") _, out("v17") _, out("v18") _, out("v19") _,
        out("v20") _, out("v21") _, out("v22") _, out("v23") _,
        out("v24") _, out("v25") _, out("v26") _, out("v27") _,
        out("v28") _, out("v29") _, out("v30") _, out("v31") _,
        options(nostack),
    );
}

/// Zero-spill single-sponge Keccak-f[1600] (24 rounds) using `FEAT_SHA3`.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_f1600_1x_sha3(state: &mut [u64; 25]) {
    keccak_p1600_1x_sha3_rounds::<0>(state);
}

/// Zero-spill single-sponge `Keccak-p[1600, 12]` (`RC[12..24]`) using `FEAT_SHA3`.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_p1600_12_1x_sha3(state: &mut [u64; 25]) {
    keccak_p1600_1x_sha3_rounds::<12>(state);
}

/// Hardware `FEAT_SHA3` FIPS-202 SHA3-256 over arbitrary byte slices.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn sha3_256_sha3(data: &[u8]) -> [u8; 32] {
    let mut state = [0u64; 25];
    let mut chunks = data.chunks_exact(SHA3_256_RATE);
    for chunk in &mut chunks {
        for (i, w) in chunk.chunks_exact(8).enumerate() {
            state[i] ^= u64::from_le_bytes(w.try_into().unwrap());
        }
        keccak_f1600_1x_sha3(&mut state);
    }

    let rem = chunks.remainder();
    let mut last = [0u8; SHA3_256_RATE];
    last[..rem.len()].copy_from_slice(rem);
    last[rem.len()] ^= 0x06;
    last[SHA3_256_RATE - 1] ^= 0x80;
    for (i, w) in last.chunks_exact(8).enumerate() {
        state[i] ^= u64::from_le_bytes(w.try_into().unwrap());
    }
    keccak_f1600_1x_sha3(&mut state);

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

/// 4-way Keccak-f[1600] using hardware `FEAT_SHA3` (`veor3q_u64`, `vrax1q_u64`, `vxarq_u64`,
/// `vbcaxq_u64`) via two lockstep 2-way 128-bit passes.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_f1600_4x_sha3(state: &mut [[u64; 4]; 25]) {
    let base = state.as_mut_ptr().cast::<u8>();
    keccak_p1600_2x_strided_asm::<32, 0>(base);
    keccak_p1600_2x_strided_asm::<32, 0>(base.add(16));
}

/// 4-way `Keccak-p[1600, 12]` (`RC[12..24]`, TurboSHAKE256) using hardware `FEAT_SHA3`.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_p1600_12_4x_sha3(state: &mut [[u64; 4]; 25]) {
    let base = state.as_mut_ptr().cast::<u8>();
    keccak_p1600_2x_strided_asm::<32, 12>(base);
    keccak_p1600_2x_strided_asm::<32, 12>(base.add(16));
}

/// Intrinsic-based 4-way Keccak-f[1600] (`veor3q_u64`/`vrax1q_u64`/`vxarq_u64`/`vbcaxq_u64`)
/// provided for direct verification and parity testing.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_f1600_4x_sha3_intrinsics(state: &mut [[u64; 4]; 25]) {
    for half in 0..2 {
        let mut v = [vdupq_n_u64(0); 25];
        for i in 0..25 {
            v[i] = vld1q_u64(state[i].as_ptr().add(half * 2));
        }
        keccak_f1600_2x_intrinsics(&mut v);
        for i in 0..25 {
            vst1q_u64(state[i].as_mut_ptr().add(half * 2), v[i]);
        }
    }
}

/// 8-way Keccak-f[1600] using hardware `FEAT_SHA3` across four 2-way zero-spill passes.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_f1600_8x_sha3(state: &mut [[u64; 8]; 25]) {
    let base = state.as_mut_ptr().cast::<u8>();
    keccak_p1600_2x_strided_asm::<64, 0>(base);
    keccak_p1600_2x_strided_asm::<64, 0>(base.add(16));
    keccak_p1600_2x_strided_asm::<64, 0>(base.add(32));
    keccak_p1600_2x_strided_asm::<64, 0>(base.add(48));
}

/// 8-way `Keccak-p[1600, 12]` (`RC[12..24]`, TurboSHAKE256) using hardware `FEAT_SHA3`.
#[target_feature(enable = "neon,sha3")]
pub unsafe fn keccak_p1600_12_8x_sha3(state: &mut [[u64; 8]; 25]) {
    let base = state.as_mut_ptr().cast::<u8>();
    keccak_p1600_2x_strided_asm::<64, 12>(base);
    keccak_p1600_2x_strided_asm::<64, 12>(base.add(16));
    keccak_p1600_2x_strided_asm::<64, 12>(base.add(32));
    keccak_p1600_2x_strided_asm::<64, 12>(base.add(48));
}

/// Fused in-register 2-way 32-byte SHA3-256 chain `H^steps` (`0x06` / `0x80` padding in-register,
/// zero memory loads/stores between chain steps!).
///
/// `pair_words` holds `[[w0_a, w0_b], [w1_a, w1_b], [w2_a, w2_b], [w3_a, w3_b]]` (64 bytes).
#[target_feature(enable = "neon,sha3")]
pub unsafe fn sha3_chain_2x_sha3(pair_words: &mut [[u64; 2]; 4], steps: u32) {
    if steps == 0 {
        return;
    }
    let ptr = pair_words.as_mut_ptr().cast::<u8>();
    let rc_base = KECCAK_RC.as_ptr();
    let pad06: u64 = 0x06;
    let pad80: u64 = 0x8000_0000_0000_0000;
    let steps_u64 = steps as u64;

    core::arch::asm!(
        "ldr q0, [{p}, #0]",
        "ldr q1, [{p}, #16]",
        "ldr q2, [{p}, #32]",
        "ldr q3, [{p}, #48]",

        "1:",
        // Set 32-byte SHA3-256 padding directly in registers (zero byte copies)
        "dup v4.2d, {p06}",
        "movi v5.2d, #0",
        "movi v6.2d, #0",
        "movi v7.2d, #0",
        "movi v8.2d, #0",
        "movi v9.2d, #0",
        "movi v10.2d, #0",
        "movi v11.2d, #0",
        "movi v12.2d, #0",
        "movi v13.2d, #0",
        "movi v14.2d, #0",
        "movi v15.2d, #0",
        "dup v16.2d, {p80}",
        "movi v17.2d, #0",
        "movi v18.2d, #0",
        "movi v19.2d, #0",
        "movi v20.2d, #0",
        "movi v21.2d, #0",
        "movi v22.2d, #0",
        "movi v23.2d, #0",
        "movi v24.2d, #0",

        "mov {rc}, {rc0}",
        "mov {rnd}, #24",
        "2:",
        "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
        "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
        "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
        "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
        "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
        "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
        "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
        "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
        "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
        "eor3 v29.16b, v29.16b, v19.16b, v24.16b",

        "rax1 v30.2d, v29.2d, v26.2d",
        "rax1 v31.2d, v25.2d, v27.2d",
        "rax1 v25.2d, v28.2d, v25.2d",
        "rax1 v28.2d, v26.2d, v28.2d",
        "rax1 v27.2d, v27.2d, v29.2d",

        "eor  v0.16b, v0.16b, v30.16b",
        "xar  v26.2d, v1.2d,  v31.2d, #63",
        "xar  v1.2d,  v6.2d,  v31.2d, #20",
        "xar  v6.2d,  v9.2d,  v25.2d, #44",
        "xar  v9.2d,  v22.2d, v28.2d, #3",
        "xar  v22.2d, v14.2d, v25.2d, #25",
        "xar  v14.2d, v20.2d, v30.2d, #46",
        "xar  v20.2d, v2.2d,  v28.2d, #2",
        "xar  v2.2d,  v12.2d, v28.2d, #21",
        "xar  v12.2d, v13.2d, v27.2d, #39",
        "xar  v13.2d, v19.2d, v25.2d, #56",
        "xar  v19.2d, v23.2d, v27.2d, #8",
        "xar  v23.2d, v15.2d, v30.2d, #23",
        "xar  v15.2d, v4.2d,  v25.2d, #37",
        "xar  v4.2d,  v24.2d, v25.2d, #50",
        "xar  v24.2d, v21.2d, v31.2d, #62",
        "xar  v21.2d, v8.2d,  v27.2d, #9",
        "xar  v8.2d,  v16.2d, v31.2d, #19",
        "xar  v16.2d, v5.2d,  v30.2d, #28",
        "xar  v5.2d,  v3.2d,  v27.2d, #36",
        "xar  v3.2d,  v18.2d, v27.2d, #43",
        "xar  v18.2d, v17.2d, v28.2d, #49",
        "xar  v17.2d, v11.2d, v31.2d, #54",
        "xar  v11.2d, v7.2d,  v28.2d, #58",
        "xar  v7.2d,  v10.2d, v30.2d, #61",
        "mov  v10.16b, v26.16b",

        "mov  v25.16b, v0.16b",
        "mov  v26.16b, v1.16b",
        "bcax v0.16b,  v0.16b, v2.16b,  v1.16b",
        "bcax v1.16b,  v1.16b, v3.16b,  v2.16b",
        "bcax v2.16b,  v2.16b, v4.16b,  v3.16b",
        "bcax v3.16b,  v3.16b, v25.16b, v4.16b",
        "bcax v4.16b,  v4.16b, v26.16b, v25.16b",

        "mov  v25.16b, v5.16b",
        "mov  v26.16b, v6.16b",
        "bcax v5.16b,  v5.16b, v7.16b,  v6.16b",
        "bcax v6.16b,  v6.16b, v8.16b,  v7.16b",
        "bcax v7.16b,  v7.16b, v9.16b,  v8.16b",
        "bcax v8.16b,  v8.16b, v25.16b, v9.16b",
        "bcax v9.16b,  v9.16b, v26.16b, v25.16b",

        "mov  v25.16b, v10.16b",
        "mov  v26.16b, v11.16b",
        "bcax v10.16b, v10.16b, v12.16b, v11.16b",
        "bcax v11.16b, v11.16b, v13.16b, v12.16b",
        "bcax v12.16b, v12.16b, v14.16b, v13.16b",
        "bcax v13.16b, v13.16b, v25.16b, v14.16b",
        "bcax v14.16b, v14.16b, v26.16b, v25.16b",

        "mov  v25.16b, v15.16b",
        "mov  v26.16b, v16.16b",
        "bcax v15.16b, v15.16b, v17.16b, v16.16b",
        "bcax v16.16b, v16.16b, v18.16b, v17.16b",
        "bcax v17.16b, v17.16b, v19.16b, v18.16b",
        "bcax v18.16b, v18.16b, v25.16b, v19.16b",
        "bcax v19.16b, v19.16b, v26.16b, v25.16b",

        "mov  v25.16b, v20.16b",
        "mov  v26.16b, v21.16b",
        "bcax v20.16b, v20.16b, v22.16b, v21.16b",
        "bcax v21.16b, v21.16b, v23.16b, v22.16b",
        "bcax v22.16b, v22.16b, v24.16b, v23.16b",
        "bcax v23.16b, v23.16b, v25.16b, v24.16b",
        "bcax v24.16b, v24.16b, v26.16b, v25.16b",

        "ld1r {{v25.2d}}, [{rc}], #8",
        "eor  v0.16b, v0.16b, v25.16b",

        "subs {rnd}, {rnd}, #1",
        "b.ne 2b",

        "subs {steps}, {steps}, #1",
        "b.ne 1b",

        "str q0, [{p}, #0]",
        "str q1, [{p}, #16]",
        "str q2, [{p}, #32]",
        "str q3, [{p}, #48]",

        p = in(reg) ptr,
        rc0 = in(reg) rc_base,
        rc = out(reg) _,
        rnd = out(reg) _,
        p06 = in(reg) pad06,
        p80 = in(reg) pad80,
        steps = inout(reg) steps_u64 => _,
        out("v0") _, out("v1") _, out("v2") _, out("v3") _,
        out("v4") _, out("v5") _, out("v6") _, out("v7") _,
        out("v8") _, out("v9") _, out("v10") _, out("v11") _,
        out("v12") _, out("v13") _, out("v14") _, out("v15") _,
        out("v16") _, out("v17") _, out("v18") _, out("v19") _,
        out("v20") _, out("v21") _, out("v22") _, out("v23") _,
        out("v24") _, out("v25") _, out("v26") _, out("v27") _,
        out("v28") _, out("v29") _, out("v30") _, out("v31") _,
        options(nostack),
    );
}

/// Fused in-register 2-way 40-byte PoW batch kernel `H(core[32] | nonce[8])` using `FEAT_SHA3`.
#[cfg(test)]
#[target_feature(enable = "neon,sha3")]
pub unsafe fn mine_pow_2x_scan_sha3(
    core_words: &[u64; 4],
    start_nonce: u64,
    pairs: u64,
    upper_limb3_max: u64,
) -> u64 {
    if pairs == 0 {
        return u64::MAX;
    }
    let c0 = core_words[0];
    let c1 = core_words[1];
    let c2 = core_words[2];
    let c3 = core_words[3];
    let rc_base = KECCAK_RC.as_ptr();
    let pad06: u64 = 0x06;
    let pad80: u64 = 0x8000_0000_0000_0000;
    let mut found: u64 = u64::MAX;

    core::arch::asm!(
        "1:",
        "dup v0.2d, {c0}",
        "dup v1.2d, {c1}",
        "dup v2.2d, {c2}",
        "dup v3.2d, {c3}",
        "add {tmp}, {n}, #1",
        "ins v4.d[0], {n}",
        "ins v4.d[1], {tmp}",
        "dup v5.2d, {p06}",
        "movi v6.2d, #0",
        "movi v7.2d, #0",
        "movi v8.2d, #0",
        "movi v9.2d, #0",
        "movi v10.2d, #0",
        "movi v11.2d, #0",
        "movi v12.2d, #0",
        "movi v13.2d, #0",
        "movi v14.2d, #0",
        "movi v15.2d, #0",
        "dup v16.2d, {p80}",
        "movi v17.2d, #0",
        "movi v18.2d, #0",
        "movi v19.2d, #0",
        "movi v20.2d, #0",
        "movi v21.2d, #0",
        "movi v22.2d, #0",
        "movi v23.2d, #0",
        "movi v24.2d, #0",

        "mov {rc}, {rc0}",
        "mov {rnd}, #24",
        "2:",
        "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
        "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
        "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
        "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
        "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
        "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
        "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
        "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
        "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
        "eor3 v29.16b, v29.16b, v19.16b, v24.16b",

        "rax1 v30.2d, v29.2d, v26.2d",
        "rax1 v31.2d, v25.2d, v27.2d",
        "rax1 v25.2d, v28.2d, v25.2d",
        "rax1 v28.2d, v26.2d, v28.2d",
        "rax1 v27.2d, v27.2d, v29.2d",

        "eor  v0.16b, v0.16b, v30.16b",
        "xar  v26.2d, v1.2d,  v31.2d, #63",
        "xar  v1.2d,  v6.2d,  v31.2d, #20",
        "xar  v6.2d,  v9.2d,  v25.2d, #44",
        "xar  v9.2d,  v22.2d, v28.2d, #3",
        "xar  v22.2d, v14.2d, v25.2d, #25",
        "xar  v14.2d, v20.2d, v30.2d, #46",
        "xar  v20.2d, v2.2d,  v28.2d, #2",
        "xar  v2.2d,  v12.2d, v28.2d, #21",
        "xar  v12.2d, v13.2d, v27.2d, #39",
        "xar  v13.2d, v19.2d, v25.2d, #56",
        "xar  v19.2d, v23.2d, v27.2d, #8",
        "xar  v23.2d, v15.2d, v30.2d, #23",
        "xar  v15.2d, v4.2d,  v25.2d, #37",
        "xar  v4.2d,  v24.2d, v25.2d, #50",
        "xar  v24.2d, v21.2d, v31.2d, #62",
        "xar  v21.2d, v8.2d,  v27.2d, #9",
        "xar  v8.2d,  v16.2d, v31.2d, #19",
        "xar  v16.2d, v5.2d,  v30.2d, #28",
        "xar  v5.2d,  v3.2d,  v27.2d, #36",
        "xar  v3.2d,  v18.2d, v27.2d, #43",
        "xar  v18.2d, v17.2d, v28.2d, #49",
        "xar  v17.2d, v11.2d, v31.2d, #54",
        "xar  v11.2d, v7.2d,  v28.2d, #58",
        "xar  v7.2d,  v10.2d, v30.2d, #61",
        "mov  v10.16b, v26.16b",

        "mov  v25.16b, v0.16b",
        "mov  v26.16b, v1.16b",
        "bcax v0.16b,  v0.16b, v2.16b,  v1.16b",
        "bcax v1.16b,  v1.16b, v3.16b,  v2.16b",
        "bcax v2.16b,  v2.16b, v4.16b,  v3.16b",
        "bcax v3.16b,  v3.16b, v25.16b, v4.16b",
        "bcax v4.16b,  v4.16b, v26.16b, v25.16b",

        "mov  v25.16b, v5.16b",
        "mov  v26.16b, v6.16b",
        "bcax v5.16b,  v5.16b, v7.16b,  v6.16b",
        "bcax v6.16b,  v6.16b, v8.16b,  v7.16b",
        "bcax v7.16b,  v7.16b, v9.16b,  v8.16b",
        "bcax v8.16b,  v8.16b, v25.16b, v9.16b",
        "bcax v9.16b,  v9.16b, v26.16b, v25.16b",

        "mov  v25.16b, v10.16b",
        "mov  v26.16b, v11.16b",
        "bcax v10.16b, v10.16b, v12.16b, v11.16b",
        "bcax v11.16b, v11.16b, v13.16b, v12.16b",
        "bcax v12.16b, v12.16b, v14.16b, v13.16b",
        "bcax v13.16b, v13.16b, v25.16b, v14.16b",
        "bcax v14.16b, v14.16b, v26.16b, v25.16b",

        "mov  v25.16b, v15.16b",
        "mov  v26.16b, v16.16b",
        "bcax v15.16b, v15.16b, v17.16b, v16.16b",
        "bcax v16.16b, v16.16b, v18.16b, v17.16b",
        "bcax v17.16b, v17.16b, v19.16b, v18.16b",
        "bcax v18.16b, v18.16b, v25.16b, v19.16b",
        "bcax v19.16b, v19.16b, v26.16b, v25.16b",

        "mov  v25.16b, v20.16b",
        "mov  v26.16b, v21.16b",
        "bcax v20.16b, v20.16b, v22.16b, v21.16b",
        "bcax v21.16b, v21.16b, v23.16b, v22.16b",
        "bcax v22.16b, v22.16b, v24.16b, v23.16b",
        "bcax v23.16b, v23.16b, v25.16b, v24.16b",
        "bcax v24.16b, v24.16b, v26.16b, v25.16b",

        "ld1r {{v25.2d}}, [{rc}], #8",
        "eor  v0.16b, v0.16b, v25.16b",

        "subs {rnd}, {rnd}, #1",
        "b.ne 2b",

        // Check limb3 of both results against upper_limb3_max
        "umov {tmp}, v3.d[0]",
        "cmp {tmp}, {lim}",
        "b.ls 3f",
        "umov {tmp}, v3.d[1]",
        "cmp {tmp}, {lim}",
        "b.ls 4f",

        "add {n}, {n}, #2",
        "subs {rem}, {rem}, #1",
        "b.ne 1b",
        "b 5f",

        "3:",
        "mov {found}, {n}",
        "b 5f",

        "4:",
        "add {found}, {n}, #1",

        "5:",
        c0 = in(reg) c0,
        c1 = in(reg) c1,
        c2 = in(reg) c2,
        c3 = in(reg) c3,
        rc0 = in(reg) rc_base,
        rc = out(reg) _,
        rnd = out(reg) _,
        tmp = out(reg) _,
        p06 = in(reg) pad06,
        p80 = in(reg) pad80,
        lim = in(reg) upper_limb3_max,
        n = inout(reg) start_nonce => _,
        rem = inout(reg) pairs => _,
        found = inout(reg) found,
        out("v0") _, out("v1") _, out("v2") _, out("v3") _,
        out("v4") _, out("v5") _, out("v6") _, out("v7") _,
        out("v8") _, out("v9") _, out("v10") _, out("v11") _,
        out("v12") _, out("v13") _, out("v14") _, out("v15") _,
        out("v16") _, out("v17") _, out("v18") _, out("v19") _,
        out("v20") _, out("v21") _, out("v22") _, out("v23") _,
        out("v24") _, out("v25") _, out("v26") _, out("v27") _,
        out("v28") _, out("v29") _, out("v30") _, out("v31") _,
        options(nostack),
    );

    found
}

// ============================================================================
// Zero-spill interleaved 3-way hybrid (`2 NEON FEAT_SHA3 + 1 Scalar GPR`)
// Keccak-f[1600] kernels in `global_asm!`.
//
// Executes two sponges across `v0..v31` (`eor3`/`rax1`/`xar`/`bcax`) while
// simultaneously driving a third sponge across `x0..x17, x19..x25` (`eor`/`ror`/`bic`)
// on the disjoint integer ALU pipes (`x18` untouched per Darwin ABI).
// ============================================================================

macro_rules! sync_round_body {
    () => {
        concat!(
            // ---- Interleaved Theta C (binary-tree XORs on Scalar) ----
            "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b\n",
            "eor  x26, x0,  x5\n",
            "eor  x27, x10, x15\n",
            "eor3 v25.16b, v25.16b, v15.16b, v20.16b\n",
            "eor  x26, x26, x27\n",
            "eor  x26, x26, x21\n",

            "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b\n",
            "eor  x27, x1,  x6\n",
            "eor  x28, x11, x16\n",
            "eor3 v26.16b, v26.16b, v16.16b, v21.16b\n",
            "eor  x27, x27, x28\n",
            "eor  x27, x27, x22\n",
            "stp  x26, x27, [sp, #16]\n",

            "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b\n",
            "eor  x28, x2,  x7\n",
            "eor  x30, x12, x17\n",
            "eor3 v27.16b, v27.16b, v17.16b, v22.16b\n",
            "eor  x28, x28, x30\n",
            "eor  x28, x28, x23\n",

            "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b\n",
            "eor  x30, x3,  x8\n",
            "eor  x26, x13, x19\n",
            "eor3 v28.16b, v28.16b, v18.16b, v23.16b\n",
            "eor  x30, x30, x26\n",
            "eor  x30, x30, x24\n",

            "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b\n",
            "eor  x26, x4,  x9\n",
            "eor  x26, x26, x14\n",
            "eor3 v29.16b, v29.16b, v19.16b, v24.16b\n",
            "eor  x26, x26, x20\n",
            "eor  x26, x26, x25\n",

            // ---- Interleaved Theta D + Scalar Theta-XOR ----
            "rax1 v30.2d, v29.2d, v26.2d\n",
            "eor  x27, x26, x27, ror #63\n",
            "eor  x0,  x0,  x27\n",
            "eor  x5,  x5,  x27\n",
            "eor  x10, x10, x27\n",
            "eor  x15, x15, x27\n",
            "eor  x21, x21, x27\n",

            "rax1 v31.2d, v25.2d, v27.2d\n",
            "eor  x26, x28, x26, ror #63\n",
            "eor  x3,  x3,  x26\n",
            "eor  x8,  x8,  x26\n",
            "eor  x13, x13, x26\n",
            "eor  x19, x19, x26\n",
            "eor  x24, x24, x26\n",

            "rax1 v25.2d, v28.2d, v25.2d\n",
            "ldr  x26, [sp, #16]\n",
            "eor  x27, x26, x28, ror #63\n",
            "eor  x1,  x1,  x27\n",
            "eor  x6,  x6,  x27\n",
            "eor  x11, x11, x27\n",
            "eor  x16, x16, x27\n",
            "eor  x22, x22, x27\n",

            "rax1 v28.2d, v26.2d, v28.2d\n",
            "eor  x26, x30, x26, ror #63\n",
            "eor  x4,  x4,  x26\n",
            "eor  x9,  x9,  x26\n",
            "eor  x14, x14, x26\n",
            "eor  x20, x20, x26\n",
            "eor  x25, x25, x26\n",

            "rax1 v27.2d, v27.2d, v29.2d\n",
            "ldr  x26, [sp, #24]\n",
            "eor  x26, x26, x30, ror #63\n",
            "eor  x2,  x2,  x26\n",
            "eor  x7,  x7,  x26\n",
            "eor  x12, x12, x26\n",
            "eor  x17, x17, x26\n",
            "eor  x23, x23, x26\n",

            // ---- Interleaved Rho + Pi ----
            "eor  v0.16b, v0.16b, v30.16b\n",
            "xar  v26.2d, v1.2d,  v31.2d, #63\n",
            "ror  x26, x1,  #63\n",
            "xar  v1.2d,  v6.2d,  v31.2d, #20\n",
            "ror  x1,  x6,  #20\n",
            "xar  v6.2d,  v9.2d,  v25.2d, #44\n",
            "ror  x6,  x9,  #44\n",
            "xar  v9.2d,  v22.2d, v28.2d, #3\n",
            "ror  x9,  x23, #3\n",
            "xar  v22.2d, v14.2d, v25.2d, #25\n",
            "ror  x23, x14, #25\n",
            "xar  v14.2d, v20.2d, v30.2d, #46\n",
            "ror  x14, x21, #46\n",
            "xar  v20.2d, v2.2d,  v28.2d, #2\n",
            "ror  x21, x2,  #2\n",
            "xar  v2.2d,  v12.2d, v28.2d, #21\n",
            "ror  x2,  x12, #21\n",
            "xar  v12.2d, v13.2d, v27.2d, #39\n",
            "ror  x12, x13, #39\n",
            "xar  v13.2d, v19.2d, v25.2d, #56\n",
            "ror  x13, x20, #56\n",
            "xar  v19.2d, v23.2d, v27.2d, #8\n",
            "ror  x20, x24, #8\n",
            "xar  v23.2d, v15.2d, v30.2d, #23\n",
            "ror  x24, x15, #23\n",
            "xar  v15.2d, v4.2d,  v25.2d, #37\n",
            "ror  x15, x4,  #37\n",
            "xar  v4.2d,  v24.2d, v25.2d, #50\n",
            "ror  x4,  x25, #50\n",
            "xar  v24.2d, v21.2d, v31.2d, #62\n",
            "ror  x25, x22, #62\n",
            "xar  v21.2d, v8.2d,  v27.2d, #9\n",
            "ror  x22, x8,  #9\n",
            "xar  v8.2d,  v16.2d, v31.2d, #19\n",
            "ror  x8,  x16, #19\n",
            "xar  v16.2d, v5.2d,  v30.2d, #28\n",
            "ror  x16, x5,  #28\n",
            "xar  v5.2d,  v3.2d,  v27.2d, #36\n",
            "ror  x5,  x3,  #36\n",
            "xar  v3.2d,  v18.2d, v27.2d, #43\n",
            "ror  x3,  x19, #43\n",
            "xar  v18.2d, v17.2d, v28.2d, #49\n",
            "ror  x19, x17, #49\n",
            "xar  v17.2d, v11.2d, v31.2d, #54\n",
            "ror  x17, x11, #54\n",
            "xar  v11.2d, v7.2d,  v28.2d, #58\n",
            "ror  x11, x7,  #58\n",
            "xar  v7.2d,  v10.2d, v30.2d, #61\n",
            "ror  x7,  x10, #61\n",
            "mov  v10.16b, v26.16b\n",
            "mov  x10, x26\n",

            // ---- Interleaved Chi (Rows 0..4) + Early Iota via x29 ----
            "ld1r {{v31.2d}}, [x29]\n",
            "mov  v25.16b, v0.16b\n",
            "mov  v26.16b, v1.16b\n",
            "mov  x28, x0\n",
            "mov  x30, x1\n",
            "bcax v0.16b,  v0.16b, v2.16b,  v1.16b\n",
            "bic  x26, x2,  x1\n",
            "bic  x27, x3,  x2\n",
            "bcax v1.16b,  v1.16b, v3.16b,  v2.16b\n",
            "eor  x0,  x0,  x26\n",
            "eor  x1,  x1,  x27\n",
            "bcax v2.16b,  v2.16b, v4.16b,  v3.16b\n",
            "bic  x26, x4,  x3\n",
            "bic  x27, x28, x4\n",
            "bcax v3.16b,  v3.16b, v25.16b, v4.16b\n",
            "eor  x2,  x2,  x26\n",
            "eor  x3,  x3,  x27\n",
            "bcax v4.16b,  v4.16b, v26.16b, v25.16b\n",
            "bic  x26, x30, x28\n",
            "eor  x4,  x4,  x26\n",
            "ldr  x26, [x29], #8\n",
            "eor  v0.16b, v0.16b, v31.16b\n",

            "mov  v25.16b, v5.16b\n",
            "mov  v26.16b, v6.16b\n",
            "mov  x28, x5\n",
            "mov  x30, x6\n",
            "bcax v5.16b,  v5.16b, v7.16b,  v6.16b\n",
            "eor  x0,  x0,  x26\n",
            "bic  x26, x7,  x6\n",
            "bic  x27, x8,  x7\n",
            "bcax v6.16b,  v6.16b, v8.16b,  v7.16b\n",
            "eor  x5,  x5,  x26\n",
            "eor  x6,  x6,  x27\n",
            "bcax v7.16b,  v7.16b, v9.16b,  v8.16b\n",
            "bic  x26, x9,  x8\n",
            "bic  x27, x28, x9\n",
            "bcax v8.16b,  v8.16b, v25.16b, v9.16b\n",
            "eor  x7,  x7,  x26\n",
            "eor  x8,  x8,  x27\n",
            "bcax v9.16b,  v9.16b, v26.16b, v25.16b\n",
            "bic  x26, x30, x28\n",
            "eor  x9,  x9,  x26\n",

            "mov  v25.16b, v10.16b\n",
            "mov  v26.16b, v11.16b\n",
            "mov  x28, x10\n",
            "mov  x30, x11\n",
            "bcax v10.16b, v10.16b, v12.16b, v11.16b\n",
            "bic  x26, x12, x11\n",
            "bic  x27, x13, x12\n",
            "bcax v11.16b, v11.16b, v13.16b, v12.16b\n",
            "eor  x10, x10, x26\n",
            "eor  x11, x11, x27\n",
            "bcax v12.16b, v12.16b, v14.16b, v13.16b\n",
            "bic  x26, x14, x13\n",
            "bic  x27, x28, x14\n",
            "bcax v13.16b, v13.16b, v25.16b, v14.16b\n",
            "eor  x12, x12, x26\n",
            "eor  x13, x13, x27\n",
            "bcax v14.16b, v14.16b, v26.16b, v25.16b\n",
            "bic  x26, x30, x28\n",
            "eor  x14, x14, x26\n",

            "mov  v25.16b, v15.16b\n",
            "mov  v26.16b, v16.16b\n",
            "mov  x28, x15\n",
            "mov  x30, x16\n",
            "bcax v15.16b, v15.16b, v17.16b, v16.16b\n",
            "bic  x26, x17, x16\n",
            "bic  x27, x19, x17\n",
            "bcax v16.16b, v16.16b, v18.16b, v17.16b\n",
            "eor  x15, x15, x26\n",
            "eor  x16, x16, x27\n",
            "bcax v17.16b, v17.16b, v19.16b, v18.16b\n",
            "bic  x26, x20, x19\n",
            "bic  x27, x28, x20\n",
            "bcax v18.16b, v18.16b, v25.16b, v19.16b\n",
            "eor  x17, x17, x26\n",
            "eor  x19, x19, x27\n",
            "bcax v19.16b, v19.16b, v26.16b, v25.16b\n",
            "bic  x26, x30, x28\n",
            "eor  x20, x20, x26\n",

            "mov  v25.16b, v20.16b\n",
            "mov  v26.16b, v21.16b\n",
            "mov  x28, x21\n",
            "mov  x30, x22\n",
            "bcax v20.16b, v20.16b, v22.16b, v21.16b\n",
            "bic  x26, x23, x22\n",
            "bic  x27, x24, x23\n",
            "bcax v21.16b, v21.16b, v23.16b, v22.16b\n",
            "eor  x21, x21, x26\n",
            "eor  x22, x22, x27\n",
            "bcax v22.16b, v22.16b, v24.16b, v23.16b\n",
            "bic  x26, x25, x24\n",
            "bic  x27, x28, x25\n",
            "bcax v23.16b, v23.16b, v25.16b, v24.16b\n",
            "eor  x23, x23, x26\n",
            "eor  x24, x24, x27\n",
            "bcax v24.16b, v24.16b, v26.16b, v25.16b\n",
            "bic  x26, x30, x28\n",
            "eor  x25, x25, x26\n",

            "ldr  x27, [sp, #8]\n",
            "cmp  x29, x27\n",
            "b.ne 2b\n"
        )
    };
}

macro_rules! define_hybrid_3x_asm {
    ($sym_chain:literal, $sym_pow:literal) => {
        global_asm!(
            ".arch armv8.4-a+sha3",
            ".text",

            concat!(".globl ", $sym_chain),
            ".p2align 4",
            concat!($sym_chain, ":"),
            "sub sp, sp, #240",
            "stp x19, x20, [sp, #80]",
            "stp x21, x22, [sp, #96]",
            "stp x23, x24, [sp, #112]",
            "stp x25, x26, [sp, #128]",
            "stp x27, x28, [sp, #144]",
            "stp d8,  d9,  [sp, #160]",
            "stp d10, d11, [sp, #176]",
            "stp d12, d13, [sp, #192]",
            "stp d14, d15, [sp, #208]",
            "stp x29, x30, [sp, #224]",

            "str x0, [sp, #48]",
            "str x1, [sp, #56]",
            "str x2, [sp, #32]",
            // 23 full rounds (`0..22`), then trimmed Round 23 computing only words 0..3!
            "add x4, x2, #184",
            "str x4, [sp, #8]",
            "str x3, [sp, #40]",

            "ldr q0, [x0, #0]",
            "ldr q1, [x0, #16]",
            "ldr q2, [x0, #32]",
            "ldr q3, [x0, #48]",
            "ldp x2, x3, [x1, #16]",
            "ldp x0, x1, [x1, #0]",

            "1:",
            "mov  x26, #6",
            "movz x27, #0x8000, lsl #48",
            "dup  v4.2d, x26",
            "mov  x4, #6",
            "movi v5.2d,  #0",
            "mov  x5, #0",
            "movi v6.2d,  #0",
            "mov  x6, #0",
            "movi v7.2d,  #0",
            "mov  x7, #0",
            "movi v8.2d,  #0",
            "mov  x8, #0",
            "movi v9.2d,  #0",
            "mov  x9, #0",
            "movi v10.2d, #0",
            "mov  x10, #0",
            "movi v11.2d, #0",
            "mov  x11, #0",
            "movi v12.2d, #0",
            "mov  x12, #0",
            "movi v13.2d, #0",
            "mov  x13, #0",
            "movi v14.2d, #0",
            "mov  x14, #0",
            "movi v15.2d, #0",
            "mov  x15, #0",
            "dup  v16.2d, x27",
            "mov  x16, x27",
            "movi v17.2d, #0",
            "mov  x17, #0",
            "movi v18.2d, #0",
            "mov  x19, #0",
            "movi v19.2d, #0",
            "mov  x20, #0",
            "movi v20.2d, #0",
            "mov  x21, #0",
            "movi v21.2d, #0",
            "mov  x22, #0",
            "movi v22.2d, #0",
            "mov  x23, #0",
            "movi v23.2d, #0",
            "mov  x24, #0",
            "movi v24.2d, #0",
            "mov  x25, #0",

            "ldr x29, [sp, #32]",

            "2:",
            sync_round_body!(),

            // ---- Trimmed Round 23 (only output words 0..3 survive!) ----
            "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
            "eor  x26, x0,  x5",
            "eor  x27, x10, x15",
            "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
            "eor  x26, x26, x27",
            "eor  x26, x26, x21",
            "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
            "eor  x27, x1,  x6",
            "eor  x28, x11, x16",
            "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
            "eor  x27, x27, x28",
            "eor  x27, x27, x22",
            "stp  x26, x27, [sp, #16]",
            "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
            "eor  x28, x2,  x7",
            "eor  x30, x12, x17",
            "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
            "eor  x28, x28, x30",
            "eor  x28, x28, x23",
            "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
            "eor  x30, x3,  x8",
            "eor  x26, x13, x19",
            "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
            "eor  x30, x30, x26",
            "eor  x30, x30, x24",
            "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
            "eor  x26, x4,  x9",
            "eor  x26, x26, x14",
            "eor3 v29.16b, v29.16b, v19.16b, v24.16b",
            "eor  x26, x26, x20",
            "eor  x26, x26, x25",

            "rax1 v30.2d, v29.2d, v26.2d",
            "eor  x27, x26, x27, ror #63",
            "eor  x0,  x0,  x27",
            "rax1 v31.2d, v25.2d, v27.2d",
            "eor  x26, x28, x26, ror #63",
            "eor  x19, x19, x26",
            "ror  x3,  x19, #43",
            "rax1 v25.2d, v28.2d, v25.2d",
            "ldr  x26, [sp, #16]",
            "eor  x27, x26, x28, ror #63",
            "eor  x6,  x6,  x27",
            "ror  x1,  x6,  #20",
            "rax1 v28.2d, v26.2d, v28.2d",
            "eor  x26, x30, x26, ror #63",
            "eor  x25, x25, x26",
            "ror  x4,  x25, #50",
            "rax1 v27.2d, v27.2d, v29.2d",
            "ldr  x26, [sp, #24]",
            "eor  x26, x26, x30, ror #63",
            "eor  x12, x12, x26",
            "ror  x2,  x12, #21",

            "eor  v0.16b, v0.16b, v30.16b",
            "xar  v1.2d,  v6.2d,  v31.2d, #20",
            "xar  v2.2d,  v12.2d, v28.2d, #21",
            "xar  v3.2d,  v18.2d, v27.2d, #43",
            "xar  v4.2d,  v24.2d, v25.2d, #50",

            "ld1r {{v31.2d}}, [x29]",
            "mov  v25.16b, v0.16b",
            "mov  x28, x0",
            "bcax v0.16b,  v0.16b, v2.16b,  v1.16b",
            "bic  x26, x2,  x1",
            "bic  x27, x3,  x2",
            "bcax v1.16b,  v1.16b, v3.16b,  v2.16b",
            "eor  x0,  x0,  x26",
            "eor  x1,  x1,  x27",
            "bcax v2.16b,  v2.16b, v4.16b,  v3.16b",
            "bic  x26, x4,  x3",
            "bic  x27, x28, x4",
            "bcax v3.16b,  v3.16b, v25.16b, v4.16b",
            "eor  x2,  x2,  x26",
            "eor  x3,  x3,  x27",
            "ldr  x26, [x29]",
            "eor  v0.16b,  v0.16b, v31.16b",
            "eor  x0,  x0,  x26",

            "ldr  x26, [sp, #40]",
            "subs x26, x26, #1",
            "str  x26, [sp, #40]",
            "b.ne 1b",

            "ldr x26, [sp, #48]",
            "ldr x27, [sp, #56]",
            "str q0, [x26, #0]",
            "str q1, [x26, #16]",
            "str q2, [x26, #32]",
            "str q3, [x26, #48]",
            "stp x0, x1, [x27, #0]",
            "stp x2, x3, [x27, #16]",

            "ldp x19, x20, [sp, #80]",
            "ldp x21, x22, [sp, #96]",
            "ldp x23, x24, [sp, #112]",
            "ldp x25, x26, [sp, #128]",
            "ldp x27, x28, [sp, #144]",
            "ldp d8,  d9,  [sp, #160]",
            "ldp d10, d11, [sp, #176]",
            "ldp d12, d13, [sp, #192]",
            "ldp d14, d15, [sp, #208]",
            "ldp x29, x30, [sp, #224]",
            "add sp, sp, #240",
            "ret",

            concat!(".globl ", $sym_pow),
            ".p2align 4",
            concat!($sym_pow, ":"),
            "sub sp, sp, #240",
            "stp x19, x20, [sp, #80]",
            "stp x21, x22, [sp, #96]",
            "stp x23, x24, [sp, #112]",
            "stp x25, x26, [sp, #128]",
            "stp x27, x28, [sp, #144]",
            "stp d8,  d9,  [sp, #160]",
            "stp d10, d11, [sp, #176]",
            "stp d12, d13, [sp, #192]",
            "stp d14, d15, [sp, #208]",
            "stp x29, x30, [sp, #224]",

            "str x0, [sp, #48]",
            "str x1, [sp, #56]",
            "str x2, [sp, #40]",
            "str x3, [sp, #64]",
            "str x4, [sp, #32]",
            // 23 full rounds (`0..22`), then trimmed Round 23 computing ONLY limb 3!
            "add x5, x4, #184",
            "str x5, [sp, #8]",

            "1:",
            "ldr x26, [sp, #48]",
            "ldp x0, x1, [x26, #0]",
            "ldp x2, x3, [x26, #16]",
            "dup v0.2d, x0",
            "dup v1.2d, x1",
            "dup v2.2d, x2",
            "dup v3.2d, x3",
            "ldr x26, [sp, #56]",
            "add x27, x26, #1",
            "add x4,  x26, #2",
            "ins v4.d[0], x26",
            "ins v4.d[1], x27",

            "mov  x26, #6",
            "movz x27, #0x8000, lsl #48",
            "dup  v5.2d, x26",
            "mov  x5, #6",
            "movi v6.2d,  #0",
            "mov  x6, #0",
            "movi v7.2d,  #0",
            "mov  x7, #0",
            "movi v8.2d,  #0",
            "mov  x8, #0",
            "movi v9.2d,  #0",
            "mov  x9, #0",
            "movi v10.2d, #0",
            "mov  x10, #0",
            "movi v11.2d, #0",
            "mov  x11, #0",
            "movi v12.2d, #0",
            "mov  x12, #0",
            "movi v13.2d, #0",
            "mov  x13, #0",
            "movi v14.2d, #0",
            "mov  x14, #0",
            "movi v15.2d, #0",
            "mov  x15, #0",
            "dup  v16.2d, x27",
            "mov  x16, x27",
            "movi v17.2d, #0",
            "mov  x17, #0",
            "movi v18.2d, #0",
            "mov  x19, #0",
            "movi v19.2d, #0",
            "mov  x20, #0",
            "movi v20.2d, #0",
            "mov  x21, #0",
            "movi v21.2d, #0",
            "mov  x22, #0",
            "movi v22.2d, #0",
            "mov  x23, #0",
            "movi v23.2d, #0",
            "mov  x24, #0",
            "movi v24.2d, #0",
            "mov  x25, #0",

            "ldr x29, [sp, #32]",

            "2:",
            sync_round_body!(),

            // ---- Trimmed Round 23 for PoW (ONLY limb 3 (`v3` and `x3`) is needed!) ----
            "eor3 v25.16b, v0.16b,  v5.16b,  v10.16b",
            "eor  x26, x0,  x5",
            "eor  x27, x10, x15",
            "eor3 v25.16b, v25.16b, v15.16b, v20.16b",
            "eor  x26, x26, x27",
            "eor  x26, x26, x21",
            "eor3 v26.16b, v1.16b,  v6.16b,  v11.16b",
            "eor  x27, x1,  x6",
            "eor  x28, x11, x16",
            "eor3 v26.16b, v26.16b, v16.16b, v21.16b",
            "eor  x27, x27, x28",
            "eor  x27, x27, x22",
            "stp  x26, x27, [sp, #16]",
            "eor3 v27.16b, v2.16b,  v7.16b,  v12.16b",
            "eor  x28, x2,  x7",
            "eor  x30, x12, x17",
            "eor3 v27.16b, v27.16b, v17.16b, v22.16b",
            "eor  x28, x28, x30",
            "eor  x28, x28, x23",
            "eor3 v28.16b, v3.16b,  v8.16b,  v13.16b",
            "eor  x30, x3,  x8",
            "eor  x26, x13, x19",
            "eor3 v28.16b, v28.16b, v18.16b, v23.16b",
            "eor  x30, x30, x26",
            "eor  x30, x30, x24",
            "eor3 v29.16b, v4.16b,  v9.16b,  v14.16b",
            "eor  x26, x4,  x9",
            "eor  x26, x26, x14",
            "eor3 v29.16b, v29.16b, v19.16b, v24.16b",
            "eor  x26, x26, x20",
            "eor  x26, x26, x25",

            "rax1 v30.2d, v29.2d, v26.2d",
            "eor  x27, x26, x27, ror #63",
            "eor  x0,  x0,  x27",
            "rax1 v31.2d, v28.2d, v25.2d",
            "eor  x26, x28, x26, ror #63",
            "eor  x19, x19, x26",
            "ror  x3,  x19, #43",
            "rax1 v27.2d, v27.2d, v29.2d",
            "ldr  x26, [sp, #16]",
            "eor  x26, x30, x26, ror #63",
            "eor  x25, x25, x26",
            "ror  x4,  x25, #50",

            "eor  v0.16b, v0.16b, v30.16b",
            "xar  v3.2d,  v18.2d, v27.2d, #43",
            "xar  v4.2d,  v24.2d, v31.2d, #50",
            "bcax v3.16b, v3.16b, v0.16b, v4.16b",
            "bic  x26, x0, x4",
            "eor  x3,  x3, x26",

            "ldr  x27, [sp, #64]",
            "umov x26, v3.d[0]",
            "cmp  x26, x27",
            "b.ls 3f",
            "umov x26, v3.d[1]",
            "cmp  x26, x27",
            "b.ls 4f",
            "cmp  x3, x27",
            "b.ls 5f",

            "ldr  x26, [sp, #56]",
            "add  x26, x26, #3",
            "str  x26, [sp, #56]",
            "ldr  x27, [sp, #40]",
            "subs x27, x27, #1",
            "str  x27, [sp, #40]",
            "b.ne 1b",

            "mov  x0, #-1",
            "b    6f",

            "3:",
            "ldr  x0, [sp, #56]",
            "b    6f",

            "4:",
            "ldr  x0, [sp, #56]",
            "add  x0, x0, #1",
            "b    6f",

            "5:",
            "ldr  x0, [sp, #56]",
            "add  x0, x0, #2",

            "6:",
            "ldp x19, x20, [sp, #80]",
            "ldp x21, x22, [sp, #96]",
            "ldp x23, x24, [sp, #112]",
            "ldp x25, x26, [sp, #128]",
            "ldp x27, x28, [sp, #144]",
            "ldp d8,  d9,  [sp, #160]",
            "ldp d10, d11, [sp, #176]",
            "ldp d12, d13, [sp, #192]",
            "ldp d14, d15, [sp, #208]",
            "ldp x29, x30, [sp, #224]",
            "add sp, sp, #240",
            "ret",
            ".arch armv8-a",
        );
    };
}

#[cfg(target_vendor = "apple")]
define_hybrid_3x_asm!(
    "_kindliad_sha3_chain_3x_hybrid_aarch64",
    "_kindliad_mine_pow_3x_hybrid_aarch64"
);

#[cfg(not(target_vendor = "apple"))]
define_hybrid_3x_asm!(
    "kindliad_sha3_chain_3x_hybrid_aarch64",
    "kindliad_mine_pow_3x_hybrid_aarch64"
);

extern "C" {
    fn kindliad_sha3_chain_3x_hybrid_aarch64(
        pair_ptr: *mut u8,
        scalar_ptr: *mut u8,
        rc_ptr: *const u64,
        steps: u64,
    );

    fn kindliad_mine_pow_3x_hybrid_aarch64(
        core_ptr: *const u64,
        start_nonce: u64,
        triples: u64,
        upper_limb3_max: u64,
        rc_ptr: *const u64,
    ) -> u64;
}

/// Fused 3-way hybrid (`2 NEON FEAT_SHA3 + 1 Scalar GPR`) 32-byte SHA3-256 chain `H^steps`.
#[inline]
pub unsafe fn sha3_chain_3x_hybrid(
    pair_words: &mut [[u64; 2]; 4],
    scalar_words: &mut [u64; 4],
    steps: u32,
) {
    if steps == 0 {
        return;
    }
    kindliad_sha3_chain_3x_hybrid_aarch64(
        pair_words.as_mut_ptr().cast::<u8>(),
        scalar_words.as_mut_ptr().cast::<u8>(),
        KECCAK_RC.as_ptr(),
        steps as u64,
    );
}

/// Fused 3-way hybrid (`2 NEON FEAT_SHA3 + 1 Scalar GPR`) PoW scanner for `H(core 32 | nonce 8)`.
#[inline]
pub unsafe fn mine_pow_3x_hybrid(
    core_words: &[u64; 4],
    start_nonce: u64,
    triples: u64,
    upper_limb3_max: u64,
) -> u64 {
    if triples == 0 {
        return u64::MAX;
    }
    kindliad_mine_pow_3x_hybrid_aarch64(
        core_words.as_ptr(),
        start_nonce,
        triples,
        upper_limb3_max,
        KECCAK_RC.as_ptr(),
    )
}
