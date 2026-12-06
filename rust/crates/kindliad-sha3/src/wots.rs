//! 32-chain SIMD-parallel Winternitz WOTS (`sign_part`, `sign_key`, `sign_make`, `sign_open`),
//! 8-way transaction salt grinding (`SIGN_SUM = 4080`), and SIMD PoW mining.

use crate::diff::{diff_limb3_upper_bound, diff_meets, Diff};
use crate::scalar::{sha3_chain_scalar, PowPrecomp, KECCAK_RC, SHA3_256_RATE};
use crate::{
    hash_from, hash_numb, hash_sum, hash_with, keccak_f1600_8x, sha3_256, Hash, Sign, SIGN_SUM,
};

#[inline]
fn hash_to_words(h: Hash) -> [u64; 4] {
    [
        hash_numb(h, 0),
        hash_numb(h, 1),
        hash_numb(h, 2),
        hash_numb(h, 3),
    ]
}

#[inline]
fn words_to_hash(w: [u64; 4]) -> Hash {
    hash_from(&w)
}

/// Secret of chain `i` (`0..32`): `H(secret | byte i)` (33 bytes).
#[inline]
pub fn sign_part(secret: Hash, i: u8) -> Hash {
    let mut seed = [0u8; 33];
    seed[..32].copy_from_slice(&secret);
    seed[32] = i;
    sha3_256(&seed)
}

/// Portable sparse-Round-0 / trimmed-Round-23 derivation of all 32 WOTS chain starting secrets
/// (zero `[[0u64; 8]; 25]` stack clearing).
#[inline]
fn sign_parts_32_portable(sw: &[u64; 4]) -> [[u64; 4]; 32] {
    let mut out = [[0u64; 4]; 32];
    let pad80 = 0x8000_0000_0000_0000u64;
    let c0 = sw[0];
    let c1 = sw[1] ^ pad80;
    let c2 = sw[2];
    let c3 = sw[3];
    let d1 = c0 ^ c2.rotate_left(1);
    let d2 = c1 ^ c3.rotate_left(1);
    let d4 = c3 ^ c0.rotate_left(1);
    let c1_rot1 = c1.rotate_left(1);

    let kb1 = d1.rotate_left(44);
    let kb2 = d2.rotate_left(43);
    let kb4 = d4.rotate_left(14);
    let kb6 = d4.rotate_left(20);
    let kb8 = (pad80 ^ d1).rotate_left(45);
    let kb9 = d2.rotate_left(61);
    let kb10 = (sw[1] ^ d1).rotate_left(1);
    let kb11 = d2.rotate_left(6);
    let kb13 = d4.rotate_left(8);
    let kb17 = d1.rotate_left(10);
    let kb18 = d2.rotate_left(15);
    let kb20 = (sw[2] ^ d2).rotate_left(62);
    let kb22 = d4.rotate_left(39);
    let kb24 = d1.rotate_left(2);

    for idx in 0..32usize {
        let w4 = (idx as u64) | (0x06u64 << 8);
        let d0 = w4 ^ c1_rot1;
        let d3 = c2 ^ w4.rotate_left(1);

        let b0 = c0 ^ d0;
        let b3 = d3.rotate_left(21);
        let mut a0 = b0 ^ ((!kb1) & kb2) ^ KECCAK_RC[0];
        let mut a1 = kb1 ^ ((!kb2) & b3);
        let mut a2 = kb2 ^ ((!b3) & kb4);
        let mut a3 = b3 ^ ((!kb4) & b0);
        let mut a4 = kb4 ^ ((!b0) & kb1);

        let b5 = (c3 ^ d3).rotate_left(28);
        let b7 = d0.rotate_left(3);
        let mut a5 = b5 ^ ((!kb6) & b7);
        let mut a6 = kb6 ^ ((!b7) & kb8);
        let mut a7 = b7 ^ ((!kb8) & kb9);
        let mut a8 = kb8 ^ ((!kb9) & b5);
        let mut a9 = kb9 ^ ((!b5) & kb6);

        let b12 = d3.rotate_left(25);
        let b14 = d0.rotate_left(18);
        let mut a10 = kb10 ^ ((!kb11) & b12);
        let mut a11 = kb11 ^ ((!b12) & kb13);
        let mut a12 = b12 ^ ((!kb13) & b14);
        let mut a13 = kb13 ^ ((!b14) & kb10);
        let mut a14 = b14 ^ ((!kb10) & kb11);

        let b15 = (w4 ^ d4).rotate_left(27);
        let b16 = d0.rotate_left(36);
        let b19 = d3.rotate_left(56);
        let mut a15 = b15 ^ ((!b16) & kb17);
        let mut a16 = b16 ^ ((!kb17) & kb18);
        let mut a17 = kb17 ^ ((!kb18) & b19);
        let mut a18 = kb18 ^ ((!b19) & b15);
        let mut a19 = b19 ^ ((!b15) & b16);

        let b21 = d3.rotate_left(55);
        let b23 = d0.rotate_left(41);
        let mut a20 = kb20 ^ ((!b21) & kb22);
        let mut a21 = b21 ^ ((!kb22) & b23);
        let mut a22 = kb22 ^ ((!b23) & kb24);
        let mut a23 = b23 ^ ((!kb24) & kb20);
        let mut a24 = kb24 ^ ((!kb20) & b21);

        for &rc in &KECCAK_RC[1..23] {
            let tc0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
            let tc1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
            let tc2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
            let tc3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
            let tc4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

            let td0 = tc4 ^ tc1.rotate_left(1);
            let td1 = tc0 ^ tc2.rotate_left(1);
            let td2 = tc1 ^ tc3.rotate_left(1);
            let td3 = tc2 ^ tc4.rotate_left(1);
            let td4 = tc3 ^ tc0.rotate_left(1);

            let tb0 = a0 ^ td0;
            let tb10 = (a1 ^ td1).rotate_left(1);
            let tb1 = (a6 ^ td1).rotate_left(44);
            let tb6 = (a9 ^ td4).rotate_left(20);
            let tb9 = (a22 ^ td2).rotate_left(61);
            let tb22 = (a14 ^ td4).rotate_left(39);
            let tb14 = (a20 ^ td0).rotate_left(18);
            let tb20 = (a2 ^ td2).rotate_left(62);
            let tb2 = (a12 ^ td2).rotate_left(43);
            let tb12 = (a13 ^ td3).rotate_left(25);
            let tb13 = (a19 ^ td4).rotate_left(8);
            let tb19 = (a23 ^ td3).rotate_left(56);
            let tb23 = (a15 ^ td0).rotate_left(41);
            let tb15 = (a4 ^ td4).rotate_left(27);
            let tb4 = (a24 ^ td4).rotate_left(14);
            let tb24 = (a21 ^ td1).rotate_left(2);
            let tb21 = (a8 ^ td3).rotate_left(55);
            let tb8 = (a16 ^ td1).rotate_left(45);
            let tb16 = (a5 ^ td0).rotate_left(36);
            let tb5 = (a3 ^ td3).rotate_left(28);
            let tb3 = (a18 ^ td3).rotate_left(21);
            let tb18 = (a17 ^ td2).rotate_left(15);
            let tb17 = (a11 ^ td1).rotate_left(10);
            let tb11 = (a7 ^ td2).rotate_left(6);
            let tb7 = (a10 ^ td0).rotate_left(3);

            a0 = tb0 ^ ((!tb1) & tb2) ^ rc;
            a1 = tb1 ^ ((!tb2) & tb3);
            a2 = tb2 ^ ((!tb3) & tb4);
            a3 = tb3 ^ ((!tb4) & tb0);
            a4 = tb4 ^ ((!tb0) & tb1);

            a5 = tb5 ^ ((!tb6) & tb7);
            a6 = tb6 ^ ((!tb7) & tb8);
            a7 = tb7 ^ ((!tb8) & tb9);
            a8 = tb8 ^ ((!tb9) & tb5);
            a9 = tb9 ^ ((!tb5) & tb6);

            a10 = tb10 ^ ((!tb11) & tb12);
            a11 = tb11 ^ ((!tb12) & tb13);
            a12 = tb12 ^ ((!tb13) & tb14);
            a13 = tb13 ^ ((!tb14) & tb10);
            a14 = tb14 ^ ((!tb10) & tb11);

            a15 = tb15 ^ ((!tb16) & tb17);
            a16 = tb16 ^ ((!tb17) & tb18);
            a17 = tb17 ^ ((!tb18) & tb19);
            a18 = tb18 ^ ((!tb19) & tb15);
            a19 = tb19 ^ ((!tb15) & tb16);

            a20 = tb20 ^ ((!tb21) & tb22);
            a21 = tb21 ^ ((!tb22) & tb23);
            a22 = tb22 ^ ((!tb23) & tb24);
            a23 = tb23 ^ ((!tb24) & tb20);
            a24 = tb24 ^ ((!tb20) & tb21);
        }

        let fc0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let fc1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let fc2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let fc3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let fc4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        let fd0 = fc4 ^ fc1.rotate_left(1);
        let fd1 = fc0 ^ fc2.rotate_left(1);
        let fd2 = fc1 ^ fc3.rotate_left(1);
        let fd3 = fc2 ^ fc4.rotate_left(1);
        let fd4 = fc3 ^ fc0.rotate_left(1);

        let fb0 = a0 ^ fd0;
        let fb1 = (a6 ^ fd1).rotate_left(44);
        let fb2 = (a12 ^ fd2).rotate_left(43);
        let fb3 = (a18 ^ fd3).rotate_left(21);
        let fb4 = (a24 ^ fd4).rotate_left(14);

        out[idx] = [
            fb0 ^ ((!fb1) & fb2) ^ KECCAK_RC[23],
            fb1 ^ ((!fb2) & fb3),
            fb2 ^ ((!fb3) & fb4),
            fb3 ^ ((!fb4) & fb0),
        ];
    }
    out
}

/// Compute all 32 WOTS chain starting secrets `H(secret | i)`.
#[inline]
pub fn sign_parts_32(secret: Hash) -> [[u64; 4]; 32] {
    let sw = hash_to_words(secret);

    #[cfg(target_arch = "aarch64")]
    if crate::simd_aarch64::has_feat_sha3() {
        let mut out = [[0u64; 4]; 32];
        for group in 0..4usize {
            let mut st = [[0u64; 8]; 25];
            for k in 0..8usize {
                let idx = (group * 8 + k) as u64;
                st[0][k] = sw[0];
                st[1][k] = sw[1];
                st[2][k] = sw[2];
                st[3][k] = sw[3];
                st[4][k] = idx | (0x06u64 << 8);
                st[16][k] = 0x8000_0000_0000_0000;
            }
            unsafe {
                crate::simd_aarch64::keccak_f1600_8x_sha3(&mut st);
            }
            for k in 0..8usize {
                out[group * 8 + k] = [st[0][k], st[1][k], st[2][k], st[3][k]];
            }
        }
        return out;
    }

    #[cfg(target_arch = "x86_64")]
    {
        if crate::simd_x86_64::has_avx512() {
            return unsafe { crate::simd_x86_64::sha3_parts_32_avx512(&sw) };
        }
        if crate::simd_x86_64::has_avx2() {
            return unsafe { crate::simd_x86_64::sha3_parts_32_avx2(&sw) };
        }
    }

    sign_parts_32_portable(&sw)
}

/// Insertion-sort `order[0..32]` in descending order of `rem[idx]` and return the count of
/// active (`rem > 0`) chains.
#[cfg(target_arch = "x86_64")]
#[inline]
fn sort_desc_active(rem: &[u32; 32], order: &mut [u8; 32]) -> usize {
    for i in 1..32 {
        let key = order[i];
        let key_rem = rem[key as usize];
        let mut j = i;
        while j > 0 && rem[order[j - 1] as usize] < key_rem {
            order[j] = order[j - 1];
            j -= 1;
        }
        order[j] = key;
    }
    let mut alive = 0usize;
    while alive < 32 && rem[order[alive] as usize] > 0 {
        alive += 1;
    }
    alive
}

/// Run 32 independent 32-byte SHA3-256 chains in parallel for exact step counts `steps[0..32]`.
///
/// - Uses a zero-allocation preemptive LRPT (Longest Remaining Processing Time) stack scheduler
///   so heterogeneous `sign_make` / `sign_open` chains drain evenly with near-100% SIMD lane
///   utilization and zero leftover scalar tails.
/// - On `aarch64` with `FEAT_SHA3`, drives zero-spill `sha3_chain_3x_hybrid` (`2 NEON + 1 GPR`)
///   plus `sha3_chain_2x_sha3` (never falling back to `sha3_chain_scalar`).
/// - On `x86_64`, drives fused zero-spill `sha3_chain_8x_avx512` or `sha3_chain_4x_avx2`.
pub fn run_32_chains(chains: &mut [[u64; 4]; 32], steps: &[u32; 32]) {
    #[cfg(target_arch = "aarch64")]
    if crate::simd_aarch64::has_feat_sha3() {
        run_32_chains_aarch64_sha3(chains, steps);
        return;
    }

    run_32_chains_8x(chains, steps);
}

#[cfg(target_arch = "aarch64")]
fn run_32_chains_aarch64_sha3(chains: &mut [[u64; 4]; 32], steps: &[u32; 32]) {
    let s0 = steps[0];
    if steps.iter().all(|&s| s == s0) {
        if s0 == 0 {
            return;
        }
        let mut pair = [[0u64; 2]; 4];
        if s0 % 3 == 0 {
            // Exact McNaughton 3-track wrap-around (`s0 = 255 = 3 * 85` in `sign_key`):
            // 100.0% occupancy across all 3 hybrid tracks (`2720` steps vs `2805`), zero sorting!
            for g in 0..9usize {
                let base = g * 3;
                for j in 0..4 {
                    pair[j] = [chains[base][j], chains[base + 1][j]];
                }
                let mut sc = chains[base + 2];
                unsafe {
                    crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut sc, s0);
                }
                chains[base] = [pair[0][0], pair[1][0], pair[2][0], pair[3][0]];
                chains[base + 1] = [pair[0][1], pair[1][1], pair[2][1], pair[3][1]];
                chains[base + 2] = sc;
            }
            let q = s0 / 3;
            // Wrap-around on final 5 chains (indices 27..32): 170 + 85 + 85 + 85 = 425 steps.
            for j in 0..4 {
                pair[j] = [chains[27][j], chains[28][j]];
            }
            let mut sc = chains[29];
            unsafe {
                crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut sc, 2 * q);
            }
            let c27 = [pair[0][0], pair[1][0], pair[2][0], pair[3][0]];
            let c28 = [pair[0][1], pair[1][1], pair[2][1], pair[3][1]];
            let c29 = sc;

            for j in 0..4 {
                pair[j] = [chains[30][j], chains[31][j]];
            }
            sc = c27;
            unsafe {
                crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut sc, q);
            }
            chains[27] = sc;

            sc = c28;
            unsafe {
                crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut sc, q);
            }
            chains[28] = sc;

            sc = c29;
            unsafe {
                crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut sc, q);
            }
            chains[29] = sc;
            chains[30] = [pair[0][0], pair[1][0], pair[2][0], pair[3][0]];
            chains[31] = [pair[0][1], pair[1][1], pair[2][1], pair[3][1]];
            return;
        }

        // General uniform `s0`: 10 x 3x_hybrid + 1 x 2x_sha3.
        for g in 0..10usize {
            let base = g * 3;
            for j in 0..4 {
                pair[j] = [chains[base][j], chains[base + 1][j]];
            }
            let mut sc = chains[base + 2];
            unsafe {
                crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut sc, s0);
            }
            chains[base] = [pair[0][0], pair[1][0], pair[2][0], pair[3][0]];
            chains[base + 1] = [pair[0][1], pair[1][1], pair[2][1], pair[3][1]];
            chains[base + 2] = sc;
        }
        for j in 0..4 {
            pair[j] = [chains[30][j], chains[31][j]];
        }
        unsafe {
            crate::simd_aarch64::sha3_chain_2x_sha3(&mut pair, s0);
        }
        chains[30] = [pair[0][0], pair[1][0], pair[2][0], pair[3][0]];
        chains[31] = [pair[0][1], pair[1][1], pair[2][1], pair[3][1]];
        return;
    }

    // Single-sort zero-allocation 3-track hybrid queue + zero-scalar-tail `2x_sha3` drain.
    let mut order: [(u32, u8); 32] = core::array::from_fn(|i| (steps[i], i as u8));
    order.sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut next_pos = 0usize;
    let mut active_idx = [usize::MAX; 3];
    let mut active_rem = [0u32; 3];
    let mut pair = [[0u64; 2]; 4];
    let mut scalar = [0u64; 4];

    for t in 0..3 {
        while next_pos < 32 && order[next_pos].0 == 0 {
            next_pos += 1;
        }
        if next_pos < 32 {
            let (rem, idx) = order[next_pos];
            next_pos += 1;
            active_idx[t] = idx as usize;
            active_rem[t] = rem;
            let w = chains[idx as usize];
            if t < 2 {
                for j in 0..4 {
                    pair[j][t] = w[j];
                }
            } else {
                scalar = w;
            }
        }
    }

    while active_rem[0] > 0 && active_rem[1] > 0 && active_rem[2] > 0 {
        let run = active_rem[0].min(active_rem[1]).min(active_rem[2]);
        unsafe {
            crate::simd_aarch64::sha3_chain_3x_hybrid(&mut pair, &mut scalar, run);
        }
        active_rem[0] -= run;
        active_rem[1] -= run;
        active_rem[2] -= run;

        for t in 0..3 {
            if active_rem[t] == 0 {
                let done_i = active_idx[t];
                chains[done_i] = if t < 2 {
                    [pair[0][t], pair[1][t], pair[2][t], pair[3][t]]
                } else {
                    scalar
                };
                active_idx[t] = usize::MAX;

                while next_pos < 32 && order[next_pos].0 == 0 {
                    next_pos += 1;
                }
                if next_pos < 32 {
                    let (rem, idx) = order[next_pos];
                    next_pos += 1;
                    active_idx[t] = idx as usize;
                    active_rem[t] = rem;
                    let w = chains[idx as usize];
                    if t < 2 {
                        for j in 0..4 {
                            pair[j][t] = w[j];
                        }
                    } else {
                        scalar = w;
                    }
                }
            }
        }
    }

    // Zero-alloc stack drain of the <= 2 remaining active tracks using `sha3_chain_2x_sha3`
    // (never falling back to scalar GPR!).
    let mut rem_buf = [(0usize, 0u32, [0u64; 4]); 2];
    let mut rem_len = 0usize;
    for t in 0..3 {
        if active_rem[t] > 0 {
            let w = if t < 2 {
                [pair[0][t], pair[1][t], pair[2][t], pair[3][t]]
            } else {
                scalar
            };
            rem_buf[rem_len] = (active_idx[t], active_rem[t], w);
            rem_len += 1;
        }
    }
    if rem_len == 2 {
        let run = rem_buf[0].1.min(rem_buf[1].1);
        for t in 0..2 {
            for j in 0..4 {
                pair[j][t] = rem_buf[t].2[j];
            }
        }
        unsafe {
            crate::simd_aarch64::sha3_chain_2x_sha3(&mut pair, run);
        }
        for t in 0..2 {
            rem_buf[t].1 -= run;
            rem_buf[t].2 = [pair[0][t], pair[1][t], pair[2][t], pair[3][t]];
        }
    }
    for &(idx, rem, w) in &rem_buf[..rem_len] {
        if rem > 0 {
            pair = [[w[0], 0], [w[1], 0], [w[2], 0], [w[3], 0]];
            unsafe {
                crate::simd_aarch64::sha3_chain_2x_sha3(&mut pair, rem);
            }
            chains[idx] = [pair[0][0], pair[1][0], pair[2][0], pair[3][0]];
        } else {
            chains[idx] = w;
        }
    }
}

/// 8-way / 4-way parallel chain engine (specialized for `x86_64` AVX-512 & AVX2 + portable fallback).
pub fn run_32_chains_8x(chains: &mut [[u64; 4]; 32], steps: &[u32; 32]) {
    #[cfg(target_arch = "x86_64")]
    {
        if crate::simd_x86_64::has_avx512() {
            let s0 = steps[0];
            if steps.iter().all(|&s| s == s0) {
                if s0 == 0 {
                    return;
                }
                let mut cur = [[0u64; 8]; 4];
                for g in 0..4usize {
                    let base = g * 8;
                    for k in 0..8 {
                        let w = chains[base + k];
                        cur[0][k] = w[0];
                        cur[1][k] = w[1];
                        cur[2][k] = w[2];
                        cur[3][k] = w[3];
                    }
                    unsafe {
                        crate::simd_x86_64::sha3_chain_8x_avx512(&mut cur, s0);
                    }
                    for k in 0..8 {
                        chains[base + k] = [cur[0][k], cur[1][k], cur[2][k], cur[3][k]];
                    }
                }
                return;
            }

            let mut rem = *steps;
            let mut order: [u8; 32] = core::array::from_fn(|i| i as u8);
            let mut cur = [[0u64; 8]; 4];
            loop {
                let alive = sort_desc_active(&rem, &mut order);
                if alive == 0 {
                    break;
                }
                let width = alive.min(8);
                let r_last = rem[order[width - 1] as usize];
                let run = if alive > 8 {
                    let r_next = rem[order[8] as usize];
                    if r_last > r_next {
                        r_last - r_next
                    } else {
                        r_last.min(8)
                    }
                } else {
                    r_last
                };
                for k in 0..width {
                    let w = chains[order[k] as usize];
                    cur[0][k] = w[0];
                    cur[1][k] = w[1];
                    cur[2][k] = w[2];
                    cur[3][k] = w[3];
                }
                unsafe {
                    crate::simd_x86_64::sha3_chain_8x_avx512(&mut cur, run);
                }
                for k in 0..width {
                    let idx = order[k] as usize;
                    chains[idx] = [cur[0][k], cur[1][k], cur[2][k], cur[3][k]];
                    rem[idx] -= run;
                }
            }
            return;
        }

        if crate::simd_x86_64::has_avx2() {
            let s0 = steps[0];
            if steps.iter().all(|&s| s == s0) {
                if s0 == 0 {
                    return;
                }
                let mut quad = [[0u64; 4]; 4];
                for g in 0..8usize {
                    let base = g * 4;
                    for k in 0..4 {
                        let w = chains[base + k];
                        quad[0][k] = w[0];
                        quad[1][k] = w[1];
                        quad[2][k] = w[2];
                        quad[3][k] = w[3];
                    }
                    unsafe {
                        crate::simd_x86_64::sha3_chain_4x_avx2(&mut quad, s0);
                    }
                    for k in 0..4 {
                        chains[base + k] = [quad[0][k], quad[1][k], quad[2][k], quad[3][k]];
                    }
                }
                return;
            }

            let mut rem = *steps;
            let mut order: [u8; 32] = core::array::from_fn(|i| i as u8);
            let mut quad = [[0u64; 4]; 4];
            loop {
                let alive = sort_desc_active(&rem, &mut order);
                if alive == 0 {
                    break;
                }
                let width = alive.min(4);
                let r_last = rem[order[width - 1] as usize];
                let run = if alive > 4 {
                    let r_next = rem[order[4] as usize];
                    if r_last > r_next {
                        r_last - r_next
                    } else {
                        r_last.min(8)
                    }
                } else {
                    r_last
                };
                for k in 0..width {
                    let w = chains[order[k] as usize];
                    quad[0][k] = w[0];
                    quad[1][k] = w[1];
                    quad[2][k] = w[2];
                    quad[3][k] = w[3];
                }
                unsafe {
                    crate::simd_x86_64::sha3_chain_4x_avx2(&mut quad, run);
                }
                for k in 0..width {
                    let idx = order[k] as usize;
                    chains[idx] = [quad[0][k], quad[1][k], quad[2][k], quad[3][k]];
                    rem[idx] -= run;
                }
            }
            return;
        }
    }

    // Portable fallback: in-register sparse-R0 / trimmed-R23 scalar chains (zero 1,600-byte copies).
    for i in 0..32 {
        let s = steps[i];
        if s > 0 {
            sha3_chain_scalar(&mut chains[i], s);
        }
    }
}

/// Public key of a WOTS secret: `H(H^255(part 0) | .. | H^255(part 31))`.
pub fn sign_key(secret: Hash) -> Hash {
    let mut chains = sign_parts_32(secret);
    let steps = [255u32; 32];
    run_32_chains(&mut chains, &steps);
    let mut tops = [0u8; 1024];
    for i in 0..32 {
        let h = words_to_hash(chains[i]);
        tops[32 * i..32 * i + 32].copy_from_slice(&h);
    }
    sha3_256(&tops)
}

/// Sign `digest` with `secret`: `link[i] = H^digest[i](part i)`.
pub fn sign_make(secret: Hash, digest: Hash) -> Sign {
    let mut chains = sign_parts_32(secret);
    let steps: [u32; 32] = core::array::from_fn(|i| digest[i] as u32);
    run_32_chains(&mut chains, &steps);
    let mut sig = [0u8; 1024];
    for i in 0..32 {
        let h = words_to_hash(chains[i]);
        sig[32 * i..32 * i + 32].copy_from_slice(&h);
    }
    sig
}

/// Open signature `sig` on `digest`: returns the public key that signed it.
pub fn sign_open(sig: &Sign, digest: Hash) -> Hash {
    let mut chains: [[u64; 4]; 32] = core::array::from_fn(|i| {
        let mut h = [0u8; 32];
        h.copy_from_slice(&sig[32 * i..32 * i + 32]);
        hash_to_words(h)
    });
    let steps: [u32; 32] = core::array::from_fn(|i| 255u32 - digest[i] as u32);
    run_32_chains(&mut chains, &steps);
    let mut tops = [0u8; 1024];
    for i in 0..32 {
        let h = words_to_hash(chains[i]);
        tops[32 * i..32 * i + 32].copy_from_slice(&h);
    }
    sha3_256(&tops)
}

/// Grind a `u64` salt starting from `start_salt` such that
/// `hash_sum(sha3_256(prefix || salt.to_le_bytes() || suffix)) == SIGN_SUM (4080)`.
///
/// Pre-absorbs all full 136-byte blocks in `prefix` once, uses stack buffers for common
/// transactions (`<= 4` tail blocks, zero heap allocations), and evaluates 8 consecutive salts
/// per SIMD pass using `keccak_f1600_8x`.
pub fn grind_tx_salt(prefix: &[u8], suffix: &[u8], start_salt: u64) -> (u64, Hash) {
    let mut base_state = [0u64; 25];
    let full_prefix_blocks = prefix.len() / SHA3_256_RATE;
    let pre_consumed = full_prefix_blocks * SHA3_256_RATE;
    for blk in prefix[..pre_consumed].chunks_exact(SHA3_256_RATE) {
        for (i, w) in blk.chunks_exact(8).enumerate() {
            base_state[i] ^= u64::from_le_bytes(w.try_into().unwrap());
        }
        crate::keccak_f1600_scalar(&mut base_state);
    }

    let rem_prefix = &prefix[pre_consumed..];
    let salt_off = rem_prefix.len();
    let tail_len = salt_off + 8 + suffix.len();
    let num_tail_blocks = (tail_len / SHA3_256_RATE) + 1;
    let padded_len = num_tail_blocks * SHA3_256_RATE;

    let mut stack_tpl = [0u8; 4 * SHA3_256_RATE];
    let mut heap_tpl: Vec<u8>;
    let template: &mut [u8] = if padded_len <= stack_tpl.len() {
        &mut stack_tpl[..padded_len]
    } else {
        heap_tpl = vec![0u8; padded_len];
        &mut heap_tpl
    };
    template[..salt_off].copy_from_slice(rem_prefix);
    template[salt_off + 8..tail_len].copy_from_slice(suffix);
    template[tail_len] ^= 0x06;
    template[padded_len - 1] ^= 0x80;

    let mut stack_words = [[0u64; 17]; 4];
    let mut heap_words: Vec<[u64; 17]>;
    let tail_words: &mut [[u64; 17]] = if num_tail_blocks <= 4 {
        &mut stack_words[..num_tail_blocks]
    } else {
        heap_words = vec![[0u64; 17]; num_tail_blocks];
        &mut heap_words
    };
    for (bi, blk) in template.chunks_exact(SHA3_256_RATE).enumerate() {
        for (i, chunk) in blk.chunks_exact(8).enumerate() {
            tail_words[bi][i] = u64::from_le_bytes(chunk.try_into().unwrap());
        }
    }

    let aligned_in_blk0 = (salt_off % 8 == 0) && (salt_off + 8 <= SHA3_256_RATE);
    let salt_word = salt_off / 8;

    let mut salt = start_salt;
    let mut st = [[0u64; 8]; 25];
    loop {
        if aligned_in_blk0 {
            let blk0 = &tail_words[0];
            if full_prefix_blocks == 0 {
                for i in 0..17 {
                    let v = blk0[i];
                    if i == salt_word {
                        st[i] = core::array::from_fn(|k| v ^ salt.wrapping_add(k as u64));
                    } else {
                        st[i] = [v; 8];
                    }
                }
                for row in &mut st[17..25] {
                    *row = [0; 8];
                }
            } else {
                for i in 0..17 {
                    let v = base_state[i] ^ blk0[i];
                    if i == salt_word {
                        st[i] = core::array::from_fn(|k| v ^ salt.wrapping_add(k as u64));
                    } else {
                        st[i] = [v; 8];
                    }
                }
                for row in 17..25 {
                    st[row] = [base_state[row]; 8];
                }
            }
            keccak_f1600_8x(&mut st);
            for blk in &tail_words[1..] {
                for i in 0..17 {
                    let v = blk[i];
                    for k in 0..8 {
                        st[i][k] ^= v;
                    }
                }
                keccak_f1600_8x(&mut st);
            }
        } else {
            for row in 0..25 {
                st[row] = [base_state[row]; 8];
            }
            let mut b0 = [0u8; SHA3_256_RATE];
            let mut b1 = [0u8; SHA3_256_RATE];
            for k in 0..8 {
                let sbytes = salt.wrapping_add(k as u64).to_le_bytes();
                b0.copy_from_slice(&template[..SHA3_256_RATE]);
                let first_part = (SHA3_256_RATE - salt_off).min(8);
                b0[salt_off..salt_off + first_part].copy_from_slice(&sbytes[..first_part]);
                for i in 0..17 {
                    st[i][k] ^= u64::from_le_bytes(b0[8 * i..8 * i + 8].try_into().unwrap());
                }
            }
            keccak_f1600_8x(&mut st);
            for (bi, blk) in tail_words.iter().enumerate().skip(1) {
                if bi == 1 && salt_off + 8 > SHA3_256_RATE {
                    let first_part = SHA3_256_RATE - salt_off;
                    let second_part = 8 - first_part;
                    for k in 0..8 {
                        let sbytes = salt.wrapping_add(k as u64).to_le_bytes();
                        b1.copy_from_slice(&template[SHA3_256_RATE..2 * SHA3_256_RATE]);
                        b1[..second_part].copy_from_slice(&sbytes[first_part..]);
                        for i in 0..17 {
                            st[i][k] ^=
                                u64::from_le_bytes(b1[8 * i..8 * i + 8].try_into().unwrap());
                        }
                    }
                } else {
                    for i in 0..17 {
                        let v = blk[i];
                        for k in 0..8 {
                            st[i][k] ^= v;
                        }
                    }
                }
                keccak_f1600_8x(&mut st);
            }
        }

        for k in 0..8 {
            let cand = words_to_hash([st[0][k], st[1][k], st[2][k], st[3][k]]);
            if hash_sum(cand) == SIGN_SUM {
                return (salt.wrapping_add(k as u64), cand);
            }
        }
        salt = salt.wrapping_add(8);
    }
}

/// Portable scalar PoW scanner using `PowPrecomp` Round-0 invariants and `a3`-only Round 23.
#[inline]
fn mine_pow_portable_precomp(
    core_hash: Hash,
    cw: &[u64; 4],
    diff: Diff,
    start_nonce: u64,
    max_iters: u64,
    limb3_max: u64,
) -> Option<(u64, Hash)> {
    let p = PowPrecomp::from_core(cw);
    for i in 0..max_iters {
        let nonce = start_nonce.wrapping_add(i);
        let d3 = p.c2 ^ nonce.rotate_left(1);
        let d0 = nonce ^ p.k_d0;

        let b0 = nonce ^ p.k_b0;
        let b3 = d3.rotate_left(21);
        let mut a0 = nonce ^ p.k_a0;
        let mut a1 = p.kb1 ^ ((!p.kb2) & b3);
        let mut a2 = p.kb2 ^ ((!b3) & p.kb4);
        let mut a3 = b3 ^ ((!p.kb4) & b0);
        let mut a4 = p.kb4 ^ ((!b0) & p.kb1);

        let b5 = (p.c3 ^ d3).rotate_left(28);
        let b7 = d0.rotate_left(3);
        let mut a5 = b5 ^ ((!p.kb6) & b7);
        let mut a6 = p.kb6 ^ ((!b7) & p.kb8);
        let mut a7 = b7 ^ ((!p.kb8) & p.kb9);
        let mut a8 = p.kb8 ^ ((!p.kb9) & b5);
        let mut a9 = p.kb9 ^ ((!b5) & p.kb6);

        let b12 = d3.rotate_left(25);
        let b14 = d0.rotate_left(18);
        let mut a10 = p.kb10 ^ ((!p.kb11) & b12);
        let mut a11 = p.kb11 ^ ((!b12) & p.kb13);
        let mut a12 = b12 ^ ((!p.kb13) & b14);
        let mut a13 = p.kb13 ^ ((!b14) & p.kb10);
        let mut a14 = b14 ^ ((!p.kb10) & p.kb11);

        let b15 = (nonce ^ p.d4).rotate_left(27);
        let b16 = (nonce ^ p.k_d0_06).rotate_left(36);
        let b19 = d3.rotate_left(56);
        let mut a15 = b15 ^ ((!b16) & p.kb17);
        let mut a16 = b16 ^ ((!p.kb17) & p.kb18);
        let mut a17 = p.kb17 ^ ((!p.kb18) & b19);
        let mut a18 = p.kb18 ^ ((!b19) & b15);
        let mut a19 = b19 ^ ((!b15) & b16);

        let b21 = d3.rotate_left(55);
        let b23 = d0.rotate_left(41);
        let mut a20 = p.kb20 ^ ((!b21) & p.kb22);
        let mut a21 = b21 ^ ((!p.kb22) & b23);
        let mut a22 = p.kb22 ^ ((!b23) & p.kb24);
        let mut a23 = b23 ^ ((!p.kb24) & p.kb20);
        let mut a24 = p.kb24 ^ ((!p.kb20) & b21);

        for &rc in &KECCAK_RC[1..23] {
            let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
            let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
            let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
            let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
            let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

            let td0 = c4 ^ c1.rotate_left(1);
            let td1 = c0 ^ c2.rotate_left(1);
            let td2 = c1 ^ c3.rotate_left(1);
            let td3 = c2 ^ c4.rotate_left(1);
            let td4 = c3 ^ c0.rotate_left(1);

            let tb0 = a0 ^ td0;
            let tb10 = (a1 ^ td1).rotate_left(1);
            let tb1 = (a6 ^ td1).rotate_left(44);
            let tb6 = (a9 ^ td4).rotate_left(20);
            let tb9 = (a22 ^ td2).rotate_left(61);
            let tb22 = (a14 ^ td4).rotate_left(39);
            let tb14 = (a20 ^ td0).rotate_left(18);
            let tb20 = (a2 ^ td2).rotate_left(62);
            let tb2 = (a12 ^ td2).rotate_left(43);
            let tb12 = (a13 ^ td3).rotate_left(25);
            let tb13 = (a19 ^ td4).rotate_left(8);
            let tb19 = (a23 ^ td3).rotate_left(56);
            let tb23 = (a15 ^ td0).rotate_left(41);
            let tb15 = (a4 ^ td4).rotate_left(27);
            let tb4 = (a24 ^ td4).rotate_left(14);
            let tb24 = (a21 ^ td1).rotate_left(2);
            let tb21 = (a8 ^ td3).rotate_left(55);
            let tb8 = (a16 ^ td1).rotate_left(45);
            let tb16 = (a5 ^ td0).rotate_left(36);
            let tb5 = (a3 ^ td3).rotate_left(28);
            let tb3 = (a18 ^ td3).rotate_left(21);
            let tb18 = (a17 ^ td2).rotate_left(15);
            let tb17 = (a11 ^ td1).rotate_left(10);
            let tb11 = (a7 ^ td2).rotate_left(6);
            let tb7 = (a10 ^ td0).rotate_left(3);

            a0 = tb0 ^ ((!tb1) & tb2) ^ rc;
            a1 = tb1 ^ ((!tb2) & tb3);
            a2 = tb2 ^ ((!tb3) & tb4);
            a3 = tb3 ^ ((!tb4) & tb0);
            a4 = tb4 ^ ((!tb0) & tb1);

            a5 = tb5 ^ ((!tb6) & tb7);
            a6 = tb6 ^ ((!tb7) & tb8);
            a7 = tb7 ^ ((!tb8) & tb9);
            a8 = tb8 ^ ((!tb9) & tb5);
            a9 = tb9 ^ ((!tb5) & tb6);

            a10 = tb10 ^ ((!tb11) & tb12);
            a11 = tb11 ^ ((!tb12) & tb13);
            a12 = tb12 ^ ((!tb13) & tb14);
            a13 = tb13 ^ ((!tb14) & tb10);
            a14 = tb14 ^ ((!tb10) & tb11);

            a15 = tb15 ^ ((!tb16) & tb17);
            a16 = tb16 ^ ((!tb17) & tb18);
            a17 = tb17 ^ ((!tb18) & tb19);
            a18 = tb18 ^ ((!tb19) & tb15);
            a19 = tb19 ^ ((!tb15) & tb16);

            a20 = tb20 ^ ((!tb21) & tb22);
            a21 = tb21 ^ ((!tb22) & tb23);
            a22 = tb22 ^ ((!tb23) & tb24);
            a23 = tb23 ^ ((!tb24) & tb20);
            a24 = tb24 ^ ((!tb20) & tb21);
        }

        let fc0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let fc1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let fc2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let fc3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let fc4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        let fd0 = fc4 ^ fc1.rotate_left(1);
        let fd3 = fc2 ^ fc4.rotate_left(1);
        let fd4 = fc3 ^ fc0.rotate_left(1);

        let fb0 = a0 ^ fd0;
        let fb3 = (a18 ^ fd3).rotate_left(21);
        let fb4 = (a24 ^ fd4).rotate_left(14);
        let out_a3 = fb3 ^ ((!fb4) & fb0);

        if out_a3 <= limb3_max {
            let h = hash_with(core_hash, nonce);
            if diff_meets(diff, h) {
                return Some((nonce, h));
            }
        }
    }
    None
}

/// SIMD proof-of-work miner: finds the first nonce in `[start_nonce .. start_nonce + max_iters)`
/// such that `diff_meets(diff, H(core 32 | nonce 8))`.
pub fn mine_pow(
    core_hash: Hash,
    diff: Diff,
    start_nonce: u64,
    max_iters: u64,
) -> Option<(u64, Hash)> {
    if max_iters == 0 {
        return None;
    }
    let cw = hash_to_words(core_hash);
    let limb3_max = diff_limb3_upper_bound(diff);

    #[cfg(target_arch = "aarch64")]
    if crate::simd_aarch64::has_feat_sha3() {
        let mut cur = start_nonce;
        let mut rem = max_iters;
        while rem >= 3 {
            let triples = rem / 3;
            let hit = unsafe {
                crate::simd_aarch64::mine_pow_3x_hybrid(&cw, cur, triples, limb3_max)
            };
            if hit == u64::MAX {
                let done = triples * 3;
                cur = cur.wrapping_add(done);
                rem -= done;
                break;
            }
            let h = hash_with(core_hash, hit);
            if diff_meets(diff, h) {
                return Some((hit, h));
            }
            let consumed = hit.wrapping_sub(cur) + 1;
            cur = hit.wrapping_add(1);
            rem -= consumed;
        }
        for i in 0..rem {
            let n = cur.wrapping_add(i);
            let h = hash_with(core_hash, n);
            if diff_meets(diff, h) {
                return Some((n, h));
            }
        }
        return None;
    }

    #[cfg(target_arch = "x86_64")]
    {
        if crate::simd_x86_64::has_avx512() {
            let mut cur = start_nonce;
            let mut rem = max_iters;
            while rem >= 8 {
                let octets = rem / 8;
                match unsafe { crate::simd_x86_64::mine_pow_8x_avx512(&cw, cur, octets, limb3_max) }
                {
                    None => {
                        let done = octets * 8;
                        cur = cur.wrapping_add(done);
                        rem -= done;
                        break;
                    }
                    Some(hit) => {
                        let h = hash_with(core_hash, hit);
                        if diff_meets(diff, h) {
                            return Some((hit, h));
                        }
                        let consumed = hit.wrapping_sub(cur) + 1;
                        cur = hit.wrapping_add(1);
                        rem -= consumed;
                    }
                }
            }
            for i in 0..rem {
                let n = cur.wrapping_add(i);
                let h = hash_with(core_hash, n);
                if diff_meets(diff, h) {
                    return Some((n, h));
                }
            }
            return None;
        }

        if crate::simd_x86_64::has_avx2() {
            let mut cur = start_nonce;
            let mut rem = max_iters;
            while rem >= 4 {
                let quads = rem / 4;
                match unsafe { crate::simd_x86_64::mine_pow_4x_avx2(&cw, cur, quads, limb3_max) } {
                    None => {
                        let done = quads * 4;
                        cur = cur.wrapping_add(done);
                        rem -= done;
                        break;
                    }
                    Some(hit) => {
                        let h = hash_with(core_hash, hit);
                        if diff_meets(diff, h) {
                            return Some((hit, h));
                        }
                        let consumed = hit.wrapping_sub(cur) + 1;
                        cur = hit.wrapping_add(1);
                        rem -= consumed;
                    }
                }
            }
            for i in 0..rem {
                let n = cur.wrapping_add(i);
                let h = hash_with(core_hash, n);
                if diff_meets(diff, h) {
                    return Some((n, h));
                }
            }
            return None;
        }
    }

    mine_pow_portable_precomp(core_hash, &cw, diff, start_nonce, max_iters, limb3_max)
}

/// Multi-core SIMD proof-of-work miner using `std::thread::scope`.
///
/// Splits `[start_nonce .. start_nonce + max_iters)` into dynamic chunks across `threads`
/// workers (defaulting to `available_parallelism()` when `threads == 0`), stopping all workers
/// as soon as any valid nonce is found.
pub fn mine_pow_parallel(
    core_hash: Hash,
    diff: Diff,
    start_nonce: u64,
    max_iters: u64,
    threads: usize,
) -> Option<(u64, Hash)> {
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

    if max_iters == 0 {
        return None;
    }
    let num_threads = if threads == 0 {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    } else {
        threads
    }
    .max(1);

    if num_threads == 1 || max_iters < 16_384 {
        return mine_pow(core_hash, diff, start_nonce, max_iters);
    }

    let found_flag = AtomicBool::new(false);
    let found_nonce = AtomicU64::new(0);
    let next_offset = AtomicU64::new(0);
    // Fine-grained adaptive chunks prevent E-core stragglers on hybrid big.LITTLE CPUs.
    let chunk = (max_iters / ((num_threads as u64) * 8)).clamp(4_096, 32_768);

    std::thread::scope(|s| {
        for _ in 0..num_threads {
            s.spawn(|| {
                while !found_flag.load(Ordering::Relaxed) {
                    let off = next_offset.fetch_add(chunk, Ordering::Relaxed);
                    if off >= max_iters {
                        break;
                    }
                    let count = chunk.min(max_iters - off);
                    if let Some((n, _)) =
                        mine_pow(core_hash, diff, start_nonce.wrapping_add(off), count)
                    {
                        if !found_flag.swap(true, Ordering::AcqRel) {
                            found_nonce.store(n, Ordering::Release);
                        }
                        break;
                    }
                }
            });
        }
    });

    if found_flag.load(Ordering::Acquire) {
        let n = found_nonce.load(Ordering::Acquire);
        let h = hash_with(core_hash, n);
        if diff_meets(diff, h) {
            return Some((n, h));
        }
    }
    None
}
