//! 32-chain SIMD-parallel Winternitz WOTS (`sign_part`, `sign_key`, `sign_make`, `sign_open`),
//! 8-way transaction salt grinding (`SIGN_SUM = 4080`), and SIMD PoW mining.

use crate::diff::{diff_limb3_upper_bound, diff_meets, Diff};
#[cfg(target_arch = "aarch64")]
use crate::scalar::sha3_chain_scalar;
use crate::scalar::SHA3_256_RATE;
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

/// Compute all 32 WOTS chain starting secrets `H(secret | i)` in 4 batches of 8-way SIMD.
#[inline]
pub fn sign_parts_32(secret: Hash) -> [[u64; 4]; 32] {
    let sw = hash_to_words(secret);
    let mut out = [[0u64; 4]; 32];

    for group in 0..4usize {
        let mut st = [[0u64; 8]; 25];
        for k in 0..8usize {
            let idx = (group * 8 + k) as u64;
            st[0][k] = sw[0];
            st[1][k] = sw[1];
            st[2][k] = sw[2];
            st[3][k] = sw[3];
            // Byte 32 = idx, byte 33 = 0x06
            st[4][k] = idx | (0x06u64 << 8);
            st[16][k] = 0x8000_0000_0000_0000;
        }
        keccak_f1600_8x(&mut st);
        for k in 0..8usize {
            out[group * 8 + k] = [st[0][k], st[1][k], st[2][k], st[3][k]];
        }
    }
    out
}

/// Run 32 independent 32-byte SHA3-256 chains in parallel for exact step counts `steps[0..32]`.
///
/// - On `aarch64` with `FEAT_SHA3`, uses a work-balanced 2-track queue over the zero-spill
///   in-register `sha3_chain_2x_sha3` kernel (near-zero idle tracks and zero memory copies
///   between chain iterations!).
/// - On `x86_64` (AVX-512 8-way / AVX2 4-way) and portable targets, uses an active 8-track
///   queue driving `keccak_f1600_8x` with in-place padding and zero wasted rounds.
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
    // Sort active indices descending by step count so all 3 tracks (2 NEON + 1 Scalar) drain evenly.
    let mut order: [(u32, u8); 32] = core::array::from_fn(|i| (steps[i], i as u8));
    order.sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut next_pos = 0usize;
    let mut active_idx = [usize::MAX; 3];
    let mut active_rem = [0u32; 3];
    let mut pair = [[0u64; 2]; 4];
    let mut scalar = [0u64; 4];

    // Seed all 3 tracks with non-zero work items.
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

    // Drive all 3 tracks simultaneously (2 NEON FEAT_SHA3 + 1 Scalar GPR)!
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

    // Compact any 2 remaining active tracks into `pair` and run 2-way NEON.
    let mut rem_list: Vec<(usize, u32, [u64; 4])> = Vec::new();
    for t in 0..3 {
        if active_rem[t] > 0 {
            let w = if t < 2 {
                [pair[0][t], pair[1][t], pair[2][t], pair[3][t]]
            } else {
                scalar
            };
            rem_list.push((active_idx[t], active_rem[t], w));
        }
    }
    if rem_list.len() == 2 {
        let run = rem_list[0].1.min(rem_list[1].1);
        for t in 0..2 {
            for j in 0..4 {
                pair[j][t] = rem_list[t].2[j];
            }
        }
        unsafe {
            crate::simd_aarch64::sha3_chain_2x_sha3(&mut pair, run);
        }
        for t in 0..2 {
            rem_list[t].1 -= run;
            rem_list[t].2 = [pair[0][t], pair[1][t], pair[2][t], pair[3][t]];
        }
    }
    for (idx, rem, mut w) in rem_list {
        if rem > 0 {
            sha3_chain_scalar(&mut w, rem);
        }
        chains[idx] = w;
    }
}

/// 8-way parallel chain engine (optimal for AVX-512 8-way and AVX2 2x4-way).
pub fn run_32_chains_8x(chains: &mut [[u64; 4]; 32], steps: &[u32; 32]) {
    let mut order: [(u32, u8); 32] = core::array::from_fn(|i| (steps[i], i as u8));
    order.sort_unstable_by(|a, b| b.0.cmp(&a.0));

    let mut next_pos = 0usize;
    let mut active_idx = [usize::MAX; 8];
    let mut active_rem = [0u32; 8];
    let mut cur = [[0u64; 8]; 4];
    let mut alive = 0usize;

    for t in 0..8 {
        while next_pos < 32 && order[next_pos].0 == 0 {
            next_pos += 1;
        }
        if next_pos < 32 {
            let (rem, idx) = order[next_pos];
            next_pos += 1;
            active_idx[t] = idx as usize;
            active_rem[t] = rem;
            let w = chains[idx as usize];
            for j in 0..4 {
                cur[j][t] = w[j];
            }
            alive += 1;
        }
    }

    let mut st = [[0u64; 8]; 25];
    while alive > 0 {
        // Minimum remaining steps among active tracks.
        let mut run = u32::MAX;
        for t in 0..8 {
            if active_rem[t] > 0 && active_rem[t] < run {
                run = active_rem[t];
            }
        }
        for _ in 0..run {
            st[0] = cur[0];
            st[1] = cur[1];
            st[2] = cur[2];
            st[3] = cur[3];
            st[4] = [0x06; 8];
            for row in &mut st[5..16] {
                *row = [0; 8];
            }
            st[16] = [0x8000_0000_0000_0000; 8];
            for row in &mut st[17..25] {
                *row = [0; 8];
            }
            keccak_f1600_8x(&mut st);
            cur[0] = st[0];
            cur[1] = st[1];
            cur[2] = st[2];
            cur[3] = st[3];
        }

        for t in 0..8 {
            if active_rem[t] > 0 {
                active_rem[t] -= run;
                if active_rem[t] == 0 {
                    let done_i = active_idx[t];
                    chains[done_i] = [cur[0][t], cur[1][t], cur[2][t], cur[3][t]];
                    active_idx[t] = usize::MAX;
                    alive -= 1;

                    while next_pos < 32 && order[next_pos].0 == 0 {
                        next_pos += 1;
                    }
                    if next_pos < 32 {
                        let (rem, idx) = order[next_pos];
                        next_pos += 1;
                        active_idx[t] = idx as usize;
                        active_rem[t] = rem;
                        let w = chains[idx as usize];
                        for j in 0..4 {
                            cur[j][t] = w[j];
                        }
                        alive += 1;
                    }
                }
            }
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
/// Pre-absorbs all full 136-byte blocks in `prefix` once, then evaluates 8 consecutive salts
/// per SIMD pass using `keccak_f1600_8x`.
pub fn grind_tx_salt(prefix: &[u8], suffix: &[u8], start_salt: u64) -> (u64, Hash) {
    // Pre-absorb full 136-byte rate blocks from `prefix`.
    let mut base_state = [0u64; 25];
    let full_prefix_blocks = prefix.len() / SHA3_256_RATE;
    let pre_consumed = full_prefix_blocks * SHA3_256_RATE;
    for blk in prefix[..pre_consumed].chunks_exact(SHA3_256_RATE) {
        for (i, w) in blk.chunks_exact(8).enumerate() {
            base_state[i] ^= u64::from_le_bytes(w.try_into().unwrap());
        }
        crate::keccak_f1600_scalar(&mut base_state);
    }

    // Build tail template: `prefix[pre_consumed..] || [0; 8] || suffix` + SHA3-256 padding.
    let rem_prefix = &prefix[pre_consumed..];
    let salt_off = rem_prefix.len();
    let tail_len = salt_off + 8 + suffix.len();
    let num_tail_blocks = (tail_len / SHA3_256_RATE) + 1;
    let padded_len = num_tail_blocks * SHA3_256_RATE;

    let mut template = vec![0u8; padded_len];
    template[..salt_off].copy_from_slice(rem_prefix);
    template[salt_off + 8..tail_len].copy_from_slice(suffix);
    template[tail_len] ^= 0x06;
    template[padded_len - 1] ^= 0x80;

    // Pre-convert all tail blocks into u64 words.
    let mut tail_words: Vec<[u64; 17]> = Vec::with_capacity(num_tail_blocks);
    for blk in template.chunks_exact(SHA3_256_RATE) {
        let mut w = [0u64; 17];
        for (i, chunk) in blk.chunks_exact(8).enumerate() {
            w[i] = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        tail_words.push(w);
    }

    // Fast path when salt lies 8-byte aligned inside block 0 (true for Kindelia Tx: offset 104 = word 13!).
    let aligned_in_blk0 = (salt_off % 8 == 0) && (salt_off + 8 <= SHA3_256_RATE);
    let salt_word = salt_off / 8;

    let mut salt = start_salt;
    let mut st = [[0u64; 8]; 25];
    loop {
        for row in 0..25 {
            st[row] = [base_state[row]; 8];
        }

        if aligned_in_blk0 {
            let blk0 = &tail_words[0];
            for i in 0..17 {
                if i == salt_word {
                    for k in 0..8 {
                        st[i][k] ^= blk0[i] ^ salt.wrapping_add(k as u64);
                    }
                } else {
                    let v = blk0[i];
                    for k in 0..8 {
                        st[i][k] ^= v;
                    }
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
            // General unaligned salt (may even straddle block 0 / block 1 boundary).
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
                if first_part < 8 {
                    let second_part = 8 - first_part;
                    b1.copy_from_slice(&template[SHA3_256_RATE..2 * SHA3_256_RATE]);
                    b1[..second_part].copy_from_slice(&sbytes[first_part..]);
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

        // Check if any of the 8 digests has byte-sum == SIGN_SUM (4080).
        for k in 0..8 {
            let cand = words_to_hash([st[0][k], st[1][k], st[2][k], st[3][k]]);
            if hash_sum(cand) == SIGN_SUM {
                return (salt.wrapping_add(k as u64), cand);
            }
        }
        salt = salt.wrapping_add(8);
    }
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
        // Remaining 0..2 iterations
        for i in 0..rem {
            let n = cur.wrapping_add(i);
            let h = hash_with(core_hash, n);
            if diff_meets(diff, h) {
                return Some((n, h));
            }
        }
        return None;
    }

    // 8-way SIMD path (AVX-512 / AVX2 / portable)
    let mut st = [[0u64; 8]; 25];
    let mut done = 0u64;
    while done + 8 <= max_iters {
        let base_n = start_nonce.wrapping_add(done);
        st[0] = [cw[0]; 8];
        st[1] = [cw[1]; 8];
        st[2] = [cw[2]; 8];
        st[3] = [cw[3]; 8];
        st[4] = core::array::from_fn(|k| base_n.wrapping_add(k as u64));
        st[5] = [0x06; 8];
        for row in &mut st[6..16] {
            *row = [0; 8];
        }
        st[16] = [0x8000_0000_0000_0000; 8];
        for row in &mut st[17..25] {
            *row = [0; 8];
        }
        keccak_f1600_8x(&mut st);
        for k in 0..8 {
            if st[3][k] <= limb3_max {
                let h = words_to_hash([st[0][k], st[1][k], st[2][k], st[3][k]]);
                if diff_meets(diff, h) {
                    return Some((base_n.wrapping_add(k as u64), h));
                }
            }
        }
        done += 8;
    }

    while done < max_iters {
        let n = start_nonce.wrapping_add(done);
        let h = hash_with(core_hash, n);
        if diff_meets(diff, h) {
            return Some((n, h));
        }
        done += 1;
    }
    None
}

/// Multi-core SIMD proof-of-work miner using `std::thread::scope`.
///
/// Splits `[start_nonce .. start_nonce + max_iters)` into chunked ranges across `threads`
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

    if num_threads == 1 || max_iters < 65_536 {
        return mine_pow(core_hash, diff, start_nonce, max_iters);
    }

    let found_flag = AtomicBool::new(false);
    let found_nonce = AtomicU64::new(0);
    let next_offset = AtomicU64::new(0);
    const CHUNK: u64 = 65_536;

    std::thread::scope(|s| {
        for _ in 0..num_threads {
            s.spawn(|| {
                while !found_flag.load(Ordering::Relaxed) {
                    let off = next_offset.fetch_add(CHUNK, Ordering::Relaxed);
                    if off >= max_iters {
                        break;
                    }
                    let count = CHUNK.min(max_iters - off);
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
