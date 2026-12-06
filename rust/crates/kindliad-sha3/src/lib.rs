//! SIMD-accelerated FIPS-202 SHA3-256, 32-chain parallel Winternitz WOTS,
//! ASERT difficulty arithmetic, and SIMD PoW miner for `kindliad`.

pub mod diff;
pub mod scalar;
#[cfg(target_arch = "aarch64")]
pub mod simd_aarch64;
#[cfg(target_arch = "x86_64")]
pub mod simd_x86_64;
pub mod turboshake;
pub mod wots;

pub use diff::{
    accumulate_work, diff_at, diff_at_with_mode, diff_meets, diff_work, diff_work_c,
    diff_work_u256, diff_work_with_mode, Diff, U256,
};
pub use scalar::{keccak_f1600_scalar, keccak_p1600_12_scalar, KECCAK_RC, SHA3_256_RATE};
pub use turboshake::{
    digest50_from_words, digest50_to_words, hash_leaf50, hash_node50, hash_node50_batch,
    steiner_octopus_root50, turboshake256, BinTranscript, Digest50, TurboShake256Sponge,
    DIGEST50_BYTES, DOMAIN_GATE_TABLE, DOMAIN_LEAF, DOMAIN_NODE, DOMAIN_TRANSCRIPT,
    TURBOSHAKE256_RATE,
};
pub use wots::{
    grind_tx_salt, mine_pow, mine_pow_parallel, run_32_chains, sign_key, sign_make, sign_open,
    sign_part,
};

/// Consensus specification profile:
/// - [`SpecMode::Kindliad`] (default): exact `kindliad` Lean 4.36 consensus rules
///   (coinductive intra-file `μ`-unfolding with cross-file nominal `@N`, arrival-order-independent
///   canonical fork-choice tie-break, and wide unclamped 256-bit ASERT difficulty & work).
/// - [`SpecMode::KindeliaC`]: bug-for-bug parity with the Kindelia C reference client
///   (`clang/{nanobend.c,block.c,chain.c}`) for differential oracle testing.
/// - [`SpecMode::Rollup`]: clean [`SpecMode::Kindliad`] semantics plus Rollup-only VM opcodes
///   (`*~`, `*^~`, `~@`), built-in Genesis `@3 Digest50` & `@4..@7` SIMD crypto/Merkle intrinsics,
///   and rollup L1 protocol upgrades.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SpecMode {
    #[default]
    Kindliad,
    KindeliaC,
    Rollup,
}

impl SpecMode {
    /// True for [`SpecMode::Kindliad`] and [`SpecMode::Rollup`] (clean Kindliad semantics,
    /// distinct from [`SpecMode::KindeliaC`] C-client quirks).
    #[inline]
    pub const fn is_kindliad_semantics(self) -> bool {
        matches!(self, SpecMode::Kindliad | SpecMode::Rollup)
    }

    /// True only for [`SpecMode::Rollup`].
    #[inline]
    pub const fn is_rollup(self) -> bool {
        matches!(self, SpecMode::Rollup)
    }
}

/// 32-byte SHA3-256 digest / address / key.
pub type Hash = [u8; 32];

/// 1,024-byte Winternitz one-time signature (32 chains x 32 bytes).
pub type Sign = [u8; 1024];

/// Required byte sum of a signable digest (`32 * 255 / 2 = 4080`).
pub const SIGN_SUM: u32 = 4080;

/// Compute FIPS-202 SHA3-256 of `data`.
#[inline]
pub fn sha3_256(data: &[u8]) -> Hash {
    #[cfg(target_arch = "aarch64")]
    {
        if simd_aarch64::has_feat_sha3() {
            return unsafe { simd_aarch64::sha3_256_sha3(data) };
        }
    }
    scalar::sha3_256_scalar(data)
}

/// Compute `H(h 32 | n 8 LE)` (40 bytes), matching `hash.c` `hash_with`.
#[inline]
pub fn hash_with(h: Hash, n: u64) -> Hash {
    let mut buf = [0u8; 40];
    buf[..32].copy_from_slice(&h);
    buf[32..40].copy_from_slice(&n.to_le_bytes());
    sha3_256(&buf)
}

/// Sum of the 32 bytes of a digest.
#[inline]
pub fn hash_sum(h: Hash) -> u32 {
    let mut s = 0u32;
    for b in h {
        s += b as u32;
    }
    s
}

/// Read the `i`-th little-endian `u64` word (`0..4`) of a hash.
#[inline]
pub fn hash_numb(h: Hash, i: usize) -> u64 {
    u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().unwrap())
}

/// Construct a hash from four little-endian `u64` words.
#[inline]
pub fn hash_from(words: &[u64; 4]) -> Hash {
    let mut h = [0u8; 32];
    for i in 0..4 {
        h[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    h
}

/// Bit `i` (`0..256`) of a hash, LSB-first from byte 0.
#[inline]
pub fn hash_bit(h: Hash, i: usize) -> u32 {
    ((h[i / 8] >> (i % 8)) & 1) as u32
}

/// Encode bytes as lowercase hex.
pub fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

/// Decode hex string into exact-length byte vector.
pub fn hex_decode(text: &str) -> Option<Vec<u8>> {
    let b = text.as_bytes();
    if b.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(b.len() / 2);
    for chunk in b.chunks_exact(2) {
        let hi = hex_nibble(chunk[0])?;
        let lo = hex_nibble(chunk[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

/// Decode 64 hex characters into a `Hash`.
pub fn hash_from_hex(text: &str) -> Option<Hash> {
    if text.len() != 64 {
        return None;
    }
    let v = hex_decode(text)?;
    v.try_into().ok()
}

#[inline]
fn hex_nibble(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// 4-way SIMD Keccak-f[1600] over transposed `[[u64; 4]; 25]`.
///
/// Dispatches to hardware `FEAT_SHA3` NEON on `aarch64`, AVX2 on `x86_64`, or scalar fallback.
#[inline]
pub fn keccak_f1600_4x(state: &mut [[u64; 4]; 25]) {
    #[cfg(target_arch = "aarch64")]
    {
        if simd_aarch64::has_feat_sha3() {
            unsafe {
                simd_aarch64::keccak_f1600_4x_sha3(state);
            }
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if simd_x86_64::has_avx2() {
            unsafe {
                simd_x86_64::keccak_f1600_4x_avx2(state);
            }
            return;
        }
    }
    scalar::keccak_f1600_4x_scalar(state);
}

/// 8-way SIMD Keccak-f[1600] over transposed `[[u64; 8]; 25]`.
///
/// Dispatches to `FEAT_SHA3` NEON on `aarch64`, AVX-512 or 2x AVX2 on `x86_64`, or scalar fallback.
#[inline]
pub fn keccak_f1600_8x(state: &mut [[u64; 8]; 25]) {
    #[cfg(target_arch = "aarch64")]
    {
        if simd_aarch64::has_feat_sha3() {
            unsafe {
                simd_aarch64::keccak_f1600_8x_sha3(state);
            }
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if simd_x86_64::has_avx512() {
            unsafe {
                simd_x86_64::keccak_f1600_8x_avx512(state);
            }
            return;
        }
        if simd_x86_64::has_avx2() {
            let mut lo = [[0u64; 4]; 25];
            let mut hi = [[0u64; 4]; 25];
            for i in 0..25 {
                lo[i].copy_from_slice(&state[i][0..4]);
                hi[i].copy_from_slice(&state[i][4..8]);
            }
            unsafe {
                simd_x86_64::keccak_f1600_4x_avx2(&mut lo);
                simd_x86_64::keccak_f1600_4x_avx2(&mut hi);
            }
            for i in 0..25 {
                state[i][0..4].copy_from_slice(&lo[i]);
                state[i][4..8].copy_from_slice(&hi[i]);
            }
            return;
        }
    }
    scalar::keccak_f1600_8x_scalar(state);
}

/// 1-way `Keccak-p[1600, 12]` (`RC[12..24]`, RFC 9861 `TurboSHAKE256`).
#[inline]
pub fn keccak_p1600_12(state: &mut [u64; 25]) {
    #[cfg(target_arch = "aarch64")]
    {
        if simd_aarch64::has_feat_sha3() {
            unsafe {
                simd_aarch64::keccak_p1600_12_1x_sha3(state);
            }
            return;
        }
    }
    scalar::keccak_p1600_12_scalar(state);
}

/// 4-way SIMD `Keccak-p[1600, 12]` (`RC[12..24]`) over transposed `[[u64; 4]; 25]`.
#[inline]
pub fn keccak_p1600_12_4x(state: &mut [[u64; 4]; 25]) {
    #[cfg(target_arch = "aarch64")]
    {
        if simd_aarch64::has_feat_sha3() {
            unsafe {
                simd_aarch64::keccak_p1600_12_4x_sha3(state);
            }
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if simd_x86_64::has_avx2() {
            unsafe {
                simd_x86_64::keccak_p1600_12_4x_avx2(state);
            }
            return;
        }
    }
    scalar::keccak_p1600_12_4x_scalar(state);
}

/// 8-way SIMD `Keccak-p[1600, 12]` (`RC[12..24]`) over transposed `[[u64; 8]; 25]`.
#[inline]
pub fn keccak_p1600_12_8x(state: &mut [[u64; 8]; 25]) {
    #[cfg(target_arch = "aarch64")]
    {
        if simd_aarch64::has_feat_sha3() {
            unsafe {
                simd_aarch64::keccak_p1600_12_8x_sha3(state);
            }
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if simd_x86_64::has_avx512() {
            unsafe {
                simd_x86_64::keccak_p1600_12_8x_avx512(state);
            }
            return;
        }
        if simd_x86_64::has_avx2() {
            let mut lo = [[0u64; 4]; 25];
            let mut hi = [[0u64; 4]; 25];
            for i in 0..25 {
                lo[i].copy_from_slice(&state[i][0..4]);
                hi[i].copy_from_slice(&state[i][4..8]);
            }
            unsafe {
                simd_x86_64::keccak_p1600_12_4x_avx2(&mut lo);
                simd_x86_64::keccak_p1600_12_4x_avx2(&mut hi);
            }
            for i in 0..25 {
                state[i][0..4].copy_from_slice(&lo[i]);
                state[i][4..8].copy_from_slice(&hi[i]);
            }
            return;
        }
    }
    scalar::keccak_p1600_12_8x_scalar(state);
}

/// Compute 4 independent SHA3-256 hashes of equal-length inputs using `keccak_f1600_4x`.
pub fn sha3_256_4x_equal(inputs: [&[u8]; 4]) -> [Hash; 4] {
    let len = inputs[0].len();
    assert!(inputs.iter().all(|s| s.len() == len));
    let mut st = [[0u64; 4]; 25];
    let full = len / SHA3_256_RATE;
    for b in 0..full {
        let off = b * SHA3_256_RATE;
        for k in 0..4 {
            let blk = &inputs[k][off..off + SHA3_256_RATE];
            for i in 0..17 {
                st[i][k] ^= u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
            }
        }
        keccak_f1600_4x(&mut st);
    }
    let off = full * SHA3_256_RATE;
    let rem_len = len - off;
    let mut last = [0u8; SHA3_256_RATE];
    for k in 0..4 {
        last.fill(0);
        last[..rem_len].copy_from_slice(&inputs[k][off..]);
        last[rem_len] ^= 0x06;
        last[SHA3_256_RATE - 1] ^= 0x80;
        for i in 0..17 {
            st[i][k] ^= u64::from_le_bytes(last[8 * i..8 * i + 8].try_into().unwrap());
        }
    }
    keccak_f1600_4x(&mut st);
    core::array::from_fn(|k| hash_from(&[st[0][k], st[1][k], st[2][k], st[3][k]]))
}

/// Compute 8 independent SHA3-256 hashes of equal-length inputs using `keccak_f1600_8x`.
pub fn sha3_256_8x_equal(inputs: [&[u8]; 8]) -> [Hash; 8] {
    let len = inputs[0].len();
    assert!(inputs.iter().all(|s| s.len() == len));
    let mut st = [[0u64; 8]; 25];
    let full = len / SHA3_256_RATE;
    for b in 0..full {
        let off = b * SHA3_256_RATE;
        for k in 0..8 {
            let blk = &inputs[k][off..off + SHA3_256_RATE];
            for i in 0..17 {
                st[i][k] ^= u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
            }
        }
        keccak_f1600_8x(&mut st);
    }
    let off = full * SHA3_256_RATE;
    let rem_len = len - off;
    let mut last = [0u8; SHA3_256_RATE];
    for k in 0..8 {
        last.fill(0);
        last[..rem_len].copy_from_slice(&inputs[k][off..]);
        last[rem_len] ^= 0x06;
        last[SHA3_256_RATE - 1] ^= 0x80;
        for i in 0..17 {
            st[i][k] ^= u64::from_le_bytes(last[8 * i..8 * i + 8].try_into().unwrap());
        }
    }
    keccak_f1600_8x(&mut st);
    core::array::from_fn(|k| hash_from(&[st[0][k], st[1][k], st[2][k], st[3][k]]))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn fips202_sha3_256_kats() {
        // Empty string NIST KAT
        assert_eq!(
            hex_encode(&sha3_256(b"")),
            "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
        );
        // "abc" NIST KAT
        assert_eq!(
            hex_encode(&sha3_256(b"abc")),
            "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
        );
        // 448-bit NIST KAT
        assert_eq!(
            hex_encode(&sha3_256(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "41c0dba2a9d6240849100376a8235e2c82e1b9998a999e21db32dd97496d3376"
        );
        // 200x 0xA3 (multi-block)
        let msg = [0xa3u8; 200];
        assert_eq!(
            hex_encode(&sha3_256(&msg)),
            "79f38adec5c20307a98ef76e8324afbfd46cfd81b22e3973c65fa1bd9de31787"
        );
    }

    #[test]
    fn simd_4x_and_8x_match_scalar_all_lengths() {
        for len in 0..=300usize {
            let mut bufs: Vec<Vec<u8>> = Vec::with_capacity(8);
            for k in 0..8usize {
                let mut v = vec![0u8; len];
                for (i, b) in v.iter_mut().enumerate() {
                    *b = ((i * 31 + k * 97 + len * 13) & 0xff) as u8;
                }
                bufs.push(v);
            }
            let r4 = sha3_256_4x_equal([&bufs[0], &bufs[1], &bufs[2], &bufs[3]]);
            let r8 = sha3_256_8x_equal([
                &bufs[0], &bufs[1], &bufs[2], &bufs[3], &bufs[4], &bufs[5], &bufs[6], &bufs[7],
            ]);
            for k in 0..4 {
                assert_eq!(r4[k], sha3_256(&bufs[k]), "4x mismatch at len={len} k={k}");
            }
            for k in 0..8 {
                assert_eq!(r8[k], sha3_256(&bufs[k]), "8x mismatch at len={len} k={k}");
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn aarch64_intrinsics_match_asm_and_scalar() {
        if !simd_aarch64::has_feat_sha3() {
            return;
        }
        let mut st_scalar = [[0u64; 4]; 25];
        for i in 0..25 {
            for k in 0..4 {
                st_scalar[i][k] =
                    0x9e37_79b9_7f4a_7c15u64.wrapping_mul((i * 4 + k + 1) as u64);
            }
        }
        let mut st_asm = st_scalar;
        let mut st_intr = st_scalar;
        scalar::keccak_f1600_4x_scalar(&mut st_scalar);
        unsafe {
            simd_aarch64::keccak_f1600_4x_sha3(&mut st_asm);
            simd_aarch64::keccak_f1600_4x_sha3_intrinsics(&mut st_intr);
        }
        assert_eq!(st_asm, st_scalar);
        assert_eq!(st_intr, st_scalar);
    }

    #[test]
    fn wots_roundtrip_and_salt_grind() {
        let secret = sha3_256(b"kindliad-wots-test-secret");
        let pk = sign_key(secret);

        // Verify sign_key matches scalar chain reference
        let mut ref_tops = [0u8; 1024];
        for i in 0..32u8 {
            let mut cur = sign_part(secret, i);
            for _ in 0..255 {
                cur = sha3_256(&cur);
            }
            ref_tops[32 * i as usize..32 * (i as usize + 1)].copy_from_slice(&cur);
        }
        assert_eq!(pk, sha3_256(&ref_tops));

        // Grind salt for a realistic Tx prefix (104 bytes) + suffix (174 bytes)
        let prefix = [0x42u8; 104];
        let suffix = [0x19u8; 174];
        let (salt, digest) = grind_tx_salt(&prefix, &suffix, 0);
        assert_eq!(hash_sum(digest), SIGN_SUM);
        let mut full = Vec::new();
        full.extend_from_slice(&prefix);
        full.extend_from_slice(&salt.to_le_bytes());
        full.extend_from_slice(&suffix);
        assert_eq!(digest, sha3_256(&full));

        // Sign and open
        let sig = sign_make(secret, digest);
        let opened = sign_open(&sig, digest);
        assert_eq!(opened, pk);

        // Tamper 1 bit in signature -> must NOT open to pk
        let mut bad_sig = sig;
        bad_sig[0] ^= 1;
        assert_ne!(sign_open(&bad_sig, digest), pk);

        // Also test unaligned salt grinding (prefix = 133 bytes straddling 136-byte boundary!)
        let prefix2 = [0xABu8; 133];
        let suffix2 = [0xCDu8; 20];
        let (salt2, digest2) = grind_tx_salt(&prefix2, &suffix2, 7);
        assert_eq!(hash_sum(digest2), SIGN_SUM);
        let mut full2 = Vec::new();
        full2.extend_from_slice(&prefix2);
        full2.extend_from_slice(&salt2.to_le_bytes());
        full2.extend_from_slice(&suffix2);
        assert_eq!(digest2, sha3_256(&full2));
    }

    #[test]
    fn pow_mining_and_diff_parity() {
        let core = sha3_256(b"kindliad-pow-core");
        let d = diff_at(1_700_000_000, 12, 0, 1_700_000_000);
        assert_eq!(diff_work(d), 1u128 << 12);
        let (nonce, hash) = mine_pow(core, d, 0, 1_000_000).expect("must find PoW at level 12");
        assert_eq!(hash, hash_with(core, nonce));
        assert!(diff_meets(d, hash));
        // Must be the FIRST winning nonce from 0
        for earlier in 0..nonce {
            assert!(!diff_meets(d, hash_with(core, earlier)));
        }
        // Multi-core parallel miner finds a valid nonce meeting difficulty
        let d_par = diff_at(1_700_000_000, 14, 0, 1_700_000_000);
        let (pn, ph) =
            mine_pow_parallel(core, d_par, 0, 2_000_000, 4).expect("parallel miner finds PoW");
        assert_eq!(ph, hash_with(core, pn));
        assert!(diff_meets(d_par, ph));
    }

    #[test]
    fn bench_wots_and_pow() {
        let secret = sha3_256(b"bench-secret-key");
        let prefix = [0x11u8; 104];
        let suffix = [0x22u8; 170];
        let (_salt, digest) = grind_tx_salt(&prefix, &suffix, 0);
        let sig = sign_make(secret, digest);
        let pk = sign_key(secret);
        assert_eq!(sign_open(&sig, digest), pk);

        let key_iters = 50u32;
        let t0 = Instant::now();
        let mut acc = [0u8; 32];
        for i in 0..key_iters {
            let mut s = secret;
            s[0] ^= i as u8;
            acc[0] ^= sign_key(s)[0];
        }
        let key_us = t0.elapsed().as_secs_f64() * 1e6 / (key_iters as f64);

        let open_iters = 100u32;
        let t1 = Instant::now();
        for _ in 0..open_iters {
            acc[1] ^= sign_open(&sig, digest)[0];
        }
        let open_us = t1.elapsed().as_secs_f64() * 1e6 / (open_iters as f64);

        // PoW throughput: scan 400,000 nonces at impossible difficulty (level 60)
        let core = sha3_256(b"bench-pow-core");
        let hard = diff_at(1_700_000_000, 60, 0, 1_700_000_000);
        let pow_iters = 400_000u64;
        let t2 = Instant::now();
        let res = mine_pow(core, hard, 0, pow_iters);
        let pow_sec = t2.elapsed().as_secs_f64();
        let mh_s = (pow_iters as f64) / pow_sec / 1e6;
        assert!(res.is_none());

        let par_iters = 2_000_000u64;
        let t3 = Instant::now();
        let res_par = mine_pow_parallel(core, hard, 0, par_iters, 0);
        let par_sec = t3.elapsed().as_secs_f64();
        let par_mh_s = (par_iters as f64) / par_sec / 1e6;
        assert!(res_par.is_none());
        std::hint::black_box(acc);

        eprintln!(
            "[kindliad-sha3 bench] sign_key={key_us:.1} us | sign_open={open_us:.1} us | PoW={mh_s:.2} MH/s (1-core) | {par_mh_s:.2} MH/s (all-core)"
        );
    }
}
