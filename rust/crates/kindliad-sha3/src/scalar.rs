//! Portable scalar FIPS-202 Keccak-f[1600] and SHA3-256 reference implementation.

/// FIPS-202 Keccak-f[1600] round constants (24 rounds).
pub const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// SHA3-256 rate in bytes (1088 bits = 17 x u64 words).
pub const SHA3_256_RATE: usize = 136;

/// Register-friendly unrolled scalar Keccak-f[1600] permutation.
#[inline]
pub fn keccak_f1600_scalar(s: &mut [u64; 25]) {
    let mut a0 = s[0];
    let mut a1 = s[1];
    let mut a2 = s[2];
    let mut a3 = s[3];
    let mut a4 = s[4];
    let mut a5 = s[5];
    let mut a6 = s[6];
    let mut a7 = s[7];
    let mut a8 = s[8];
    let mut a9 = s[9];
    let mut a10 = s[10];
    let mut a11 = s[11];
    let mut a12 = s[12];
    let mut a13 = s[13];
    let mut a14 = s[14];
    let mut a15 = s[15];
    let mut a16 = s[16];
    let mut a17 = s[17];
    let mut a18 = s[18];
    let mut a19 = s[19];
    let mut a20 = s[20];
    let mut a21 = s[21];
    let mut a22 = s[22];
    let mut a23 = s[23];
    let mut a24 = s[24];

    for &rc in &KECCAK_RC {
        // Theta
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        // Theta-XOR + Rho + Pi (in-place 24-cycle)
        let b0 = a0 ^ d0;
        let b10 = (a1 ^ d1).rotate_left(1);
        let b1 = (a6 ^ d1).rotate_left(44);
        let b6 = (a9 ^ d4).rotate_left(20);
        let b9 = (a22 ^ d2).rotate_left(61);
        let b22 = (a14 ^ d4).rotate_left(39);
        let b14 = (a20 ^ d0).rotate_left(18);
        let b20 = (a2 ^ d2).rotate_left(62);
        let b2 = (a12 ^ d2).rotate_left(43);
        let b12 = (a13 ^ d3).rotate_left(25);
        let b13 = (a19 ^ d4).rotate_left(8);
        let b19 = (a23 ^ d3).rotate_left(56);
        let b23 = (a15 ^ d0).rotate_left(41);
        let b15 = (a4 ^ d4).rotate_left(27);
        let b4 = (a24 ^ d4).rotate_left(14);
        let b24 = (a21 ^ d1).rotate_left(2);
        let b21 = (a8 ^ d3).rotate_left(55);
        let b8 = (a16 ^ d1).rotate_left(45);
        let b16 = (a5 ^ d0).rotate_left(36);
        let b5 = (a3 ^ d3).rotate_left(28);
        let b3 = (a18 ^ d3).rotate_left(21);
        let b18 = (a17 ^ d2).rotate_left(15);
        let b17 = (a11 ^ d1).rotate_left(10);
        let b11 = (a7 ^ d2).rotate_left(6);
        let b7 = (a10 ^ d0).rotate_left(3);

        // Chi + Iota
        a0 = b0 ^ ((!b1) & b2) ^ rc;
        a1 = b1 ^ ((!b2) & b3);
        a2 = b2 ^ ((!b3) & b4);
        a3 = b3 ^ ((!b4) & b0);
        a4 = b4 ^ ((!b0) & b1);

        a5 = b5 ^ ((!b6) & b7);
        a6 = b6 ^ ((!b7) & b8);
        a7 = b7 ^ ((!b8) & b9);
        a8 = b8 ^ ((!b9) & b5);
        a9 = b9 ^ ((!b5) & b6);

        a10 = b10 ^ ((!b11) & b12);
        a11 = b11 ^ ((!b12) & b13);
        a12 = b12 ^ ((!b13) & b14);
        a13 = b13 ^ ((!b14) & b10);
        a14 = b14 ^ ((!b10) & b11);

        a15 = b15 ^ ((!b16) & b17);
        a16 = b16 ^ ((!b17) & b18);
        a17 = b17 ^ ((!b18) & b19);
        a18 = b18 ^ ((!b19) & b15);
        a19 = b19 ^ ((!b15) & b16);

        a20 = b20 ^ ((!b21) & b22);
        a21 = b21 ^ ((!b22) & b23);
        a22 = b22 ^ ((!b23) & b24);
        a23 = b23 ^ ((!b24) & b20);
        a24 = b24 ^ ((!b20) & b21);
    }

    s[0] = a0;
    s[1] = a1;
    s[2] = a2;
    s[3] = a3;
    s[4] = a4;
    s[5] = a5;
    s[6] = a6;
    s[7] = a7;
    s[8] = a8;
    s[9] = a9;
    s[10] = a10;
    s[11] = a11;
    s[12] = a12;
    s[13] = a13;
    s[14] = a14;
    s[15] = a15;
    s[16] = a16;
    s[17] = a17;
    s[18] = a18;
    s[19] = a19;
    s[20] = a20;
    s[21] = a21;
    s[22] = a22;
    s[23] = a23;
    s[24] = a24;
}

/// Scalar FIPS-202 SHA3-256 over arbitrary byte slices.
#[inline]
pub fn sha3_256_scalar(data: &[u8]) -> [u8; 32] {
    let mut state = [0u64; 25];
    let mut chunks = data.chunks_exact(SHA3_256_RATE);
    for chunk in &mut chunks {
        for (i, w) in chunk.chunks_exact(8).enumerate() {
            state[i] ^= u64::from_le_bytes(w.try_into().unwrap());
        }
        keccak_f1600_scalar(&mut state);
    }

    let rem = chunks.remainder();
    let mut last = [0u8; SHA3_256_RATE];
    last[..rem.len()].copy_from_slice(rem);
    last[rem.len()] ^= 0x06;
    last[SHA3_256_RATE - 1] ^= 0x80;
    for (i, w) in last.chunks_exact(8).enumerate() {
        state[i] ^= u64::from_le_bytes(w.try_into().unwrap());
    }
    keccak_f1600_scalar(&mut state);

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

/// Scalar single-chain 32-byte SHA3-256 iteration `H^steps(x)` with zero byte copies.
#[inline]
pub fn sha3_chain_scalar(words: &mut [u64; 4], steps: u32) {
    let mut st = [0u64; 25];
    let mut w0 = words[0];
    let mut w1 = words[1];
    let mut w2 = words[2];
    let mut w3 = words[3];
    for _ in 0..steps {
        st[0] = w0;
        st[1] = w1;
        st[2] = w2;
        st[3] = w3;
        st[4] = 0x06;
        st[5] = 0;
        st[6] = 0;
        st[7] = 0;
        st[8] = 0;
        st[9] = 0;
        st[10] = 0;
        st[11] = 0;
        st[12] = 0;
        st[13] = 0;
        st[14] = 0;
        st[15] = 0;
        st[16] = 0x8000_0000_0000_0000;
        st[17] = 0;
        st[18] = 0;
        st[19] = 0;
        st[20] = 0;
        st[21] = 0;
        st[22] = 0;
        st[23] = 0;
        st[24] = 0;
        keccak_f1600_scalar(&mut st);
        w0 = st[0];
        w1 = st[1];
        w2 = st[2];
        w3 = st[3];
    }
    words[0] = w0;
    words[1] = w1;
    words[2] = w2;
    words[3] = w3;
}

/// Scalar fallback 4-way Keccak-f[1600] over transposed `[[u64; 4]; 25]`.
pub fn keccak_f1600_4x_scalar(state: &mut [[u64; 4]; 25]) {
    for k in 0..4 {
        let mut s = [0u64; 25];
        for i in 0..25 {
            s[i] = state[i][k];
        }
        keccak_f1600_scalar(&mut s);
        for i in 0..25 {
            state[i][k] = s[i];
        }
    }
}

/// Scalar fallback 8-way Keccak-f[1600] over transposed `[[u64; 8]; 25]`.
pub fn keccak_f1600_8x_scalar(state: &mut [[u64; 8]; 25]) {
    for k in 0..8 {
        let mut s = [0u64; 25];
        for i in 0..25 {
            s[i] = state[i][k];
        }
        keccak_f1600_scalar(&mut s);
        for i in 0..25 {
            state[i][k] = s[i];
        }
    }
}
