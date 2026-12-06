//! RFC 9861 `TurboSHAKE256` (last 12 rounds of `Keccak-f[1600]`, rate = 136 bytes, capacity = 64 bytes),
//! 50-byte (`400`-bit) commitment digests (`Digest50`), SIMD batch internal Merkle hashing,
//! Steiner/Octopus deduplicated multi-opening verifier, and `BinTranscript` Fiat-Shamir duplex
//! matching `dsig-field/src/{keccak.rs, merkle.rs, transcript.rs}` byte-for-byte.

use crate::{keccak_p1600_12, keccak_p1600_12_4x, keccak_p1600_12_8x};

/// Rate of `TurboSHAKE256` in bytes (`1088` bits = `17 × u64` words).
pub const TURBOSHAKE256_RATE: usize = 136;

/// 400-bit commitment digest length in bytes (`Digest50 = [u8; 50]`).
pub const DIGEST50_BYTES: usize = 50;

/// 50-byte (`400`-bit) `TurboSHAKE256` commitment digest (packed in NanoBend as `@3 Digest50`).
pub type Digest50 = [u8; DIGEST50_BYTES];

/// `dsig-field` domain separator constants (RFC 9861 `0x01..=0x7F`).
pub const DOMAIN_LEAF: u8 = 0x1A;
pub const DOMAIN_NODE: u8 = 0x1B;
pub const DOMAIN_TRANSCRIPT: u8 = 0x1C;
pub const DOMAIN_GATE_TABLE: u8 = 0x22;

/// Byte-oriented `Keccak-p[1600, 12]` sponge with rate `136` bytes (exact match to `dsig-field::keccak::Sponge::new(12)`).
#[derive(Clone, Debug)]
pub struct TurboShake256Sponge {
    state: [u64; 25],
    pos: usize,
}

impl Default for TurboShake256Sponge {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl TurboShake256Sponge {
    #[inline]
    pub const fn new() -> Self {
        Self {
            state: [0u64; 25],
            pos: 0,
        }
    }

    #[inline(always)]
    fn xor_byte(&mut self, i: usize, b: u8) {
        self.state[i / 8] ^= (b as u64) << (8 * (i % 8));
    }

    /// Absorb arbitrary bytes into the sponge.
    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            if self.pos == 0 && data.len() >= TURBOSHAKE256_RATE {
                for (lane, chunk) in self
                    .state
                    .iter_mut()
                    .zip(data[..TURBOSHAKE256_RATE].chunks_exact(8))
                {
                    *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
                keccak_p1600_12(&mut self.state);
                data = &data[TURBOSHAKE256_RATE..];
                continue;
            }
            let take = (TURBOSHAKE256_RATE - self.pos).min(data.len());
            let mut k = 0;
            while k < take {
                let at = self.pos + k;
                if at % 8 == 0 && take - k >= 8 {
                    self.state[at / 8] ^=
                        u64::from_le_bytes(data[k..k + 8].try_into().unwrap());
                    k += 8;
                } else {
                    self.xor_byte(at, data[k]);
                    k += 1;
                }
            }
            self.pos += take;
            data = &data[take..];
            if self.pos == TURBOSHAKE256_RATE {
                keccak_p1600_12(&mut self.state);
                self.pos = 0;
            }
        }
        self
    }

    /// Pad with `domain` and final `0x80` bit, permute, and squeeze `out.len()` bytes.
    pub fn finalize_into(mut self, domain: u8, out: &mut [u8]) {
        self.xor_byte(self.pos, domain);
        self.xor_byte(TURBOSHAKE256_RATE - 1, 0x80);
        keccak_p1600_12(&mut self.state);
        let mut written = 0;
        while written < out.len() {
            let take = TURBOSHAKE256_RATE.min(out.len() - written);
            let mut k = 0;
            while k + 8 <= take {
                out[written + k..written + k + 8]
                    .copy_from_slice(&self.state[k / 8].to_le_bytes());
                k += 8;
            }
            while k < take {
                out[written + k] = (self.state[k / 8] >> (8 * (k % 8))) as u8;
                k += 1;
            }
            written += take;
            if written < out.len() {
                keccak_p1600_12(&mut self.state);
            }
        }
    }
}

/// Exact RFC 9861 `TurboSHAKE256(data, domain, out.len())`:
/// 12-round `Keccak-p[1600, 12]` (`RC[12..24]`), rate = `136` bytes, capacity = `64` bytes.
#[inline]
pub fn turboshake256(data: &[u8], domain: u8, out: &mut [u8]) {
    let mut s = TurboShake256Sponge::new();
    s.absorb(data);
    s.finalize_into(domain, out);
}

/// Merkle leaf digest: `TurboSHAKE256(data, DOMAIN_LEAF = 0x1A, 50)`.
#[inline]
pub fn hash_leaf50(data: &[u8]) -> Digest50 {
    let mut out = [0u8; DIGEST50_BYTES];
    turboshake256(data, DOMAIN_LEAF, &mut out);
    out
}

#[inline(always)]
fn squeeze_digest50(state: &[u64; 25]) -> Digest50 {
    let mut out = [0u8; DIGEST50_BYTES];
    for i in 0..6 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    let tail = (state[6] as u16).to_le_bytes();
    out[48] = tail[0];
    out[49] = tail[1];
    out
}

#[inline(always)]
fn pack_node50_lanes(left: &Digest50, right: &Digest50) -> [u64; 17] {
    let mut block = [0u8; TURBOSHAKE256_RATE];
    block[..DIGEST50_BYTES].copy_from_slice(left);
    block[DIGEST50_BYTES..2 * DIGEST50_BYTES].copy_from_slice(right);
    block[2 * DIGEST50_BYTES] = DOMAIN_NODE;
    block[TURBOSHAKE256_RATE - 1] |= 0x80;
    let mut lanes = [0u64; 17];
    for i in 0..17 {
        lanes[i] = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    lanes
}

/// Single 12-round internal Merkle node: `TurboSHAKE256(left || right, DOMAIN_NODE = 0x1B, 50)`.
///
/// Since `50 + 50 = 100 < 136`, this always executes in exactly **1** 12-round permutation.
#[inline]
pub fn hash_node50(left: &Digest50, right: &Digest50) -> Digest50 {
    let lanes = pack_node50_lanes(left, right);
    let mut state = [0u64; 25];
    state[..17].copy_from_slice(&lanes);
    keccak_p1600_12(&mut state);
    squeeze_digest50(&state)
}

/// SIMD-accelerated batch internal 50-byte Merkle node hashing (`8×` AVX-512 / `4×` NEON `FEAT_SHA3`
/// / AVX2 running `Keccak-p[1600, 12]` over `RC[12..24]`).
pub fn hash_node50_batch(pairs: &[(Digest50, Digest50)], out: &mut [Digest50]) {
    assert_eq!(pairs.len(), out.len());
    let mut idx = 0usize;
    let n = pairs.len();

    while idx + 8 <= n {
        let mut st = [[0u64; 8]; 25];
        for k in 0..8 {
            let (ref l, ref r) = pairs[idx + k];
            let lanes = pack_node50_lanes(l, r);
            for i in 0..17 {
                st[i][k] = lanes[i];
            }
        }
        keccak_p1600_12_8x(&mut st);
        for k in 0..8 {
            let d = &mut out[idx + k];
            for i in 0..6 {
                d[8 * i..8 * i + 8].copy_from_slice(&st[i][k].to_le_bytes());
            }
            let tail = (st[6][k] as u16).to_le_bytes();
            d[48] = tail[0];
            d[49] = tail[1];
        }
        idx += 8;
    }

    while idx + 4 <= n {
        let mut st = [[0u64; 4]; 25];
        for k in 0..4 {
            let (ref l, ref r) = pairs[idx + k];
            let lanes = pack_node50_lanes(l, r);
            for i in 0..17 {
                st[i][k] = lanes[i];
            }
        }
        keccak_p1600_12_4x(&mut st);
        for k in 0..4 {
            let d = &mut out[idx + k];
            for i in 0..6 {
                d[8 * i..8 * i + 8].copy_from_slice(&st[i][k].to_le_bytes());
            }
            let tail = (st[6][k] as u16).to_le_bytes();
            d[48] = tail[0];
            d[49] = tail[1];
        }
        idx += 4;
    }

    while idx < n {
        let (ref l, ref r) = pairs[idx];
        out[idx] = hash_node50(l, r);
        idx += 1;
    }
}

/// Unpack a 50-byte `Digest50` into 7 NanoBend `U64` words:
/// `words[0..6]` = LE `bytes[0..48]`, `words[6]` = `u16::from_le_bytes(bytes[48..50]) as u64`.
#[inline]
pub fn digest50_to_words(d: &Digest50) -> [u64; 7] {
    let mut w = [0u64; 7];
    for i in 0..6 {
        w[i] = u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap());
    }
    w[6] = u16::from_le_bytes([d[48], d[49]]) as u64;
    w
}

/// Pack 7 NanoBend `U64` words into a 50-byte `Digest50` (taking the low 16 bits of `words[6]`).
#[inline]
pub fn digest50_from_words(words: &[u64; 7]) -> Digest50 {
    let mut d = [0u8; DIGEST50_BYTES];
    for i in 0..6 {
        d[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    let tail = (words[6] as u16).to_le_bytes();
    d[48] = tail[0];
    d[49] = tail[1];
    d
}

/// Exact Steiner/Octopus deduplicated 50-byte Merkle multi-opening verifier matching
/// `dsig-field/src/merkle.rs:135-165` byte-for-byte, using SIMD `hash_node50_batch` across
/// all parent pairs at every tree level.
///
/// Returns `None` on empty/unsorted/duplicate leaf indices, out-of-range height/indices,
/// or under/over-supplied siblings (`sib.next().is_some()` at the end).
pub fn steiner_octopus_root50(
    height: usize,
    leaves: &[(usize, Digest50)],
    siblings: &[Digest50],
) -> Option<Digest50> {
    if leaves.is_empty() || leaves.windows(2).any(|w| w[0].0 >= w[1].0) {
        return None;
    }
    if height == 0 {
        return (leaves.len() == 1 && leaves[0].0 == 0 && siblings.is_empty())
            .then_some(leaves[0].1);
    }
    if height >= usize::BITS as usize || (leaves.last()?.0 >> height) != 0 {
        return None;
    }
    let mut level: Vec<(usize, Digest50)> = leaves
        .iter()
        .map(|&(i, d)| ((1usize << height) + i, d))
        .collect();
    let mut sib = siblings.iter();
    let mut parents: Vec<usize> = Vec::with_capacity(level.len());
    let mut pairs: Vec<(Digest50, Digest50)> = Vec::with_capacity(level.len());
    let mut out_digests: Vec<Digest50> = Vec::with_capacity(level.len());

    while level[0].0 > 1 {
        parents.clear();
        pairs.clear();
        let mut k = 0usize;
        while k < level.len() {
            let (node, digest) = level[k];
            let pair = if k + 1 < level.len() && level[k + 1].0 == (node ^ 1) {
                let partner = level[k + 1].1;
                k += 2;
                (digest, partner)
            } else {
                k += 1;
                let s = *sib.next()?;
                if (node & 1) == 0 {
                    (digest, s)
                } else {
                    (s, digest)
                }
            };
            parents.push(node >> 1);
            pairs.push(pair);
        }
        out_digests.resize(pairs.len(), [0u8; DIGEST50_BYTES]);
        hash_node50_batch(&pairs, &mut out_digests);
        level.clear();
        for (&p, &d) in parents.iter().zip(out_digests.iter()) {
            level.push((p, d));
        }
    }

    sib.next().is_none().then_some(level[0].1)
}

/// Binary-field Fiat-Shamir duplex transcript matching `dsig-field/src/transcript.rs:35-92`
/// byte-for-byte (`with_domain(b"dsig-v2/bin-transcript", proto)`).
#[derive(Clone, Debug)]
pub struct BinTranscript {
    sponge: TurboShake256Sponge,
    buffer: [u8; TURBOSHAKE256_RATE],
    used: usize,
}

impl BinTranscript {
    /// Construct a binary transcript bound to domain `"dsig-v2/bin-transcript"` and `protocol`.
    pub fn new(protocol: &[u8]) -> Self {
        Self::with_domain(b"dsig-v2/bin-transcript", protocol)
    }

    /// Construct a transcript bound to an explicit `domain` separator and `protocol` label.
    pub fn with_domain(domain: &[u8], protocol: &[u8]) -> Self {
        let mut t = Self {
            sponge: TurboShake256Sponge::new(),
            buffer: [0u8; TURBOSHAKE256_RATE],
            used: TURBOSHAKE256_RATE,
        };
        t.absorb(domain, protocol);
        t
    }

    /// Frame and absorb `u64_le(label.len()) || label || u64_le(data.len()) || data` and invalidate
    /// any remaining buffered squeeze bytes (`used = 136`).
    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
        self.used = self.buffer.len();
    }

    /// Absorb a 50-byte `Digest50`.
    pub fn absorb_digest50(&mut self, label: &[u8], digest: &Digest50) {
        self.absorb(label, digest);
    }

    fn refill(&mut self) {
        let mut block = [0u8; TURBOSHAKE256_RATE];
        self.sponge
            .clone()
            .finalize_into(DOMAIN_TRANSCRIPT, &mut block);
        self.sponge.absorb(b"squeeze");
        self.sponge.absorb(&block);
        self.buffer = block;
        self.used = 0;
    }

    /// Squeeze the next 8-byte little-endian `u64` from the duplex transcript.
    pub fn next_u64(&mut self) -> u64 {
        if self.used + 8 > self.buffer.len() {
            self.refill();
        }
        let v = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        v
    }

    /// Squeeze a `GF(2^64)` challenge element (8 bytes LE).
    #[inline]
    pub fn challenge_gf64(&mut self) -> u64 {
        self.next_u64()
    }

    /// Squeeze a degree-5 binary extension (`BinExt`) challenge element (`5 × 8B = 40B` LE).
    #[inline]
    pub fn challenge_ext(&mut self) -> [u64; 5] {
        [
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
            self.next_u64(),
        ]
    }

    /// Squeeze a uniform query index in `[0, 2^bits)`.
    #[inline]
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        if bits == 0 {
            0
        } else {
            (self.next_u64() & ((1u64 << bits) - 1)) as usize
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hex_decode;

    fn hex_clean(s: &str) -> Vec<u8> {
        let filtered: String = s.chars().filter(|c| c.is_ascii_hexdigit()).collect();
        hex_decode(&filtered).unwrap()
    }

    fn ptn(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i % 251) as u8).collect()
    }

    fn ts(m: &[u8], d: u8, len: usize) -> Vec<u8> {
        let mut out = vec![0u8; len];
        turboshake256(m, d, &mut out);
        out
    }

    #[test]
    fn turboshake256_rfc9861_kats() {
        assert_eq!(
            ts(&[], 0x1F, 64),
            hex_clean("367A329DAFEA871C7802EC67F905AE13C57695DC2C6663C61035F59A18F8E7DB11EDC0E12E91EA60EB6B32DF06DD7F002FBAFABB6E13EC1CC20D995547600DB0")
        );
        let long = ts(&[], 0x1F, 10032);
        assert_eq!(
            long[10000..].to_vec(),
            hex_clean("ABEFA11630C661269249742685EC082F207265DCCF2F43534E9C61BA0C9D1D75")
        );
        assert_eq!(
            ts(&ptn(1), 0x1F, 64),
            hex_clean("3E1712F928F8EAF1054632B2AA0A246ED8B0C378728F60BC970410155C28820E90CC90D8A3006AA2372C5C5EA176B0682BF22BAE7467AC94F74D43D39B0482E2")
        );
        assert_eq!(
            ts(&ptn(17), 0x1F, 64),
            hex_clean("B3BAB0300E6A191FBE6137939835923578794EA54843F5011090FA2F3780A9E5CB22C59D78B40A0FBFF9E672C0FBE0970BD2C845091C6044D687054DA5D8E9C7")
        );
        assert_eq!(
            ts(&ptn(17 * 17), 0x1F, 64),
            hex_clean("66B810DB8E90780424C0847372FDC95710882FDE31C6DF75BEB9D4CD9305CFCAE35E7B83E8B7E6EB4B78605880116316FE2C078A09B94AD7B8213C0A738B65C0")
        );
        assert_eq!(
            ts(&ptn(17 * 17 * 17), 0x1F, 64),
            hex_clean("C74EBC919A5B3B0DD1228185BA02D29EF442D69D3D4276A93EFE0BF9A16A7DC0CD4EABADAB8CD7A5EDD96695F5D360ABE09E2C6511A3EC397DA3B76B9E1674FB")
        );
        assert_eq!(
            ts(&[0xFF; 3], 0x01, 64),
            hex_clean("D21C6FBBF587FA2282F29AEA620175FB0257413AF78A0B1B2A87419CE031D933AE7A4D383327A8A17641A34F8A1D1003AD7DA6B72DBA84BB62FEF28F62F12424")
        );
        assert_eq!(
            ts(&[0xFF], 0x06, 64),
            hex_clean("738D7B4E37D18B7F22AD1B5313E357E3DD7D07056A26A303C433FA3533455280F4F5A7D4F700EFB437FE6D281405E07BE32A0A972E22E63ADC1B090DAEFE004B")
        );
    }

    #[test]
    fn hash_node50_and_simd_batch_match_turboshake() {
        let mut pairs = Vec::new();
        for k in 0..23u8 {
            let l = hash_leaf50(&[k, 1, 2, 3]);
            let r = hash_leaf50(&[k, 4, 5, 6]);
            let mut cat = [0u8; 100];
            cat[..50].copy_from_slice(&l);
            cat[50..].copy_from_slice(&r);
            let mut expect = [0u8; 50];
            turboshake256(&cat, DOMAIN_NODE, &mut expect);
            assert_eq!(hash_node50(&l, &r), expect);
            pairs.push((l, r));
        }
        let mut batch_out = vec![[0u8; 50]; pairs.len()];
        hash_node50_batch(&pairs, &mut batch_out);
        for (i, (l, r)) in pairs.iter().enumerate() {
            assert_eq!(batch_out[i], hash_node50(l, r), "batch mismatch at {i}");
        }
    }

    #[test]
    fn steiner_octopus_root50_roundtrip_and_rejects_bad_inputs() {
        // Build a height-6 Merkle tree (64 leaves)
        let leaves: Vec<Digest50> = (0u32..64).map(|i| hash_leaf50(&i.to_le_bytes())).collect();
        let mut nodes = vec![[0u8; 50]; 128];
        nodes[64..].copy_from_slice(&leaves);
        for i in (1..64).rev() {
            nodes[i] = hash_node50(&nodes[2 * i], &nodes[2 * i + 1]);
        }
        let root = nodes[1];

        let open_set = |indices: &[usize]| -> Vec<Digest50> {
            let mut out = Vec::new();
            let mut level: Vec<usize> = indices.iter().map(|&i| 64 + i).collect();
            while level[0] > 1 {
                let mut next = Vec::new();
                let mut k = 0;
                while k < level.len() {
                    let node = level[k];
                    if k + 1 < level.len() && level[k + 1] == (node ^ 1) {
                        k += 2;
                    } else {
                        out.push(nodes[node ^ 1]);
                        k += 1;
                    }
                    next.push(node / 2);
                }
                level = next;
            }
            out
        };

        for set in [
            vec![0usize],
            vec![0, 1],
            vec![3, 9, 10, 11, 40, 63],
            (0..64).collect(),
        ] {
            let sibs = open_set(&set);
            let opened: Vec<(usize, Digest50)> = set.iter().map(|&i| (i, leaves[i])).collect();
            assert_eq!(steiner_octopus_root50(6, &opened, &sibs), Some(root));

            // Extra trailing sibling must fail
            let mut extra = sibs.clone();
            extra.push([0u8; 50]);
            assert_eq!(steiner_octopus_root50(6, &opened, &extra), None);

            // Missing sibling / tampered sibling must fail
            if !sibs.is_empty() {
                assert_eq!(steiner_octopus_root50(6, &opened, &sibs[1..]), None);
                let mut bad = sibs.clone();
                bad[0][7] ^= 1;
                assert_ne!(steiner_octopus_root50(6, &opened, &bad), Some(root));
            }
        }
        // Unsorted, duplicate, empty, OOB height/index
        assert_eq!(steiner_octopus_root50(6, &[], &[]), None);
        assert_eq!(
            steiner_octopus_root50(6, &[(5, leaves[5]), (3, leaves[3])], &[]),
            None
        );
        assert_eq!(
            steiner_octopus_root50(6, &[(5, leaves[5]), (5, leaves[5])], &[]),
            None
        );
        assert_eq!(
            steiner_octopus_root50(usize::BITS as usize, &[(0, leaves[0])], &[]),
            None
        );
        assert_eq!(steiner_octopus_root50(0, &[(0, leaves[0])], &[]), Some(leaves[0]));
        assert_eq!(steiner_octopus_root50(0, &[(1, leaves[0])], &[]), None);
    }

    #[test]
    fn bin_transcript_matches_framed_duplex_spec() {
        let mut t1 = BinTranscript::new(b"spine-v1");
        let mut t2 = BinTranscript::new(b"spine-v1");
        t1.absorb(b"a", b"12");
        t2.absorb(b"a1", b"2");
        assert_ne!(t1.challenge_gf64(), t2.challenge_gf64());

        // Verify refill uses unframed b"squeeze" + 136B block
        let mut tr = BinTranscript::new(b"test-refill");
        tr.absorb(b"k", b"val");
        let mut expected_sponge = TurboShake256Sponge::new();
        // Domain absorb
        expected_sponge.absorb(&(22u64).to_le_bytes());
        expected_sponge.absorb(b"dsig-v2/bin-transcript");
        expected_sponge.absorb(&(11u64).to_le_bytes());
        expected_sponge.absorb(b"test-refill");
        // User absorb
        expected_sponge.absorb(&(1u64).to_le_bytes());
        expected_sponge.absorb(b"k");
        expected_sponge.absorb(&(3u64).to_le_bytes());
        expected_sponge.absorb(b"val");

        let mut blk1 = [0u8; 136];
        expected_sponge
            .clone()
            .finalize_into(DOMAIN_TRANSCRIPT, &mut blk1);
        expected_sponge.absorb(b"squeeze");
        expected_sponge.absorb(&blk1);
        let mut blk2 = [0u8; 136];
        expected_sponge
            .clone()
            .finalize_into(DOMAIN_TRANSCRIPT, &mut blk2);

        // Drain 17 u64s (136 bytes) from blk1, then next u64 comes from blk2!
        for i in 0..17 {
            let want = u64::from_le_bytes(blk1[8 * i..8 * i + 8].try_into().unwrap());
            assert_eq!(tr.challenge_gf64(), want);
        }
        let ext = tr.challenge_ext();
        for i in 0..5 {
            let want = u64::from_le_bytes(blk2[8 * i..8 * i + 8].try_into().unwrap());
            assert_eq!(ext[i], want);
        }
    }
}
