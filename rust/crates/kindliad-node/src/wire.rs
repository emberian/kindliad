//! Exact wire codecs for Kindelia `Tx`, `Block`, `Head`, and `SPEC.md` section 10 UDP packets.

use kindliad_sha3::{
    grind_tx_salt, hash_from, hash_sum, hash_with, keccak_f1600_scalar, sha3_256, sign_key,
    sign_make, sign_open, Hash, Sign, SHA3_256_RATE, SIGN_SUM,
};

/// Zero-allocation stack FIPS-202 SHA3-256 streaming sponge.
#[derive(Clone)]
pub struct Sha3Hasher {
    state: [u64; 25],
    buf: [u8; SHA3_256_RATE],
    pos: usize,
}

impl Default for Sha3Hasher {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl Sha3Hasher {
    #[inline]
    pub const fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; SHA3_256_RATE],
            pos: 0,
        }
    }

    #[inline]
    fn absorb_block(state: &mut [u64; 25], block: &[u8]) {
        for i in 0..17 {
            state[i] ^= u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
        }
        keccak_f1600_scalar(state);
    }

    #[inline]
    pub fn update(&mut self, mut data: &[u8]) {
        if self.pos > 0 {
            let take = (SHA3_256_RATE - self.pos).min(data.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[..take]);
            self.pos += take;
            data = &data[take..];
            if self.pos == SHA3_256_RATE {
                Self::absorb_block(&mut self.state, &self.buf);
                self.pos = 0;
            }
        }
        while data.len() >= SHA3_256_RATE {
            Self::absorb_block(&mut self.state, &data[..SHA3_256_RATE]);
            data = &data[SHA3_256_RATE..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.pos = data.len();
        }
    }

    #[inline]
    pub fn finalize(mut self) -> Hash {
        self.buf[self.pos..].fill(0);
        self.buf[self.pos] ^= 0x06;
        self.buf[SHA3_256_RATE - 1] ^= 0x80;
        Self::absorb_block(&mut self.state, &self.buf);
        hash_from(&[self.state[0], self.state[1], self.state[2], self.state[3]])
    }
}

/// Bytes of an empty-bodied transaction (`32 + 32 + 5*8 + 1024 = 1128`).
pub const TX_BYTES: u64 = 1128;
/// Bytes of an empty block (`32 + 8 + 8 + 32 + 8 = 88`).
pub const BLOCK_BYTES: u64 = 88;
/// Bytes of a block header (`32 + 8 + 8 + 32 + 32 = 112`).
pub const HEAD_BYTES: usize = 112;
/// Maximum work per block (`2^28`).
pub const BLOCK_WORK: u64 = 1 << 28;
/// Maximum size per block (`2^14 = 16,384` bytes).
pub const BLOCK_SIZE: u64 = 1 << 14;
/// Units per Ki (`10^6`).
pub const KI: u64 = 1_000_000;
/// Initial block reward in Ki (`10 Ki`).
pub const REWARD_KI: u64 = 10;
/// Halving interval shift (`2^26` blocks).
pub const HALVE_SHIFT: u32 = 26;
/// Maximum seconds a block timestamp may lead the local clock.
pub const LEAD_SECS: u64 = 8;

/// UDP packet constants (`SPEC.md` section 10 + `SpecMode::Rollup` jumbo framing).
pub const PACKET_MAX: usize = 1024;
pub const CHUNK_MAX: usize = PACKET_MAX - 7; // 1017
pub const MAX_PACKET_COUNT: usize = 32;
pub const ROLLUP_CHUNK_MAX: usize = PACKET_MAX - 9; // 1015 (`kind 1 | name 4 | index 2 | count 2`)
pub const MAX_ROLLUP_PACKET_COUNT: usize = 540; // 540 * 1015 = 548,100 > 540,869 B max RollupBlock

/// Block reward at `height` (`(10 * 10^6) >> (height >> 26)`, 0 from era 64+).
#[inline]
pub fn block_reward(height: u64) -> u64 {
    let era = height >> HALVE_SHIFT;
    if era < 64 {
        (REWARD_KI * KI) >> era
    } else {
        0
    }
}

/// Wire transaction (`SPEC.md` section 7 & `tx.c`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tx {
    pub from: Hash,
    pub next: Hash,
    pub fees: u64,
    pub work: u64,
    pub size: u64,
    pub salt: u64,
    pub body: Vec<u8>,
    pub sign: Sign,
}

impl Tx {
    #[inline]
    pub fn wire_bytes(&self) -> u64 {
        TX_BYTES.saturating_add(self.body.len() as u64)
    }

    #[inline]
    fn update_head_hasher(&self, h: &mut Sha3Hasher) {
        h.update(&self.from);
        h.update(&self.next);
        h.update(&self.fees.to_le_bytes());
        h.update(&self.work.to_le_bytes());
        h.update(&self.size.to_le_bytes());
        h.update(&self.salt.to_le_bytes());
        h.update(&(self.body.len() as u64).to_le_bytes());
        h.update(&self.body);
    }

    /// Encode all fields before `sign`.
    pub fn push_head(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.from);
        out.extend_from_slice(&self.next);
        out.extend_from_slice(&self.fees.to_le_bytes());
        out.extend_from_slice(&self.work.to_le_bytes());
        out.extend_from_slice(&self.size.to_le_bytes());
        out.extend_from_slice(&self.salt.to_le_bytes());
        out.extend_from_slice(&(self.body.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.body);
    }

    /// Encode full wire bytes (`from | next | fees | work | size | salt | body_len | body | sign`).
    pub fn encode(&self) -> Vec<u8> {
        let cap = usize::try_from(self.wire_bytes()).unwrap_or(1128);
        let mut out = Vec::with_capacity(cap);
        self.push_head(&mut out);
        out.extend_from_slice(&self.sign);
        out
    }

    #[inline]
    fn decode_from_inner(data: &[u8], pos: &mut usize, with_hash: bool) -> Option<(Self, Hash)> {
        if *pos > data.len() {
            return None;
        }
        let start = *pos;
        let from = read_hash(data, pos)?;
        let next = read_hash(data, pos)?;
        let fees = read_u64(data, pos)?;
        let work = read_u64(data, pos)?;
        let size = read_u64(data, pos)?;
        let salt = read_u64(data, pos)?;
        let body_len_u64 = read_u64(data, pos)?;
        let body_len = usize::try_from(body_len_u64).ok()?;
        let body_end = pos.checked_add(body_len)?;
        let tx_end = body_end.checked_add(1024).filter(|&e| e <= data.len())?;
        let body = data[*pos..body_end].to_vec();
        let mut sign = [0u8; 1024];
        sign.copy_from_slice(&data[body_end..tx_end]);
        *pos = tx_end;
        let hash = if with_hash {
            sha3_256(&data[start..tx_end])
        } else {
            [0u8; 32]
        };
        Some((
            Self {
                from,
                next,
                fees,
                work,
                size,
                salt,
                body,
                sign,
            },
            hash,
        ))
    }

    /// Decode a transaction from a reader slice, advancing `pos`.
    pub fn decode_from(data: &[u8], pos: &mut usize) -> Option<(Self, Hash)> {
        Self::decode_from_inner(data, pos, true)
    }

    /// Decode a transaction from a reader slice without computing `sha3_256` over wire bytes.
    pub fn decode_from_no_hash(data: &[u8], pos: &mut usize) -> Option<Self> {
        Self::decode_from_inner(data, pos, false).map(|(tx, _)| tx)
    }

    pub fn decode_exact(data: &[u8]) -> Option<(Self, Hash)> {
        let mut pos = 0;
        let res = Self::decode_from(data, &mut pos)?;
        if pos == data.len() {
            Some(res)
        } else {
            None
        }
    }

    /// Transaction name: `H(wire_bytes)` (zero heap allocations).
    pub fn hash(&self) -> Hash {
        let mut h = Sha3Hasher::new();
        self.update_head_hasher(&mut h);
        h.update(&self.sign);
        h.finalize()
    }

    /// Network-bound signing digest: `H(start 8 | level 8 | head_before_sign)` (zero heap allocations).
    pub fn digest(&self, start: u64, level: u32) -> Hash {
        let mut h = Sha3Hasher::new();
        h.update(&start.to_le_bytes());
        h.update(&(level as u64).to_le_bytes());
        self.update_head_hasher(&mut h);
        h.finalize()
    }

    /// Grind `salt` (8-way SIMD) until `hash_sum(digest) == 4080`, then sign with `secret` (32-chain SIMD).
    pub fn sign_with(&mut self, start: u64, level: u32, secret: Hash) -> Hash {
        let mut prefix = [0u8; 104];
        prefix[0..8].copy_from_slice(&start.to_le_bytes());
        prefix[8..16].copy_from_slice(&(level as u64).to_le_bytes());
        prefix[16..48].copy_from_slice(&self.from);
        prefix[48..80].copy_from_slice(&self.next);
        prefix[80..88].copy_from_slice(&self.fees.to_le_bytes());
        prefix[88..96].copy_from_slice(&self.work.to_le_bytes());
        prefix[96..104].copy_from_slice(&self.size.to_le_bytes());

        let mut suffix = Vec::with_capacity(8usize.saturating_add(self.body.len()));
        suffix.extend_from_slice(&(self.body.len() as u64).to_le_bytes());
        suffix.extend_from_slice(&self.body);

        let (salt, digest) = grind_tx_salt(&prefix, &suffix, self.salt);
        self.salt = salt;
        self.sign = sign_make(secret, digest);
        digest
    }

    /// Verify digest byte-sum == 4,080 and WOTS signature opens to `expected_key`.
    pub fn verify_signed(&self, start: u64, level: u32, expected_key: Hash) -> bool {
        let digest = self.digest(start, level);
        if hash_sum(digest) != SIGN_SUM {
            return false;
        }
        sign_open(&self.sign, digest) == expected_key
    }
}

/// 112-byte block header (`SPEC.md` section 9 & `block.c`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    pub prev: Hash,
    pub time: u64,
    pub nonc: u64,
    pub mine: Hash,
    pub pack: Hash,
}

impl Head {
    pub fn encode(&self) -> [u8; HEAD_BYTES] {
        let mut out = [0u8; HEAD_BYTES];
        out[0..32].copy_from_slice(&self.prev);
        out[32..40].copy_from_slice(&self.time.to_le_bytes());
        out[40..48].copy_from_slice(&self.nonc.to_le_bytes());
        out[48..80].copy_from_slice(&self.mine);
        out[80..112].copy_from_slice(&self.pack);
        out
    }

    pub fn decode(data: &[u8]) -> Option<Self> {
        if data.len() != HEAD_BYTES {
            return None;
        }
        let mut prev = [0u8; 32];
        let mut mine = [0u8; 32];
        let mut pack = [0u8; 32];
        prev.copy_from_slice(&data[0..32]);
        let time = u64::from_le_bytes(data[32..40].try_into().ok()?);
        let nonc = u64::from_le_bytes(data[40..48].try_into().ok()?);
        mine.copy_from_slice(&data[48..80]);
        pack.copy_from_slice(&data[80..112]);
        Some(Self {
            prev,
            time,
            nonc,
            mine,
            pack,
        })
    }

    /// Extract `Head` directly from raw wire block bytes (`raw[0..80]` + `sha3_256(&raw[80..])`)
    /// with zero heap allocations and zero `Tx` decoding, checking static wire length and `count`
    /// bounds upfront so invalid-PoW/duplicate/orphan blocks never allocate `Vec<Tx>`.
    pub fn from_raw_block(raw: &[u8]) -> Option<Self> {
        if raw.len() < BLOCK_BYTES as usize || raw.len() > (BLOCK_BYTES + BLOCK_SIZE) as usize {
            return None;
        }
        let count = u64::from_le_bytes(raw[80..88].try_into().ok()?);
        if count > BLOCK_SIZE / TX_BYTES {
            return None;
        }
        let count_usize = usize::try_from(count).ok()?;
        let rem = raw.len() - 88;
        if count_usize == 0 {
            if rem != 0 {
                return None;
            }
        } else if count_usize > rem / (TX_BYTES as usize) {
            return None;
        }
        let mut prev = [0u8; 32];
        let mut mine = [0u8; 32];
        prev.copy_from_slice(&raw[0..32]);
        let time = u64::from_le_bytes(raw[32..40].try_into().ok()?);
        let nonc = u64::from_le_bytes(raw[40..48].try_into().ok()?);
        mine.copy_from_slice(&raw[48..80]);
        let pack = sha3_256(&raw[80..]);
        Some(Self {
            prev,
            time,
            nonc,
            mine,
            pack,
        })
    }

    /// `H(prev 32 | time 8 | mine 32 | pack 32)` (104 bytes).
    pub fn core_hash(&self) -> Hash {
        let mut seed = [0u8; HEAD_BYTES - 8];
        seed[0..32].copy_from_slice(&self.prev);
        seed[32..40].copy_from_slice(&self.time.to_le_bytes());
        seed[40..72].copy_from_slice(&self.mine);
        seed[72..104].copy_from_slice(&self.pack);
        sha3_256(&seed)
    }

    /// `H(core_hash | nonc)` (40 bytes).
    pub fn hash(&self) -> Hash {
        hash_with(self.core_hash(), self.nonc)
    }
}

/// Full wire block (`SPEC.md` section 9 & `block.c`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Block {
    pub prev: Hash,
    pub time: u64,
    pub nonc: u64,
    pub mine: Hash,
    pub txns: Vec<Tx>,
}

impl Block {
    pub fn encode(&self) -> Vec<u8> {
        let cap = (BLOCK_BYTES as usize).saturating_add(self.txns.len().saturating_mul(1200));
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&self.prev);
        out.extend_from_slice(&self.time.to_le_bytes());
        out.extend_from_slice(&self.nonc.to_le_bytes());
        out.extend_from_slice(&self.mine);
        out.extend_from_slice(&(self.txns.len() as u64).to_le_bytes());
        for tx in &self.txns {
            tx.push_head(&mut out);
            out.extend_from_slice(&tx.sign);
        }
        out
    }

    /// Decode and validate structural limits (matching `block.c` `block_read`) without hashing Txs.
    pub fn decode(data: &[u8]) -> Option<Self> {
        Self::decode_inner(data, false).map(|(b, _)| b)
    }

    /// Decode and validate structural limits while simultaneously returning each transaction's
    /// wire `sha3_256` hash directly from `data` (zero re-encoding).
    pub fn decode_with_tx_hashes(data: &[u8]) -> Option<(Self, Vec<Hash>)> {
        Self::decode_inner(data, true)
    }

    fn decode_inner(data: &[u8], with_hashes: bool) -> Option<(Self, Vec<Hash>)> {
        if data.len() < BLOCK_BYTES as usize || data.len() > (BLOCK_BYTES + BLOCK_SIZE) as usize {
            return None;
        }
        let mut pos = 0usize;
        let prev = read_hash(data, &mut pos)?;
        let time = read_u64(data, &mut pos)?;
        let nonc = read_u64(data, &mut pos)?;
        let mine = read_hash(data, &mut pos)?;
        let count = read_u64(data, &mut pos)?;
        if count > BLOCK_SIZE / TX_BYTES {
            return None;
        }
        let count_usize = usize::try_from(count).ok()?;
        let max_by_remaining = data.len().checked_sub(pos)? / (TX_BYTES as usize);
        if count_usize > max_by_remaining {
            return None;
        }
        let cap = count_usize.min(max_by_remaining);
        let mut txns = Vec::with_capacity(cap);
        let mut hashes = if with_hashes {
            Vec::with_capacity(cap)
        } else {
            Vec::new()
        };
        let mut sum_work = 0u64;
        let mut sum_size = 0u64;
        for _ in 0..count_usize {
            let (tx, h) = Tx::decode_from_inner(data, &mut pos, with_hashes)?;
            if tx.work > BLOCK_WORK || tx.size > BLOCK_SIZE {
                return None;
            }
            sum_work = sum_work.checked_add(tx.work)?;
            sum_size = sum_size.checked_add(tx.size)?;
            txns.push(tx);
            if with_hashes {
                hashes.push(h);
            }
        }
        if pos != data.len() || sum_work > BLOCK_WORK || sum_size > BLOCK_SIZE {
            return None;
        }
        Some((
            Self {
                prev,
                time,
                nonc,
                mine,
                txns,
            },
            hashes,
        ))
    }

    /// Extract the 112-byte `Head` (`pack = H(count 8 | txns)`, zero heap allocations).
    pub fn head(&self) -> Head {
        let mut h = Sha3Hasher::new();
        h.update(&(self.txns.len() as u64).to_le_bytes());
        for tx in &self.txns {
            tx.update_head_hasher(&mut h);
            h.update(&tx.sign);
        }
        let pack = h.finalize();
        Head {
            prev: self.prev,
            time: self.time,
            nonc: self.nonc,
            mine: self.mine,
            pack,
        }
    }

    pub fn core_hash(&self) -> Hash {
        self.head().core_hash()
    }

    pub fn hash(&self) -> Hash {
        self.head().hash()
    }
}

/// Wire messages over UDP (`SPEC.md` section 10 & `net.c`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NetMsg {
    Hello {
        start: u64,
        level: u64,
        mine: u64,
        yours: u64,
        ask: u64,
        who: u64,
    },
    Tip {
        hash: Hash,
    },
    Next {
        yours: u64,
        hashes: Vec<Hash>,
    },
    Heads {
        heads: Vec<Head>,
    },
    Get {
        yours: u64,
        hashes: Vec<Hash>,
    },
    Blocks {
        blocks: Vec<Vec<u8>>,
    },
    Block {
        raw: Vec<u8>,
    },
    Tx {
        raw: Vec<u8>,
    },
    /// `SpecMode::Rollup` mode-bound handshake (`b'H'`; never cross-connects with V1 `b'h'`).
    RollupHello {
        start: u64,
        level: u64,
        mine: u64,
        yours: u64,
        ask: u64,
        who: u64,
    },
    /// `SpecMode::Rollup` 208-byte header batch (`b'D'`).
    RollupHeads {
        heads: Vec<RollupHead>,
    },
    /// `SpecMode::Rollup` block (`b'B'`, up to 540 KiB via 16-bit fragment index/count).
    RollupBlock {
        raw: Vec<u8>,
    },
    /// `SpecMode::Rollup` transaction envelope (`b'T'`, up to 540 KiB via 16-bit fragment index/count).
    RollupTx {
        raw: Vec<u8>,
    },
}

/// Whether `kind` uses the 9-byte `u16` index/count jumbo header (`b'B'` / `b'T'`).
#[inline]
pub const fn is_jumbo_rollup_kind(kind: u8) -> bool {
    matches!(kind, b'B' | b'T')
}

impl NetMsg {
    #[inline]
    pub fn kind(&self) -> u8 {
        match self {
            NetMsg::Hello { .. } => b'h',
            NetMsg::Tip { .. } => b'p',
            NetMsg::Next { .. } => b'n',
            NetMsg::Heads { .. } => b'd',
            NetMsg::Get { .. } => b'g',
            NetMsg::Blocks { .. } => b'a',
            NetMsg::Block { .. } => b'b',
            NetMsg::Tx { .. } => b't',
            NetMsg::RollupHello { .. } => b'H',
            NetMsg::RollupHeads { .. } => b'D',
            NetMsg::RollupBlock { .. } => b'B',
            NetMsg::RollupTx { .. } => b'T',
        }
    }

    /// Whether this message carries PoW/header/block sync work vs unproved Tx gossip.
    #[inline]
    pub fn is_tx_gossip(&self) -> bool {
        matches!(self, NetMsg::Tx { .. } | NetMsg::RollupTx { .. })
    }

    pub fn encode_payload_into(&self, out: &mut Vec<u8>) {
        out.clear();
        match self {
            NetMsg::Hello {
                start,
                level,
                mine,
                yours,
                ask,
                who,
            }
            | NetMsg::RollupHello {
                start,
                level,
                mine,
                yours,
                ask,
                who,
            } => {
                out.reserve(48);
                out.extend_from_slice(&start.to_le_bytes());
                out.extend_from_slice(&level.to_le_bytes());
                out.extend_from_slice(&mine.to_le_bytes());
                out.extend_from_slice(&yours.to_le_bytes());
                out.extend_from_slice(&ask.to_le_bytes());
                out.extend_from_slice(&who.to_le_bytes());
            }
            NetMsg::Tip { hash } => out.extend_from_slice(hash),
            NetMsg::Next { yours, hashes } | NetMsg::Get { yours, hashes } => {
                out.reserve(8usize.saturating_add(hashes.len().saturating_mul(32)));
                out.extend_from_slice(&yours.to_le_bytes());
                for h in hashes {
                    out.extend_from_slice(h);
                }
            }
            NetMsg::Heads { heads } => {
                out.reserve(heads.len().saturating_mul(HEAD_BYTES));
                for h in heads {
                    out.extend_from_slice(&h.encode());
                }
            }
            NetMsg::RollupHeads { heads } => {
                out.reserve(heads.len().saturating_mul(ROLLUP_HEAD_BYTES));
                for h in heads {
                    out.extend_from_slice(&h.encode());
                }
            }
            NetMsg::Blocks { blocks } => {
                for b in blocks {
                    out.extend_from_slice(&(b.len() as u64).to_le_bytes());
                    out.extend_from_slice(b);
                }
            }
            NetMsg::Block { raw }
            | NetMsg::Tx { raw }
            | NetMsg::RollupBlock { raw }
            | NetMsg::RollupTx { raw } => out.extend_from_slice(raw),
        }
    }

    pub fn encode_payload(&self) -> Vec<u8> {
        let mut out = Vec::new();
        self.encode_payload_into(&mut out);
        out
    }

    pub fn decode_payload_owned(kind: u8, data: Vec<u8>) -> Option<Self> {
        match kind {
            b'b' => Some(NetMsg::Block { raw: data }),
            b't' => Some(NetMsg::Tx { raw: data }),
            b'B' => Some(NetMsg::RollupBlock { raw: data }),
            b'T' => Some(NetMsg::RollupTx { raw: data }),
            _ => Self::decode_payload(kind, &data),
        }
    }

    pub fn decode_payload(kind: u8, data: &[u8]) -> Option<Self> {
        let mut pos = 0usize;
        match kind {
            b'h' | b'H' => {
                if data.len() != 48 {
                    return None;
                }
                let start = read_u64(data, &mut pos)?;
                let level = read_u64(data, &mut pos)?;
                let mine = read_u64(data, &mut pos)?;
                let yours = read_u64(data, &mut pos)?;
                let ask = read_u64(data, &mut pos)?;
                let who = read_u64(data, &mut pos)?;
                if kind == b'H' {
                    Some(NetMsg::RollupHello {
                        start,
                        level,
                        mine,
                        yours,
                        ask,
                        who,
                    })
                } else {
                    Some(NetMsg::Hello {
                        start,
                        level,
                        mine,
                        yours,
                        ask,
                        who,
                    })
                }
            }
            b'p' => {
                if data.len() != 32 {
                    return None;
                }
                Some(NetMsg::Tip {
                    hash: read_hash(data, &mut pos)?,
                })
            }
            b'n' | b'g' => {
                let yours = read_u64(data, &mut pos)?;
                let rem = data.len().checked_sub(pos)?;
                if rem % 32 != 0 {
                    return None;
                }
                let mut hashes = Vec::with_capacity((rem / 32).min(256));
                while pos < data.len() {
                    hashes.push(read_hash(data, &mut pos)?);
                }
                if kind == b'n' {
                    Some(NetMsg::Next { yours, hashes })
                } else {
                    Some(NetMsg::Get { yours, hashes })
                }
            }
            b'd' => {
                if data.len() % HEAD_BYTES != 0 {
                    return None;
                }
                let mut heads = Vec::with_capacity((data.len() / HEAD_BYTES).min(256));
                for chunk in data.chunks_exact(HEAD_BYTES) {
                    heads.push(Head::decode(chunk)?);
                }
                Some(NetMsg::Heads { heads })
            }
            b'D' => {
                if data.len() % ROLLUP_HEAD_BYTES != 0 {
                    return None;
                }
                let mut heads = Vec::with_capacity((data.len() / ROLLUP_HEAD_BYTES).min(256));
                for chunk in data.chunks_exact(ROLLUP_HEAD_BYTES) {
                    heads.push(RollupHead::decode(chunk)?);
                }
                Some(NetMsg::RollupHeads { heads })
            }
            b'a' => {
                let mut blocks = Vec::with_capacity((data.len() / (BLOCK_BYTES as usize)).min(256));
                while pos < data.len() {
                    let len_u64 = read_u64(data, &mut pos)?;
                    let len = usize::try_from(len_u64).ok()?;
                    let end = pos.checked_add(len).filter(|&e| e <= data.len())?;
                    blocks.push(data[pos..end].to_vec());
                    pos = end;
                }
                Some(NetMsg::Blocks { blocks })
            }
            b'b' => Some(NetMsg::Block { raw: data.to_vec() }),
            b't' => Some(NetMsg::Tx { raw: data.to_vec() }),
            b'B' => Some(NetMsg::RollupBlock { raw: data.to_vec() }),
            b'T' => Some(NetMsg::RollupTx { raw: data.to_vec() }),
            _ => None,
        }
    }

    /// Fragment into `<= 1,024`-byte UDP packets (`kind 1 | name 4 | index 1 | count 1 | chunk` for V1;
    /// `kind 1 | name 4 | index 2 | count 2 | chunk` for jumbo `RollupBlock`/`RollupTx`).
    pub fn to_packets(&self, msg_name: u32) -> Option<Vec<Vec<u8>>> {
        let kind = self.kind();
        let payload = self.encode_payload();
        if is_jumbo_rollup_kind(kind) {
            let count = payload.len().div_ceil(ROLLUP_CHUNK_MAX).max(1);
            if count > MAX_ROLLUP_PACKET_COUNT {
                return None;
            }
            let count_u16 = count as u16;
            let mut packets = Vec::with_capacity(count);
            for i in 0..count {
                let from = i.checked_mul(ROLLUP_CHUNK_MAX)?;
                let end = from
                    .checked_add(ROLLUP_CHUNK_MAX)
                    .map_or(payload.len(), |e| e.min(payload.len()));
                let chunk_len = end.checked_sub(from)?;
                let mut pkt = Vec::with_capacity(9usize.saturating_add(chunk_len));
                pkt.push(kind);
                pkt.extend_from_slice(&msg_name.to_le_bytes());
                pkt.extend_from_slice(&(i as u16).to_le_bytes());
                pkt.extend_from_slice(&count_u16.to_le_bytes());
                pkt.extend_from_slice(&payload[from..end]);
                packets.push(pkt);
            }
            return Some(packets);
        }

        let count = payload.len().div_ceil(CHUNK_MAX).max(1);
        if count > MAX_PACKET_COUNT {
            return None;
        }
        let mut packets = Vec::with_capacity(count);
        for i in 0..count {
            let from = i.checked_mul(CHUNK_MAX)?;
            let end = from
                .checked_add(CHUNK_MAX)
                .map_or(payload.len(), |e| e.min(payload.len()));
            let chunk_len = end.checked_sub(from)?;
            let mut pkt = Vec::with_capacity(7usize.saturating_add(chunk_len));
            pkt.push(kind);
            pkt.extend_from_slice(&msg_name.to_le_bytes());
            pkt.push(i as u8);
            pkt.push(count as u8);
            pkt.extend_from_slice(&payload[from..end]);
            packets.push(pkt);
        }
        Some(packets)
    }
}

/// Maximum reassembly lifetime for an incomplete multi-packet UDP message (`P1-6`).
pub const REASSEMBLY_TTL: std::time::Duration = std::time::Duration::from_secs(10);

/// Per-`kind` upper bound on UDP fragment count (`1` for fixed small control messages,
/// `17` for `<= 16,472`-byte V1 `Block` / `Tx`, `32` for `Blocks` / `Next` / `Heads` / `RollupHeads`,
/// `540` for jumbo `RollupBlock` / `RollupTx`, `0` unknown).
#[inline]
pub const fn max_fragments_for_kind(kind: u8) -> usize {
    match kind {
        b'h' | b'H' | b'p' | b'g' => 1,
        b'b' | b't' => 17,
        b'a' | b'n' | b'd' | b'D' => MAX_PACKET_COUNT,
        b'B' | b'T' => MAX_ROLLUP_PACKET_COUNT,
        _ => 0,
    }
}

/// Per-peer 8-slot LRU out-of-order UDP message reassembler (`SPEC.md` section 10 & `net.c`).
///
/// Binds `kind` across all fragments of a slot, caps fragment count per `kind`, expires stale
/// slots after [`REASSEMBLY_TTL`], and stores received chunks lazily (`0` amplification on 7-byte
/// fragments).
#[derive(Clone, Debug)]
struct ReassemblySlot {
    kind: u8,
    name: u32,
    count: u8,
    have_mask: u32,
    seen_seq: u64,
    started_at: std::time::Instant,
    chunks: [Option<Box<[u8]>>; MAX_PACKET_COUNT],
}

impl ReassemblySlot {
    fn empty(now: std::time::Instant) -> Self {
        Self {
            kind: 0,
            name: 0,
            count: 0,
            have_mask: 0,
            seen_seq: 0,
            started_at: now,
            chunks: core::array::from_fn(|_| None),
        }
    }

    fn clear(&mut self) {
        self.kind = 0;
        self.name = 0;
        self.count = 0;
        self.have_mask = 0;
        self.seen_seq = 0;
        for c in &mut self.chunks {
            *c = None;
        }
    }

    fn allocated_bytes(&self) -> usize {
        self.chunks
            .iter()
            .map(|c| c.as_deref().map_or(0, <[u8]>::len))
            .sum()
    }
}

#[derive(Clone, Debug)]
struct JumboReassemblySlot {
    kind: u8,
    name: u32,
    count: u16,
    have_count: u16,
    seen_seq: u64,
    started_at: std::time::Instant,
    chunks: Vec<Option<Box<[u8]>>>,
}

impl JumboReassemblySlot {
    fn empty(now: std::time::Instant) -> Self {
        Self {
            kind: 0,
            name: 0,
            count: 0,
            have_count: 0,
            seen_seq: 0,
            started_at: now,
            chunks: Vec::new(),
        }
    }

    fn clear(&mut self) {
        self.kind = 0;
        self.name = 0;
        self.count = 0;
        self.have_count = 0;
        self.seen_seq = 0;
        self.chunks = Vec::new();
    }

    fn allocated_bytes(&self) -> usize {
        self.chunks.capacity() * core::mem::size_of::<Option<Box<[u8]>>>()
            + self
                .chunks
                .iter()
                .map(|c| c.as_deref().map_or(0, <[u8]>::len))
                .sum::<usize>()
    }
}

#[derive(Clone, Debug)]
pub struct PeerReassembler {
    slots: [ReassemblySlot; 8],
    jumbo_slots: [JumboReassemblySlot; 2],
    seq: u64,
}

impl Default for PeerReassembler {
    fn default() -> Self {
        Self::new()
    }
}

impl PeerReassembler {
    pub fn new() -> Self {
        let now = std::time::Instant::now();
        Self {
            slots: core::array::from_fn(|_| ReassemblySlot::empty(now)),
            jumbo_slots: core::array::from_fn(|_| JumboReassemblySlot::empty(now)),
            seq: 0,
        }
    }

    /// Total heap bytes currently allocated across all reassembly slot buffers (`0` when idle).
    pub fn allocated_bytes(&self) -> usize {
        self.slots.iter().map(ReassemblySlot::allocated_bytes).sum::<usize>()
            + self
                .jumbo_slots
                .iter()
                .map(JumboReassemblySlot::allocated_bytes)
                .sum::<usize>()
    }

    fn ingest_jumbo_at(
        &mut self,
        pkt: &[u8],
        peer_known: bool,
        now: std::time::Instant,
    ) -> Option<(u8, Vec<u8>)> {
        if pkt.len() < 9 || pkt.len() > PACKET_MAX {
            return None;
        }
        let kind = pkt[0];
        let max_count = max_fragments_for_kind(kind);
        let name = u32::from_le_bytes(pkt[1..5].try_into().unwrap());
        let index = u16::from_le_bytes(pkt[5..7].try_into().unwrap());
        let count = u16::from_le_bytes(pkt[7..9].try_into().unwrap());
        if count == 0 || (count as usize) > max_count || index >= count {
            return None;
        }
        if index + 1 < count && pkt.len() != PACKET_MAX {
            return None;
        }
        let chunk = &pkt[9..];
        if count == 1 {
            return Some((kind, chunk.to_vec()));
        }
        if !peer_known {
            return None;
        }

        for s in &mut self.jumbo_slots {
            if s.count != 0 && now.saturating_duration_since(s.started_at) > REASSEMBLY_TTL {
                s.clear();
            }
        }

        let mut chosen = 0usize;
        let mut found = false;
        for i in 0..self.jumbo_slots.len() {
            if self.jumbo_slots[i].count != 0 && self.jumbo_slots[i].name == name {
                chosen = i;
                found = true;
                break;
            }
            if self.jumbo_slots[i].seen_seq < self.jumbo_slots[chosen].seen_seq {
                chosen = i;
            }
        }
        let slot = &mut self.jumbo_slots[chosen];
        if found {
            if slot.kind != kind || slot.count != count {
                slot.clear();
                return None;
            }
        } else {
            slot.clear();
            slot.kind = kind;
            slot.name = name;
            slot.count = count;
            slot.started_at = now;
            slot.chunks.resize_with(count as usize, || None);
        }

        self.seq = self.seq.wrapping_add(1);
        slot.seen_seq = self.seq;
        let idx_usize = index as usize;
        if slot.chunks[idx_usize].is_none() {
            slot.have_count += 1;
        }
        slot.chunks[idx_usize] = Some(Box::from(chunk));

        if slot.have_count == count {
            let count_usize = count as usize;
            let last_len = slot.chunks[count_usize - 1].as_deref()?.len();
            let prefix_len = (count_usize - 1).checked_mul(ROLLUP_CHUNK_MAX)?;
            let total_len = prefix_len.checked_add(last_len)?;
            let mut out = Vec::with_capacity(total_len);
            for i in 0..count_usize {
                let part = slot.chunks[i].take()?;
                out.extend_from_slice(&part);
            }
            let out_kind = slot.kind;
            slot.clear();
            Some((out_kind, out))
        } else {
            None
        }
    }

    /// Feed one raw UDP datagram (`<= 1,024` bytes) at explicit timestamp `now`.
    /// Returns `Some((kind, payload))` when a complete message is reassembled.
    /// Multi-packet messages require `peer_known == true` and consistent `kind` across all fragments.
    pub fn ingest_at(
        &mut self,
        pkt: &[u8],
        peer_known: bool,
        now: std::time::Instant,
    ) -> Option<(u8, Vec<u8>)> {
        if pkt.len() < 7 || pkt.len() > PACKET_MAX {
            return None;
        }
        let kind = pkt[0];
        if is_jumbo_rollup_kind(kind) {
            return self.ingest_jumbo_at(pkt, peer_known, now);
        }
        let max_count = max_fragments_for_kind(kind);
        if max_count == 0 {
            return None;
        }
        let name = u32::from_le_bytes(pkt[1..5].try_into().unwrap());
        let index = pkt[5];
        let count = pkt[6];
        if count == 0 || (count as usize) > max_count || index >= count {
            return None;
        }
        if index + 1 < count && pkt.len() != PACKET_MAX {
            return None;
        }
        let chunk = &pkt[7..];
        if count == 1 {
            return Some((kind, chunk.to_vec()));
        }
        if !peer_known {
            return None;
        }

        // Expire stale partial slots first so abandoned fragments never pin RAM.
        for s in &mut self.slots {
            if s.count != 0 && now.saturating_duration_since(s.started_at) > REASSEMBLY_TTL {
                s.clear();
            }
        }

        // Find matching slot or LRU slot
        let mut chosen = 0usize;
        let mut found = false;
        for i in 0..8 {
            if self.slots[i].count != 0 && self.slots[i].name == name {
                chosen = i;
                found = true;
                break;
            }
            if self.slots[i].seen_seq < self.slots[chosen].seen_seq {
                chosen = i;
            }
        }
        let slot = &mut self.slots[chosen];
        if found {
            // Reject cross-kind / cross-count splicing on the same `name` (prevents P1-6
            // `PowSync` -> `TxGossip` rate-limit bypass).
            if slot.kind != kind || slot.count != count {
                slot.clear();
                return None;
            }
        } else {
            slot.clear();
            slot.kind = kind;
            slot.name = name;
            slot.count = count;
            slot.started_at = now;
        }

        self.seq = self.seq.wrapping_add(1);
        slot.seen_seq = self.seq;
        slot.have_mask |= 1u32 << (index as u32);
        slot.chunks[index as usize] = Some(Box::from(chunk));

        let full_mask = ((1u64 << (count as u32)) - 1) as u32;
        if slot.have_mask == full_mask {
            let count_usize = count as usize;
            let last_len = slot.chunks[count_usize - 1].as_deref()?.len();
            let prefix_len = (count_usize - 1).checked_mul(CHUNK_MAX)?;
            let total_len = prefix_len.checked_add(last_len)?;
            let mut out = Vec::with_capacity(total_len);
            for i in 0..count_usize {
                let part = slot.chunks[i].take()?;
                out.extend_from_slice(&part);
            }
            let out_kind = slot.kind;
            slot.clear();
            Some((out_kind, out))
        } else {
            None
        }
    }

    /// Feed one raw UDP datagram (`<= 1,024` bytes) using `Instant::now()`.
    pub fn ingest(&mut self, pkt: &[u8], peer_known: bool) -> Option<(u8, Vec<u8>)> {
        self.ingest_at(pkt, peer_known, std::time::Instant::now())
    }
}

#[inline]
fn read_u32(data: &[u8], pos: &mut usize) -> Option<u32> {
    let end = pos.checked_add(4).filter(|&e| e <= data.len())?;
    let v = u32::from_le_bytes(data[*pos..end].try_into().ok()?);
    *pos = end;
    Some(v)
}

#[inline]
fn read_u8(data: &[u8], pos: &mut usize) -> Option<u8> {
    let end = pos.checked_add(1).filter(|&e| e <= data.len())?;
    let v = data[*pos];
    *pos = end;
    Some(v)
}

#[inline]
fn read_u64(data: &[u8], pos: &mut usize) -> Option<u64> {
    let end = pos.checked_add(8).filter(|&e| e <= data.len())?;
    let v = u64::from_le_bytes(data[*pos..end].try_into().ok()?);
    *pos = end;
    Some(v)
}

#[inline]
fn read_hash(data: &[u8], pos: &mut usize) -> Option<Hash> {
    let end = pos.checked_add(32).filter(|&e| e <= data.len())?;
    let mut h = [0u8; 32];
    h.copy_from_slice(&data[*pos..end]);
    *pos = end;
    Some(h)
}

// ============================================================================
// SpecMode::Rollup — 8-Leaf XMSS-micro, Segregated Calldata/Witness Wire,
// Detached FeeBump Sponsorship, and Lagged-Root Rollup Blocks
// ============================================================================

/// Maximum total segregated witness bytes per `SpecMode::Rollup` block (`512 KiB`).
pub const ROLLUP_WITNESS_MAX: u64 = 1 << 19;
/// Number of one-time WOTS leaves per 8-leaf `XMSS-micro` account root epoch.
pub const ROLLUP_XMSS_LEAVES: usize = 8;
/// Merkle depth of an 8-leaf `XMSS-micro` account root (`2^3 = 8`).
pub const ROLLUP_XMSS_DEPTH: usize = 3;
/// Exact wire bytes of [`RollupAuth`]: `leaf_idx (1) + wots_sig (1024) + siblings (3 * 32 = 96)`.
pub const ROLLUP_AUTH_BYTES: u64 = 1 + 1024 + 96;
/// Fixed permanent wire bytes of a [`RollupTx`] before `target` and `calldata` payloads
/// (includes 1-byte [`RollupEnvelope`] discriminant tag):
/// `tag(1) + from(32) + next(32) + fees(8) + work(8) + size(8) + salt(8) + calldata_len(8) + witness_len(8) + witness_hash(32) + auth(1121) = 1266`.
pub const ROLLUP_TX_BASE_BYTES: u64 = 1 + 32 + 32 + 4 * 8 + 8 + 8 + 32 + ROLLUP_AUTH_BYTES;
/// Permanent wire overhead added by a detached [`RollupEnvelope::Sponsored`] wrapper:
/// `sponsor(32) + sponsor_next(32) + extra_fee(8) + sponsor_salt(8) + sponsor_auth(1121) = 1201`.
pub const ROLLUP_SPONSOR_OVERHEAD_BYTES: u64 = 32 + 32 + 8 + 8 + ROLLUP_AUTH_BYTES;
/// Exact byte length of a [`RollupHead`] (`prev 32 | time 8 | nonc 8 | mine 32 | pack 32 | parent_state_root 32 | effects_root 32 | witness_root 32`).
pub const ROLLUP_HEAD_BYTES: usize = 208;
/// 4-byte magic prefix identifying a binary [`RollupBlock`] wire payload.
pub const ROLLUP_BLOCK_MAGIC: [u8; 4] = *b"RLB1";
/// Fixed prefix bytes of a serialized [`RollupBlock`] before the permanent envelope payload:
/// `magic(4) + prev(32) + time(8) + nonc(8) + mine(32) + parent_state_root(32) + effects_root(32) + witness_root(32) + flags(1) + perm_len(8) = 189`.
pub const ROLLUP_BLOCK_PREFIX_BYTES: usize = 4 + 32 + 8 + 8 + 32 + 32 + 32 + 32 + 1 + 8;

/// Domain-separation tag `"XM"` (`[0x58, 0x4D]`) for 66-byte 2-to-1 `XMSS-micro` Merkle nodes.
pub const XMSS_NODE_DOMAIN_TAG: [u8; 2] = [0x58, 0x4D];
/// Domain-separation tag `"XMS"` (`[0x58, 0x4D, 0x53]`) for 60-byte `XMSS-micro` leaf secret derivation.
pub const XMSS_LEAF_SECRET_DOMAIN_TAG: [u8; 3] = [0x58, 0x4D, 0x53];
/// Domain-separation tag `"RT"` (`[0x52, 0x54]`) for 82-byte `RollupTx` sighash preimages.
pub const ROLLUP_TX_SIGHASH_TAG: [u8; 2] = [0x52, 0x54];

/// Domain-separated 2-to-1 SHA3-256 internal node hash for 8-leaf `XMSS-micro` trees:
/// `sha3_256([0x58, 0x4D] || left(32) || right(32))` (`66 < 136`, single Keccak-f[1600] block,
/// length-disjoint from 32B WOTS chain steps, 34B `slotKey`, 64B `sponsorPreimage`, 65B/67B Trie).
#[inline]
pub fn xmss_node_hash(left: Hash, right: Hash) -> Hash {
    let mut buf = [0u8; 66];
    buf[0..2].copy_from_slice(&XMSS_NODE_DOMAIN_TAG);
    buf[2..34].copy_from_slice(&left);
    buf[34..66].copy_from_slice(&right);
    sha3_256(&buf)
}

/// Deterministically derive the WOTS leaf secret for `(master_secret, start, level, epoch_idx, leaf_idx)`:
/// `sha3_256([0x58, 0x4D, 0x53] || master_secret(32) || start(8 LE) || level(8 LE) || epoch_idx(8 LE) || leaf_idx(1))` (`60` B).
#[inline]
pub fn xmss_leaf_secret(
    master_secret: Hash,
    start: u64,
    level: u32,
    epoch_idx: u64,
    leaf_idx: u8,
) -> Hash {
    let mut buf = [0u8; 60];
    buf[0..3].copy_from_slice(&XMSS_LEAF_SECRET_DOMAIN_TAG);
    buf[3..35].copy_from_slice(&master_secret);
    buf[35..43].copy_from_slice(&start.to_le_bytes());
    buf[43..51].copy_from_slice(&(level as u64).to_le_bytes());
    buf[51..59].copy_from_slice(&epoch_idx.to_le_bytes());
    buf[59] = leaf_idx;
    sha3_256(&buf)
}

/// Derive all 8 WOTS leaf secrets and 8 WOTS public keys for one `XMSS-micro` epoch.
pub fn xmss_epoch_leaves(
    master_secret: Hash,
    start: u64,
    level: u32,
    epoch_idx: u64,
) -> ([Hash; ROLLUP_XMSS_LEAVES], [Hash; ROLLUP_XMSS_LEAVES]) {
    let mut secrets = [[0u8; 32]; ROLLUP_XMSS_LEAVES];
    let mut pubkeys = [[0u8; 32]; ROLLUP_XMSS_LEAVES];
    for j in 0..ROLLUP_XMSS_LEAVES {
        let s = xmss_leaf_secret(master_secret, start, level, epoch_idx, j as u8);
        secrets[j] = s;
        pubkeys[j] = sign_key(s);
    }
    (secrets, pubkeys)
}

/// Compute the 8-leaf `XMSS-micro` Merkle root over 8 raw 32-byte WOTS public keys.
#[inline]
pub fn xmss_merkle_root_8(leaves: &[Hash; ROLLUP_XMSS_LEAVES]) -> Hash {
    let l1 = [
        xmss_node_hash(leaves[0], leaves[1]),
        xmss_node_hash(leaves[2], leaves[3]),
        xmss_node_hash(leaves[4], leaves[5]),
        xmss_node_hash(leaves[6], leaves[7]),
    ];
    let l2 = [
        xmss_node_hash(l1[0], l1[1]),
        xmss_node_hash(l1[2], l1[3]),
    ];
    xmss_node_hash(l2[0], l2[1])
}

/// Compute the 3-sibling bottom-up authentication path (`[sib_lvl0, sib_lvl1, sib_lvl2]`) for `leaf_idx` in `0..8`.
pub fn xmss_auth_path_8(
    leaves: &[Hash; ROLLUP_XMSS_LEAVES],
    leaf_idx: u8,
) -> Option<[Hash; ROLLUP_XMSS_DEPTH]> {
    if (leaf_idx as usize) >= ROLLUP_XMSS_LEAVES {
        return None;
    }
    let idx = leaf_idx as usize;
    let l1 = [
        xmss_node_hash(leaves[0], leaves[1]),
        xmss_node_hash(leaves[2], leaves[3]),
        xmss_node_hash(leaves[4], leaves[5]),
        xmss_node_hash(leaves[6], leaves[7]),
    ];
    let l2 = [
        xmss_node_hash(l1[0], l1[1]),
        xmss_node_hash(l1[2], l1[3]),
    ];
    Some([leaves[idx ^ 1], l1[(idx >> 1) ^ 1], l2[(idx >> 2) ^ 1]])
}

/// Fold a WOTS leaf public key up 3 Merkle levels using LSB-first `leaf_idx` bits (`0..7`).
#[inline]
pub fn xmss_open_root_8(
    leaf_pk: Hash,
    leaf_idx: u8,
    siblings: &[Hash; ROLLUP_XMSS_DEPTH],
) -> Option<Hash> {
    if (leaf_idx as usize) >= ROLLUP_XMSS_LEAVES {
        return None;
    }
    let mut cur = leaf_pk;
    for (lvl, &sib) in siblings.iter().enumerate() {
        cur = if ((leaf_idx >> lvl) & 1) == 0 {
            xmss_node_hash(cur, sib)
        } else {
            xmss_node_hash(sib, cur)
        };
    }
    Some(cur)
}

/// 8-leaf `XMSS-micro` authentication witness (`1 + 1024 + 96 = 1,121` bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RollupAuth {
    pub leaf_idx: u8,
    pub wots_sig: Sign,
    pub siblings: [Hash; ROLLUP_XMSS_DEPTH],
}

impl Default for RollupAuth {
    fn default() -> Self {
        Self {
            leaf_idx: 0,
            wots_sig: [0u8; 1024],
            siblings: [[0u8; 32]; ROLLUP_XMSS_DEPTH],
        }
    }
}

impl RollupAuth {
    pub fn push_bytes(&self, out: &mut Vec<u8>) {
        out.push(self.leaf_idx);
        out.extend_from_slice(&self.wots_sig);
        for s in &self.siblings {
            out.extend_from_slice(s);
        }
    }

    pub fn decode_from(data: &[u8], pos: &mut usize) -> Option<Self> {
        let leaf_idx = read_u8(data, pos)?;
        if (leaf_idx as usize) >= ROLLUP_XMSS_LEAVES {
            return None;
        }
        let sig_end = pos.checked_add(1024).filter(|&e| e <= data.len())?;
        let mut wots_sig = [0u8; 1024];
        wots_sig.copy_from_slice(&data[*pos..sig_end]);
        *pos = sig_end;
        let s0 = read_hash(data, pos)?;
        let s1 = read_hash(data, pos)?;
        let s2 = read_hash(data, pos)?;
        Some(Self {
            leaf_idx,
            wots_sig,
            siblings: [s0, s1, s2],
        })
    }

    /// Open `wots_sig` on `digest` and fold 3 Merkle levels up to the candidate account root.
    #[inline]
    pub fn open_root(&self, digest: Hash) -> Option<Hash> {
        if (self.leaf_idx as usize) >= ROLLUP_XMSS_LEAVES || hash_sum(digest) != SIGN_SUM {
            return None;
        }
        let leaf_pk = sign_open(&self.wots_sig, digest);
        xmss_open_root_8(leaf_pk, self.leaf_idx, &self.siblings)
    }

    /// Verify `digest` byte-sum == 4,080 and `XMSS-micro` opening matches `expected_root`.
    #[inline]
    pub fn verify_digest(&self, digest: Hash, expected_root: Hash) -> bool {
        self.open_root(digest) == Some(expected_root)
    }
}

/// Execution entry target of a [`RollupTx`]: inline NanoBend source OR zero-source Book `@main_idx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RollupTarget {
    Code(Vec<u8>),
    DirectCall(u32),
}

impl RollupTarget {
    #[inline]
    pub fn wire_bytes(&self) -> u64 {
        match self {
            RollupTarget::Code(code) => 1u64.saturating_add(8).saturating_add(code.len() as u64),
            RollupTarget::DirectCall(_) => 5,
        }
    }

    /// Domain-separated commitment over the target (`[0x00] || len(8 LE) || code` vs `[0x01] || idx(4 LE)`).
    pub fn hash(&self) -> Hash {
        let mut h = Sha3Hasher::new();
        match self {
            RollupTarget::Code(code) => {
                h.update(&[0x00]);
                h.update(&(code.len() as u64).to_le_bytes());
                h.update(code);
            }
            RollupTarget::DirectCall(idx) => {
                h.update(&[0x01]);
                h.update(&idx.to_le_bytes());
            }
        }
        h.finalize()
    }

    pub fn push_bytes(&self, out: &mut Vec<u8>) {
        match self {
            RollupTarget::Code(code) => {
                out.push(0x00);
                out.extend_from_slice(&(code.len() as u64).to_le_bytes());
                out.extend_from_slice(code);
            }
            RollupTarget::DirectCall(idx) => {
                out.push(0x01);
                out.extend_from_slice(&idx.to_le_bytes());
            }
        }
    }

    pub fn decode_from(data: &[u8], pos: &mut usize) -> Option<Self> {
        match read_u8(data, pos)? {
            0x00 => {
                let len_u64 = read_u64(data, pos)?;
                if len_u64 > BLOCK_SIZE {
                    return None;
                }
                let len = usize::try_from(len_u64).ok()?;
                let end = pos.checked_add(len).filter(|&e| e <= data.len())?;
                let code = data[*pos..end].to_vec();
                *pos = end;
                Some(RollupTarget::Code(code))
            }
            0x01 => Some(RollupTarget::DirectCall(read_u32(data, pos)?)),
            _ => None,
        }
    }
}

/// Segregated-witness `SpecMode::Rollup` transaction (`DirectCall` / `Code`, permanent `calldata`,
/// and prunable `witness` committed via `witness_hash = sha3_256(&witness)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RollupTx {
    pub from: Hash,
    pub next: Hash,
    pub fees: u64,
    pub work: u64,
    pub size: u64,
    pub salt: u64,
    pub target: RollupTarget,
    pub calldata: Vec<u8>,
    pub witness: Vec<u8>,
    pub witness_len: u64,
    pub witness_hash: Hash,
    pub auth: RollupAuth,
}

impl RollupTx {
    /// Construct an unsigned `RollupTx` with `witness_len` and `witness_hash` synced from `witness`
    /// and default `size` set to `permanent_wire_bytes() + extra_size_bytes`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        from: Hash,
        next: Hash,
        fees: u64,
        work: u64,
        extra_size_bytes: u64,
        target: RollupTarget,
        calldata: Vec<u8>,
        witness: Vec<u8>,
    ) -> Self {
        let witness_len = witness.len() as u64;
        let witness_hash = sha3_256(&witness);
        let mut tx = Self {
            from,
            next,
            fees,
            work,
            size: 0,
            salt: 0,
            target,
            calldata,
            witness,
            witness_len,
            witness_hash,
            auth: RollupAuth::default(),
        };
        tx.size = tx.permanent_wire_bytes().saturating_add(extra_size_bytes);
        tx
    }

    /// Synchronize `witness_len` and `witness_hash` from `self.witness`.
    #[inline]
    pub fn sync_witness_commitment(&mut self) {
        self.witness_len = self.witness.len() as u64;
        self.witness_hash = sha3_256(&self.witness);
    }

    /// Permanent archival wire bytes (counted against `BLOCK_SIZE = 16,384` B/block; excludes raw `witness`).
    #[inline]
    pub fn permanent_wire_bytes(&self) -> u64 {
        ROLLUP_TX_BASE_BYTES
            .saturating_add(self.target.wire_bytes())
            .saturating_add(self.calldata.len() as u64)
    }

    /// 160-byte inner commitment: `from(32) || next(32) || target_hash(32) || calldata_hash(32) || witness_hash(32)`.
    pub fn inner_hash(&self) -> Hash {
        let mut buf = [0u8; 160];
        buf[0..32].copy_from_slice(&self.from);
        buf[32..64].copy_from_slice(&self.next);
        buf[64..96].copy_from_slice(&self.target.hash());
        buf[96..128].copy_from_slice(&sha3_256(&self.calldata));
        buf[128..160].copy_from_slice(&self.witness_hash);
        sha3_256(&buf)
    }

    /// 74-byte prefix of the 82-byte `rollupTxSighashPreimage` before `salt`:
    /// `[0x52, 0x54] || start(8 LE) || level(8 LE) || inner_hash(32) || fees(8 LE) || work(8 LE) || size(8 LE)`.
    pub fn sighash_prefix(&self, start: u64, level: u32) -> [u8; 74] {
        let inner = self.inner_hash();
        let mut pre = [0u8; 74];
        pre[0..2].copy_from_slice(&ROLLUP_TX_SIGHASH_TAG);
        pre[2..10].copy_from_slice(&start.to_le_bytes());
        pre[10..18].copy_from_slice(&(level as u64).to_le_bytes());
        pre[18..50].copy_from_slice(&inner);
        pre[50..58].copy_from_slice(&self.fees.to_le_bytes());
        pre[58..66].copy_from_slice(&self.work.to_le_bytes());
        pre[66..74].copy_from_slice(&self.size.to_le_bytes());
        pre
    }

    /// 82-byte single-block domain-separated `tx_sighash` preimage (`< 136` rate; length-disjoint
    /// from 64B `sponsorPreimage`, 66B `xmss_node_hash`, and `>= 120B` V1 `txPreimage`).
    pub fn sighash_preimage(&self, start: u64, level: u32) -> [u8; 82] {
        let mut buf = [0u8; 82];
        buf[0..74].copy_from_slice(&self.sighash_prefix(start, level));
        buf[74..82].copy_from_slice(&self.salt.to_le_bytes());
        buf
    }

    /// Network-bound `tx_sighash` (`sha3_256(sighash_preimage)`), 100% invariant to witness pruning!
    #[inline]
    pub fn sighash(&self, start: u64, level: u32) -> Hash {
        sha3_256(&self.sighash_preimage(start, level))
    }

    /// Grind `salt` via 8-way SIMD until `hash_sum(sighash) == 4080`, then sign on XMSS-micro `leaf_idx`.
    pub fn sign_with_xmss(
        &mut self,
        start: u64,
        level: u32,
        leaf_idx: u8,
        leaf_secret: Hash,
        siblings: [Hash; ROLLUP_XMSS_DEPTH],
    ) -> Hash {
        assert!((leaf_idx as usize) < ROLLUP_XMSS_LEAVES);
        self.sync_witness_commitment();
        let prefix = self.sighash_prefix(start, level);
        let (salt, digest) = grind_tx_salt(&prefix, &[], self.salt);
        self.salt = salt;
        self.auth = RollupAuth {
            leaf_idx,
            wots_sig: sign_make(leaf_secret, digest),
            siblings,
        };
        digest
    }

    /// Verify `witness` matches `(witness_len, witness_hash)` (when `require_witness` is true) and
    /// `auth` opens `sighash` to `expected_root`.
    pub fn verify_signed(
        &self,
        start: u64,
        level: u32,
        expected_root: Hash,
        require_witness: bool,
    ) -> bool {
        if require_witness
            && (self.witness.len() as u64 != self.witness_len
                || sha3_256(&self.witness) != self.witness_hash)
        {
            return false;
        }
        let digest = self.sighash(start, level);
        self.auth.verify_digest(digest, expected_root)
    }

    /// Push permanent fields (excluding envelope tag and raw `witness`) into `out`.
    pub fn push_permanent(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.from);
        out.extend_from_slice(&self.next);
        out.extend_from_slice(&self.fees.to_le_bytes());
        out.extend_from_slice(&self.work.to_le_bytes());
        out.extend_from_slice(&self.size.to_le_bytes());
        out.extend_from_slice(&self.salt.to_le_bytes());
        self.target.push_bytes(out);
        out.extend_from_slice(&(self.calldata.len() as u64).to_le_bytes());
        out.extend_from_slice(&self.calldata);
        out.extend_from_slice(&self.witness_len.to_le_bytes());
        out.extend_from_slice(&self.witness_hash);
        self.auth.push_bytes(out);
    }

    /// Decode permanent fields of a [`RollupTx`] (`witness` initially empty; populated from block witness section).
    pub fn decode_permanent_from(data: &[u8], pos: &mut usize) -> Option<Self> {
        let from = read_hash(data, pos)?;
        let next = read_hash(data, pos)?;
        let fees = read_u64(data, pos)?;
        let work = read_u64(data, pos)?;
        let size = read_u64(data, pos)?;
        let salt = read_u64(data, pos)?;
        let target = RollupTarget::decode_from(data, pos)?;
        let cd_len_u64 = read_u64(data, pos)?;
        if cd_len_u64 > BLOCK_SIZE {
            return None;
        }
        let cd_len = usize::try_from(cd_len_u64).ok()?;
        let cd_end = pos.checked_add(cd_len).filter(|&e| e <= data.len())?;
        let calldata = data[*pos..cd_end].to_vec();
        *pos = cd_end;
        let witness_len = read_u64(data, pos)?;
        if witness_len > ROLLUP_WITNESS_MAX {
            return None;
        }
        let witness_hash = read_hash(data, pos)?;
        let auth = RollupAuth::decode_from(data, pos)?;
        Some(Self {
            from,
            next,
            fees,
            work,
            size,
            salt,
            target,
            calldata,
            witness: Vec::new(),
            witness_len,
            witness_hash,
            auth,
        })
    }

    /// Encode standalone full `RollupTx` (permanent bytes + raw witness bytes; used in WalletLatch WAL / RPC).
    pub fn encode_full(&self) -> Vec<u8> {
        let cap = (self.permanent_wire_bytes() as usize).saturating_add(self.witness.len());
        let mut out = Vec::with_capacity(cap);
        self.push_permanent(&mut out);
        out.extend_from_slice(&self.witness);
        out
    }

    /// Decode standalone full `RollupTx`, checking `witness.len() == witness_len` and `sha3_256(&witness) == witness_hash`.
    pub fn decode_full_exact(data: &[u8]) -> Option<Self> {
        let mut pos = 0usize;
        let mut tx = Self::decode_permanent_from(data, &mut pos)?;
        let wlen = usize::try_from(tx.witness_len).ok()?;
        if data.len().checked_sub(pos)? != wlen {
            return None;
        }
        let witness = data[pos..].to_vec();
        if sha3_256(&witness) != tx.witness_hash {
            return None;
        }
        tx.witness = witness;
        Some(tx)
    }
}

/// 96-byte detached sponsor inner preimage (`Sponsor.lean` `sponsorInnerPreimage` parity):
/// `tx_sighash(32) || sponsor(32) || sponsor_next(32)`.
#[inline]
pub fn rollup_sponsor_inner_hash(tx_sighash: Hash, sponsor: Hash, sponsor_next: Hash) -> Hash {
    let mut buf = [0u8; 96];
    buf[0..32].copy_from_slice(&tx_sighash);
    buf[32..64].copy_from_slice(&sponsor);
    buf[64..96].copy_from_slice(&sponsor_next);
    sha3_256(&buf)
}

/// 64-byte single-block detached sponsor preimage (`Sponsor.lean` `sponsorPreimage` exact parity):
/// `start(8 LE) || level(8 LE) || sha3_256(inner)(32) || extra_fee(8 LE) || sponsor_salt(8 LE)`.
#[inline]
pub fn rollup_sponsor_preimage(
    start: u64,
    level: u32,
    tx_sighash: Hash,
    sponsor: Hash,
    sponsor_next: Hash,
    extra_fee: u64,
    sponsor_salt: u64,
) -> [u8; 64] {
    let inner = rollup_sponsor_inner_hash(tx_sighash, sponsor, sponsor_next);
    let mut buf = [0u8; 64];
    buf[0..8].copy_from_slice(&start.to_le_bytes());
    buf[8..16].copy_from_slice(&(level as u64).to_le_bytes());
    buf[16..48].copy_from_slice(&inner);
    buf[48..56].copy_from_slice(&extra_fee.to_le_bytes());
    buf[56..64].copy_from_slice(&sponsor_salt.to_le_bytes());
    buf
}

/// `SpecMode::Rollup` block transaction entry: direct [`RollupTx`] OR detached `FeeBump` sponsor envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RollupEnvelope {
    Direct(RollupTx),
    Sponsored {
        tx: RollupTx,
        sponsor: Hash,
        sponsor_next: Hash,
        extra_fee: u64,
        sponsor_salt: u64,
        sponsor_auth: RollupAuth,
    },
}

impl RollupEnvelope {
    #[inline]
    pub fn tx(&self) -> &RollupTx {
        match self {
            RollupEnvelope::Direct(tx) | RollupEnvelope::Sponsored { tx, .. } => tx,
        }
    }

    #[inline]
    pub fn tx_mut(&mut self) -> &mut RollupTx {
        match self {
            RollupEnvelope::Direct(tx) | RollupEnvelope::Sponsored { tx, .. } => tx,
        }
    }

    /// Permanent wire bytes of this envelope (includes 1-byte envelope tag; excludes raw `witness`).
    #[inline]
    pub fn permanent_wire_bytes(&self) -> u64 {
        match self {
            RollupEnvelope::Direct(tx) => tx.permanent_wire_bytes(),
            RollupEnvelope::Sponsored { tx, .. } => tx
                .permanent_wire_bytes()
                .saturating_add(ROLLUP_SPONSOR_OVERHEAD_BYTES),
        }
    }

    /// Block size budget consumed by this envelope (`tx.size` for Direct; `tx.size + 1201` for Sponsored).
    #[inline]
    pub fn budget_size(&self) -> u64 {
        match self {
            RollupEnvelope::Direct(tx) => tx.size,
            RollupEnvelope::Sponsored { tx, .. } => {
                tx.size.saturating_add(ROLLUP_SPONSOR_OVERHEAD_BYTES)
            }
        }
    }

    /// Combined miner fee paid by this envelope (`tx.fees` or checked `tx.fees + extra_fee`).
    #[inline]
    pub fn total_fee(&self) -> Option<u64> {
        match self {
            RollupEnvelope::Direct(tx) => Some(tx.fees),
            RollupEnvelope::Sponsored { tx, extra_fee, .. } => tx.fees.checked_add(*extra_fee),
        }
    }

    /// Construct and XMSS-micro sign a detached `FeeBump` wrapping an immutable signed `RollupTx`.
    #[allow(clippy::too_many_arguments)]
    pub fn new_sponsored(
        tx: RollupTx,
        sponsor: Hash,
        sponsor_next: Hash,
        extra_fee: u64,
        start: u64,
        level: u32,
        sponsor_leaf_idx: u8,
        sponsor_leaf_secret: Hash,
        sponsor_siblings: [Hash; ROLLUP_XMSS_DEPTH],
    ) -> Self {
        assert!((sponsor_leaf_idx as usize) < ROLLUP_XMSS_LEAVES);
        let tx_sighash = tx.sighash(start, level);
        let inner = rollup_sponsor_inner_hash(tx_sighash, sponsor, sponsor_next);
        let mut prefix = [0u8; 56];
        prefix[0..8].copy_from_slice(&start.to_le_bytes());
        prefix[8..16].copy_from_slice(&(level as u64).to_le_bytes());
        prefix[16..48].copy_from_slice(&inner);
        prefix[48..56].copy_from_slice(&extra_fee.to_le_bytes());
        let (sponsor_salt, digest) = grind_tx_salt(&prefix, &[], 0);
        let sponsor_auth = RollupAuth {
            leaf_idx: sponsor_leaf_idx,
            wots_sig: sign_make(sponsor_leaf_secret, digest),
            siblings: sponsor_siblings,
        };
        RollupEnvelope::Sponsored {
            tx,
            sponsor,
            sponsor_next,
            extra_fee,
            sponsor_salt,
            sponsor_auth,
        }
    }

    /// Compute the 64-byte `FeeBump` sponsor digest (returns `None` for `Direct`).
    pub fn sponsor_digest(&self, start: u64, level: u32) -> Option<Hash> {
        match self {
            RollupEnvelope::Direct(_) => None,
            RollupEnvelope::Sponsored {
                tx,
                sponsor,
                sponsor_next,
                extra_fee,
                sponsor_salt,
                ..
            } => {
                let tx_sighash = tx.sighash(start, level);
                let pre = rollup_sponsor_preimage(
                    start,
                    level,
                    tx_sighash,
                    *sponsor,
                    *sponsor_next,
                    *extra_fee,
                    *sponsor_salt,
                );
                Some(sha3_256(&pre))
            }
        }
    }

    /// Push permanent envelope bytes (tag + permanent tx + optional sponsor trailer).
    pub fn push_permanent(&self, out: &mut Vec<u8>) {
        match self {
            RollupEnvelope::Direct(tx) => {
                out.push(0x00);
                tx.push_permanent(out);
            }
            RollupEnvelope::Sponsored {
                tx,
                sponsor,
                sponsor_next,
                extra_fee,
                sponsor_salt,
                sponsor_auth,
            } => {
                out.push(0x01);
                tx.push_permanent(out);
                out.extend_from_slice(sponsor);
                out.extend_from_slice(sponsor_next);
                out.extend_from_slice(&extra_fee.to_le_bytes());
                out.extend_from_slice(&sponsor_salt.to_le_bytes());
                sponsor_auth.push_bytes(out);
            }
        }
    }

    pub fn decode_permanent_from(data: &[u8], pos: &mut usize) -> Option<Self> {
        match read_u8(data, pos)? {
            0x00 => Some(RollupEnvelope::Direct(RollupTx::decode_permanent_from(
                data, pos,
            )?)),
            0x01 => {
                let tx = RollupTx::decode_permanent_from(data, pos)?;
                let sponsor = read_hash(data, pos)?;
                let sponsor_next = read_hash(data, pos)?;
                let extra_fee = read_u64(data, pos)?;
                let sponsor_salt = read_u64(data, pos)?;
                let sponsor_auth = RollupAuth::decode_from(data, pos)?;
                Some(RollupEnvelope::Sponsored {
                    tx,
                    sponsor,
                    sponsor_next,
                    extra_fee,
                    sponsor_salt,
                    sponsor_auth,
                })
            }
            _ => None,
        }
    }

    /// Deterministic permanent hash of this envelope (invariant to witness pruning).
    pub fn permanent_hash(&self) -> Hash {
        let mut buf = Vec::with_capacity(self.permanent_wire_bytes() as usize);
        self.push_permanent(&mut buf);
        sha3_256(&buf)
    }

    /// Encode full standalone [`RollupEnvelope`] (`permanent_bytes || raw_witness_bytes`) for
    /// P2P gossip and HTTP `POST /tx` submission.
    pub fn encode_full(&self) -> Vec<u8> {
        let cap = (self.permanent_wire_bytes() as usize).saturating_add(self.tx().witness.len());
        let mut out = Vec::with_capacity(cap);
        self.push_permanent(&mut out);
        out.extend_from_slice(&self.tx().witness);
        out
    }

    /// Decode full standalone [`RollupEnvelope`] (`permanent_bytes || raw_witness_bytes`),
    /// checking exact witness length and `sha3_256(&witness) == witness_hash`.
    pub fn decode_full_exact(data: &[u8]) -> Option<(Self, Hash)> {
        let mut pos = 0usize;
        let mut env = Self::decode_permanent_from(data, &mut pos)?;
        let perm_hash = sha3_256(&data[..pos]);
        let wlen = usize::try_from(env.tx().witness_len).ok()?;
        if data.len().checked_sub(pos)? != wlen {
            return None;
        }
        let witness = &data[pos..];
        if sha3_256(witness) != env.tx().witness_hash {
            return None;
        }
        env.tx_mut().witness = witness.to_vec();
        Some((env, perm_hash))
    }
}

/// Strictly injective binary Merkle root over per-transaction `witness_hash` commitments:
/// - Empty list: `sha3_256([0x57, 0x00])`
/// - Non-empty list `[h_0..h_{n-1}]`: pad to `next_power_of_two(n)` with `sha3_256([0x57, 0x50])`,
///   hash real leaf `i` as `sha3_256([0x57, 0x4C] || u64_le(i) || h_i)` (42 B),
///   fold internal nodes as `sha3_256([0x57, 0x4E] || left || right)` (66 B).
pub fn witness_root(witness_hashes: &[Hash]) -> Hash {
    if witness_hashes.is_empty() {
        return sha3_256(&[0x57, 0x00]);
    }
    let n = witness_hashes.len();
    let m = n.next_power_of_two();
    let pad_leaf = sha3_256(&[0x57, 0x50]);
    let mut level = Vec::with_capacity(m);
    for (i, wh) in witness_hashes.iter().enumerate() {
        let mut leaf = [0u8; 42];
        leaf[0] = 0x57;
        leaf[1] = 0x4C;
        leaf[2..10].copy_from_slice(&(i as u64).to_le_bytes());
        leaf[10..42].copy_from_slice(wh);
        level.push(sha3_256(&leaf));
    }
    while level.len() < m {
        level.push(pad_leaf);
    }
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks_exact(2) {
            let mut node = [0u8; 66];
            node[0] = 0x57;
            node[1] = 0x4E;
            node[2..34].copy_from_slice(&pair[0]);
            node[34..66].copy_from_slice(&pair[1]);
            next.push(sha3_256(&node));
        }
        level = next;
    }
    level[0]
}

/// 208-byte `SpecMode::Rollup` block header committing lagged `parent_state_root` (`h - 1`),
/// `effects_root`, and `witness_root` (all invariant to witness pruning after finality).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RollupHead {
    pub prev: Hash,
    pub time: u64,
    pub nonc: u64,
    pub mine: Hash,
    pub pack: Hash,
    pub parent_state_root: Hash,
    pub effects_root: Hash,
    pub witness_root: Hash,
}

impl RollupHead {
    pub fn encode(&self) -> [u8; ROLLUP_HEAD_BYTES] {
        let mut out = [0u8; ROLLUP_HEAD_BYTES];
        out[0..32].copy_from_slice(&self.prev);
        out[32..40].copy_from_slice(&self.time.to_le_bytes());
        out[40..48].copy_from_slice(&self.nonc.to_le_bytes());
        out[48..80].copy_from_slice(&self.mine);
        out[80..112].copy_from_slice(&self.pack);
        out[112..144].copy_from_slice(&self.parent_state_root);
        out[144..176].copy_from_slice(&self.effects_root);
        out[176..208].copy_from_slice(&self.witness_root);
        out
    }

    pub fn decode(data: &[u8]) -> Option<Self> {
        if data.len() != ROLLUP_HEAD_BYTES {
            return None;
        }
        let mut pos = 0usize;
        let prev = read_hash(data, &mut pos)?;
        let time = read_u64(data, &mut pos)?;
        let nonc = read_u64(data, &mut pos)?;
        let mine = read_hash(data, &mut pos)?;
        let pack = read_hash(data, &mut pos)?;
        let parent_state_root = read_hash(data, &mut pos)?;
        let effects_root = read_hash(data, &mut pos)?;
        let witness_root = read_hash(data, &mut pos)?;
        Some(Self {
            prev,
            time,
            nonc,
            mine,
            pack,
            parent_state_root,
            effects_root,
            witness_root,
        })
    }

    /// Zero-allocation header extraction directly from raw [`RollupBlock`] bytes (pruned or full).
    pub fn from_raw_block(raw: &[u8]) -> Option<Self> {
        if raw.len() < ROLLUP_BLOCK_PREFIX_BYTES || raw[0..4] != ROLLUP_BLOCK_MAGIC {
            return None;
        }
        let flags = raw[180];
        if flags != 0 && flags != 1 {
            return None;
        }
        let perm_len_u64 = u64::from_le_bytes(raw[181..189].try_into().ok()?);
        if perm_len_u64 < 8 || perm_len_u64 > 8 + BLOCK_SIZE {
            return None;
        }
        let perm_len = usize::try_from(perm_len_u64).ok()?;
        let perm_end = ROLLUP_BLOCK_PREFIX_BYTES
            .checked_add(perm_len)
            .filter(|&e| e <= raw.len())?;
        let witness_rem = raw.len() - perm_end;
        if flags == 0 {
            if witness_rem != 0 {
                return None;
            }
        } else if (witness_rem as u64) > ROLLUP_WITNESS_MAX {
            return None;
        }
        let mut pos = 4usize;
        let prev = read_hash(raw, &mut pos)?;
        let time = read_u64(raw, &mut pos)?;
        let nonc = read_u64(raw, &mut pos)?;
        let mine = read_hash(raw, &mut pos)?;
        let parent_state_root = read_hash(raw, &mut pos)?;
        let effects_root = read_hash(raw, &mut pos)?;
        let witness_root = read_hash(raw, &mut pos)?;
        let pack = sha3_256(&raw[ROLLUP_BLOCK_PREFIX_BYTES..perm_end]);
        Some(Self {
            prev,
            time,
            nonc,
            mine,
            pack,
            parent_state_root,
            effects_root,
            witness_root,
        })
    }

    /// `H(prev 32 | time 8 | mine 32 | pack 32 | parent_state_root 32 | effects_root 32 | witness_root 32)` (`200` B).
    pub fn core_hash(&self) -> Hash {
        let mut seed = [0u8; ROLLUP_HEAD_BYTES - 8];
        seed[0..32].copy_from_slice(&self.prev);
        seed[32..40].copy_from_slice(&self.time.to_le_bytes());
        seed[40..72].copy_from_slice(&self.mine);
        seed[72..104].copy_from_slice(&self.pack);
        seed[104..136].copy_from_slice(&self.parent_state_root);
        seed[136..168].copy_from_slice(&self.effects_root);
        seed[168..200].copy_from_slice(&self.witness_root);
        sha3_256(&seed)
    }

    /// `H(core_hash | nonc)` (40 bytes), identical PoW structure to V1 [`Head::hash`].
    #[inline]
    pub fn hash(&self) -> Hash {
        hash_with(self.core_hash(), self.nonc)
    }

    /// Project the base 112-byte fields into a V1 [`Head`] for shared fork-choice link indexing.
    #[inline]
    pub fn to_base_head(&self) -> Head {
        Head {
            prev: self.prev,
            time: self.time,
            nonc: self.nonc,
            mine: self.mine,
            pack: self.pack,
        }
    }
}

/// Full (or witness-pruned) `SpecMode::Rollup` wire block with segregated permanent & witness sections.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RollupBlock {
    pub prev: Hash,
    pub time: u64,
    pub nonc: u64,
    pub mine: Hash,
    pub parent_state_root: Hash,
    pub effects_root: Hash,
    pub witness_root: Hash,
    pub envelopes: Vec<RollupEnvelope>,
    pub witnesses_pruned: bool,
}

impl RollupBlock {
    /// Compute the canonical `witness_root` from `self.envelopes`.
    pub fn computed_witness_root(&self) -> Hash {
        let hashes: Vec<Hash> = self.envelopes.iter().map(|e| e.tx().witness_hash).collect();
        witness_root(&hashes)
    }

    /// Encode the permanent section (`count(8) || permanent_envelopes`).
    pub fn encode_permanent_section(&self) -> Vec<u8> {
        let mut perm = Vec::with_capacity(8 + self.envelopes.len() * 1400);
        perm.extend_from_slice(&(self.envelopes.len() as u64).to_le_bytes());
        for env in &self.envelopes {
            env.push_permanent(&mut perm);
        }
        perm
    }

    /// Encode full wire block (including segregated witness blobs unless `self.witnesses_pruned`).
    pub fn encode(&self) -> Vec<u8> {
        let perm = self.encode_permanent_section();
        let witness_total: usize = if self.witnesses_pruned {
            0
        } else {
            self.envelopes.iter().map(|e| e.tx().witness.len()).sum()
        };
        let mut out =
            Vec::with_capacity(ROLLUP_BLOCK_PREFIX_BYTES + perm.len() + witness_total);
        out.extend_from_slice(&ROLLUP_BLOCK_MAGIC);
        out.extend_from_slice(&self.prev);
        out.extend_from_slice(&self.time.to_le_bytes());
        out.extend_from_slice(&self.nonc.to_le_bytes());
        out.extend_from_slice(&self.mine);
        out.extend_from_slice(&self.parent_state_root);
        out.extend_from_slice(&self.effects_root);
        out.extend_from_slice(&self.witness_root);
        out.push(if self.witnesses_pruned { 0 } else { 1 });
        out.extend_from_slice(&(perm.len() as u64).to_le_bytes());
        out.extend_from_slice(&perm);
        if !self.witnesses_pruned {
            for env in &self.envelopes {
                out.extend_from_slice(&env.tx().witness);
            }
        }
        out
    }

    /// Strip raw witness bytes from a raw serialized [`RollupBlock`], preserving `RollupHead`,
    /// `pack`, `witness_root`, and PoW `hash()` 100% unchanged! Returns `(pruned_bytes, bytes_reclaimed)`.
    pub fn strip_witnesses_raw(raw: &[u8]) -> Option<(Vec<u8>, u64)> {
        let _head = RollupHead::from_raw_block(raw)?;
        let perm_len = usize::try_from(u64::from_le_bytes(raw[181..189].try_into().ok()?)).ok()?;
        let perm_end = ROLLUP_BLOCK_PREFIX_BYTES.checked_add(perm_len)?;
        if perm_end > raw.len() {
            return None;
        }
        let reclaimed = (raw.len() - perm_end) as u64;
        if reclaimed == 0 && raw[180] == 1 && Self::decode(raw).is_some() {
            // Empty / 0-witness block (`P2-2.1`): keep `flags = 1` so it remains directly executable!
            return Some((raw.to_vec(), 0));
        }
        let mut out = raw[..perm_end].to_vec();
        out[180] = 0; // mark witnesses_pruned = true
        debug_assert_eq!(RollupHead::from_raw_block(&out), Some(_head));
        Some((out, reclaimed))
    }

    /// Decode a full OR witness-pruned [`RollupBlock`], validating permanent size `<= BLOCK_SIZE`,
    /// work `<= BLOCK_WORK`, witness size `<= ROLLUP_WITNESS_MAX`, `witness_root`, and (when
    /// unpruned) exact `sha3_256(&witness) == witness_hash` for every transaction.
    pub fn decode(data: &[u8]) -> Option<Self> {
        let head = RollupHead::from_raw_block(data)?;
        let flags = data[180];
        let witnesses_pruned = flags == 0;
        let perm_len =
            usize::try_from(u64::from_le_bytes(data[181..189].try_into().ok()?)).ok()?;
        let perm_end = ROLLUP_BLOCK_PREFIX_BYTES.checked_add(perm_len)?;
        let perm = &data[ROLLUP_BLOCK_PREFIX_BYTES..perm_end];
        let mut pos = 0usize;
        let count_u64 = read_u64(perm, &mut pos)?;
        if count_u64 > BLOCK_SIZE / ROLLUP_TX_BASE_BYTES {
            return None;
        }
        let count = usize::try_from(count_u64).ok()?;
        let max_by_rem = perm.len().checked_sub(pos)? / (ROLLUP_TX_BASE_BYTES as usize);
        if count > max_by_rem {
            return None;
        }
        let mut envelopes = Vec::with_capacity(count);
        let mut sum_work = 0u64;
        let mut sum_size = 0u64;
        let mut sum_witness = 0u64;
        let mut whs = Vec::with_capacity(count);
        for _ in 0..count {
            let env = RollupEnvelope::decode_permanent_from(perm, &mut pos)?;
            let tx = env.tx();
            let env_size = env.budget_size();
            if tx.work > BLOCK_WORK
                || tx.size < tx.permanent_wire_bytes()
                || env_size > BLOCK_SIZE
                || tx.witness_len > ROLLUP_WITNESS_MAX
            {
                return None;
            }
            if env.total_fee().is_none() {
                return None;
            }
            sum_work = sum_work.checked_add(tx.work)?;
            sum_size = sum_size.checked_add(env_size)?;
            sum_witness = sum_witness.checked_add(tx.witness_len)?;
            whs.push(tx.witness_hash);
            envelopes.push(env);
        }
        if pos != perm.len()
            || sum_work > BLOCK_WORK
            || sum_size > BLOCK_SIZE
            || sum_witness > ROLLUP_WITNESS_MAX
        {
            return None;
        }
        if witness_root(&whs) != head.witness_root {
            return None;
        }
        if !witnesses_pruned {
            let mut wpos = perm_end;
            for env in &mut envelopes {
                let tx = env.tx_mut();
                let wlen = usize::try_from(tx.witness_len).ok()?;
                let wend = wpos.checked_add(wlen).filter(|&e| e <= data.len())?;
                let wbytes = &data[wpos..wend];
                if sha3_256(wbytes) != tx.witness_hash {
                    return None;
                }
                tx.witness = wbytes.to_vec();
                wpos = wend;
            }
            if wpos != data.len() {
                return None;
            }
        }
        Some(Self {
            prev: head.prev,
            time: head.time,
            nonc: head.nonc,
            mine: head.mine,
            parent_state_root: head.parent_state_root,
            effects_root: head.effects_root,
            witness_root: head.witness_root,
            envelopes,
            witnesses_pruned,
        })
    }

    /// Extract the 208-byte [`RollupHead`], invariant to witness pruning.
    pub fn head(&self) -> RollupHead {
        let perm = self.encode_permanent_section();
        RollupHead {
            prev: self.prev,
            time: self.time,
            nonc: self.nonc,
            mine: self.mine,
            pack: sha3_256(&perm),
            parent_state_root: self.parent_state_root,
            effects_root: self.effects_root,
            witness_root: self.witness_root,
        }
    }

    pub fn core_hash(&self) -> Hash {
        self.head().core_hash()
    }

    pub fn hash(&self) -> Hash {
        self.head().hash()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adversarial_overflow_lengths_never_panic_across_wire_decoders() {
        let adversarial_lengths: [u64; 8] = [
            u64::MAX,
            u64::MAX - 7,
            u64::MAX - 8,
            u64::MAX - 1023,
            u64::MAX - 1024,
            u64::MAX - 1128,
            (usize::MAX - 4) as u64,
            (usize::MAX / 2) as u64,
        ];

        // 1. NetMsg::Blocks (`b'a'`) with wrapping 64-bit length prefixes
        for &bad_len in &adversarial_lengths {
            let mut payload = Vec::with_capacity(24);
            payload.extend_from_slice(&bad_len.to_le_bytes());
            assert!(
                NetMsg::decode_payload(b'a', &payload).is_none(),
                "NetMsg::Blocks must reject 8-byte payload with len={bad_len:#x}"
            );
            payload.extend_from_slice(&[0xAAu8; 16]);
            assert!(
                NetMsg::decode_payload(b'a', &payload).is_none(),
                "NetMsg::Blocks must reject 24-byte payload with len={bad_len:#x}"
            );

            // Also test through single-packet PeerReassembler (`count == 1`, pre-handshake path!)
            let mut pkt = vec![b'a', 1, 0, 0, 0, 0, 1];
            pkt.extend_from_slice(&bad_len.to_le_bytes());
            let mut reasm = PeerReassembler::new();
            let (kind, assembled) = reasm.ingest(&pkt, false).expect("single packet reassembles");
            assert!(NetMsg::decode_payload(kind, &assembled).is_none());
        }

        // 2. Tx::decode_from / Tx::decode_exact with adversarial `body_len` and near-MAX `pos`
        for &bad_body_len in &adversarial_lengths {
            let mut raw = Vec::with_capacity(1200);
            raw.extend_from_slice(&[0x11u8; 32]); // from
            raw.extend_from_slice(&[0x22u8; 32]); // next
            raw.extend_from_slice(&0u64.to_le_bytes()); // fees
            raw.extend_from_slice(&0u64.to_le_bytes()); // work
            raw.extend_from_slice(&TX_BYTES.to_le_bytes()); // size
            raw.extend_from_slice(&0u64.to_le_bytes()); // salt
            raw.extend_from_slice(&bad_body_len.to_le_bytes()); // body_len
            raw.extend_from_slice(&[0x33u8; 1024]); // sign-sized tail
            assert!(
                Tx::decode_exact(&raw).is_none(),
                "Tx::decode_exact must reject body_len={bad_body_len:#x}"
            );
            let mut pos = 0usize;
            assert!(Tx::decode_from(&raw, &mut pos).is_none());
        }

        for near_max_pos in [usize::MAX, usize::MAX - 1, usize::MAX - 7, usize::MAX - 31] {
            let mut p1 = near_max_pos;
            assert!(read_u64(&[0u8; 64], &mut p1).is_none());
            let mut p2 = near_max_pos;
            assert!(read_hash(&[0u8; 64], &mut p2).is_none());
            let mut p3 = near_max_pos;
            assert!(Tx::decode_from(&[0u8; 1200], &mut p3).is_none());
        }

        // 3. Block::decode with huge `tx_count` (`u64::MAX`, `usize::MAX`, and count > remaining bytes)
        for &bad_count in &[
            u64::MAX,
            u64::MAX - 7,
            (usize::MAX - 4) as u64,
            1_000_000u64,
            14u64, // <= BLOCK_SIZE / TX_BYTES (14), yet data has 0 tx bytes!
            1u64,  // claims 1 tx in an 88-byte empty block!
        ] {
            let mut blk_bytes = Vec::with_capacity(88);
            blk_bytes.extend_from_slice(&[0u8; 32]); // prev
            blk_bytes.extend_from_slice(&0u64.to_le_bytes()); // time
            blk_bytes.extend_from_slice(&0u64.to_le_bytes()); // nonc
            blk_bytes.extend_from_slice(&[0u8; 32]); // mine
            blk_bytes.extend_from_slice(&bad_count.to_le_bytes()); // count
            assert_eq!(blk_bytes.len(), BLOCK_BYTES as usize);
            assert!(
                Block::decode(&blk_bytes).is_none(),
                "Block::decode must reject count={bad_count:#x} on 88-byte buffer without panic"
            );
        }

        // 4. Block::decode where single Tx has overflowing `body_len` inside valid-sized block buffer
        for &bad_body_len in &adversarial_lengths {
            let mut blk_bytes = Vec::with_capacity(88 + 1128);
            blk_bytes.extend_from_slice(&[0u8; 32]); // prev
            blk_bytes.extend_from_slice(&0u64.to_le_bytes()); // time
            blk_bytes.extend_from_slice(&0u64.to_le_bytes()); // nonc
            blk_bytes.extend_from_slice(&[0u8; 32]); // mine
            blk_bytes.extend_from_slice(&1u64.to_le_bytes()); // count = 1
            blk_bytes.extend_from_slice(&[0x11u8; 64]); // from + next
            blk_bytes.extend_from_slice(&[0u8; 32]); // fees, work, size, salt
            blk_bytes.extend_from_slice(&bad_body_len.to_le_bytes());
            blk_bytes.extend_from_slice(&[0u8; 1024]);
            assert!(Block::decode(&blk_bytes).is_none());
        }

        // 5. NetMsg `b'n'`, `b'g'`, `b'd'` truncated / unaligned buffers
        for kind in [b'n', b'g', b'd', b'h', b'p'] {
            for len in [0usize, 1, 7, 8, 9, 31, 33, 47, 49, 111, 113] {
                let buf = vec![0u8; len];
                let _ = NetMsg::decode_payload(kind, &buf);
            }
        }
    }
}
