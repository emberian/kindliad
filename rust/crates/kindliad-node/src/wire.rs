//! Exact wire codecs for Kindelia `Tx`, `Block`, `Head`, and `SPEC.md` section 10 UDP packets.

use kindliad_sha3::{
    grind_tx_salt, hash_from, hash_sum, hash_with, keccak_f1600_scalar, sha3_256, sign_make,
    sign_open, Hash, Sign, SHA3_256_RATE, SIGN_SUM,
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

/// UDP packet constants (`SPEC.md` section 10).
pub const PACKET_MAX: usize = 1024;
pub const CHUNK_MAX: usize = PACKET_MAX - 7; // 1017
pub const MAX_PACKET_COUNT: usize = 32;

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
        }
    }

    /// Whether this message carries PoW/header/block sync work vs unproved Tx gossip.
    #[inline]
    pub fn is_tx_gossip(&self) -> bool {
        matches!(self, NetMsg::Tx { .. })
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
            NetMsg::Blocks { blocks } => {
                for b in blocks {
                    out.extend_from_slice(&(b.len() as u64).to_le_bytes());
                    out.extend_from_slice(b);
                }
            }
            NetMsg::Block { raw } | NetMsg::Tx { raw } => out.extend_from_slice(raw),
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
            _ => Self::decode_payload(kind, &data),
        }
    }

    pub fn decode_payload(kind: u8, data: &[u8]) -> Option<Self> {
        let mut pos = 0usize;
        match kind {
            b'h' => {
                if data.len() != 48 {
                    return None;
                }
                Some(NetMsg::Hello {
                    start: read_u64(data, &mut pos)?,
                    level: read_u64(data, &mut pos)?,
                    mine: read_u64(data, &mut pos)?,
                    yours: read_u64(data, &mut pos)?,
                    ask: read_u64(data, &mut pos)?,
                    who: read_u64(data, &mut pos)?,
                })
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
            _ => None,
        }
    }

    /// Fragment into `<= 1,024`-byte UDP packets (`kind 1 | name 4 | index 1 | count 1 | chunk`).
    pub fn to_packets(&self, msg_name: u32) -> Option<Vec<Vec<u8>>> {
        let payload = self.encode_payload();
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
            pkt.push(self.kind());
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
/// `17` for `<= 16,472`-byte `Block` / `Tx`, `32` for `Blocks` / `Next` / `Heads`, `0` unknown).
#[inline]
pub const fn max_fragments_for_kind(kind: u8) -> usize {
    match kind {
        b'h' | b'p' | b'g' => 1,
        b'b' | b't' => 17,
        b'a' | b'n' | b'd' => MAX_PACKET_COUNT,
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
pub struct PeerReassembler {
    slots: [ReassemblySlot; 8],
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
            seq: 0,
        }
    }

    /// Total heap bytes currently allocated across all reassembly slot buffers (`0` when idle).
    pub fn allocated_bytes(&self) -> usize {
        self.slots.iter().map(ReassemblySlot::allocated_bytes).sum()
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
