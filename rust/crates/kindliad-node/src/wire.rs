//! Exact wire codecs for Kindelia `Tx`, `Block`, `Head`, and `SPEC.md` section 10 UDP packets.

use kindliad_sha3::{
    grind_tx_salt, hash_sum, hash_with, sha3_256, sign_make, sign_open, Hash, Sign, SIGN_SUM,
};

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
        let mut out = Vec::with_capacity(self.wire_bytes() as usize);
        self.push_head(&mut out);
        out.extend_from_slice(&self.sign);
        out
    }

    /// Decode a transaction from a reader slice, advancing `pos`.
    pub fn decode_from(data: &[u8], pos: &mut usize) -> Option<(Self, Hash)> {
        let start = *pos;
        let from = read_hash(data, pos)?;
        let next = read_hash(data, pos)?;
        let fees = read_u64(data, pos)?;
        let work = read_u64(data, pos)?;
        let size = read_u64(data, pos)?;
        let salt = read_u64(data, pos)?;
        let body_len = read_u64(data, pos)? as usize;
        if *pos + body_len + 1024 > data.len() {
            return None;
        }
        let body = data[*pos..*pos + body_len].to_vec();
        *pos += body_len;
        let mut sign = [0u8; 1024];
        sign.copy_from_slice(&data[*pos..*pos + 1024]);
        *pos += 1024;
        let hash = sha3_256(&data[start..*pos]);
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

    pub fn decode_exact(data: &[u8]) -> Option<(Self, Hash)> {
        let mut pos = 0;
        let res = Self::decode_from(data, &mut pos)?;
        if pos == data.len() {
            Some(res)
        } else {
            None
        }
    }

    /// Transaction name: `H(wire_bytes)`.
    pub fn hash(&self) -> Hash {
        sha3_256(&self.encode())
    }

    /// Network-bound signing digest: `H(start 8 | level 8 | head_before_sign)`.
    pub fn digest(&self, start: u64, level: u32) -> Hash {
        let mut buf = Vec::with_capacity(16 + 104 + self.body.len());
        buf.extend_from_slice(&start.to_le_bytes());
        buf.extend_from_slice(&(level as u64).to_le_bytes());
        self.push_head(&mut buf);
        sha3_256(&buf)
    }

    /// Grind `salt` (8-way SIMD) until `hash_sum(digest) == 4080`, then sign with `secret` (32-chain SIMD).
    pub fn sign_with(&mut self, start: u64, level: u32, secret: Hash) -> Hash {
        let mut prefix = Vec::with_capacity(104);
        prefix.extend_from_slice(&start.to_le_bytes());
        prefix.extend_from_slice(&(level as u64).to_le_bytes());
        prefix.extend_from_slice(&self.from);
        prefix.extend_from_slice(&self.next);
        prefix.extend_from_slice(&self.fees.to_le_bytes());
        prefix.extend_from_slice(&self.work.to_le_bytes());
        prefix.extend_from_slice(&self.size.to_le_bytes());
        debug_assert_eq!(prefix.len(), 104);

        let mut suffix = Vec::with_capacity(8 + self.body.len());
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
        let time = u64::from_le_bytes(data[32..40].try_into().unwrap());
        let nonc = u64::from_le_bytes(data[40..48].try_into().unwrap());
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
        let mut out = Vec::with_capacity(BLOCK_BYTES as usize + self.txns.len() * 1200);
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

    /// Decode and validate structural limits (matching `block.c` `block_read`).
    pub fn decode(data: &[u8]) -> Option<Self> {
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
        let mut txns = Vec::with_capacity(count as usize);
        let mut sum_work = 0u64;
        let mut sum_size = 0u64;
        for _ in 0..count {
            let (tx, _) = Tx::decode_from(data, &mut pos)?;
            if tx.work > BLOCK_WORK || tx.size > BLOCK_SIZE {
                return None;
            }
            sum_work = sum_work.checked_add(tx.work)?;
            sum_size = sum_size.checked_add(tx.size)?;
            txns.push(tx);
        }
        if pos != data.len() || sum_work > BLOCK_WORK || sum_size > BLOCK_SIZE {
            return None;
        }
        Some(Self {
            prev,
            time,
            nonc,
            mine,
            txns,
        })
    }

    /// Extract the 112-byte `Head` (`pack = H(count 8 | txns)`).
    pub fn head(&self) -> Head {
        let raw = self.encode();
        let pack = sha3_256(&raw[80..]);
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

    pub fn encode_payload(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            NetMsg::Hello {
                start,
                level,
                mine,
                yours,
                ask,
                who,
            } => {
                out.extend_from_slice(&start.to_le_bytes());
                out.extend_from_slice(&level.to_le_bytes());
                out.extend_from_slice(&mine.to_le_bytes());
                out.extend_from_slice(&yours.to_le_bytes());
                out.extend_from_slice(&ask.to_le_bytes());
                out.extend_from_slice(&who.to_le_bytes());
            }
            NetMsg::Tip { hash } => out.extend_from_slice(hash),
            NetMsg::Next { yours, hashes } | NetMsg::Get { yours, hashes } => {
                out.extend_from_slice(&yours.to_le_bytes());
                for h in hashes {
                    out.extend_from_slice(h);
                }
            }
            NetMsg::Heads { heads } => {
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
        out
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
                if (data.len() - pos) % 32 != 0 {
                    return None;
                }
                let mut hashes = Vec::new();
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
                let mut heads = Vec::with_capacity(data.len() / HEAD_BYTES);
                for chunk in data.chunks_exact(HEAD_BYTES) {
                    heads.push(Head::decode(chunk)?);
                }
                Some(NetMsg::Heads { heads })
            }
            b'a' => {
                let mut blocks = Vec::new();
                while pos < data.len() {
                    let len = read_u64(data, &mut pos)? as usize;
                    if pos + len > data.len() {
                        return None;
                    }
                    blocks.push(data[pos..pos + len].to_vec());
                    pos += len;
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
            let from = i * CHUNK_MAX;
            let end = (from + CHUNK_MAX).min(payload.len());
            let mut pkt = Vec::with_capacity(7 + (end - from));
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

/// Per-peer 8-slot LRU out-of-order UDP message reassembler (`SPEC.md` section 10 & `net.c`).
#[derive(Clone, Debug)]
struct ReassemblySlot {
    name: u32,
    count: u8,
    have_mask: u32,
    last_len: usize,
    seen_seq: u64,
    data: Vec<u8>,
}

impl Default for ReassemblySlot {
    fn default() -> Self {
        Self {
            name: 0,
            count: 0,
            have_mask: 0,
            last_len: 0,
            seen_seq: 0,
            data: Vec::new(),
        }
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
        Self {
            slots: core::array::from_fn(|_| ReassemblySlot::default()),
            seq: 0,
        }
    }

    /// Total heap bytes currently allocated across all reassembly slot buffers (`0` when idle).
    pub fn allocated_bytes(&self) -> usize {
        self.slots.iter().map(|s| s.data.capacity()).sum()
    }

    /// Feed one raw UDP datagram (`<= 1,024` bytes). Returns `Some((kind, payload))` when a
    /// complete message is reassembled. Multi-packet messages require `peer_known == true`.
    pub fn ingest(&mut self, pkt: &[u8], peer_known: bool) -> Option<(u8, Vec<u8>)> {
        if pkt.len() < 7 || pkt.len() > PACKET_MAX {
            return None;
        }
        let kind = pkt[0];
        let name = u32::from_le_bytes(pkt[1..5].try_into().unwrap());
        let index = pkt[5];
        let count = pkt[6];
        if count == 0 || (count as usize) > MAX_PACKET_COUNT || index >= count {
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
        if !found || slot.count != count {
            slot.name = name;
            slot.count = count;
            slot.have_mask = 0;
            slot.last_len = 0;
        }
        let needed = (count as usize) * CHUNK_MAX;
        if slot.data.len() < needed {
            slot.data.resize(needed, 0);
        }
        self.seq += 1;
        slot.seen_seq = self.seq;
        slot.have_mask |= 1u32 << (index as u32);
        let off = (index as usize) * CHUNK_MAX;
        slot.data[off..off + chunk.len()].copy_from_slice(chunk);
        if index + 1 == count {
            slot.last_len = chunk.len();
        }
        let full_mask = ((1u64 << (count as u32)) - 1) as u32;
        if slot.have_mask == full_mask {
            let total_len = ((count as usize) - 1) * CHUNK_MAX + slot.last_len;
            let out = slot.data[..total_len].to_vec();
            slot.count = 0;
            slot.seen_seq = 0;
            slot.data = Vec::new();
            Some((kind, out))
        } else {
            None
        }
    }
}

#[inline]
fn read_u64(data: &[u8], pos: &mut usize) -> Option<u64> {
    if *pos + 8 > data.len() {
        return None;
    }
    let v = u64::from_le_bytes(data[*pos..*pos + 8].try_into().unwrap());
    *pos += 8;
    Some(v)
}

#[inline]
fn read_hash(data: &[u8], pos: &mut usize) -> Option<Hash> {
    if *pos + 32 > data.len() {
        return None;
    }
    let mut h = [0u8; 32];
    h.copy_from_slice(&data[*pos..*pos + 32]);
    *pos += 32;
    Some(h)
}
