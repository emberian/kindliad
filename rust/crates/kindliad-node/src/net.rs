//! Eclipse-resistant `/16` subnet-bucketed peer scoring + anchor protection + dual CPU/packet
//! token buckets isolating PoW header/block sync from unproved Tx gossip (`SPEC.md` Gaps 19 & 24),
//! plus real `std::net::UdpSocket` (`:42000`) and `std::net::TcpListener` (`:8420` HTTP RPC).

use std::collections::{HashMap, HashSet};
use std::io::{self, Read, Write};
use std::net::{IpAddr, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::time::{Duration, Instant};

use kindliad_jit::FILE_MOST;
use kindliad_sha3::{hash_numb, hex_decode, hex_encode, sha3_256, Hash};

use crate::chain::{AddResult, Chain, ZERO_HASH};
use crate::state::{effects_root, Entry};
use crate::storage::BlockStore;
use crate::wire::{
    is_jumbo_rollup_kind, max_fragments_for_kind, witness_root, NetMsg, PeerReassembler,
    RollupEnvelope, RollupHead, RollupTarget, RollupTx, Tx, BLOCK_SIZE, BLOCK_WORK, CHUNK_MAX,
    MAX_PACKET_COUNT, MAX_ROLLUP_PACKET_COUNT, PACKET_MAX, ROLLUP_CHUNK_MAX, ROLLUP_WITNESS_MAX,
};

pub const DEFAULT_UDP_PORT: u16 = 42_000;
pub const DEFAULT_RPC_PORT: u16 = 8_420;
pub const MAX_PEERS: usize = 1024;
pub const MAX_MEMPOOL_TXS: usize = 1024;

pub const INITIAL_SCORE: f64 = 1.0;
pub const REWARD_POW_DELIVERY: f64 = 0.5;
pub const PENALTY_INVALID_MSG: f64 = 2.0;
pub const PENALTY_PROTOCOL_VIOLATION: f64 = 4.0;
pub const PENALTY_BYZANTINE_FAULT: f64 = 10.0;
pub const GRAYLIST_THRESHOLD: f64 = -1.0;
pub const MIN_SCORE: f64 = -20.0;
pub const MAX_SCORE: f64 = 50.0;
pub const DECAY_TOWARD_INITIAL: f64 = 0.05;

/// Eclipse resistance: at most this many selected relay peers may share one `/16` IPv4 (or `/32`
/// IPv6) subnet prefix.
pub const MAX_PEERS_PER_SUBNET: usize = 2;

/// Separate default token bucket capacities (per peer + global ingress):
/// - PoW/header/block sync gets high priority and generous burst so honest sync is never starved.
/// - Unproved Tx gossip gets a strictly isolated, tighter CPU/packet budget (Gap 19).
pub const POW_BUCKET_CAP: f64 = 256.0;
pub const POW_BUCKET_RATE_PER_SEC: f64 = 128.0;
pub const TX_BUCKET_CAP: f64 = 16.0;
pub const TX_BUCKET_RATE_PER_SEC: f64 = 8.0;

pub const GLOBAL_POW_BUCKET_CAP: f64 = 4096.0;
pub const GLOBAL_POW_BUCKET_RATE_PER_SEC: f64 = 2048.0;
pub const GLOBAL_TX_BUCKET_CAP: f64 = 256.0;
pub const GLOBAL_TX_BUCKET_RATE_PER_SEC: f64 = 128.0;
pub const GLOBAL_HELLO_BUCKET_CAP: f64 = 512.0;
pub const GLOBAL_HELLO_BUCKET_RATE_PER_SEC: f64 = 256.0;
pub const SUBNET_HELLO_BUCKET_CAP: f64 = 32.0;
pub const SUBNET_HELLO_BUCKET_RATE_PER_SEC: f64 = 16.0;
const SUBNET_HELLO_SLOTS: usize = 256;

/// Cookie rotation interval (`10` minutes; accepts both `secret` and `prev_secret`).
pub const COOKIE_ROTATION_INTERVAL: Duration = Duration::from_secs(600);

/// Subnet bucket (`/16` for IPv4, `/32` for IPv6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SubnetBucket {
    V4Net16([u8; 2]),
    V6Net32([u8; 4]),
}

impl SubnetBucket {
    pub fn of(addr: &SocketAddr) -> Self {
        match addr.ip() {
            IpAddr::V4(v4) => {
                let o = v4.octets();
                SubnetBucket::V4Net16([o[0], o[1]])
            }
            IpAddr::V6(v6) => {
                let o = v6.octets();
                SubnetBucket::V6Net32([o[0], o[1], o[2], o[3]])
            }
        }
    }

    #[inline]
    fn slot_index(self) -> usize {
        match self {
            SubnetBucket::V4Net16([a, b]) => ((a as usize).wrapping_mul(131) ^ (b as usize)) & (SUBNET_HELLO_SLOTS - 1),
            SubnetBucket::V6Net32([a, b, c, d]) => {
                (((a as usize).wrapping_mul(131) ^ (b as usize))
                    .wrapping_mul(137)
                    ^ ((c as usize).wrapping_mul(149) ^ (d as usize)))
                    & (SUBNET_HELLO_SLOTS - 1)
            }
        }
    }
}

/// Token bucket rate limiter with explicit clock injection for deterministic testing.
#[derive(Clone, Debug)]
pub struct TokenBucket {
    tokens: f64,
    cap: f64,
    rate_per_sec: f64,
    last_refill: Instant,
}

impl TokenBucket {
    pub fn new(cap: f64, rate_per_sec: f64, now: Instant) -> Self {
        Self {
            tokens: cap,
            cap,
            rate_per_sec,
            last_refill: now,
        }
    }

    #[inline]
    pub fn refill(&mut self, now: Instant) {
        let elapsed = now.saturating_duration_since(self.last_refill).as_secs_f64();
        if elapsed > 0.0 {
            self.tokens = (self.tokens + elapsed * self.rate_per_sec).min(self.cap);
            self.last_refill = now;
        }
    }

    #[inline]
    pub fn can_afford(&mut self, cost: f64, now: Instant) -> bool {
        self.refill(now);
        self.tokens >= cost
    }

    #[inline]
    pub fn debit_unchecked(&mut self, cost: f64) {
        self.tokens = (self.tokens - cost).max(0.0);
    }

    pub fn try_consume(&mut self, cost: f64, now: Instant) -> bool {
        if self.can_afford(cost, now) {
            self.debit_unchecked(cost);
            true
        } else {
            false
        }
    }

    pub fn available(&self) -> f64 {
        self.tokens
    }
}

/// Traffic class separating PoW-carrying sync messages from unproved Tx gossip (Gap 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrafficClass {
    /// Headers, blocks, tips, hello handshakes (`'h'`, `'p'`, `'n'`, `'d'`, `'g'`, `'a'`, `'b'`).
    PowSync,
    /// Unproved transaction gossip (`'t'`).
    TxGossip,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Penalty {
    InvalidMessage,
    ProtocolViolation,
    ByzantineFault,
}

impl Penalty {
    fn weight(self) -> f64 {
        match self {
            Penalty::InvalidMessage => PENALTY_INVALID_MSG,
            Penalty::ProtocolViolation => PENALTY_PROTOCOL_VIOLATION,
            Penalty::ByzantineFault => PENALTY_BYZANTINE_FAULT,
        }
    }
}

/// State tracked per peer: reputation, anchor flag, handshake token, lazy reassembler, and dual budgets.
#[derive(Clone, Debug)]
pub struct PeerEntry {
    pub addr: SocketAddr,
    pub score: f64,
    pub byzantine_faults: u32,
    pub is_anchor: bool,
    pub proved_handshake: bool,
    pub peer_token: u64,
    pub last_seen: Instant,
    pub seq_touch: u64,
    pub pow_budget: TokenBucket,
    pub tx_budget: TokenBucket,
    /// Allocated lazily ONLY after the peer proves ownership of its UDP address via cookie handshake.
    pub reassembler: Option<PeerReassembler>,
}

impl PeerEntry {
    fn new(addr: SocketAddr, now: Instant, seq_touch: u64) -> Self {
        Self {
            addr,
            score: INITIAL_SCORE,
            byzantine_faults: 0,
            is_anchor: false,
            proved_handshake: false,
            peer_token: 0,
            last_seen: now,
            seq_touch,
            pow_budget: TokenBucket::new(POW_BUCKET_CAP, POW_BUCKET_RATE_PER_SEC, now),
            tx_budget: TokenBucket::new(TX_BUCKET_CAP, TX_BUCKET_RATE_PER_SEC, now),
            reassembler: None,
        }
    }

    /// Trusted anchor peers are exempt from score-erosion graylisting (eclipse-by-attrition
    /// defense), and categorical Byzantine faults can only be recorded after handshake proof.
    pub fn is_graylisted(&self) -> bool {
        if self.byzantine_faults > 0 {
            return true;
        }
        if self.is_anchor {
            return false;
        }
        self.score <= GRAYLIST_THRESHOLD
    }
}

/// Eclipse-resistant peer manager with `/16` subnet bucketing, anchor pinning, rotating handshake
/// cookie tokens (`H(secret | ip | port)`), bounded `MAX_PEERS` LRU table, global + per-subnet
/// ingress buckets, and strictly isolated PoW vs Tx CPU/packet budgets.
pub struct PeerManager {
    secret: Hash,
    prev_secret: Hash,
    last_secret_rotation: Instant,
    peers: HashMap<SocketAddr, PeerEntry>,
    anchors: HashSet<SocketAddr>,
    touch_seq: u64,
    global_pow_budget: TokenBucket,
    global_tx_budget: TokenBucket,
    global_hello_budget: TokenBucket,
    subnet_hello_budgets: Vec<TokenBucket>,
}

fn token_with_secret(secret: &Hash, addr: SocketAddr) -> u64 {
    let mut seed = [0u8; 50];
    seed[..32].copy_from_slice(secret);
    let len = match addr.ip() {
        IpAddr::V4(v4) => {
            seed[32..36].copy_from_slice(&v4.octets());
            seed[36..38].copy_from_slice(&addr.port().to_be_bytes());
            38
        }
        IpAddr::V6(v6) => {
            seed[32..48].copy_from_slice(&v6.octets());
            seed[48..50].copy_from_slice(&addr.port().to_be_bytes());
            50
        }
    };
    hash_numb(sha3_256(&seed[..len]), 0)
}

impl PeerManager {
    pub fn new(secret: Hash) -> Self {
        let now = Instant::now();
        Self {
            secret,
            prev_secret: secret,
            last_secret_rotation: now,
            peers: HashMap::new(),
            anchors: HashSet::new(),
            touch_seq: 0,
            global_pow_budget: TokenBucket::new(
                GLOBAL_POW_BUCKET_CAP,
                GLOBAL_POW_BUCKET_RATE_PER_SEC,
                now,
            ),
            global_tx_budget: TokenBucket::new(
                GLOBAL_TX_BUCKET_CAP,
                GLOBAL_TX_BUCKET_RATE_PER_SEC,
                now,
            ),
            global_hello_budget: TokenBucket::new(
                GLOBAL_HELLO_BUCKET_CAP,
                GLOBAL_HELLO_BUCKET_RATE_PER_SEC,
                now,
            ),
            subnet_hello_budgets: (0..SUBNET_HELLO_SLOTS)
                .map(|_| {
                    TokenBucket::new(
                        SUBNET_HELLO_BUCKET_CAP,
                        SUBNET_HELLO_BUCKET_RATE_PER_SEC,
                        now,
                    )
                })
                .collect(),
        }
    }

    #[inline]
    pub fn global_pow_available(&self) -> f64 {
        self.global_pow_budget.available()
    }

    #[inline]
    pub fn global_tx_available(&self) -> f64 {
        self.global_tx_budget.available()
    }

    #[inline]
    pub fn global_hello_available(&self) -> f64 {
        self.global_hello_budget.available()
    }

    #[inline]
    pub fn peer_count(&self) -> usize {
        self.peers.len()
    }

    #[inline]
    pub fn peer(&self, addr: &SocketAddr) -> Option<&PeerEntry> {
        self.peers.get(addr)
    }

    #[inline]
    pub fn is_handshake_proved(&self, addr: &SocketAddr) -> bool {
        self.peers.get(addr).is_some_and(|p| p.proved_handshake)
    }

    /// Compute the current anti-spoofing handshake token for `addr` (`net.c` `net_token`, zero heap allocs).
    pub fn token_for(&self, addr: SocketAddr) -> u64 {
        token_with_secret(&self.secret, addr)
    }

    /// Verify an incoming handshake/query token against either the active cookie secret or the
    /// immediately preceding epoch's secret (`P0-1` seamless rotation).
    pub fn valid_token_for(&self, addr: SocketAddr, token: u64) -> bool {
        token == token_with_secret(&self.secret, addr)
            || token == token_with_secret(&self.prev_secret, addr)
    }

    /// Rotate the cookie secret explicitly (`prev_secret <- secret`, `secret <- new_secret`).
    pub fn rotate_cookie_secret(&mut self, new_secret: Hash, now: Instant) {
        self.prev_secret = self.secret;
        self.secret = new_secret;
        self.last_secret_rotation = now;
    }

    /// Rotate the cookie secret from OS randomness when [`COOKIE_ROTATION_INTERVAL`] has elapsed.
    pub fn maybe_rotate_cookie_secret(&mut self, now: Instant) -> bool {
        if now.saturating_duration_since(self.last_secret_rotation) < COOKIE_ROTATION_INTERVAL {
            return false;
        }
        let next = crate::storage::os_random_hash().unwrap_or_else(|_| {
            let mut ratchet = [0u8; 48];
            ratchet[..32].copy_from_slice(&self.secret);
            ratchet[32..40].copy_from_slice(&self.touch_seq.to_le_bytes());
            ratchet[40..48].copy_from_slice(
                &(now
                    .saturating_duration_since(self.last_secret_rotation)
                    .as_nanos() as u64)
                    .to_le_bytes(),
            );
            sha3_256(&ratchet)
        });
        self.rotate_cookie_secret(next, now);
        true
    }

    fn evict_lru_if_needed(&mut self) {
        if self.peers.len() < MAX_PEERS {
            return;
        }
        // Evict unproved non-anchor peers first, then graylisted peers, then least-recently-touched.
        let victim = self
            .peers
            .iter()
            .filter(|(_, p)| !p.is_anchor)
            .min_by_key(|(_, p)| (p.proved_handshake, !p.is_graylisted(), p.seq_touch))
            .map(|(&addr, _)| addr);
        if let Some(v) = victim {
            self.peers.remove(&v);
        }
    }

    pub fn observe(&mut self, addr: SocketAddr, now: Instant) -> &mut PeerEntry {
        self.touch_seq = self.touch_seq.wrapping_add(1);
        let seq = self.touch_seq;
        if !self.peers.contains_key(&addr) {
            self.evict_lru_if_needed();
        }
        let e = self
            .peers
            .entry(addr)
            .or_insert_with(|| PeerEntry::new(addr, now, seq));
        e.last_seen = now;
        e.seq_touch = seq;
        e
    }

    pub fn mark_anchor(&mut self, addr: SocketAddr, now: Instant) {
        self.anchors.insert(addr);
        self.observe(addr, now).is_anchor = true;
    }

    /// Mark `addr` as handshake-proved (`yours == token_for(addr)`) and enable multi-packet
    /// reassembly, enforcing [`MAX_PEERS_PER_SUBNET`] across non-anchor proved peers so a single
    /// IP / `/16` port-Sybil flood cannot fill the peer table or evict honest peers.
    pub fn mark_handshake_proved(&mut self, addr: SocketAddr, peer_token: u64, now: Instant) {
        let is_anchor = self.anchors.contains(&addr);
        let already_proved = self.is_handshake_proved(&addr);
        if !is_anchor && !already_proved {
            let target_bucket = SubnetBucket::of(&addr);
            let mut proved_in_subnet = self
                .peers
                .values()
                .filter(|p| {
                    p.proved_handshake
                        && p.addr != addr
                        && SubnetBucket::of(&p.addr) == target_bucket
                })
                .count();
            if proved_in_subnet >= MAX_PEERS_PER_SUBNET {
                // Reclaim a graylisted peer in the same subnet if one exists; otherwise refuse
                // promotion so same-`/16` Sybils cannot evict honest peers anywhere.
                let gray_same_subnet = self
                    .peers
                    .iter()
                    .find(|(_, p)| {
                        !p.is_anchor
                            && p.proved_handshake
                            && p.is_graylisted()
                            && SubnetBucket::of(&p.addr) == target_bucket
                    })
                    .map(|(&a, _)| a);
                if let Some(dead) = gray_same_subnet {
                    self.peers.remove(&dead);
                    proved_in_subnet -= 1;
                }
            }
            if proved_in_subnet >= MAX_PEERS_PER_SUBNET {
                return;
            }
        }
        let e = self.observe(addr, now);
        e.proved_handshake = true;
        e.peer_token = peer_token;
        if e.reassembler.is_none() {
            e.reassembler = Some(PeerReassembler::new());
        }
    }

    pub fn reward_pow_delivery(&mut self, addr: SocketAddr, now: Instant) {
        let e = self.observe(addr, now);
        e.score = (e.score + REWARD_POW_DELIVERY).min(MAX_SCORE);
    }

    /// Apply a reputation or Byzantine penalty ONLY to handshake-proved peers so spoofed unproved
    /// UDP packets can never frame honest peers, allocate table slots, or blacklist anchors.
    pub fn penalize(&mut self, addr: SocketAddr, reason: Penalty, now: Instant) {
        let Some(e) = self.peers.get_mut(&addr) else {
            return;
        };
        if !e.proved_handshake {
            return;
        }
        e.last_seen = now;
        e.score = (e.score - reason.weight()).max(MIN_SCORE);
        if reason == Penalty::ByzantineFault {
            e.byzantine_faults = e.byzantine_faults.saturating_add(1);
        }
    }

    pub fn decay_all(&mut self) {
        for p in self.peers.values_mut() {
            p.score += (INITIAL_SCORE - p.score) * DECAY_TOWARD_INITIAL;
        }
    }

    pub fn is_graylisted(&self, addr: &SocketAddr) -> bool {
        self.peers.get(addr).is_some_and(PeerEntry::is_graylisted)
    }

    /// Admit a message of `class` with CPU/packet `cost` from `addr`.
    ///
    /// Atomically verifies BOTH the global class ingress bucket and the per-peer class bucket
    /// before debiting either, so a single noisy peer rejected by its per-peer bucket can NEVER
    /// drain `global_pow_budget` or `global_tx_budget` (`P1-5`).
    pub fn admit_message(
        &mut self,
        addr: SocketAddr,
        class: TrafficClass,
        cost: f64,
        now: Instant,
    ) -> bool {
        if self.is_graylisted(&addr) {
            return false;
        }
        let global_can = match class {
            TrafficClass::PowSync => self.global_pow_budget.can_afford(cost, now),
            TrafficClass::TxGossip => self.global_tx_budget.can_afford(cost, now),
        };
        if !global_can {
            return false;
        }
        let entry = self.observe(addr, now);
        let peer_ok = match class {
            TrafficClass::PowSync => entry.pow_budget.try_consume(cost, now),
            TrafficClass::TxGossip => entry.tx_budget.try_consume(cost, now),
        };
        if !peer_ok {
            return false;
        }
        match class {
            TrafficClass::PowSync => self.global_pow_budget.debit_unchecked(cost),
            TrafficClass::TxGossip => self.global_tx_budget.debit_unchecked(cost),
        }
        true
    }

    /// Ingest one raw UDP packet from `addr`:
    /// - Spoofed/unproved non-`Hello` packets are dropped in `O(1)` BEFORE `admit_message` or
    ///   `peers` insertion (`0` `global_pow_budget` drained, `0` peer eviction, `0` heap allocs).
    /// - Unproved single-packet `Hello` handshakes use per-`/16` + global `Hello` budgets and
    ///   stateless cookie challenges (`token_for(addr)`) without inserting into `self.peers`.
    /// - Unauthenticated malformed UDP datagrams are dropped without score penalties so off-path
    ///   spoofers cannot graylist honest peers (`P1-7`).
    pub fn ingest_udp_packet(
        &mut self,
        addr: SocketAddr,
        pkt: &[u8],
        now: Instant,
    ) -> Option<NetMsg> {
        if pkt.len() < 7 || pkt.len() > PACKET_MAX {
            return None;
        }
        let kind = pkt[0];
        let max_count = max_fragments_for_kind(kind);
        if max_count == 0 {
            return None;
        }
        if is_jumbo_rollup_kind(kind) {
            if pkt.len() < 9 || !self.is_handshake_proved(&addr) {
                return None;
            }
            let index = u16::from_le_bytes([pkt[5], pkt[6]]);
            let count = u16::from_le_bytes([pkt[7], pkt[8]]);
            if count == 0 || (count as usize) > max_count || index >= count {
                return None;
            }
            if index + 1 < count && pkt.len() != PACKET_MAX {
                return None;
            }
            let (class, frag_cost) = if kind == b'T' {
                // Allow a full 512 KiB RollupTx (`<= 540` fragments) within `TX_BUCKET_CAP = 16.0`
                // while bounding sustained unproved witness bandwidth (`<= ~9` max-size txs/s).
                (TrafficClass::TxGossip, 1.0 / 64.0)
            } else {
                // Allow multiple full 512 KiB RollupBlocks within `POW_BUCKET_CAP = 256.0`.
                (TrafficClass::PowSync, 1.0 / 32.0)
            };
            if !self.admit_message(addr, class, frag_cost, now) {
                return None;
            }
            if count == 1 {
                return NetMsg::decode_payload(kind, &pkt[9..]);
            }
            let entry = self.peers.get_mut(&addr)?;
            if !entry.proved_handshake {
                return None;
            }
            let (akind, owned_payload) = entry
                .reassembler
                .get_or_insert_with(PeerReassembler::new)
                .ingest_at(pkt, true, now)?;
            return NetMsg::decode_payload_owned(akind, owned_payload);
        }

        let index = pkt[5];
        let count = pkt[6];
        if count == 0 || (count as usize) > max_count || index >= count {
            return None;
        }
        if index + 1 < count && pkt.len() != PACKET_MAX {
            return None;
        }
        if !self.is_handshake_proved(&addr) {
            if (kind != b'h' && kind != b'H') || count != 1 {
                return None;
            }
            if self.is_graylisted(&addr) {
                return None;
            }
            let s_idx = SubnetBucket::of(&addr).slot_index();
            if !self.subnet_hello_budgets[s_idx].can_afford(1.0, now)
                || !self.global_hello_budget.can_afford(1.0, now)
            {
                return None;
            }
            self.subnet_hello_budgets[s_idx].debit_unchecked(1.0);
            self.global_hello_budget.debit_unchecked(1.0);
            return NetMsg::decode_payload(kind, &pkt[7..]);
        }

        let class = if kind == b't' {
            TrafficClass::TxGossip
        } else {
            TrafficClass::PowSync
        };
        if !self.admit_message(addr, class, 1.0, now) {
            return None;
        }
        if count == 1 {
            NetMsg::decode_payload(kind, &pkt[7..])
        } else {
            let entry = self.peers.get_mut(&addr)?;
            if !entry.proved_handshake {
                return None;
            }
            let (akind, owned_payload) = entry
                .reassembler
                .get_or_insert_with(PeerReassembler::new)
                .ingest_at(pkt, true, now)?;
            NetMsg::decode_payload_owned(akind, owned_payload)
        }
    }

    /// Select up to `degree` active relay peers:
    /// 1. Pin non-graylisted trusted anchors first.
    /// 2. Sort remaining non-graylisted peers by descending reputation (deterministic tiebreak).
    /// 3. Enforce `/16` IPv4 (or `/32` IPv6) diversity: at most [`MAX_PEERS_PER_SUBNET`] peers per
    ///    subnet bucket.
    /// 4. Top up from deferred peers ONLY if the network lacks enough distinct subnets.
    pub fn select_peers(&self, candidates: &[SocketAddr], degree: usize) -> Vec<SocketAddr> {
        if degree == 0 || candidates.is_empty() {
            return Vec::new();
        }
        let cap = degree.min(candidates.len());
        let mut chosen = Vec::with_capacity(cap);
        let mut seen: HashSet<SocketAddr> = HashSet::with_capacity(candidates.len());
        let mut per_subnet: HashMap<SubnetBucket, usize> = HashMap::new();

        // (1) Pin non-graylisted trusted anchors first
        let mut anchor_list: Vec<SocketAddr> = candidates
            .iter()
            .filter(|a| self.anchors.contains(a) && !self.is_graylisted(a))
            .copied()
            .collect();
        anchor_list.sort_by_key(addr_sort_key);
        for a in anchor_list {
            if chosen.len() == degree {
                return chosen;
            }
            if seen.insert(a) {
                *per_subnet.entry(SubnetBucket::of(&a)).or_insert(0) += 1;
                chosen.push(a);
            }
        }

        // (2) Rank unique non-anchor non-graylisted candidates by score descending
        let mut ranked: Vec<(SocketAddr, f64)> = Vec::with_capacity(candidates.len());
        for &a in candidates {
            if !self.is_graylisted(&a) && seen.insert(a) {
                let sc = self.peers.get(&a).map(|p| p.score).unwrap_or(INITIAL_SCORE);
                ranked.push((a, sc));
            }
        }
        ranked.sort_by(|(a_addr, a_s), (b_addr, b_s)| {
            b_s.partial_cmp(a_s)
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| addr_sort_key(a_addr).cmp(&addr_sort_key(b_addr)))
        });

        // (3) Subnet-diverse greedy admission
        let mut deferred = Vec::new();
        for (addr, _) in ranked {
            if chosen.len() == degree {
                break;
            }
            let bucket = SubnetBucket::of(&addr);
            let cnt = per_subnet.entry(bucket).or_insert(0);
            if *cnt < MAX_PEERS_PER_SUBNET {
                *cnt += 1;
                chosen.push(addr);
            } else {
                deferred.push(addr);
            }
        }

        // (4) Availability top-up only when subnet diversity cannot fill `degree`
        for addr in deferred {
            if chosen.len() == degree {
                break;
            }
            chosen.push(addr);
        }

        chosen
    }
}

fn addr_sort_key(addr: &SocketAddr) -> ([u8; 16], u8, u16) {
    match addr.ip() {
        IpAddr::V4(v4) => {
            let mut b = [0u8; 16];
            b[..4].copy_from_slice(&v4.octets());
            (b, 4, addr.port())
        }
        IpAddr::V6(v6) => (v6.octets(), 6, addr.port()),
    }
}

/// Capped exponential backoff for missing-block re-requests.
pub struct RequestBackoff<K> {
    base: Duration,
    max: Duration,
    entries: HashMap<K, (Instant, Duration, u32)>,
}

const MAX_BACKOFF_ENTRIES: usize = 4096;

impl<K: std::hash::Hash + Eq> RequestBackoff<K> {
    pub fn new(base: Duration, max: Duration) -> Self {
        Self {
            base,
            max,
            entries: HashMap::new(),
        }
    }

    pub fn should_request(&mut self, key: K, now: Instant) -> bool {
        if let Some((next_allowed, window, attempts)) = self.entries.get_mut(&key) {
            if now >= *next_allowed {
                *window = (*window * 2).min(self.max);
                *next_allowed = now + *window;
                *attempts = attempts.saturating_add(1);
                return true;
            }
            return false;
        }
        if self.entries.len() >= MAX_BACKOFF_ENTRIES {
            self.entries.retain(|_, (next_allowed, _, _)| now < *next_allowed);
            if self.entries.len() >= MAX_BACKOFF_ENTRIES {
                return false;
            }
        }
        self.entries.insert(key, (now + self.base, self.base, 1));
        true
    }

    pub fn clear(&mut self, key: &K) {
        self.entries.remove(key);
    }
}

/// Structured mempool rejection reason (`P1-8`: separates normal gossip races/capacity limits
/// from static consensus-bound violations).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MempoolReject {
    MempoolFull,
    ConflictingLowerFee,
    AccountCannotPayFee,
    StaleOrInvalidSignature,
    ConsensusLimitExceeded,
    SizeBelowWireBytes,
}

impl MempoolReject {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MempoolFull => "mempool full",
            Self::ConflictingLowerFee => "conflicting transaction for account requires higher fee",
            Self::AccountCannotPayFee => "the account cannot pay the fee",
            Self::StaleOrInvalidSignature => "the signature is not of the account's key",
            Self::ConsensusLimitExceeded => "transaction exceeds consensus work or size limit",
            Self::SizeBelowWireBytes => "size is less than the bytes of the transaction",
        }
    }

    pub const fn is_benign_race(self) -> bool {
        matches!(
            self,
            Self::MempoolFull
                | Self::ConflictingLowerFee
                | Self::AccountCannotPayFee
                | Self::StaleOrInvalidSignature
        )
    }
}

impl core::fmt::Display for MempoolReject {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl std::error::Error for MempoolReject {}

fn validate_mempool_tx_key(chain: &Chain, tx: &Tx) -> Result<Hash, MempoolReject> {
    if tx.work > BLOCK_WORK || tx.size > BLOCK_SIZE || tx.body.len() >= FILE_MOST {
        return Err(MempoolReject::ConsensusLimitExceeded);
    }
    if tx.size < tx.wire_bytes() {
        return Err(MempoolReject::SizeBelowWireBytes);
    }
    let Entry::User { key, coin } = chain.entry(tx.from) else {
        return Err(MempoolReject::AccountCannotPayFee);
    };
    if coin < tx.fees {
        return Err(MempoolReject::AccountCannotPayFee);
    }
    if !tx.verify_signed(chain.start, chain.level, key) {
        return Err(MempoolReject::StaleOrInvalidSignature);
    }
    Ok(key)
}

/// Validate a candidate mempool transaction against static consensus limits and current account
/// WOTS key/fee balance on `chain`.
pub fn validate_mempool_tx(chain: &Chain, tx: &Tx) -> Result<Hash, MempoolReject> {
    let _ = validate_mempool_tx_key(chain, tx)?;
    Ok(tx.hash())
}

fn validate_rollup_mempool_keys(
    chain: &Chain,
    env: &RollupEnvelope,
) -> Result<(Hash, Option<Hash>, u64), MempoolReject> {
    if !chain.spec_mode.is_rollup() {
        return Err(MempoolReject::ConsensusLimitExceeded);
    }
    let tx = env.tx();
    let code_too_long = matches!(&tx.target, RollupTarget::Code(c) if c.len() >= FILE_MOST);
    if tx.work > BLOCK_WORK
        || env.budget_size() > BLOCK_SIZE
        || tx.witness_len > ROLLUP_WITNESS_MAX
        || code_too_long
    {
        return Err(MempoolReject::ConsensusLimitExceeded);
    }
    if tx.size < tx.permanent_wire_bytes() {
        return Err(MempoolReject::SizeBelowWireBytes);
    }
    let Some(total_fee) = env.total_fee() else {
        return Err(MempoolReject::ConsensusLimitExceeded);
    };
    if let RollupEnvelope::Sponsored { sponsor, .. } = env {
        if *sponsor == tx.from {
            return Err(MempoolReject::ConsensusLimitExceeded);
        }
    }
    let Entry::User {
        key: sender_key,
        coin: sender_coin,
    } = chain.entry(tx.from)
    else {
        return Err(MempoolReject::AccountCannotPayFee);
    };
    if sender_coin < tx.fees {
        return Err(MempoolReject::AccountCannotPayFee);
    }
    let sponsor_key_opt = match env {
        RollupEnvelope::Direct(_) => None,
        RollupEnvelope::Sponsored {
            sponsor, extra_fee, ..
        } => {
            let Entry::User {
                key: sp_key,
                coin: sp_coin,
            } = chain.entry(*sponsor)
            else {
                return Err(MempoolReject::AccountCannotPayFee);
            };
            if sp_coin < *extra_fee {
                return Err(MempoolReject::AccountCannotPayFee);
            }
            Some(sp_key)
        }
    };
    if !tx.verify_signed(chain.start, chain.level, sender_key, true) {
        return Err(MempoolReject::StaleOrInvalidSignature);
    }
    if let (
        RollupEnvelope::Sponsored { sponsor_auth, .. },
        Some(sp_key),
    ) = (env, sponsor_key_opt)
    {
        let Some(sp_dig) = env.sponsor_digest(chain.start, chain.level) else {
            return Err(MempoolReject::StaleOrInvalidSignature);
        };
        if !sponsor_auth.verify_digest(sp_dig, sp_key) {
            return Err(MempoolReject::StaleOrInvalidSignature);
        }
    }
    Ok((sender_key, sponsor_key_opt, total_fee))
}

/// Validate a candidate `SpecMode::Rollup` [`RollupEnvelope`] against static consensus bounds,
/// segregated witness commitment, and current sender (+ optional sponsor) XMSS-micro epoch roots
/// and balances on `chain`.
pub fn validate_rollup_mempool_tx(
    chain: &Chain,
    env: &RollupEnvelope,
) -> Result<Hash, MempoolReject> {
    let _ = validate_rollup_mempool_keys(chain, env)?;
    Ok(env.permanent_hash())
}

#[derive(Clone, Debug)]
struct MempoolEntry {
    hash: Hash,
    expected_key: Hash,
    tx: Tx,
}

#[derive(Clone, Debug)]
struct RollupMempoolEntry {
    hash: Hash,
    expected_sender_key: Hash,
    expected_sponsor_key: Option<Hash>,
    total_fee: u64,
    env: RollupEnvelope,
}

/// `O(1)` hash-deduplicating and per-account-capped transaction mempool (`<= 1` pending Tx per
/// one-time-key account, replaced only by strictly higher total fee; supports both V1 [`Tx`] and
/// `SpecMode::Rollup` [`RollupEnvelope`]).
#[derive(Clone, Debug, Default)]
pub struct Mempool {
    entries: Vec<MempoolEntry>,
    pub by_hash: HashMap<Hash, usize>,
    pub by_from: HashMap<Hash, Hash>,
    rollup_entries: Vec<RollupMempoolEntry>,
    pub rollup_by_hash: HashMap<Hash, usize>,
    pub rollup_by_account: HashMap<Hash, Hash>,
}

impl Mempool {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len() + self.rollup_entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty() && self.rollup_entries.is_empty()
    }

    #[inline]
    pub fn contains_hash(&self, tx_hash: &Hash) -> bool {
        self.by_hash.contains_key(tx_hash) || self.rollup_by_hash.contains_key(tx_hash)
    }

    #[inline]
    pub fn get(&self, tx_hash: &Hash) -> Option<&Tx> {
        self.by_hash.get(tx_hash).map(|&idx| &self.entries[idx].tx)
    }

    #[inline]
    pub fn get_rollup(&self, perm_hash: &Hash) -> Option<&RollupEnvelope> {
        self.rollup_by_hash
            .get(perm_hash)
            .map(|&idx| &self.rollup_entries[idx].env)
    }

    #[inline]
    pub fn pending_for(&self, from: &Hash) -> Option<&Tx> {
        self.by_from
            .get(from)
            .and_then(|h| self.by_hash.get(h))
            .map(|&idx| &self.entries[idx].tx)
    }

    #[inline]
    pub fn pending_rollup_for(&self, account: &Hash) -> Option<&RollupEnvelope> {
        self.rollup_by_account
            .get(account)
            .and_then(|h| self.rollup_by_hash.get(h))
            .map(|&idx| &self.rollup_entries[idx].env)
    }

    pub fn iter(&self) -> impl Iterator<Item = &Tx> {
        self.entries.iter().map(|e| &e.tx)
    }

    pub fn rollup_iter(&self) -> impl Iterator<Item = &RollupEnvelope> {
        self.rollup_entries.iter().map(|e| &e.env)
    }

    pub fn remove_by_hash(&mut self, tx_hash: &Hash) -> Option<Tx> {
        let idx = self.by_hash.remove(tx_hash)?;
        let removed = self.entries.swap_remove(idx);
        if self.by_from.get(&removed.tx.from) == Some(&removed.hash) {
            self.by_from.remove(&removed.tx.from);
        }
        if idx < self.entries.len() {
            let moved_hash = self.entries[idx].hash;
            self.by_hash.insert(moved_hash, idx);
        }
        Some(removed.tx)
    }

    pub fn remove_rollup_by_hash(&mut self, perm_hash: &Hash) -> Option<RollupEnvelope> {
        let idx = self.rollup_by_hash.remove(perm_hash)?;
        let removed = self.rollup_entries.swap_remove(idx);
        let from = removed.env.tx().from;
        if self.rollup_by_account.get(&from) == Some(&removed.hash) {
            self.rollup_by_account.remove(&from);
        }
        if let RollupEnvelope::Sponsored { sponsor, .. } = &removed.env {
            if self.rollup_by_account.get(sponsor) == Some(&removed.hash) {
                self.rollup_by_account.remove(sponsor);
            }
        }
        if idx < self.rollup_entries.len() {
            let moved_hash = self.rollup_entries[idx].hash;
            self.rollup_by_hash.insert(moved_hash, idx);
        }
        Some(removed.env)
    }

    fn insert_validated(&mut self, tx_hash: Hash, expected_key: Hash, tx: Tx) {
        if let Some(&prev_hash) = self.by_from.get(&tx.from) {
            let _ = self.remove_by_hash(&prev_hash);
        }
        let from = tx.from;
        let idx = self.entries.len();
        self.entries.push(MempoolEntry {
            hash: tx_hash,
            expected_key,
            tx,
        });
        self.by_hash.insert(tx_hash, idx);
        self.by_from.insert(from, tx_hash);
    }

    fn conflicting_rollup_hashes(&self, env: &RollupEnvelope) -> (Vec<Hash>, u64) {
        let mut conflicts = Vec::with_capacity(2);
        let mut sum_fee = 0u64;
        if let Some(&h) = self.rollup_by_account.get(&env.tx().from) {
            conflicts.push(h);
            if let Some(&idx) = self.rollup_by_hash.get(&h) {
                sum_fee = sum_fee.saturating_add(self.rollup_entries[idx].total_fee);
            }
        }
        if let RollupEnvelope::Sponsored { sponsor, .. } = env {
            if let Some(&h) = self.rollup_by_account.get(sponsor) {
                if !conflicts.contains(&h) {
                    conflicts.push(h);
                    if let Some(&idx) = self.rollup_by_hash.get(&h) {
                        sum_fee = sum_fee.saturating_add(self.rollup_entries[idx].total_fee);
                    }
                }
            }
        }
        (conflicts, sum_fee)
    }

    fn insert_rollup_validated(
        &mut self,
        perm_hash: Hash,
        expected_sender_key: Hash,
        expected_sponsor_key: Option<Hash>,
        total_fee: u64,
        env: RollupEnvelope,
    ) {
        let (conflicts, _) = self.conflicting_rollup_hashes(&env);
        for ch in conflicts {
            let _ = self.remove_rollup_by_hash(&ch);
        }
        let from = env.tx().from;
        let sponsor_opt = match &env {
            RollupEnvelope::Direct(_) => None,
            RollupEnvelope::Sponsored { sponsor, .. } => Some(*sponsor),
        };
        let idx = self.rollup_entries.len();
        self.rollup_entries.push(RollupMempoolEntry {
            hash: perm_hash,
            expected_sender_key,
            expected_sponsor_key,
            total_fee,
            env,
        });
        self.rollup_by_hash.insert(perm_hash, idx);
        self.rollup_by_account.insert(from, perm_hash);
        if let Some(sp) = sponsor_opt {
            self.rollup_by_account.insert(sp, perm_hash);
        }
    }

    fn min_fee_entry(&self) -> Option<(Hash, u64)> {
        self.entries
            .iter()
            .min_by_key(|e| e.tx.fees)
            .map(|e| (e.hash, e.tx.fees))
    }

    fn min_rollup_fee_entry(&self) -> Option<(Hash, u64)> {
        self.rollup_entries
            .iter()
            .min_by_key(|e| e.total_fee)
            .map(|e| (e.hash, e.total_fee))
    }

    /// Prune any mempool entries whose sender (or sponsor) key rotated or whose balance fell below
    /// required fees after a canonical chain advance (`0` SHA3 / WOTS calls).
    pub fn prune_against_chain(&mut self, chain: &Chain) {
        let mut i = self.entries.len();
        while i > 0 {
            i -= 1;
            let keep = {
                let e = &self.entries[i];
                matches!(
                    chain.entry(e.tx.from),
                    Entry::User { key, coin } if key == e.expected_key && coin >= e.tx.fees
                )
            };
            if !keep {
                let h = self.entries[i].hash;
                let _ = self.remove_by_hash(&h);
            }
        }

        let mut j = self.rollup_entries.len();
        while j > 0 {
            j -= 1;
            let keep = {
                let e = &self.rollup_entries[j];
                let tx = e.env.tx();
                let sender_ok = matches!(
                    chain.entry(tx.from),
                    Entry::User { key, coin } if key == e.expected_sender_key && coin >= tx.fees
                );
                let sponsor_ok = match (&e.env, e.expected_sponsor_key) {
                    (RollupEnvelope::Direct(_), None) => true,
                    (
                        RollupEnvelope::Sponsored {
                            sponsor, extra_fee, ..
                        },
                        Some(exp_sp),
                    ) => matches!(
                        chain.entry(*sponsor),
                        Entry::User { key, coin } if key == exp_sp && coin >= *extra_fee
                    ),
                    _ => false,
                };
                sender_ok && sponsor_ok
            };
            if !keep {
                let h = self.rollup_entries[j].hash;
                let _ = self.remove_rollup_by_hash(&h);
            }
        }
    }
}

impl std::ops::Index<usize> for Mempool {
    type Output = Tx;

    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        &self.entries[index].tx
    }
}

const MAX_RPC_CONNS: usize = 32;
const RPC_CONN_DEADLINE: Duration = Duration::from_millis(500);

struct PendingRpcConn {
    stream: TcpStream,
    deadline: Instant,
    buf: Vec<u8>,
    hdr_end: Option<usize>,
    method: String,
    path: String,
    content_len: usize,
    sent_continue: bool,
}

/// Live non-blocking UDP (`:42000`) + HTTP/1.1 RPC (`:8420`) network endpoint.
pub struct NodeEndpoint {
    pub udp: UdpSocket,
    pub rpc: TcpListener,
    pub peers: PeerManager,
    pub mempool: Mempool,
    out_seq: u32,
    out_buf: Vec<u8>,
    tip_backoff: RequestBackoff<Hash>,
    rpc_conns: Vec<PendingRpcConn>,
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
fn tune_udp_socket_buffers(udp: &UdpSocket) {
    use std::os::fd::AsRawFd;
    unsafe extern "C" {
        fn setsockopt(
            socket: core::ffi::c_int,
            level: core::ffi::c_int,
            option_name: core::ffi::c_int,
            option_value: *const core::ffi::c_void,
            option_len: u32,
        ) -> core::ffi::c_int;
    }
    #[cfg(target_os = "macos")]
    const SOL_SOCKET: core::ffi::c_int = 0xffff;
    #[cfg(target_os = "macos")]
    const SO_SNDBUF: core::ffi::c_int = 0x1001;
    #[cfg(target_os = "macos")]
    const SO_RCVBUF: core::ffi::c_int = 0x1002;

    #[cfg(target_os = "linux")]
    const SOL_SOCKET: core::ffi::c_int = 1;
    #[cfg(target_os = "linux")]
    const SO_SNDBUF: core::ffi::c_int = 7;
    #[cfg(target_os = "linux")]
    const SO_RCVBUF: core::ffi::c_int = 8;

    let want: core::ffi::c_int = 2 * 1024 * 1024;
    let fd = udp.as_raw_fd();
    unsafe {
        let _ = setsockopt(
            fd,
            SOL_SOCKET,
            SO_RCVBUF,
            (&raw const want).cast(),
            core::mem::size_of::<core::ffi::c_int>() as u32,
        );
        let _ = setsockopt(
            fd,
            SOL_SOCKET,
            SO_SNDBUF,
            (&raw const want).cast(),
            core::mem::size_of::<core::ffi::c_int>() as u32,
        );
    }
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn tune_udp_socket_buffers(_udp: &UdpSocket) {}

impl NodeEndpoint {
    /// Bind non-blocking UDP P2P and TCP HTTP RPC sockets.
    pub fn bind(udp_addr: SocketAddr, rpc_addr: SocketAddr, secret: Hash) -> io::Result<Self> {
        let udp = UdpSocket::bind(udp_addr)?;
        tune_udp_socket_buffers(&udp);
        udp.set_nonblocking(true)?;
        let rpc = TcpListener::bind(rpc_addr)?;
        rpc.set_nonblocking(true)?;
        Ok(Self {
            udp,
            rpc,
            peers: PeerManager::new(secret),
            mempool: Mempool::new(),
            out_seq: 1,
            out_buf: Vec::with_capacity(PACKET_MAX),
            tip_backoff: RequestBackoff::new(
                Duration::from_millis(250),
                Duration::from_secs(8),
            ),
            rpc_conns: Vec::with_capacity(16),
        })
    }

    pub fn udp_local_addr(&self) -> io::Result<SocketAddr> {
        self.udp.local_addr()
    }

    pub fn rpc_local_addr(&self) -> io::Result<SocketAddr> {
        self.rpc.local_addr()
    }

    fn send_datagram_paced(&self, pkt: &[u8], dst: SocketAddr) -> io::Result<()> {
        for attempt in 0..16u8 {
            match self.udp.send_to(pkt, dst) {
                Ok(_) => return Ok(()),
                Err(e)
                    if e.kind() == io::ErrorKind::WouldBlock
                        || e.kind() == io::ErrorKind::Interrupted =>
                {
                    if attempt == 15 {
                        return Err(e);
                    }
                    std::thread::sleep(Duration::from_micros(50));
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }

    /// Fragment and transmit a [`NetMsg`] over UDP to `dst` reusing `self.out_buf` + a stack
    /// `[u8; PACKET_MAX]` packet buffer (`0` heap allocations per send).
    pub fn send_udp(&mut self, dst: SocketAddr, msg: &NetMsg) -> io::Result<()> {
        let name = self.out_seq;
        self.out_seq = self.out_seq.wrapping_add(1);
        msg.encode_payload_into(&mut self.out_buf);
        let kind = msg.kind();
        let name_le = name.to_le_bytes();
        let mut pkt = [0u8; PACKET_MAX];
        pkt[0] = kind;
        pkt[1..5].copy_from_slice(&name_le);

        if is_jumbo_rollup_kind(kind) {
            let count = self.out_buf.len().div_ceil(ROLLUP_CHUNK_MAX).max(1);
            if count > MAX_ROLLUP_PACKET_COUNT {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "NetMsg exceeds MAX_ROLLUP_PACKET_COUNT",
                ));
            }
            pkt[7..9].copy_from_slice(&(count as u16).to_le_bytes());
            for i in 0..count {
                let from = i * ROLLUP_CHUNK_MAX;
                let end = (from + ROLLUP_CHUNK_MAX).min(self.out_buf.len());
                let chunk_len = end - from;
                pkt[5..7].copy_from_slice(&(i as u16).to_le_bytes());
                pkt[9..9 + chunk_len].copy_from_slice(&self.out_buf[from..end]);
                self.send_datagram_paced(&pkt[..9 + chunk_len], dst)?;
            }
            return Ok(());
        }

        let count = self.out_buf.len().div_ceil(CHUNK_MAX).max(1);
        if count > MAX_PACKET_COUNT {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "NetMsg exceeds MAX_PACKET_COUNT",
            ));
        }
        pkt[6] = count as u8;
        for i in 0..count {
            let from = i * CHUNK_MAX;
            let end = (from + CHUNK_MAX).min(self.out_buf.len());
            let chunk_len = end - from;
            pkt[5] = i as u8;
            pkt[7..7 + chunk_len].copy_from_slice(&self.out_buf[from..end]);
            self.send_datagram_paced(&pkt[..7 + chunk_len], dst)?;
        }
        Ok(())
    }

    /// Initiate a mode-bound cookie handshake with `peer` (`Hello` `b'h'` for V1, `RollupHello`
    /// `b'H'` for `SpecMode::Rollup` so cross-mode peers never complete a handshake, `P0-3`).
    pub fn send_hello(&mut self, peer: SocketAddr, chain: &Chain) -> io::Result<()> {
        let my_cookie = self.peers.token_for(peer);
        let msg = if chain.spec_mode.is_rollup() {
            NetMsg::RollupHello {
                start: chain.start,
                level: chain.level as u64,
                mine: my_cookie,
                yours: 0,
                ask: 1,
                who: 0,
            }
        } else {
            NetMsg::Hello {
                start: chain.start,
                level: chain.level as u64,
                mine: my_cookie,
                yours: 0,
                ask: 1,
                who: 0,
            }
        };
        self.send_udp(peer, &msg)
    }

    /// Insert a transaction into the mempool with `O(1)` hash deduplication BEFORE WOTS `sign_open`.
    pub fn submit_mempool_tx(&mut self, chain: &Chain, tx: Tx) -> Result<Hash, MempoolReject> {
        let tx_hash = tx.hash();
        self.insert_mempool_tx_with_hash(chain, tx, tx_hash)
    }

    pub fn insert_mempool_tx_with_hash(
        &mut self,
        chain: &Chain,
        tx: Tx,
        tx_hash: Hash,
    ) -> Result<Hash, MempoolReject> {
        if chain.spec_mode.is_rollup() {
            return Err(MempoolReject::ConsensusLimitExceeded);
        }
        // 1. O(1) deduplication BEFORE 275 us WOTS `sign_open`!
        if self.mempool.contains_hash(&tx_hash) {
            return Ok(tx_hash);
        }
        // 2. At most 1 pending Tx per WOTS account; replace only on strictly higher fee.
        let mut replacing_same_sender = false;
        if let Some(existing) = self.mempool.pending_for(&tx.from) {
            if tx.fees <= existing.fees {
                return Err(MempoolReject::ConflictingLowerFee);
            }
            replacing_same_sender = true;
        }
        // 3. If mempool is full, require strictly beating the lowest-fee entry BEFORE WOTS `sign_open`.
        let mut evict_hash: Option<Hash> = None;
        if !replacing_same_sender && self.mempool.len() >= MAX_MEMPOOL_TXS {
            match self.mempool.min_fee_entry() {
                Some((min_h, min_fee)) if tx.fees > min_fee => evict_hash = Some(min_h),
                _ => return Err(MempoolReject::MempoolFull),
            }
        }
        // 4. Full consensus + WOTS verification only for genuinely new candidate Txs.
        let expected_key = validate_mempool_tx_key(chain, &tx)?;
        if let Some(min_h) = evict_hash {
            let _ = self.mempool.remove_by_hash(&min_h);
        }
        self.mempool.insert_validated(tx_hash, expected_key, tx);
        Ok(tx_hash)
    }

    /// Insert a `SpecMode::Rollup` [`RollupEnvelope`] into the mempool with `O(1)` permanent-hash
    /// deduplication and XMSS-micro retry / `FeeBump` RBF fee-escalation support!
    pub fn submit_rollup_mempool_tx(
        &mut self,
        chain: &Chain,
        env: RollupEnvelope,
    ) -> Result<Hash, MempoolReject> {
        let perm_hash = env.permanent_hash();
        self.insert_rollup_mempool_tx_with_hash(chain, env, perm_hash)
    }

    pub fn insert_rollup_mempool_tx_with_hash(
        &mut self,
        chain: &Chain,
        env: RollupEnvelope,
        perm_hash: Hash,
    ) -> Result<Hash, MempoolReject> {
        if !chain.spec_mode.is_rollup() {
            return Err(MempoolReject::ConsensusLimitExceeded);
        }
        if self.mempool.contains_hash(&perm_hash) {
            return Ok(perm_hash);
        }
        let Some(new_fee) = env.total_fee() else {
            return Err(MempoolReject::ConsensusLimitExceeded);
        };
        let (conflicts, conflicting_fee_sum) = self.mempool.conflicting_rollup_hashes(&env);
        if !conflicts.is_empty() && new_fee <= conflicting_fee_sum {
            return Err(MempoolReject::ConflictingLowerFee);
        }
        let mut evict_hash: Option<Hash> = None;
        if conflicts.is_empty() && self.mempool.len() >= MAX_MEMPOOL_TXS {
            match self.mempool.min_rollup_fee_entry() {
                Some((min_h, min_fee)) if new_fee > min_fee => evict_hash = Some(min_h),
                _ => return Err(MempoolReject::MempoolFull),
            }
        }
        let (sender_key, sponsor_key, total_fee) = validate_rollup_mempool_keys(chain, &env)?;
        if let Some(min_h) = evict_hash {
            let _ = self.mempool.remove_rollup_by_hash(&min_h);
        }
        self.mempool
            .insert_rollup_validated(perm_hash, sender_key, sponsor_key, total_fee, env);
        Ok(perm_hash)
    }

    /// Process at most one pending UDP datagram. Returns `Ok(true)` if a datagram was read.
    /// Disk I/O errors from `store.append_block` are propagated to the caller (`P1-9`).
    pub fn poll_udp_once(
        &mut self,
        chain: &mut Chain,
        mut store: Option<&mut BlockStore>,
        now: Instant,
        unix_secs: u64,
    ) -> io::Result<bool> {
        let mut buf = [0u8; PACKET_MAX + 16];
        let (n, peer) = match self.udp.recv_from(&mut buf) {
            Ok(pair) => pair,
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::WouldBlock
                        | io::ErrorKind::Interrupted
                        | io::ErrorKind::ConnectionReset
                        | io::ErrorKind::ConnectionRefused
                ) =>
            {
                return Ok(false);
            }
            Err(e) => return Err(e),
        };
        let Some(msg) = self.peers.ingest_udp_packet(peer, &buf[..n], now) else {
            return Ok(true);
        };

        match msg {
            NetMsg::Hello {
                start,
                level,
                mine,
                yours,
                ask,
                who,
            } => {
                let yours_ok = self.peers.valid_token_for(peer, yours);
                if chain.spec_mode.is_rollup() || start != chain.start || level != chain.level as u64 {
                    if yours_ok {
                        self.peers.penalize(peer, Penalty::ProtocolViolation, now);
                    }
                    return Ok(true);
                }
                if yours_ok && mine != 0 {
                    self.peers.mark_handshake_proved(peer, mine, now);
                }
                let expected = self.peers.token_for(peer);
                let proved = self.peers.is_handshake_proved(&peer);
                if ask != 0 && mine != 0 {
                    let reply = NetMsg::Hello {
                        start: chain.start,
                        level: chain.level as u64,
                        mine: expected,
                        yours: mine,
                        ask: u64::from(!proved),
                        who,
                    };
                    let _ = self.send_udp(peer, &reply);
                }
                if proved && chain.height() > 0 {
                    let tip = NetMsg::Tip {
                        hash: chain.best_hash(),
                    };
                    let _ = self.send_udp(peer, &tip);
                }
            }
            NetMsg::RollupHello {
                start,
                level,
                mine,
                yours,
                ask,
                who,
            } => {
                let yours_ok = self.peers.valid_token_for(peer, yours);
                if !chain.spec_mode.is_rollup() || start != chain.start || level != chain.level as u64 {
                    if yours_ok {
                        self.peers.penalize(peer, Penalty::ProtocolViolation, now);
                    }
                    return Ok(true);
                }
                if yours_ok && mine != 0 {
                    self.peers.mark_handshake_proved(peer, mine, now);
                }
                let expected = self.peers.token_for(peer);
                let proved = self.peers.is_handshake_proved(&peer);
                if ask != 0 && mine != 0 {
                    let reply = NetMsg::RollupHello {
                        start: chain.start,
                        level: chain.level as u64,
                        mine: expected,
                        yours: mine,
                        ask: u64::from(!proved),
                        who,
                    };
                    let _ = self.send_udp(peer, &reply);
                }
                if proved && chain.height() > 0 {
                    let tip = NetMsg::Tip {
                        hash: chain.best_hash(),
                    };
                    let _ = self.send_udp(peer, &tip);
                }
            }
            other => {
                if !self.peers.is_handshake_proved(&peer) {
                    return Ok(true);
                }
                match other {
                    NetMsg::Tip { hash } => {
                        if !chain.index.contains_key(&hash)
                            && self.tip_backoff.should_request(hash, now)
                        {
                            if let Some(pe) = self.peers.peer(&peer) {
                                let req = NetMsg::Get {
                                    yours: pe.peer_token,
                                    hashes: vec![hash],
                                };
                                let _ = self.send_udp(peer, &req);
                            }
                        }
                    }
                    NetMsg::RollupHeads { heads } if chain.spec_mode.is_rollup() => {
                        let mut missing = Vec::new();
                        for rh in heads.into_iter().take(64) {
                            let h = rh.hash();
                            if !chain.index.contains_key(&h)
                                && self.tip_backoff.should_request(h, now)
                            {
                                missing.push(h);
                                if missing.len() == 8 {
                                    break;
                                }
                            }
                        }
                        if !missing.is_empty() {
                            if let Some(pe) = self.peers.peer(&peer) {
                                let req = NetMsg::Get {
                                    yours: pe.peer_token,
                                    hashes: missing,
                                };
                                let _ = self.send_udp(peer, &req);
                            }
                        }
                    }
                    NetMsg::Get { yours, hashes } => {
                        if self.peers.valid_token_for(peer, yours) {
                            for h in hashes.into_iter().take(8) {
                                if let Some(&idx) = chain.index.get(&h) {
                                    if !chain.links[idx].bad && !chain.links[idx].raw.is_empty() {
                                        if chain.spec_mode.is_rollup() {
                                            if chain.links[idx].raw.get(180) == Some(&1)
                                                && chain.verify_link_applied(idx)
                                            {
                                                let blk = NetMsg::RollupBlock {
                                                    raw: chain.links[idx].raw.clone(),
                                                };
                                                let _ = self.send_udp(peer, &blk);
                                            }
                                        } else if chain.verify_link_applied(idx) {
                                            let blk = NetMsg::Block {
                                                raw: chain.links[idx].raw.clone(),
                                            };
                                            let _ = self.send_udp(peer, &blk);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    NetMsg::Block { raw } if !chain.spec_mode.is_rollup() => {
                        self.handle_incoming_block(
                            peer,
                            &raw,
                            chain,
                            store.as_deref_mut(),
                            now,
                            unix_secs,
                        )?;
                    }
                    NetMsg::RollupBlock { raw } if chain.spec_mode.is_rollup() => {
                        self.handle_incoming_block(
                            peer,
                            &raw,
                            chain,
                            store.as_deref_mut(),
                            now,
                            unix_secs,
                        )?;
                    }
                    NetMsg::Blocks { blocks } => {
                        for (bi, raw) in blocks.into_iter().take(64).enumerate() {
                            if bi > 0
                                && !self.peers.admit_message(peer, TrafficClass::PowSync, 1.0, now)
                            {
                                break;
                            }
                            self.handle_incoming_block(
                                peer,
                                &raw,
                                chain,
                                store.as_deref_mut(),
                                now,
                                unix_secs,
                            )?;
                        }
                    }
                    NetMsg::Tx { raw } if !chain.spec_mode.is_rollup() => {
                        // Unauthenticated UDP `Tx` datagrams carry neither a cookie token nor PoW:
                        // never penalize `peer` on malformed/stale/full-mempool `Tx` (`P1-7` & `P1-8`).
                        if let Some((tx, tx_hash)) = Tx::decode_exact(&raw) {
                            let _ = self.insert_mempool_tx_with_hash(chain, tx, tx_hash);
                        }
                    }
                    NetMsg::RollupTx { raw } if chain.spec_mode.is_rollup() => {
                        let decoded = RollupEnvelope::decode_full_exact(&raw).or_else(|| {
                            RollupTx::decode_full_exact(&raw).map(|tx| {
                                let env = RollupEnvelope::Direct(tx);
                                let h = env.permanent_hash();
                                (env, h)
                            })
                        });
                        if let Some((env, perm_hash)) = decoded {
                            let _ = self.insert_rollup_mempool_tx_with_hash(chain, env, perm_hash);
                        }
                    }
                    NetMsg::Block { .. }
                    | NetMsg::RollupBlock { .. }
                    | NetMsg::Tx { .. }
                    | NetMsg::RollupTx { .. }
                    | NetMsg::Next { .. }
                    | NetMsg::Heads { .. }
                    | NetMsg::RollupHeads { .. }
                    | NetMsg::Hello { .. }
                    | NetMsg::RollupHello { .. } => {}
                }
            }
        }
        Ok(true)
    }

    fn handle_incoming_block(
        &mut self,
        peer: SocketAddr,
        raw: &[u8],
        chain: &mut Chain,
        store: Option<&mut BlockStore>,
        now: Instant,
        unix_secs: u64,
    ) -> io::Result<()> {
        let prev_best = chain.best_hash();
        match chain.add_block_with_place(raw, Some(unix_secs)) {
            (AddResult::Took, Some(idx)) => {
                let bhash = chain.links[idx].hash;
                self.tip_backoff.clear(&bhash);
                // Verify WOTS + execution even on lower-work side-fork blocks BEFORE rewarding,
                // persisting to `blocks.log`, or serving on `Get` (`P0-2`)!
                if chain.links[idx].bad || !chain.verify_link_applied(idx) {
                    self.peers.penalize(peer, Penalty::InvalidMessage, now);
                } else {
                    self.peers.reward_pow_delivery(peer, now);
                    if let Some(st) = store {
                        st.append_block(raw)?;
                    }
                    if chain.best_hash() != prev_best && !self.mempool.is_empty() {
                        self.mempool.prune_against_chain(chain);
                    }
                }
            }
            // Do not penalize on 0-PoW `Void` datagrams (prevents off-path 8-byte `b'b'` framing, `P1-7`).
            (AddResult::Took, None)
            | (AddResult::Void, _)
            | (AddResult::Have | AddResult::Lone | AddResult::Soon, _) => {}
        }
        Ok(())
    }

    /// Non-blocking HTTP/1.1 RPC poll (`GET /head`, `POST /tx`, `Expect: 100-continue`).
    ///
    /// Advances all in-flight RPC connections without blocking UDP P2P sync (`0 ms` stall under
    /// slowloris, `P1-9`), enforcing a strict `500 ms` total per-connection deadline.
    /// Returns `Ok(true)` when at least one HTTP request finished (served or rejected/timed out).
    pub fn poll_rpc_once(&mut self, chain: &Chain) -> io::Result<bool> {
        let now = Instant::now();
        while self.rpc_conns.len() < MAX_RPC_CONNS {
            match self.rpc.accept() {
                Ok((stream, _)) => {
                    stream.set_nonblocking(true)?;
                    self.rpc_conns.push(PendingRpcConn {
                        stream,
                        deadline: now + RPC_CONN_DEADLINE,
                        buf: Vec::with_capacity(2048),
                        hdr_end: None,
                        method: String::new(),
                        path: String::new(),
                        content_len: 0,
                        sent_continue: false,
                    });
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }

        let is_rollup = chain.spec_mode.is_rollup();
        let mut completed_any = false;
        let mut i = 0usize;
        while i < self.rpc_conns.len() {
            let tick_now = Instant::now();
            match step_rpc_conn(&mut self.rpc_conns[i], tick_now, is_rollup) {
                RpcStep::Pending => {
                    i += 1;
                }
                RpcStep::Reject { code, status, msg } => {
                    let mut conn = self.rpc_conns.swap_remove(i);
                    let json = format!("{{\"ok\":false,\"error\":\"{}\"}}", json_escape(msg));
                    let _ = write_http_json(&mut conn.stream, code, status, &json);
                    completed_any = true;
                }
                RpcStep::Ready { method, path, body } => {
                    let mut conn = self.rpc_conns.swap_remove(i);
                    self.serve_http_request(&mut conn.stream, chain, &method, &path, body);
                    completed_any = true;
                }
            }
        }
        Ok(completed_any)
    }

    fn serve_http_request(
        &mut self,
        stream: &mut TcpStream,
        chain: &Chain,
        method: &str,
        path: &str,
        body: Vec<u8>,
    ) {
        if method == "GET" {
            if let Some(hex_h) = path.strip_prefix("/block/") {
                let Some(hb) = hex_decode(hex_h.trim()) else {
                    let _ = write_http_json(
                        stream,
                        400,
                        "Bad Request",
                        r#"{"ok":false,"error":"invalid block hash hex"}"#,
                    );
                    return;
                };
                let Ok(h): Result<Hash, _> = hb.try_into() else {
                    let _ = write_http_json(
                        stream,
                        400,
                        "Bad Request",
                        r#"{"ok":false,"error":"invalid block hash length"}"#,
                    );
                    return;
                };
                if let Some(&idx) = chain.index.get(&h) {
                    if !chain.links[idx].bad && !chain.links[idx].raw.is_empty() {
                        let _ = write_http_bytes(
                            stream,
                            200,
                            "OK",
                            "application/octet-stream",
                            &chain.links[idx].raw,
                        );
                        return;
                    }
                }
                let _ = write_http_json(
                    stream,
                    404,
                    "Not Found",
                    r#"{"ok":false,"error":"block not found"}"#,
                );
                return;
            }
        }

        match (method, path) {
            ("GET", "/head") => {
                let json = if chain.spec_mode.is_rollup() {
                    let best_rh: Option<RollupHead> =
                        chain.best.and_then(|i| chain.links[i].rollup_head);
                    let cur_state = chain.canonical_state_root();
                    let parent_state_root =
                        best_rh.map_or(cur_state, |rh| rh.parent_state_root);
                    let eff_root = best_rh.map_or_else(|| effects_root(&[]), |rh| rh.effects_root);
                    let wit_root = best_rh.map_or_else(|| witness_root(&[]), |rh| rh.witness_root);
                    let pack_root = best_rh.map_or(ZERO_HASH, |rh| rh.pack);
                    format!(
                        "{{\"mode\":\"rollup\",\"height\":{},\"best_hash\":\"{}\",\"state_root\":\"{}\",\"parent_state_root\":\"{}\",\"effects_root\":\"{}\",\"witness_root\":\"{}\",\"pack\":\"{}\",\"receipt_tip\":\"{}\",\"mempool_len\":{}}}",
                        chain.height(),
                        hex_encode(&chain.best_hash()),
                        hex_encode(&cur_state),
                        hex_encode(&parent_state_root),
                        hex_encode(&eff_root),
                        hex_encode(&wit_root),
                        hex_encode(&pack_root),
                        hex_encode(&chain.receipt_chain_tip()),
                        self.mempool.len()
                    )
                } else {
                    format!(
                        "{{\"height\":{},\"best_hash\":\"{}\",\"state_root\":\"{}\",\"receipt_tip\":\"{}\",\"mempool_len\":{}}}",
                        chain.height(),
                        hex_encode(&chain.best_hash()),
                        hex_encode(&chain.canonical_state_root()),
                        hex_encode(&chain.receipt_chain_tip()),
                        self.mempool.len()
                    )
                };
                let _ = write_http_json(stream, 200, "OK", &json);
            }
            ("POST", "/tx") => {
                let raw_opt = if let Ok(s) = std::str::from_utf8(&body) {
                    let trimmed = s.trim();
                    if !trimmed.is_empty() && trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
                        hex_decode(trimmed)
                    } else {
                        Some(body)
                    }
                } else {
                    Some(body)
                };
                if chain.spec_mode.is_rollup() {
                    let decoded = raw_opt.and_then(|raw| {
                        RollupEnvelope::decode_full_exact(&raw).or_else(|| {
                            RollupTx::decode_full_exact(&raw).map(|tx| {
                                let env = RollupEnvelope::Direct(tx);
                                let h = env.permanent_hash();
                                (env, h)
                            })
                        })
                    });
                    match decoded {
                        None => {
                            let _ = write_http_json(
                                stream,
                                400,
                                "Bad Request",
                                r#"{"ok":false,"error":"invalid rollup tx wire encoding"}"#,
                            );
                        }
                        Some((env, perm_hash)) => {
                            match self.insert_rollup_mempool_tx_with_hash(chain, env, perm_hash) {
                                Ok(tx_hash) => {
                                    let json = format!(
                                        "{{\"ok\":true,\"tx_hash\":\"{}\"}}",
                                        hex_encode(&tx_hash)
                                    );
                                    let _ = write_http_json(stream, 200, "OK", &json);
                                }
                                Err(reason) => {
                                    let escaped = json_escape(reason.as_str());
                                    let json = format!("{{\"ok\":false,\"error\":\"{escaped}\"}}");
                                    let _ = write_http_json(stream, 400, "Bad Request", &json);
                                }
                            }
                        }
                    }
                } else {
                    match raw_opt.and_then(|raw| Tx::decode_exact(&raw)) {
                        None => {
                            let _ = write_http_json(
                                stream,
                                400,
                                "Bad Request",
                                r#"{"ok":false,"error":"invalid tx wire encoding"}"#,
                            );
                        }
                        Some((tx, tx_hash)) => {
                            match self.insert_mempool_tx_with_hash(chain, tx, tx_hash) {
                                Ok(tx_hash) => {
                                    let json = format!(
                                        "{{\"ok\":true,\"tx_hash\":\"{}\"}}",
                                        hex_encode(&tx_hash)
                                    );
                                    let _ = write_http_json(stream, 200, "OK", &json);
                                }
                                Err(reason) => {
                                    let escaped = json_escape(reason.as_str());
                                    let json = format!("{{\"ok\":false,\"error\":\"{escaped}\"}}");
                                    let _ = write_http_json(stream, 400, "Bad Request", &json);
                                }
                            }
                        }
                    }
                }
            }
            _ => {
                let _ = write_http_json(
                    stream,
                    404,
                    "Not Found",
                    r#"{"ok":false,"error":"not found"}"#,
                );
            }
        }
    }
}

enum RpcStep {
    Pending,
    Reject {
        code: u16,
        status: &'static str,
        msg: &'static str,
    },
    Ready {
        method: String,
        path: String,
        body: Vec<u8>,
    },
}

enum ParsedHeaders {
    Ok {
        method: String,
        path: String,
        content_len: usize,
        expect_continue: bool,
    },
    Reject {
        code: u16,
        status: &'static str,
        msg: &'static str,
    },
}

const MAX_V1_RPC_BODY_BYTES: usize = 65_536;
const MAX_ROLLUP_RPC_BODY_BYTES: usize = 1_200_000;

fn parse_http_headers(hdr_bytes: &[u8], max_content_len: usize) -> ParsedHeaders {
    let Ok(hdr_str) = std::str::from_utf8(hdr_bytes) else {
        return ParsedHeaders::Reject {
            code: 400,
            status: "Bad Request",
            msg: "malformed http request",
        };
    };
    let mut lines = hdr_str.split("\r\n");
    let Some(req_line) = lines.next() else {
        return ParsedHeaders::Reject {
            code: 400,
            status: "Bad Request",
            msg: "malformed http request",
        };
    };
    let mut parts = req_line.split_whitespace();
    let (Some(method), Some(path), Some(_version)) = (parts.next(), parts.next(), parts.next())
    else {
        return ParsedHeaders::Reject {
            code: 400,
            status: "Bad Request",
            msg: "malformed http request",
        };
    };
    if parts.next().is_some() {
        return ParsedHeaders::Reject {
            code: 400,
            status: "Bad Request",
            msg: "malformed http request",
        };
    }

    let mut seen_content_len: Option<usize> = None;
    let mut expect_continue = false;
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let Some((k, v)) = line.split_once(':') else {
            return ParsedHeaders::Reject {
                code: 400,
                status: "Bad Request",
                msg: "malformed http header",
            };
        };
        let key = k.trim();
        let val = v.trim();
        if key.eq_ignore_ascii_case("transfer-encoding") {
            return ParsedHeaders::Reject {
                code: 501,
                status: "Not Implemented",
                msg: "transfer-encoding not supported",
            };
        }
        if key.eq_ignore_ascii_case("content-length") {
            if seen_content_len.is_some() {
                return ParsedHeaders::Reject {
                    code: 400,
                    status: "Bad Request",
                    msg: "duplicate content-length",
                };
            }
            let Ok(cl) = val.parse::<usize>() else {
                return ParsedHeaders::Reject {
                    code: 400,
                    status: "Bad Request",
                    msg: "invalid content-length",
                };
            };
            if cl > max_content_len {
                return ParsedHeaders::Reject {
                    code: 400,
                    status: "Bad Request",
                    msg: "payload too large",
                };
            }
            seen_content_len = Some(cl);
        } else if key.eq_ignore_ascii_case("expect") {
            if val.eq_ignore_ascii_case("100-continue") {
                expect_continue = true;
            } else {
                return ParsedHeaders::Reject {
                    code: 417,
                    status: "Expectation Failed",
                    msg: "unsupported expect header",
                };
            }
        }
    }

    ParsedHeaders::Ok {
        method: method.to_string(),
        path: path.to_string(),
        content_len: seen_content_len.unwrap_or(0),
        expect_continue,
    }
}

fn step_rpc_conn(conn: &mut PendingRpcConn, now: Instant, is_rollup: bool) -> RpcStep {
    let max_body = if is_rollup {
        MAX_ROLLUP_RPC_BODY_BYTES
    } else {
        MAX_V1_RPC_BODY_BYTES
    };
    let mut chunk = [0u8; 8192];
    let mut eof = false;

    loop {
        let max_total = match conn.hdr_end {
            Some(he) => he + 4 + conn.content_len,
            None => 8192 + max_body,
        };
        if conn.buf.len() >= max_total {
            break;
        }
        let want = (max_total - conn.buf.len()).min(chunk.len());
        match conn.stream.read(&mut chunk[..want]) {
            Ok(0) => {
                eof = true;
                break;
            }
            Ok(n) => conn.buf.extend_from_slice(&chunk[..n]),
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => {
                return RpcStep::Reject {
                    code: 400,
                    status: "Bad Request",
                    msg: "malformed http request",
                };
            }
        }
    }

    if conn.hdr_end.is_none() {
        let search_limit = conn.buf.len().min(8192);
        if let Some(he) = conn.buf[..search_limit]
            .windows(4)
            .position(|w| w == b"\r\n\r\n")
        {
            match parse_http_headers(&conn.buf[..he], max_body) {
                ParsedHeaders::Reject { code, status, msg } => {
                    return RpcStep::Reject { code, status, msg };
                }
                ParsedHeaders::Ok {
                    method,
                    path,
                    content_len,
                    expect_continue,
                } => {
                    conn.hdr_end = Some(he);
                    conn.method = method;
                    conn.path = path;
                    conn.content_len = content_len;
                    if is_rollup && content_len > MAX_V1_RPC_BODY_BYTES {
                        conn.deadline = conn.deadline.max(now + Duration::from_millis(2000));
                    }
                    if expect_continue
                        && !conn.sent_continue
                        && conn.buf.len() < he + 4 + content_len
                    {
                        conn.sent_continue = true;
                        let _ = write_nonblocking_bounded(
                            &mut conn.stream,
                            b"HTTP/1.1 100 Continue\r\n\r\n",
                            Duration::from_millis(25),
                        );
                    }
                }
            }
        } else if conn.buf.len() >= 8192 {
            return RpcStep::Reject {
                code: 400,
                status: "Bad Request",
                msg: "malformed http request",
            };
        }
    }

    if let Some(he) = conn.hdr_end {
        let body_start = he + 4;
        let needed_end = body_start + conn.content_len;
        if conn.buf.len() >= needed_end {
            let body = conn.buf[body_start..needed_end].to_vec();
            let method = std::mem::take(&mut conn.method);
            let path = std::mem::take(&mut conn.path);
            return RpcStep::Ready { method, path, body };
        }
    }

    if eof || now >= conn.deadline {
        return RpcStep::Reject {
            code: 400,
            status: "Bad Request",
            msg: "malformed http request",
        };
    }

    RpcStep::Pending
}

/// Escape a string for safe inclusion inside a JSON string literal (`\\`, `"`, `\n`, `\r`, `\t`,
/// and `< 0x20` control characters as `\u00XX`).
pub fn json_escape(s: &str) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let b = c as u8;
                out.push_str("\\u00");
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0f) as usize] as char);
            }
            c => out.push(c),
        }
    }
    out
}

fn write_nonblocking_bounded(
    stream: &mut TcpStream,
    mut data: &[u8],
    max_wait: Duration,
) -> io::Result<()> {
    let deadline = Instant::now() + max_wait;
    while !data.is_empty() {
        match stream.write(data) {
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "http rpc socket closed on write",
                ));
            }
            Ok(n) => data = &data[n..],
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                if Instant::now() >= deadline {
                    return Err(e);
                }
                std::thread::sleep(Duration::from_micros(200));
            }
            Err(e) => return Err(e),
        }
    }
    let _ = stream.flush();
    Ok(())
}

fn write_http_bytes(
    stream: &mut TcpStream,
    code: u16,
    status: &str,
    content_type: &str,
    body: &[u8],
) -> io::Result<()> {
    let hdr = format!(
        "HTTP/1.1 {code} {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    write_nonblocking_bounded(stream, hdr.as_bytes(), Duration::from_millis(50))?;
    write_nonblocking_bounded(stream, body, Duration::from_millis(500))
}

fn write_http_json(stream: &mut TcpStream, code: u16, status: &str, body: &str) -> io::Result<()> {
    let resp = format!(
        "HTTP/1.1 {code} {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    write_nonblocking_bounded(stream, resp.as_bytes(), Duration::from_millis(50))
}
