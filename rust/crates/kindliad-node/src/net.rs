//! Eclipse-resistant `/16` subnet-bucketed peer scoring + anchor protection + dual CPU/packet
//! token buckets isolating PoW header/block sync from unproved Tx gossip (`SPEC.md` Gaps 19 & 24),
//! plus real `std::net::UdpSocket` (`:42000`) and `std::net::TcpListener` (`:8420` HTTP RPC).

use std::collections::{HashMap, HashSet};
use std::io::{self, Read, Write};
use std::net::{IpAddr, SocketAddr, TcpListener, TcpStream, UdpSocket};
use std::time::{Duration, Instant};

use kindliad_jit::FILE_MOST;
use kindliad_sha3::{hash_numb, hex_decode, hex_encode, sha3_256, Hash};

use crate::chain::{AddResult, Chain};
use crate::state::Entry;
use crate::storage::BlockStore;
use crate::wire::{
    NetMsg, PeerReassembler, Tx, BLOCK_SIZE, BLOCK_WORK, MAX_PACKET_COUNT, PACKET_MAX,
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

    pub fn try_consume(&mut self, cost: f64, now: Instant) -> bool {
        let elapsed = now.saturating_duration_since(self.last_refill).as_secs_f64();
        if elapsed > 0.0 {
            self.tokens = (self.tokens + elapsed * self.rate_per_sec).min(self.cap);
            self.last_refill = now;
        }
        if self.tokens >= cost {
            self.tokens -= cost;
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

/// Eclipse-resistant peer manager with `/16` subnet bucketing, anchor pinning, handshake cookie
/// tokens (`H(secret | ip | port)`), bounded `MAX_PEERS` LRU table, global ingress buckets, and
/// strictly isolated PoW vs Tx CPU/packet budgets.
pub struct PeerManager {
    secret: Hash,
    peers: HashMap<SocketAddr, PeerEntry>,
    anchors: HashSet<SocketAddr>,
    touch_seq: u64,
    global_pow_budget: TokenBucket,
    global_tx_budget: TokenBucket,
}

impl PeerManager {
    pub fn new(secret: Hash) -> Self {
        let now = Instant::now();
        Self {
            secret,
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
        }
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

    /// Compute the anti-spoofing handshake token for `addr` (`net.c` `net_token`).
    pub fn token_for(&self, addr: SocketAddr) -> u64 {
        let mut seed = Vec::with_capacity(50);
        seed.extend_from_slice(&self.secret);
        match addr.ip() {
            IpAddr::V4(v4) => seed.extend_from_slice(&v4.octets()),
            IpAddr::V6(v6) => seed.extend_from_slice(&v6.octets()),
        }
        seed.extend_from_slice(&addr.port().to_be_bytes());
        hash_numb(sha3_256(&seed), 0)
    }

    fn evict_lru_if_needed(&mut self) {
        if self.peers.len() < MAX_PEERS {
            return;
        }
        // Evict unproved non-anchor peers first, then the least-recently-touched non-anchor peer.
        let victim = self
            .peers
            .iter()
            .filter(|(_, p)| !p.is_anchor)
            .min_by_key(|(_, p)| (p.proved_handshake, p.seq_touch))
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

    /// Mark `addr` as handshake-proved (`yours == token_for(addr)`) and enable multi-packet reassembly.
    pub fn mark_handshake_proved(&mut self, addr: SocketAddr, peer_token: u64, now: Instant) {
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
    /// Enforces both the global class ingress bucket and the per-peer class bucket.
    /// PoW sync messages draw ONLY from PoW budgets; unproved Tx gossip draws ONLY from Tx budgets.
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
        let global_ok = match class {
            TrafficClass::PowSync => self.global_pow_budget.try_consume(cost, now),
            TrafficClass::TxGossip => self.global_tx_budget.try_consume(cost, now),
        };
        if !global_ok {
            return false;
        }
        let entry = self.observe(addr, now);
        match class {
            TrafficClass::PowSync => entry.pow_budget.try_consume(cost, now),
            TrafficClass::TxGossip => entry.tx_budget.try_consume(cost, now),
        }
    }

    /// Ingest one raw UDP packet from `addr`, enforcing global + per-peer budgets and refusing
    /// multi-packet reassembly for unproved peers (zero `PeerReassembler` allocation before handshake).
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
        let index = pkt[5];
        let count = pkt[6];
        if count == 0 || (count as usize) > MAX_PACKET_COUNT || index >= count {
            return None;
        }
        if index + 1 < count && pkt.len() != PACKET_MAX {
            return None;
        }
        let class = if kind == b't' {
            TrafficClass::TxGossip
        } else {
            TrafficClass::PowSync
        };
        if !self.admit_message(addr, class, 1.0, now) {
            return None;
        }
        let assembled = if count == 1 {
            Some((kind, pkt[7..].to_vec()))
        } else {
            let entry = self.peers.get_mut(&addr)?;
            if !entry.proved_handshake {
                return None;
            }
            entry
                .reassembler
                .get_or_insert_with(PeerReassembler::new)
                .ingest(pkt, true)
        }?;
        match NetMsg::decode_payload(assembled.0, &assembled.1) {
            Some(msg) => Some(msg),
            None => {
                self.penalize(addr, Penalty::InvalidMessage, now);
                None
            }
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
        let mut chosen = Vec::with_capacity(degree.min(candidates.len()));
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
            if !chosen.contains(&a) {
                *per_subnet.entry(SubnetBucket::of(&a)).or_insert(0) += 1;
                chosen.push(a);
            }
        }

        // (2) Rank non-anchor non-graylisted candidates by score descending
        let mut ranked: Vec<(SocketAddr, f64)> = candidates
            .iter()
            .filter(|a| !chosen.contains(a) && !self.is_graylisted(a))
            .map(|a| {
                let sc = self.peers.get(a).map(|p| p.score).unwrap_or(INITIAL_SCORE);
                (*a, sc)
            })
            .collect();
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

impl<K: std::hash::Hash + Eq> RequestBackoff<K> {
    pub fn new(base: Duration, max: Duration) -> Self {
        Self {
            base,
            max,
            entries: HashMap::new(),
        }
    }

    pub fn should_request(&mut self, key: K, now: Instant) -> bool {
        match self.entries.get_mut(&key) {
            None => {
                self.entries.insert(key, (now + self.base, self.base, 1));
                true
            }
            Some((next_allowed, window, attempts)) => {
                if now >= *next_allowed {
                    *window = (*window * 2).min(self.max);
                    *next_allowed = now + *window;
                    *attempts = attempts.saturating_add(1);
                    true
                } else {
                    false
                }
            }
        }
    }

    pub fn clear(&mut self, key: &K) {
        self.entries.remove(key);
    }
}

/// Validate a candidate mempool transaction against static consensus limits and current account
/// WOTS key/fee balance on `chain`.
pub fn validate_mempool_tx(chain: &Chain, tx: &Tx) -> Result<Hash, &'static str> {
    if tx.work > BLOCK_WORK || tx.size > BLOCK_SIZE || tx.body.len() >= FILE_MOST {
        return Err("transaction exceeds consensus work or size limit");
    }
    if tx.size < tx.wire_bytes() {
        return Err("size is less than the bytes of the transaction");
    }
    let Entry::User { key, coin } = chain.entry(tx.from) else {
        return Err("the account cannot pay the fee");
    };
    if coin < tx.fees {
        return Err("the account cannot pay the fee");
    }
    if !tx.verify_signed(chain.start, chain.level, key) {
        return Err("the signature is not of the account's key");
    }
    Ok(tx.hash())
}

/// Live non-blocking UDP (`:42000`) + HTTP/1.1 RPC (`:8420`) network endpoint.
pub struct NodeEndpoint {
    pub udp: UdpSocket,
    pub rpc: TcpListener,
    pub peers: PeerManager,
    pub mempool: Vec<Tx>,
    out_seq: u32,
}

impl NodeEndpoint {
    /// Bind non-blocking UDP P2P and TCP HTTP RPC sockets.
    pub fn bind(udp_addr: SocketAddr, rpc_addr: SocketAddr, secret: Hash) -> io::Result<Self> {
        let udp = UdpSocket::bind(udp_addr)?;
        udp.set_nonblocking(true)?;
        let rpc = TcpListener::bind(rpc_addr)?;
        rpc.set_nonblocking(true)?;
        Ok(Self {
            udp,
            rpc,
            peers: PeerManager::new(secret),
            mempool: Vec::new(),
            out_seq: 1,
        })
    }

    pub fn udp_local_addr(&self) -> io::Result<SocketAddr> {
        self.udp.local_addr()
    }

    pub fn rpc_local_addr(&self) -> io::Result<SocketAddr> {
        self.rpc.local_addr()
    }

    /// Fragment and transmit a [`NetMsg`] over UDP to `dst`.
    pub fn send_udp(&mut self, dst: SocketAddr, msg: &NetMsg) -> io::Result<()> {
        let name = self.out_seq;
        self.out_seq = self.out_seq.wrapping_add(1);
        let Some(pkts) = msg.to_packets(name) else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "NetMsg exceeds MAX_PACKET_COUNT",
            ));
        };
        for pkt in pkts {
            let _ = self.udp.send_to(&pkt, dst)?;
        }
        Ok(())
    }

    /// Initiate a cookie handshake with `peer`.
    pub fn send_hello(&mut self, peer: SocketAddr, chain: &Chain) -> io::Result<()> {
        let my_cookie = self.peers.token_for(peer);
        let msg = NetMsg::Hello {
            start: chain.start,
            level: chain.level as u64,
            mine: my_cookie,
            yours: 0,
            ask: 1,
            who: 0,
        };
        self.send_udp(peer, &msg)
    }

    fn insert_mempool_tx(&mut self, chain: &Chain, tx: Tx) -> Result<Hash, &'static str> {
        let tx_hash = validate_mempool_tx(chain, &tx)?;
        if self.mempool.iter().any(|existing| existing.hash() == tx_hash) {
            return Ok(tx_hash);
        }
        if self.mempool.len() >= MAX_MEMPOOL_TXS {
            return Err("mempool full");
        }
        self.mempool.push(tx);
        Ok(tx_hash)
    }

    /// Process at most one pending UDP datagram. Returns `Ok(true)` if a datagram was read.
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
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(false),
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
                if start != chain.start || level != chain.level as u64 {
                    self.peers.penalize(peer, Penalty::ProtocolViolation, now);
                    return Ok(true);
                }
                let expected = self.peers.token_for(peer);
                if yours == expected && mine != 0 {
                    self.peers.mark_handshake_proved(peer, mine, now);
                }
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
            other => {
                if !self.peers.is_handshake_proved(&peer) {
                    return Ok(true);
                }
                match other {
                    NetMsg::Tip { hash } => {
                        if !chain.index.contains_key(&hash) {
                            if let Some(pe) = self.peers.peer(&peer) {
                                let req = NetMsg::Get {
                                    yours: pe.peer_token,
                                    hashes: vec![hash],
                                };
                                let _ = self.send_udp(peer, &req);
                            }
                        }
                    }
                    NetMsg::Get { yours, hashes } => {
                        if yours == self.peers.token_for(peer) {
                            for h in hashes.into_iter().take(8) {
                                if let Some(&idx) = chain.index.get(&h) {
                                    if !chain.links[idx].bad {
                                        let blk = NetMsg::Block {
                                            raw: chain.links[idx].raw.clone(),
                                        };
                                        let _ = self.send_udp(peer, &blk);
                                    }
                                }
                            }
                        }
                    }
                    NetMsg::Block { raw } => {
                        self.handle_incoming_block(peer, &raw, chain, store.as_deref_mut(), now, unix_secs)?;
                    }
                    NetMsg::Blocks { blocks } => {
                        for raw in blocks {
                            self.handle_incoming_block(peer, &raw, chain, store.as_deref_mut(), now, unix_secs)?;
                        }
                    }
                    NetMsg::Tx { raw } => {
                        match Tx::decode_exact(&raw) {
                            Some((tx, _)) => {
                                if self.insert_mempool_tx(chain, tx).is_err() {
                                    self.peers.penalize(peer, Penalty::InvalidMessage, now);
                                }
                            }
                            None => self.peers.penalize(peer, Penalty::InvalidMessage, now),
                        }
                    }
                    NetMsg::Next { .. } | NetMsg::Heads { .. } | NetMsg::Hello { .. } => {}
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
        let Some(blk) = crate::wire::Block::decode(raw) else {
            self.peers.penalize(peer, Penalty::InvalidMessage, now);
            return Ok(());
        };
        let bhash = blk.hash();
        match chain.add_block(raw, Some(unix_secs)) {
            AddResult::Took => {
                let bad = chain
                    .index
                    .get(&bhash)
                    .is_none_or(|&idx| chain.links[idx].bad);
                if bad {
                    self.peers.penalize(peer, Penalty::InvalidMessage, now);
                } else {
                    self.peers.reward_pow_delivery(peer, now);
                    if let Some(st) = store {
                        st.append_block(raw)?;
                    }
                }
            }
            AddResult::Void => {
                self.peers.penalize(peer, Penalty::InvalidMessage, now);
            }
            AddResult::Have | AddResult::Lone | AddResult::Soon => {}
        }
        Ok(())
    }

    /// Accept and serve at most one HTTP/1.1 RPC connection (`GET /head`, `POST /tx`).
    pub fn poll_rpc_once(&mut self, chain: &Chain) -> io::Result<bool> {
        let (mut stream, _) = match self.rpc.accept() {
            Ok(pair) => pair,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(false),
            Err(e) => return Err(e),
        };
        let deadline = Instant::now() + Duration::from_millis(500);
        stream.set_nonblocking(false)?;
        stream.set_read_timeout(Some(Duration::from_millis(500)))?;
        stream.set_write_timeout(Some(Duration::from_millis(500)))?;

        let Some((method, path, body)) = read_http_request(&mut stream, deadline) else {
            let _ = write_http_json(&mut stream, 400, "Bad Request", r#"{"ok":false,"error":"malformed http request"}"#);
            return Ok(true);
        };

        match (method.as_str(), path.as_str()) {
            ("GET", "/head") => {
                let json = format!(
                    "{{\"height\":{},\"best_hash\":\"{}\",\"state_root\":\"{}\",\"receipt_tip\":\"{}\",\"mempool_len\":{}}}",
                    chain.height(),
                    hex_encode(&chain.best_hash()),
                    hex_encode(&chain.canonical_state_root()),
                    hex_encode(&chain.receipt_chain_tip()),
                    self.mempool.len()
                );
                let _ = write_http_json(&mut stream, 200, "OK", &json);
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
                match raw_opt.and_then(|raw| Tx::decode_exact(&raw)) {
                    None => {
                        let _ = write_http_json(
                            &mut stream,
                            400,
                            "Bad Request",
                            r#"{"ok":false,"error":"invalid tx wire encoding"}"#,
                        );
                    }
                    Some((tx, _)) => match self.insert_mempool_tx(chain, tx) {
                        Ok(tx_hash) => {
                            let json = format!(
                                "{{\"ok\":true,\"tx_hash\":\"{}\"}}",
                                hex_encode(&tx_hash)
                            );
                            let _ = write_http_json(&mut stream, 200, "OK", &json);
                        }
                        Err(reason) => {
                            let escaped = json_escape(reason);
                            let json = format!("{{\"ok\":false,\"error\":\"{escaped}\"}}");
                            let _ = write_http_json(&mut stream, 400, "Bad Request", &json);
                        }
                    },
                }
            }
            _ => {
                let _ = write_http_json(
                    &mut stream,
                    404,
                    "Not Found",
                    r#"{"ok":false,"error":"not found"}"#,
                );
            }
        }
        Ok(true)
    }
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

fn read_http_request(stream: &mut TcpStream, deadline: Instant) -> Option<(String, String, Vec<u8>)> {
    let mut buf = Vec::with_capacity(2048);
    let mut chunk = [0u8; 1024];
    let hdr_end = loop {
        if let Some(pos) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
            break pos;
        }
        if buf.len() >= 8192 {
            return None;
        }
        let rem = deadline.checked_duration_since(Instant::now())?;
        if rem.is_zero() {
            return None;
        }
        stream.set_read_timeout(Some(rem)).ok()?;
        let n = match stream.read(&mut chunk) {
            Ok(0) => return None,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => return None,
        };
        buf.extend_from_slice(&chunk[..n]);
    };

    let hdr_str = std::str::from_utf8(&buf[..hdr_end]).ok()?;
    let mut lines = hdr_str.split("\r\n");
    let req_line = lines.next()?;
    let mut parts = req_line.split_whitespace();
    let method = parts.next()?.to_string();
    let path = parts.next()?.to_string();

    let mut content_len = 0usize;
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                content_len = v.trim().parse::<usize>().ok()?;
            }
        }
    }
    if content_len > 65_536 {
        return None;
    }

    let body_start = hdr_end.checked_add(4)?;
    let already = buf.len().checked_sub(body_start)?;
    let initial_take = already.min(content_len);
    let initial_end = body_start.checked_add(initial_take)?;
    let mut body = Vec::with_capacity(content_len.min(4096));
    body.extend_from_slice(&buf[body_start..initial_end]);
    while body.len() < content_len {
        let rem = deadline.checked_duration_since(Instant::now())?;
        if rem.is_zero() {
            return None;
        }
        stream.set_read_timeout(Some(rem)).ok()?;
        let want = (content_len - body.len()).min(chunk.len());
        let n = match stream.read(&mut chunk[..want]) {
            Ok(0) => return None,
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => return None,
        };
        body.extend_from_slice(&chunk[..n]);
    }
    Some((method, path, body))
}

fn write_http_json(stream: &mut TcpStream, code: u16, status: &str, body: &str) -> io::Result<()> {
    let resp = format!(
        "HTTP/1.1 {code} {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    stream.write_all(resp.as_bytes())?;
    stream.flush()
}
