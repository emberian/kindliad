//! Canonical heaviest-chain fork choice (`Kindliad/Chain/ForkChoice.lean` in `SpecMode::Kindliad`,
//! `clang/chain.c` in `SpecMode::KindeliaC`), block mining helper, and snapshot-assisted chain reorgs.

use core::cmp::Ordering;
use std::collections::HashMap;

use kindliad_jit::{Book, BookMark, Heap, Val};
use kindliad_sha3::{
    accumulate_work, diff_at_with_mode, diff_meets, mine_pow, Diff, Hash, SpecMode, U256,
};

use crate::exec::{block_apply, ExecBackend};
use crate::state::{
    effects_root, map_none, state_get, state_root, vm_init, Entry, TxReceipt, VmTypes,
    WitnessedReceipt,
};
use crate::wire::{Block, Head, Tx, BLOCK_BYTES, BLOCK_SIZE};

/// Zero hash (parent of height-0 genesis block).
pub const ZERO_HASH: Hash = [0u8; 32];

/// One validated header/block node in the chain tree.
#[derive(Clone, Debug)]
pub struct ChainLink {
    pub hash: Hash,
    pub head: Head,
    pub prev: Option<usize>,
    pub height: u64,
    pub time: u64,
    pub pack: Hash,
    pub work: U256,
    pub bad: bool,
    pub raw: Vec<u8>,
}

/// Snapshot of a kept state after an applied block on the canonical line.
struct Snapshot {
    root: Val,
    mark: BookMark,
}

/// Result of submitting a block to [`Chain::add_block`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddResult {
    Took,
    Have,
    Lone,
    Soon,
    Void,
}

/// Full consensus chain state supporting both [`SpecMode::Kindliad`] (default: wide `U256` work
/// + deterministic lower-LE-hash tie-break) and [`SpecMode::KindeliaC`] (`u128` clamped work +
/// first-seen tie-break).
pub struct Chain {
    pub start: u64,
    pub level: u32,
    pub backend: ExecBackend,
    pub spec_mode: SpecMode,
    pub book: Book,
    pub vt: VmTypes,
    pub heap: Heap,
    pub links: Vec<ChainLink>,
    pub index: HashMap<Hash, usize>,
    pub line: Vec<usize>,
    pub best: Option<usize>,
    pub at: Option<usize>,
    pub root: Val,
    pub origin_mark: BookMark,
    snapshots: HashMap<usize, Snapshot>,
    pub last_receipts: Vec<TxReceipt>,
    pub receipt_chain: Vec<WitnessedReceipt>,
}

impl Chain {
    /// Create a new chain under [`SpecMode::Kindliad`] (default).
    pub fn new(start: u64, level: u32, backend: ExecBackend) -> Self {
        Self::with_spec_mode(start, level, backend, SpecMode::Kindliad)
    }

    /// Create a new chain with explicit [`SpecMode`].
    pub fn with_spec_mode(
        start: u64,
        level: u32,
        backend: ExecBackend,
        spec_mode: SpecMode,
    ) -> Self {
        let mut book = Book::with_spec_mode(spec_mode);
        let vt = vm_init(&mut book);
        let mut heap = Heap::new();
        let root = map_none(&mut heap, &book, &vt);
        let origin_mark = book.mark();
        Self {
            start,
            level,
            backend,
            spec_mode,
            book,
            vt,
            heap,
            links: Vec::new(),
            index: HashMap::new(),
            line: Vec::new(),
            best: None,
            at: None,
            root,
            origin_mark,
            snapshots: HashMap::new(),
            last_receipts: Vec::new(),
            receipt_chain: Vec::new(),
        }
    }

    #[inline]
    pub fn retained_snapshot_count(&self) -> usize {
        self.snapshots.len()
    }

    #[inline]
    pub fn best_work(&self) -> U256 {
        self.best
            .map(|i| self.links[i].work)
            .unwrap_or(U256::ZERO)
    }

    #[inline]
    pub fn height(&self) -> u64 {
        self.best.map(|i| self.links[i].height + 1).unwrap_or(0)
    }

    #[inline]
    pub fn best_hash(&self) -> Hash {
        self.best.map(|i| self.links[i].hash).unwrap_or(ZERO_HASH)
    }

    pub fn entry(&self, addr: Hash) -> Entry {
        let mut dummy = 0u64;
        state_get(&self.heap, &self.book, &self.vt, self.root, addr, &mut dummy)
    }

    pub fn canonical_state_root(&self) -> Hash {
        state_root(&self.heap, &self.book, &self.vt, self.root)
    }

    /// Off-wire `receiptChainTip` (`sha3_256(&[0x00])` when empty, else `last.digest()`).
    pub fn receipt_chain_tip(&self) -> Hash {
        WitnessedReceipt::chain_tip(&self.receipt_chain)
    }

    /// Whether candidate link `cand` is strictly preferred over `curr` under `self.spec_mode`.
    ///
    /// - [`SpecMode::Kindliad`]: matches `chainBetter` in `Kindliad/Chain/ForkChoice.lean`:
    ///   1. Higher 256-bit cumulative ASERT work (`U256`);
    ///   2. On equal work, lexicographically smaller `head_hash` in little-endian 256-bit integer
    ///      order (`U256::from_hash_le`), compared from tip back toward genesis;
    ///   3. Injective fallback on 5-word header fields (`prev`, `time`, `nonc`, `mine`, `pack`)
    ///      from tip back toward genesis.
    /// - [`SpecMode::KindeliaC`]: matches `clang/chain.c` (`cand.work > curr.work` strictly;
    ///   ties keep the first-seen chain).
    pub fn link_better(&self, cand: usize, curr: usize) -> bool {
        if cand == curr {
            return false;
        }
        match self.spec_mode {
            SpecMode::KindeliaC => self.links[cand].work > self.links[curr].work,
            SpecMode::Kindliad => {
                match self.links[cand].work.cmp(&self.links[curr].work) {
                    Ordering::Greater => return true,
                    Ordering::Less => return false,
                    Ordering::Equal => {}
                }
                let mut p1 = Some(cand);
                let mut p2 = Some(curr);
                loop {
                    match (p1, p2) {
                        (None, None) => break,
                        (None, Some(_)) => return true,
                        (Some(_), None) => return false,
                        (Some(i1), Some(i2)) => {
                            if i1 == i2 {
                                break;
                            }
                            let h1 = U256::from_hash_le(self.links[i1].hash);
                            let h2 = U256::from_hash_le(self.links[i2].hash);
                            match h1.cmp(&h2) {
                                Ordering::Less => return true,
                                Ordering::Greater => return false,
                                Ordering::Equal => {
                                    p1 = self.links[i1].prev;
                                    p2 = self.links[i2].prev;
                                }
                            }
                        }
                    }
                }
                let mut p1 = Some(cand);
                let mut p2 = Some(curr);
                loop {
                    match (p1, p2) {
                        (None, None) => return false,
                        (None, Some(_)) => return true,
                        (Some(_), None) => return false,
                        (Some(i1), Some(i2)) => {
                            if i1 == i2 {
                                return false;
                            }
                            let hd1 = &self.links[i1].head;
                            let hd2 = &self.links[i2].head;
                            let f1 = [
                                U256::from_hash_le(hd1.prev),
                                U256::from_u64(hd1.time),
                                U256::from_u64(hd1.nonc),
                                U256::from_hash_le(hd1.mine),
                                U256::from_hash_le(hd1.pack),
                            ];
                            let f2 = [
                                U256::from_hash_le(hd2.prev),
                                U256::from_u64(hd2.time),
                                U256::from_u64(hd2.nonc),
                                U256::from_hash_le(hd2.mine),
                                U256::from_hash_le(hd2.pack),
                            ];
                            match f1.cmp(&f2) {
                                Ordering::Less => return true,
                                Ordering::Greater => return false,
                                Ordering::Equal => {
                                    p1 = self.links[i1].prev;
                                    p2 = self.links[i2].prev;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn rewind_to(&mut self, target: Option<usize>) {
        // Release snapshots after target height
        let from_h = match target {
            None => 0usize,
            Some(p) => (self.links[p].height + 1) as usize,
        };
        for h in from_h..self.line.len() {
            let p = self.line[h];
            if let Some(snap) = self.snapshots.remove(&p) {
                self.heap.val_lose(snap.root);
            }
        }
        self.line.truncate(from_h);
        self.receipt_chain.truncate(from_h);
        self.last_receipts.clear();
        self.heap.val_lose(self.root);
        match target {
            None => {
                self.root = map_none(&mut self.heap, &self.book, &self.vt);
                self.book.undo(self.origin_mark);
            }
            Some(p) => {
                let snap = self.snapshots.get(&p).expect("target snapshot must exist");
                self.root = self.heap.val_hold(snap.root);
                self.book.undo(snap.mark);
            }
        }
        self.at = target;
    }

    fn apply_place(&mut self, place: usize) -> bool {
        let (height, block_hash, raw) = {
            let l = &self.links[place];
            (l.height, l.hash, l.raw.clone())
        };
        let Some(block) = Block::decode(&raw) else {
            return false;
        };
        let pre_state_root = state_root(&self.heap, &self.book, &self.vt, self.root);
        match block_apply(
            &mut self.book,
            &self.vt,
            &mut self.heap,
            &mut self.root,
            &block,
            self.start,
            self.level,
            height,
            self.backend,
        ) {
            Ok(tx_receipts) => {
                let post_state_root = state_root(&self.heap, &self.book, &self.vt, self.root);
                let prev_receipt = WitnessedReceipt::next_prev_receipt(&self.receipt_chain);
                let eff_root = effects_root(&tx_receipts);
                self.receipt_chain.push(WitnessedReceipt {
                    height,
                    prev_receipt,
                    block_hash,
                    pre_state_root,
                    post_state_root,
                    effects_root: eff_root,
                });
                self.at = Some(place);
                self.last_receipts = tx_receipts;
                let held = self.heap.val_hold(self.root);
                let snap = Snapshot {
                    root: held,
                    mark: self.book.mark(),
                };
                if let Some(old) = self.snapshots.insert(place, snap) {
                    self.heap.val_lose(old.root);
                }
                true
            }
            Err(_) => false,
        }
    }

    fn mark_bad(&mut self, place: usize) {
        self.links[place].bad = true;
        for i in (place + 1)..self.links.len() {
            if let Some(prev) = self.links[i].prev {
                if self.links[prev].bad {
                    self.links[i].bad = true;
                }
            }
        }
    }

    fn stand_at(&mut self, target: Option<usize>) -> bool {
        let mut cursor = target;
        let mut path = Vec::new();
        while let Some(p) = cursor {
            if self.snapshots.contains_key(&p) && self.is_on_line(p) {
                break;
            }
            path.push(p);
            cursor = self.links[p].prev;
        }
        if cursor != self.at {
            self.rewind_to(cursor);
        }
        for p in path.into_iter().rev() {
            if !self.apply_place(p) {
                self.mark_bad(p);
                return false;
            }
            self.line.push(p);
            let h = self.links[p].height;
            self.thin_snapshots(h);
        }
        true
    }

    /// Exponentially thin retained canonical snapshots across 15 octaves (`128 * 2^j`, matching
    /// `clang/chain.c` `KEEP = 128` + `2^15` checkpoints): keeps all newest 128 blocks for `O(1)`
    /// shallow reorgs, 64 exponentially spaced checkpoints per octave, and every `32,768`-height
    /// anchor for bounded replay on arbitrarily deep reorgs without leaking kept-heap roots.
    fn thin_snapshots(&mut self, height: u64) {
        const SNAP_KEEP: u64 = 128;
        for j in 0..15u32 {
            let span = SNAP_KEEP << j;
            if height >= span {
                let back = height - span;
                if back % (2u64 << j) != 0 {
                    if let Some(&old_place) = self.line.get(back as usize) {
                        if let Some(snap) = self.snapshots.remove(&old_place) {
                            self.heap.val_lose(snap.root);
                        }
                    }
                }
            }
        }
    }

    fn is_on_line(&self, place: usize) -> bool {
        let h = self.links[place].height as usize;
        h < self.line.len() && self.line[h] == place
    }

    fn select_best(&mut self) {
        loop {
            let mut best: Option<usize> = None;
            for i in 0..self.links.len() {
                if self.links[i].bad {
                    continue;
                }
                let take = match best {
                    None => self.spec_mode == SpecMode::Kindliad || self.links[i].work > U256::ZERO,
                    Some(curr) => self.link_better(i, curr),
                };
                if take {
                    best = Some(i);
                }
            }
            self.best = best;
            if self.stand_at(best) {
                return;
            }
        }
    }

    /// Validate and insert a raw block into the chain tree.
    ///
    /// If `now_secs` is `Some(now)`, rejects blocks whose timestamp exceeds `now + LEAD_SECS`
    /// with [`AddResult::Soon`]. Pass `None` during offline/disk replay.
    pub fn add_block(&mut self, raw: &[u8], now_secs: Option<u64>) -> AddResult {
        if raw.len() < BLOCK_BYTES as usize || raw.len() > (BLOCK_BYTES + BLOCK_SIZE) as usize {
            return AddResult::Void;
        }
        let Some(block) = Block::decode(raw) else {
            return AddResult::Void;
        };
        let head = block.head();
        let hash = head.hash();
        if self.index.contains_key(&hash) {
            return AddResult::Have;
        }

        let (prev, height, prev_work, prev_bad, after) = if head.prev == ZERO_HASH {
            (None, 0u64, U256::ZERO, false, self.start)
        } else if let Some(&p) = self.index.get(&head.prev) {
            let pl = &self.links[p];
            (Some(p), pl.height + 1, pl.work, pl.bad, pl.time)
        } else {
            return AddResult::Lone;
        };

        let diff = diff_at_with_mode(self.start, self.level, height, after, self.spec_mode);
        if head.time < after || !diff_meets(diff, hash) {
            return AddResult::Void;
        }
        if let Some(now) = now_secs {
            if head.time > now.saturating_add(crate::wire::LEAD_SECS) {
                return AddResult::Soon;
            }
        }

        let work = accumulate_work(prev_work, diff, self.spec_mode);
        let place = self.links.len();
        self.links.push(ChainLink {
            hash,
            head,
            prev,
            height,
            time: head.time,
            pack: head.pack,
            work,
            bad: prev_bad,
            raw: raw.to_vec(),
        });
        self.index.insert(hash, place);

        let takes_lead = match self.best {
            None => self.spec_mode == SpecMode::Kindliad || work > U256::ZERO,
            Some(curr) => self.link_better(place, curr),
        };
        if !prev_bad && takes_lead {
            self.best = Some(place);
            if !self.stand_at(Some(place)) {
                self.select_best();
            }
        }
        AddResult::Took
    }

    /// Force full execution/WOTS verification of link `place` (even if it sits on a lower-work
    /// side branch) and restore the canonical heaviest tip afterward.
    pub fn verify_link_applied(&mut self, place: usize) -> bool {
        if place >= self.links.len() || self.links[place].bad {
            return false;
        }
        if self.is_on_line(place) || self.snapshots.contains_key(&place) {
            return true;
        }
        let saved_best = self.best;
        let ok = self.stand_at(Some(place));
        self.best = saved_best;
        if !self.stand_at(saved_best) {
            self.select_best();
        }
        ok && !self.links[place].bad
    }

    /// Next difficulty for mining on top of the current best block.
    pub fn next_diff(&self) -> (Hash, u64, u64, Diff) {
        match self.best {
            None => {
                let d = diff_at_with_mode(self.start, self.level, 0, self.start, self.spec_mode);
                (ZERO_HASH, 0, self.start, d)
            }
            Some(p) => {
                let l = &self.links[p];
                let d =
                    diff_at_with_mode(self.start, self.level, l.height + 1, l.time, self.spec_mode);
                (l.hash, l.height + 1, l.time, d)
            }
        }
    }
}

/// Mine a valid block extending `prev` at `time` with `txns` using SIMD `mine_pow`.
pub fn mine_block(
    prev: Hash,
    time: u64,
    mine: Hash,
    txns: Vec<Tx>,
    diff: Diff,
    start_nonce: u64,
    max_iters: u64,
) -> Option<(Block, Head, Hash)> {
    let mut blk = Block {
        prev,
        time,
        nonc: 0,
        mine,
        txns,
    };
    let core = blk.core_hash();
    let (nonce, hash) = mine_pow(core, diff, start_nonce, max_iters)?;
    blk.nonc = nonce;
    let head = blk.head();
    debug_assert_eq!(head.hash(), hash);
    Some((blk, head, hash))
}
