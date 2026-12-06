//! Canonical heaviest-chain fork choice (`Kindliad/Chain/ForkChoice.lean` in `SpecMode::Kindliad`,
//! `clang/chain.c` in `SpecMode::KindeliaC`), block mining helper, and snapshot-assisted chain reorgs.

use core::cmp::Ordering;
use std::collections::{HashMap, HashSet};

use kindliad_jit::{
    Book, BookMark, Heap, IncrementalJit, Val, DEFAULT_FLOW_WORDS, DEFAULT_RUN_CELLS,
};
use kindliad_sha3::{
    accumulate_work, diff_at_with_mode, diff_meets, mine_pow, Diff, Hash, SpecMode, U256,
};

use crate::exec::{block_apply, block_apply_merkle, ExecBackend};
use crate::state::{
    effects_root, map_none, state_get, state_root, vm_init, Entry, MerkleArena, TxReceipt,
    VmTypes, WitnessedReceipt,
};
use crate::wire::{Block, Head, Tx};

/// Zero hash (parent of height-0 genesis block).
pub const ZERO_HASH: Hash = [0u8; 32];

/// One validated header/block node in the chain tree.
#[derive(Clone, Debug)]
pub struct ChainLink {
    pub hash: Hash,
    pub head: Head,
    pub prev: Option<usize>,
    pub first_child: Option<usize>,
    pub next_sibling: Option<usize>,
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
    merkle_root: u32,
}

#[inline]
fn same_book_mark(a: BookMark, b: BookMark) -> bool {
    a.types == b.types && a.defs == b.defs && a.files == b.files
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
    pub active_tips: Vec<usize>,
    pub best: Option<usize>,
    pub at: Option<usize>,
    pub root: Val,
    pub merkle: MerkleArena,
    pub merkle_root: u32,
    merkle_gc_threshold: usize,
    pub jit_cache: IncrementalJit,
    pub origin_mark: BookMark,
    snapshots: HashMap<usize, Snapshot>,
    verified_side_links: HashSet<usize>,
    pub last_receipts: Vec<TxReceipt>,
    pub receipt_chain: Vec<WitnessedReceipt>,
}

impl Chain {
    /// Minimum `MerkleArena` node count before triggering `gc_compact` (`1_000_000` nodes).
    pub const MERKLE_GC_MIN_NODES: usize = 1_000_000;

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
        let mut heap = Heap::with_run_capacity(DEFAULT_RUN_CELLS, DEFAULT_FLOW_WORDS);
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
            active_tips: Vec::new(),
            best: None,
            at: None,
            root,
            merkle: MerkleArena::new(),
            merkle_root: MerkleArena::EMPTY_ROOT,
            merkle_gc_threshold: Self::MERKLE_GC_MIN_NODES,
            jit_cache: IncrementalJit::new(),
            origin_mark,
            snapshots: HashMap::new(),
            verified_side_links: HashSet::new(),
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

    /// `O(1)` canonical state root from the persistent COW `MerkleArena` (`0` SHA3 hashes).
    #[inline]
    pub fn canonical_state_root(&self) -> Hash {
        let h = self.merkle.root_hash(self.merkle_root);
        debug_assert_eq!(h, state_root(&self.heap, &self.book, &self.vt, self.root));
        h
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
                self.merkle_root = MerkleArena::EMPTY_ROOT;
                self.book.undo(self.origin_mark);
                self.jit_cache.truncate_to_book_mark(self.origin_mark);
            }
            Some(p) => {
                let snap = self.snapshots.get(&p).expect("target snapshot must exist");
                self.root = self.heap.val_hold(snap.root);
                self.merkle_root = snap.merkle_root;
                self.book.undo(snap.mark);
                self.jit_cache.truncate_to_book_mark(snap.mark);
            }
        }
        self.at = target;
        self.maybe_gc_merkle();
    }

    fn apply_place_decoded(
        &mut self,
        place: usize,
        block: &Block,
        tx_hashes: Option<&[Hash]>,
    ) -> bool {
        let (height, block_hash) = {
            let l = &self.links[place];
            (l.height, l.hash)
        };
        let pre_state_root = self.merkle.root_hash(self.merkle_root);
        match block_apply_merkle(
            &mut self.book,
            &self.vt,
            &mut self.heap,
            &mut self.root,
            &mut self.merkle,
            &mut self.merkle_root,
            &mut self.jit_cache,
            block,
            tx_hashes,
            self.start,
            self.level,
            height,
            self.backend,
        ) {
            Ok(tx_receipts) => {
                let post_state_root = self.merkle.root_hash(self.merkle_root);
                if (height & 255) == 0 {
                    assert_eq!(
                        post_state_root,
                        state_root(&self.heap, &self.book, &self.vt, self.root),
                        "MerkleArena root_hash diverged from canonical state_root at height {height}"
                    );
                }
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
                    merkle_root: self.merkle_root,
                };
                if let Some(old) = self.snapshots.insert(place, snap) {
                    self.heap.val_lose(old.root);
                }
                true
            }
            Err(_) => false,
        }
    }

    fn apply_place(&mut self, place: usize) -> bool {
        let Some((block, tx_hashes)) = Block::decode_with_tx_hashes(&self.links[place].raw) else {
            return false;
        };
        self.apply_place_decoded(place, &block, Some(&tx_hashes))
    }

    fn mark_bad(&mut self, place: usize) {
        let parent = self.links[place].prev;
        let mut stack = vec![place];
        while let Some(u) = stack.pop() {
            self.links[u].bad = true;
            self.links[u].raw = Vec::new();
            self.verified_side_links.remove(&u);
            if let Ok(pos) = self.active_tips.binary_search(&u) {
                self.active_tips.remove(pos);
            }
            let mut child_opt = self.links[u].first_child;
            while let Some(c) = child_opt {
                if !self.links[c].bad || !self.links[c].raw.is_empty() {
                    stack.push(c);
                }
                child_opt = self.links[c].next_sibling;
            }
        }
        if let Some(p) = parent {
            if !self.links[p].bad {
                let p_work = self.links[p].work;
                let mut has_dominating_child = false;
                let mut child_opt = self.links[p].first_child;
                while let Some(c) = child_opt {
                    if !self.links[c].bad && self.links[c].work > p_work {
                        has_dominating_child = true;
                        break;
                    }
                    child_opt = self.links[c].next_sibling;
                }
                if !has_dominating_child {
                    if let Err(pos) = self.active_tips.binary_search(&p) {
                        self.active_tips.insert(pos, p);
                    }
                }
            }
        }
    }

    fn stand_at(&mut self, target: Option<usize>) -> bool {
        self.stand_at_with_decoded(target, None)
    }

    fn stand_at_with_decoded(
        &mut self,
        target: Option<usize>,
        predecoded: Option<(usize, &Block, &[Hash])>,
    ) -> bool {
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
            let applied = match predecoded {
                Some((dp, blk, hs)) if dp == p => self.apply_place_decoded(p, blk, Some(hs)),
                _ => self.apply_place(p),
            };
            if !applied {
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
        self.maybe_gc_merkle();
    }

    /// Compact `self.merkle` across `self.merkle_root` and all retained `self.snapshots` roots.
    pub fn gc_merkle(&mut self) {
        let mut places = Vec::with_capacity(self.snapshots.len());
        let mut roots = Vec::with_capacity(self.snapshots.len() + 1);
        roots.push(self.merkle_root);
        for (&place, snap) in &self.snapshots {
            places.push(place);
            roots.push(snap.merkle_root);
        }
        self.merkle.gc_compact(&mut roots);
        self.merkle_root = roots[0];
        for (i, place) in places.into_iter().enumerate() {
            if let Some(snap) = self.snapshots.get_mut(&place) {
                snap.merkle_root = roots[i + 1];
            }
        }
        self.merkle_gc_threshold = self
            .merkle
            .len()
            .saturating_mul(2)
            .max(Self::MERKLE_GC_MIN_NODES);
    }

    fn maybe_gc_merkle(&mut self) {
        if self.merkle.len() <= self.merkle_gc_threshold {
            return;
        }
        let mut places = Vec::with_capacity(self.snapshots.len());
        let mut roots = Vec::with_capacity(self.snapshots.len() + 1);
        roots.push(self.merkle_root);
        for (&place, snap) in &self.snapshots {
            places.push(place);
            roots.push(snap.merkle_root);
        }
        let live = self.merkle.live_node_count(&roots);
        if self.merkle.len() > live.saturating_mul(2) {
            self.merkle.gc_compact(&mut roots);
            self.merkle_root = roots[0];
            for (i, place) in places.into_iter().enumerate() {
                if let Some(snap) = self.snapshots.get_mut(&place) {
                    snap.merkle_root = roots[i + 1];
                }
            }
        }
        self.merkle_gc_threshold = self
            .merkle
            .len()
            .max(live)
            .saturating_mul(2)
            .max(Self::MERKLE_GC_MIN_NODES);
    }

    fn is_on_line(&self, place: usize) -> bool {
        let h = self.links[place].height as usize;
        h < self.line.len() && self.line[h] == place
    }

    fn select_best(&mut self) {
        loop {
            let mut best: Option<usize> = None;
            for &i in &self.active_tips {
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
        self.add_block_with_place(raw, now_secs).0
    }

    /// Validate and insert a raw block into the chain tree, also returning its `links` index
    /// when admitted (`Took` or `Have`) so callers never need to re-decode `raw`.
    pub fn add_block_with_place(
        &mut self,
        raw: &[u8],
        now_secs: Option<u64>,
    ) -> (AddResult, Option<usize>) {
        // Pre-PoW zero-alloc header check BEFORE allocating `Vec<Tx>` or decoding `Block`!
        let Some(head) = Head::from_raw_block(raw) else {
            return (AddResult::Void, None);
        };
        let hash = head.hash();
        if let Some(&existing) = self.index.get(&hash) {
            return (AddResult::Have, Some(existing));
        }

        let (prev, height, prev_work, prev_bad, after) = if head.prev == ZERO_HASH {
            (None, 0u64, U256::ZERO, false, self.start)
        } else if let Some(&p) = self.index.get(&head.prev) {
            let pl = &self.links[p];
            (Some(p), pl.height + 1, pl.work, pl.bad, pl.time)
        } else {
            return (AddResult::Lone, None);
        };

        let diff = diff_at_with_mode(self.start, self.level, height, after, self.spec_mode);
        if head.time < after || !diff_meets(diff, hash) {
            return (AddResult::Void, None);
        }
        if let Some(now) = now_secs {
            if head.time > now.saturating_add(crate::wire::LEAD_SECS) {
                return (AddResult::Soon, None);
            }
        }

        let Some((block, tx_hashes)) = Block::decode_with_tx_hashes(raw) else {
            return (AddResult::Void, None);
        };

        let work = accumulate_work(prev_work, diff, self.spec_mode);
        let place = self.links.len();
        let next_sibling = prev.and_then(|p| self.links[p].first_child);
        self.links.push(ChainLink {
            hash,
            head,
            prev,
            first_child: None,
            next_sibling,
            height,
            time: head.time,
            pack: head.pack,
            work,
            bad: prev_bad,
            raw: if prev_bad { Vec::new() } else { raw.to_vec() },
        });
        if let Some(p) = prev {
            self.links[p].first_child = Some(place);
        }
        self.index.insert(hash, place);

        if !prev_bad {
            if let Some(p) = prev {
                if work > prev_work {
                    if let Ok(pos) = self.active_tips.binary_search(&p) {
                        self.active_tips.remove(pos);
                    }
                }
            }
            self.active_tips.push(place);
        }

        let takes_lead = match self.best {
            None => self.spec_mode == SpecMode::Kindliad || work > U256::ZERO,
            Some(curr) => self.link_better(place, curr),
        };
        if !prev_bad && takes_lead {
            if prev == self.at {
                // Common tip-extension fast path: single decode, zero reorg scan.
                if self.apply_place_decoded(place, &block, Some(&tx_hashes)) {
                    self.best = Some(place);
                    self.line.push(place);
                    self.thin_snapshots(height);
                } else {
                    self.mark_bad(place);
                    self.select_best();
                }
            } else {
                self.best = Some(place);
                if !self.stand_at_with_decoded(Some(place), Some((place, &block, &tx_hashes))) {
                    self.select_best();
                }
            }
        }
        (AddResult::Took, Some(place))
    }

    /// Force full execution/WOTS verification of link `place` (even if it sits on a lower-work
    /// side branch) and restore the canonical heaviest tip afterward without discarding canonical
    /// snapshots when `Book` state at the fork point matches current `Book`.
    pub fn verify_link_applied(&mut self, place: usize) -> bool {
        if place >= self.links.len() || self.links[place].bad {
            return false;
        }
        if self.is_on_line(place)
            || self.snapshots.contains_key(&place)
            || self.verified_side_links.contains(&place)
        {
            return true;
        }

        // Walk up `prev` to find the nearest canonical snapshot ancestor (or genesis `None`).
        let mut cursor = Some(place);
        let mut side_path = Vec::new();
        while let Some(p) = cursor {
            if self.snapshots.contains_key(&p) && self.is_on_line(p) {
                break;
            }
            side_path.push(p);
            cursor = self.links[p].prev;
        }

        let fork_mark = match cursor {
            None => self.origin_mark,
            Some(p) => self.snapshots[&p].mark,
        };
        if same_book_mark(fork_mark, self.book.mark()) {
            let mut temp_root = match cursor {
                None => map_none(&mut self.heap, &self.book, &self.vt),
                Some(p) => self.heap.val_hold(self.snapshots[&p].root),
            };
            let saved_mark = self.book.mark();
            let mut all_ok = true;
            for &q in side_path.iter().rev() {
                let height = self.links[q].height;
                let ok = match Block::decode(&self.links[q].raw) {
                    Some(blk) => block_apply(
                        &mut self.book,
                        &self.vt,
                        &mut self.heap,
                        &mut temp_root,
                        &blk,
                        self.start,
                        self.level,
                        height,
                        self.backend,
                    )
                    .is_ok(),
                    None => false,
                };
                if !ok {
                    self.mark_bad(q);
                    all_ok = false;
                    break;
                }
                self.verified_side_links.insert(q);
            }
            self.heap.val_lose(temp_root);
            self.book.undo(saved_mark);
            return all_ok && !self.links[place].bad;
        }

        let saved_best = self.best;
        let ok = self.stand_at(Some(place));
        if ok {
            for &q in &side_path {
                self.verified_side_links.insert(q);
            }
        }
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
    let mut head = blk.head();
    let core = head.core_hash();
    let (nonce, hash) = mine_pow(core, diff, start_nonce, max_iters)?;
    blk.nonc = nonce;
    head.nonc = nonce;
    debug_assert_eq!(head.hash(), hash);
    Some((blk, head, hash))
}
