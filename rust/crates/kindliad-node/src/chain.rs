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

use crate::exec::{
    block_apply, block_apply_merkle, rollup_block_apply, rollup_block_apply_merkle, ExecBackend,
};
use crate::state::{
    collect_state_entries, decode_entry_exact, effects_root, encode_entry, map_none, state_get,
    state_put, state_root, vm_init, Entry, MerkleArena, TxReceipt, VmTypes, WitnessedReceipt,
    RECEIPT_BYTES,
};
use crate::wire::{
    witness_root, Block, Head, RollupBlock, RollupEnvelope, RollupHead, Tx,
};

/// Zero hash (parent of height-0 genesis block).
pub const ZERO_HASH: Hash = [0u8; 32];

/// One validated header/block node in the chain tree.
#[derive(Clone, Debug)]
pub struct ChainLink {
    pub hash: Hash,
    pub head: Head,
    pub rollup_head: Option<RollupHead>,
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
    pruned_anchor_place: Option<usize>,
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
            pruned_anchor_place: None,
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
            SpecMode::Kindliad | SpecMode::Rollup => {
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

    fn apply_place_rollup_decoded(&mut self, place: usize, block: &RollupBlock) -> bool {
        let (height, block_hash) = {
            let l = &self.links[place];
            (l.height, l.hash)
        };
        let pre_state_root = self.merkle.root_hash(self.merkle_root);
        match rollup_block_apply_merkle(
            &mut self.book,
            &self.vt,
            &mut self.heap,
            &mut self.root,
            &mut self.merkle,
            &mut self.merkle_root,
            &mut self.jit_cache,
            block,
            true,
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
        if self.spec_mode.is_rollup() {
            let Some(block) = RollupBlock::decode(&self.links[place].raw) else {
                return false;
            };
            self.apply_place_rollup_decoded(place, &block)
        } else {
            let Some((block, tx_hashes)) = Block::decode_with_tx_hashes(&self.links[place].raw)
            else {
                return false;
            };
            self.apply_place_decoded(place, &block, Some(&tx_hashes))
        }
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
                        if Some(old_place) != self.pruned_anchor_place {
                            if let Some(snap) = self.snapshots.remove(&old_place) {
                                self.heap.val_lose(snap.root);
                            }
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
                    None => self.spec_mode.is_kindliad_semantics() || self.links[i].work > U256::ZERO,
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
        if self.spec_mode.is_rollup() {
            return self.add_rollup_block_with_place(raw, now_secs);
        }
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
            rollup_head: None,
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
            None => self.spec_mode.is_kindliad_semantics() || work > U256::ZERO,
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

    fn add_rollup_block_with_place(
        &mut self,
        raw: &[u8],
        now_secs: Option<u64>,
    ) -> (AddResult, Option<usize>) {
        let Some(rhead) = RollupHead::from_raw_block(raw) else {
            return (AddResult::Void, None);
        };
        let hash = rhead.hash();
        if let Some(&existing) = self.index.get(&hash) {
            return (AddResult::Have, Some(existing));
        }
        let (prev, height, prev_work, prev_bad, after) = if rhead.prev == ZERO_HASH {
            (None, 0u64, U256::ZERO, false, self.start)
        } else if let Some(&p) = self.index.get(&rhead.prev) {
            let pl = &self.links[p];
            (Some(p), pl.height + 1, pl.work, pl.bad, pl.time)
        } else {
            return (AddResult::Lone, None);
        };
        if let Some(anchor) = self.pruned_anchor_place {
            if height <= self.links[anchor].height {
                return (AddResult::Void, None);
            }
        }
        let diff = diff_at_with_mode(self.start, self.level, height, after, self.spec_mode);
        if rhead.time < after || !diff_meets(diff, hash) {
            return (AddResult::Void, None);
        }
        if let Some(now) = now_secs {
            if rhead.time > now.saturating_add(crate::wire::LEAD_SECS) {
                return (AddResult::Soon, None);
            }
        }
        let Some(block) = RollupBlock::decode(raw) else {
            return (AddResult::Void, None);
        };
        if block.witnesses_pruned {
            return (AddResult::Void, None);
        }

        let work = accumulate_work(prev_work, diff, self.spec_mode);
        let place = self.links.len();
        let next_sibling = prev.and_then(|p| self.links[p].first_child);
        self.links.push(ChainLink {
            hash,
            head: rhead.to_base_head(),
            rollup_head: Some(rhead),
            prev,
            first_child: None,
            next_sibling,
            height,
            time: rhead.time,
            pack: rhead.pack,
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
            None => true,
            Some(curr) => self.link_better(place, curr),
        };
        if !prev_bad && takes_lead {
            if prev == self.at {
                if self.apply_place_rollup_decoded(place, &block) {
                    self.best = Some(place);
                    self.line.push(place);
                    self.thin_snapshots(height);
                } else {
                    self.mark_bad(place);
                    self.select_best();
                }
            } else {
                self.best = Some(place);
                if !self.stand_at(Some(place)) {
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
                let ok = if self.spec_mode.is_rollup() {
                    match RollupBlock::decode(&self.links[q].raw) {
                        Some(blk) => rollup_block_apply(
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
                    }
                } else {
                    match Block::decode(&self.links[q].raw) {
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
                    }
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

    /// Non-destructively compute `(parent_state_root, effects_root, receipts)` for a candidate
    /// `SpecMode::Rollup` block on top of the current canonical tip so a miner can construct and
    /// PoW-mine a valid [`RollupBlock`] committing exact lagged `parent_state_root` and `effects_root`.
    pub fn preview_rollup_block_roots(
        &mut self,
        time: u64,
        mine: Hash,
        envelopes: Vec<RollupEnvelope>,
    ) -> Result<(Hash, Hash, Vec<TxReceipt>), String> {
        if !self.spec_mode.is_rollup() {
            return Err("preview_rollup_block_roots requires SpecMode::Rollup".to_string());
        }
        let parent_state_root = self.canonical_state_root();
        if envelopes.is_empty() {
            return Ok((parent_state_root, effects_root(&[]), Vec::new()));
        }
        let (prev, height, _, _) = self.next_diff();
        let w_hashes: Vec<Hash> = envelopes.iter().map(|e| e.tx().witness_hash).collect();
        let candidate = RollupBlock {
            prev,
            time,
            nonc: 0,
            mine,
            parent_state_root,
            effects_root: ZERO_HASH,
            witness_root: witness_root(&w_hashes),
            envelopes,
            witnesses_pruned: false,
        };
        let saved_mark = self.book.mark();
        let saved_root = self.heap.val_hold(self.root);
        let saved_mroot = self.merkle_root;
        let saved_mmark = self.merkle.mark();

        let res = rollup_block_apply_merkle(
            &mut self.book,
            &self.vt,
            &mut self.heap,
            &mut self.root,
            &mut self.merkle,
            &mut self.merkle_root,
            &mut self.jit_cache,
            &candidate,
            false,
            self.start,
            self.level,
            height,
            self.backend,
        );

        // Always restore canonical state atomically.
        self.heap.val_lose(self.root);
        self.root = saved_root;
        self.book.undo(saved_mark);
        self.jit_cache.truncate_to_book_mark(saved_mark);
        self.merkle_root = saved_mroot;
        self.merkle.truncate(saved_mmark);

        let receipts = res?;
        let eff_root = effects_root(&receipts);
        Ok((parent_state_root, eff_root, receipts))
    }

    /// Verify a linear sequence of raw `SpecMode::Rollup` blocks (pruned or full) for header/PoW/
    /// ASERT/commitment integrity: checks `prev` linkage, timestamp monotonicity, ASERT PoW,
    /// permanent size & work bounds, `pack`, `witness_root`, and `XMSS-micro` permanent signatures
    /// (works identically even after `BlockStore::prune_witnesses_before`!).
    pub fn verify_rollup_header_chain(
        start: u64,
        level: u32,
        raw_blocks: &[Vec<u8>],
    ) -> Result<Vec<RollupHead>, String> {
        let mut heads = Vec::with_capacity(raw_blocks.len());
        let mut prev_hash = ZERO_HASH;
        let mut prev_time = start;
        for (h, raw) in raw_blocks.iter().enumerate() {
            let height = h as u64;
            let rh = RollupHead::from_raw_block(raw)
                .ok_or_else(|| format!("invalid rollup block header at height {height}"))?;
            let blk = RollupBlock::decode(raw)
                .ok_or_else(|| format!("invalid rollup block encoding at height {height}"))?;
            if rh.prev != prev_hash {
                return Err(format!("prev hash mismatch at height {height}"));
            }
            let diff = diff_at_with_mode(start, level, height, prev_time, SpecMode::Rollup);
            let hash = rh.hash();
            if rh.time < prev_time || !diff_meets(diff, hash) {
                return Err(format!("PoW or timestamp invalid at height {height}"));
            }
            if rh.witness_root != blk.computed_witness_root() {
                return Err(format!("witness_root mismatch at height {height}"));
            }
            for env in &blk.envelopes {
                let sighash = env.tx().sighash(start, level);
                if env.tx().auth.open_root(sighash).is_none() {
                    return Err(format!("invalid tx XMSS-micro auth at height {height}"));
                }
                if let RollupEnvelope::Sponsored {
                    sponsor,
                    sponsor_auth,
                    ..
                } = env
                {
                    if *sponsor == env.tx().from {
                        return Err(format!("self-sponsored envelope at height {height}"));
                    }
                    let sp_dig = env
                        .sponsor_digest(start, level)
                        .ok_or_else(|| format!("missing sponsor digest at height {height}"))?;
                    if sponsor_auth.open_root(sp_dig).is_none() {
                        return Err(format!("invalid sponsor XMSS-micro auth at height {height}"));
                    }
                }
            }
            prev_hash = hash;
            prev_time = rh.time;
            heads.push(rh);
        }
        Ok(heads)
    }

    /// Serialize an authenticated pruning checkpoint (`KNDCP001`) at canonical block `anchor_height`
    /// (`0 <= anchor_height < self.line.len()`) without mutating `self.line` or `self.best`.
    pub fn export_pruning_checkpoint(&mut self, anchor_height: u64) -> Result<Vec<u8>, String> {
        const CKPT_MAGIC: &[u8; 8] = b"KNDCP001";
        if !self.spec_mode.is_rollup() {
            return Err("pruning checkpoints are only supported in SpecMode::Rollup".to_string());
        }
        let h_usize = usize::try_from(anchor_height).map_err(|_| "anchor_height overflow".to_string())?;
        let &anchor_place = self
            .line
            .get(h_usize)
            .ok_or_else(|| format!("canonical chain height {} does not reach anchor {anchor_height}", self.line.len()))?;
        let anchor_hash = self.links[anchor_place].hash;
        if self.receipt_chain.len() <= h_usize {
            return Err("receipt_chain shorter than anchor_height".to_string());
        }

        // Obtain `(anchor_root, anchor_mark, anchor_state_root)` from retained snapshot or replay
        // from nearest ancestor snapshot without disturbing `self.line` / `self.best`.
        let (temp_hold, anchor_mark, anchor_state_root) =
            if let Some(snap) = self.snapshots.get(&anchor_place) {
                let held = self.heap.val_hold(snap.root);
                let sroot = self.merkle.root_hash(snap.merkle_root);
                (held, snap.mark, sroot)
            } else {
                let mut lo_opt: Option<usize> = None;
                for back in (0..h_usize).rev() {
                    let p = self.line[back];
                    if self.snapshots.contains_key(&p) {
                        lo_opt = Some(back);
                        break;
                    }
                }
                let (mut replay_book, mut replay_root, replay_from) = match lo_opt {
                    None => {
                        let mut b = self.book.clone();
                        b.undo(self.origin_mark);
                        let r = map_none(&mut self.heap, &b, &self.vt);
                        (b, r, 0usize)
                    }
                    Some(lo_h) => {
                        let p = self.line[lo_h];
                        let snap = &self.snapshots[&p];
                        let mut b = self.book.clone();
                        b.undo(snap.mark);
                        let r = self.heap.val_hold(snap.root);
                        (b, r, lo_h + 1)
                    }
                };
                for step_h in replay_from..=h_usize {
                    let q = self.line[step_h];
                    let Some(blk) = RollupBlock::decode(&self.links[q].raw) else {
                        self.heap.val_lose(replay_root);
                        return Err(format!(
                            "cannot build checkpoint: block at height {step_h} is already pruned without snapshot"
                        ));
                    };
                    if let Err(e) = rollup_block_apply(
                        &mut replay_book,
                        &self.vt,
                        &mut self.heap,
                        &mut replay_root,
                        &blk,
                        self.start,
                        self.level,
                        step_h as u64,
                        self.backend,
                    ) {
                        self.heap.val_lose(replay_root);
                        return Err(format!("checkpoint replay failed at height {step_h}: {e}"));
                    }
                }
                let sroot = state_root(&self.heap, &replay_book, &self.vt, replay_root);
                let mark = replay_book.mark();
                (replay_root, mark, sroot)
            };

        let mut ckpt_book = self.book.clone();
        ckpt_book.undo(anchor_mark);
        let entries = collect_state_entries(&self.heap, &ckpt_book, &self.vt, temp_hold);

        let mut out = Vec::with_capacity(256 + entries.len() * 80);
        out.extend_from_slice(CKPT_MAGIC);
        out.push(2u8); // SpecMode::Rollup
        out.extend_from_slice(&self.start.to_le_bytes());
        out.extend_from_slice(&self.level.to_le_bytes());
        out.extend_from_slice(&anchor_height.to_le_bytes());
        out.extend_from_slice(&anchor_hash);
        out.extend_from_slice(&anchor_state_root);

        let rcpt_cnt = (h_usize + 1) as u64;
        out.extend_from_slice(&rcpt_cnt.to_le_bytes());
        for r in &self.receipt_chain[..=h_usize] {
            out.extend_from_slice(&r.to_bytes());
        }

        let user_files = if ckpt_book.files.len() > 1 {
            &ckpt_book.files[1..]
        } else {
            &[]
        };
        let bf_cnt = u32::try_from(user_files.len()).map_err(|_| "book file count overflow".to_string())?;
        out.extend_from_slice(&bf_cnt.to_le_bytes());
        for bf in user_files {
            let raw_text = bf.text.as_bytes();
            let flen = u32::try_from(raw_text.len()).map_err(|_| "book file len overflow".to_string())?;
            out.extend_from_slice(&flen.to_le_bytes());
            out.extend_from_slice(raw_text);
        }

        out.extend_from_slice(&(entries.len() as u64).to_le_bytes());
        for (addr, entry) in &entries {
            let enc = encode_entry(&self.heap, &ckpt_book, *entry);
            let elen = u32::try_from(enc.len()).map_err(|_| "entry encoding overflow".to_string())?;
            out.extend_from_slice(addr);
            out.extend_from_slice(&elen.to_le_bytes());
            out.extend_from_slice(&enc);
        }

        self.pruned_anchor_place = Some(anchor_place);
        if !self.snapshots.contains_key(&anchor_place) {
            let mut mroot = MerkleArena::EMPTY_ROOT;
            let mut sbuf = Vec::with_capacity(128);
            let mut sstk = Vec::with_capacity(16);
            for (addr, entry) in &entries {
                mroot = self.merkle.upsert_entry(
                    mroot,
                    &self.heap,
                    &ckpt_book,
                    *addr,
                    *entry,
                    &mut sbuf,
                    &mut sstk,
                );
            }
            self.snapshots.insert(
                anchor_place,
                Snapshot {
                    root: temp_hold,
                    mark: anchor_mark,
                    merkle_root: mroot,
                },
            );
        } else {
            self.heap.val_lose(temp_hold);
        }
        let csum = kindliad_sha3::sha3_256(&out);
        out.extend_from_slice(&csum);
        Ok(out)
    }

    /// Verify `pruned_prefix_raws` (`0 ..= anchor_height`) + `ckpt_bytes` (`KNDCP001`) from scratch
    /// and populate `self` up to `anchor_height` so subsequent unpruned blocks replay seamlessly.
    pub fn import_pruned_prefix_and_checkpoint(
        &mut self,
        pruned_prefix_raws: &[Vec<u8>],
        ckpt_bytes: &[u8],
    ) -> Result<usize, String> {
        const CKPT_MAGIC: &[u8; 8] = b"KNDCP001";
        if !self.spec_mode.is_rollup() {
            return Err("pruning checkpoint import requires SpecMode::Rollup".to_string());
        }
        if !self.links.is_empty() {
            return Err("pruning checkpoint must be imported into a fresh Chain".to_string());
        }
        if ckpt_bytes.len() < 8 + 1 + 8 + 4 + 8 + 32 + 32 + 8 + 4 + 8 + 32 {
            return Err("pruning checkpoint truncated".to_string());
        }
        let body_end = ckpt_bytes.len() - 32;
        let expected_csum = kindliad_sha3::sha3_256(&ckpt_bytes[..body_end]);
        if ckpt_bytes[body_end..] != expected_csum {
            return Err("pruning checkpoint SHA3-256 checksum mismatch".to_string());
        }
        let data = &ckpt_bytes[..body_end];
        if &data[0..8] != CKPT_MAGIC || data[8] != 2u8 {
            return Err("bad pruning checkpoint magic or mode".to_string());
        }
        let mut pos = 9usize;
        let rd_u64 = |b: &[u8], p: &mut usize| -> Result<u64, String> {
            let e = p.checked_add(8).filter(|&e| e <= b.len()).ok_or("unexpected EOF")?;
            let v = u64::from_le_bytes(b[*p..e].try_into().unwrap());
            *p = e;
            Ok(v)
        };
        let rd_u32 = |b: &[u8], p: &mut usize| -> Result<u32, String> {
            let e = p.checked_add(4).filter(|&e| e <= b.len()).ok_or("unexpected EOF")?;
            let v = u32::from_le_bytes(b[*p..e].try_into().unwrap());
            *p = e;
            Ok(v)
        };
        let rd_hash = |b: &[u8], p: &mut usize| -> Result<Hash, String> {
            let e = p.checked_add(32).filter(|&e| e <= b.len()).ok_or("unexpected EOF")?;
            let mut h = [0u8; 32];
            h.copy_from_slice(&b[*p..e]);
            *p = e;
            Ok(h)
        };

        let ckpt_start = rd_u64(data, &mut pos)?;
        let ckpt_level = rd_u32(data, &mut pos)?;
        if ckpt_start != self.start || ckpt_level != self.level {
            return Err("pruning checkpoint network (start, level) mismatch".to_string());
        }
        let anchor_height = rd_u64(data, &mut pos)?;
        let anchor_hash = rd_hash(data, &mut pos)?;
        let anchor_state_root = rd_hash(data, &mut pos)?;

        let prefix_len = usize::try_from(anchor_height)
            .ok()
            .and_then(|h| h.checked_add(1))
            .ok_or_else(|| "anchor_height overflow".to_string())?;
        if pruned_prefix_raws.len() != prefix_len {
            return Err(format!(
                "pruned prefix length {} != anchor_height + 1 ({prefix_len})",
                pruned_prefix_raws.len()
            ));
        }

        // Verify all pruned prefix headers, PoW, ASERT, witness_root, XMSS-micro auths, & sponsor != tx.from.
        let heads = Self::verify_rollup_header_chain(self.start, self.level, pruned_prefix_raws)?;
        if heads[prefix_len - 1].hash() != anchor_hash {
            return Err("pruning checkpoint anchor_hash does not match pruned prefix tip".to_string());
        }

        let rcpt_cnt_u64 = rd_u64(data, &mut pos)?;
        if rcpt_cnt_u64 != prefix_len as u64 {
            return Err("pruning checkpoint receipt_count mismatch".to_string());
        }
        let mut receipts = Vec::with_capacity(prefix_len);
        for h in 0..prefix_len {
            let rend = pos
                .checked_add(RECEIPT_BYTES)
                .filter(|&e| e <= data.len())
                .ok_or_else(|| "truncated receipt in checkpoint".to_string())?;
            let r = WitnessedReceipt::from_bytes(&data[pos..rend])
                .ok_or_else(|| "invalid WitnessedReceipt in checkpoint".to_string())?;
            pos = rend;
            let expected_prev_rcpt = WitnessedReceipt::next_prev_receipt(&receipts);
            let rh = &heads[h];
            if r.height != h as u64
                || r.prev_receipt != expected_prev_rcpt
                || r.block_hash != rh.hash()
                || r.pre_state_root != rh.parent_state_root
                || r.effects_root != rh.effects_root
                || (h > 0 && r.pre_state_root != receipts[h - 1].post_state_root)
            {
                return Err(format!(
                    "checkpoint WitnessedReceipt at height {h} failed header commitment cross-check"
                ));
            }
            receipts.push(r);
        }
        if receipts[prefix_len - 1].post_state_root != anchor_state_root {
            return Err("checkpoint final receipt post_state_root != anchor_state_root".to_string());
        }

        let bf_cnt = rd_u32(data, &mut pos)? as usize;
        for _ in 0..bf_cnt {
            let flen = rd_u32(data, &mut pos)? as usize;
            let fend = pos
                .checked_add(flen)
                .filter(|&e| e <= data.len())
                .ok_or_else(|| "truncated book file in checkpoint".to_string())?;
            kindliad_jit::book_load_bytes(&mut self.book, &data[pos..fend])
                .map_err(|e| format!("checkpoint Book file load failed: {e}"))?;
            pos = fend;
        }

        let entry_cnt_u64 = rd_u64(data, &mut pos)?;
        let entry_cnt =
            usize::try_from(entry_cnt_u64).map_err(|_| "entry count overflow".to_string())?;
        let mut new_root = map_none(&mut self.heap, &self.book, &self.vt);
        let mut new_mroot = MerkleArena::EMPTY_ROOT;
        let mut scratch_buf = Vec::with_capacity(128);
        let mut scratch_stack = Vec::with_capacity(16);

        for idx in 0..entry_cnt {
            let Some(addr_end) = pos.checked_add(36).filter(|&e| e <= data.len()) else {
                self.heap.val_keep(&mut new_root, self.vt.map, &self.book, &[]);
                self.heap.val_lose(new_root);
                self.book.undo(self.origin_mark);
                return Err("truncated state entry header in checkpoint".to_string());
            };
            let _ = addr_end;
            let addr = rd_hash(data, &mut pos).unwrap();
            let elen = rd_u32(data, &mut pos).unwrap() as usize;
            let Some(eend) = pos.checked_add(elen).filter(|&e| e <= data.len()) else {
                self.heap.val_keep(&mut new_root, self.vt.map, &self.book, &[]);
                self.heap.val_lose(new_root);
                self.book.undo(self.origin_mark);
                return Err("truncated state entry in checkpoint".to_string());
            };
            let Some(entry) = decode_entry_exact(&mut self.heap, &self.book, &data[pos..eend]) else {
                self.heap.val_keep(&mut new_root, self.vt.map, &self.book, &[]);
                self.heap.val_lose(new_root);
                self.book.undo(self.origin_mark);
                return Err("malformed state entry in checkpoint".to_string());
            };
            pos = eend;
            let mut dummy_met = 0u64;
            state_put(
                &mut self.heap,
                &self.book,
                &self.vt,
                &mut new_root,
                addr,
                entry,
                &mut dummy_met,
            );
            new_mroot = self.merkle.upsert_entry(
                new_mroot,
                &self.heap,
                &self.book,
                addr,
                entry,
                &mut scratch_buf,
                &mut scratch_stack,
            );
            if (idx & 255) == 255 || self.heap.run_born > 65_536 {
                self.heap.val_keep(&mut new_root, self.vt.map, &self.book, &[]);
            }
        }
        if pos != data.len() {
            self.heap.val_keep(&mut new_root, self.vt.map, &self.book, &[]);
            self.heap.val_lose(new_root);
            self.book.undo(self.origin_mark);
            return Err("trailing bytes in pruning checkpoint".to_string());
        }
        self.heap.val_keep(&mut new_root, self.vt.map, &self.book, &[]);

        let computed_root = state_root(&self.heap, &self.book, &self.vt, new_root);
        let merkle_hash = self.merkle.root_hash(new_mroot);
        if computed_root != anchor_state_root || merkle_hash != anchor_state_root {
            self.heap.val_lose(new_root);
            return Err("pruning checkpoint state_root mismatch against decoded state".to_string());
        }

        // Populate `self.links`, `self.index`, `self.line`, and anchor snapshot cleanly.
        let mut prev_work = U256::ZERO;
        let mut prev_time = self.start;
        for (h, (raw, rh)) in pruned_prefix_raws.iter().zip(heads.into_iter()).enumerate() {
            let diff = diff_at_with_mode(self.start, self.level, h as u64, prev_time, self.spec_mode);
            let work = accumulate_work(prev_work, diff, self.spec_mode);
            let bhash = rh.hash();
            let prev_idx = if h == 0 { None } else { Some(h - 1) };
            self.links.push(ChainLink {
                hash: bhash,
                head: rh.to_base_head(),
                rollup_head: Some(rh),
                prev: prev_idx,
                first_child: None,
                next_sibling: None,
                height: h as u64,
                time: rh.time,
                pack: rh.pack,
                work,
                bad: false,
                raw: raw.clone(),
            });
            if let Some(p) = prev_idx {
                self.links[p].first_child = Some(h);
            }
            self.index.insert(bhash, h);
            self.line.push(h);
            prev_work = work;
            prev_time = rh.time;
        }
        let anchor_place = prefix_len - 1;
        self.pruned_anchor_place = Some(anchor_place);
        self.active_tips.clear();
        self.active_tips.push(anchor_place);
        self.best = Some(anchor_place);
        self.at = Some(anchor_place);
        self.heap.val_lose(self.root);
        self.root = new_root;
        self.merkle_root = new_mroot;
        self.receipt_chain = receipts;
        let held = self.heap.val_hold(self.root);
        self.snapshots.insert(
            anchor_place,
            Snapshot {
                root: held,
                mark: self.book.mark(),
                merkle_root: self.merkle_root,
            },
        );
        Ok(prefix_len)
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

/// Mine a valid `SpecMode::Rollup` block committing lagged `parent_state_root`, `effects_root`,
/// and canonical `witness_root` using SIMD `mine_pow`.
#[allow(clippy::too_many_arguments)]
pub fn mine_rollup_block(
    prev: Hash,
    time: u64,
    mine: Hash,
    parent_state_root: Hash,
    effects_root: Hash,
    envelopes: Vec<RollupEnvelope>,
    diff: Diff,
    start_nonce: u64,
    max_iters: u64,
) -> Option<(RollupBlock, RollupHead, Hash)> {
    let w_hashes: Vec<Hash> = envelopes.iter().map(|e| e.tx().witness_hash).collect();
    let w_root = witness_root(&w_hashes);
    let mut blk = RollupBlock {
        prev,
        time,
        nonc: 0,
        mine,
        parent_state_root,
        effects_root,
        witness_root: w_root,
        envelopes,
        witnesses_pruned: false,
    };
    let mut head = blk.head();
    let core = head.core_hash();
    let (nonce, hash) = mine_pow(core, diff, start_nonce, max_iters)?;
    blk.nonc = nonce;
    head.nonc = nonce;
    debug_assert_eq!(head.hash(), hash);
    Some((blk, head, hash))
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
