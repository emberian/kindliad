//! Shared 64-bit `Val` encoding, flat 16-byte-cell bump + kept heap, far-read working-set
//! model, and `val_pay` / `val_keep` / `val_size` / `val_show` matching `nanobend.c` and `SPEC.md`.

use crate::jit_mem::MmapArena;
use crate::types::{Book, TypeNode, TypeTag};

/// Packed 64-bit NanoBend value (identical layout across interpreter, JIT, and ledger).
pub type Val = u64;

/// Inline sign-chain encoding constants (`nanobend.c` lines 529-549).
pub const CHAIN: u32 = 20;
pub const ROW: u32 = CHAIN + 1; // 21
pub const FULL: u64 = 1u64 << CHAIN; // 1 << 20
pub const HIGH: u64 = !0u64 << ROW;
pub const UNIT: Val = 1;
pub const ROW2: Val = 1u64 << 62;

/// Far-read working-set and memory-pricing constants (`SPEC.md` section 6).
pub const WINDOW: u64 = 1u64 << 18;
pub const CELL_PAGE: u64 = 1024;
pub const HOT: usize = 256;
pub const COLD_WORK: u64 = 256;
pub const KEPT_WORK: u64 = 128;
pub const KEEP_WORK: u64 = 256;

/// Cell-number split between kept heap (`< RUN_BASE_CELL`) and run heap (`>= RUN_BASE_CELL`).
pub const RUN_BASE_CELL: u64 = 1u64 << 31;
pub const RUN_BASE_WORD: u64 = RUN_BASE_CELL * 2; // 1 << 32

/// `val_size` saturating ceiling and word-is-value marker bits.
const SIZE_MOST: u64 = 1u64 << 61;
const WORD0_BIT: u64 = 1u64 << 62;
const WORD1_BIT: u64 = 1u64 << 63;
const KEPT_REF_FLAG: u32 = 1u32 << 31;
const BOX_TYPE_FLAG: u32 = 1u32 << 31;

/// Execution outcome (deterministic across interpreter and native JIT).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Ok {
        value: Val,
        fuel_left: u64,
        cold_left: u64,
    },
    NoArm {
        fun_name: String,
        side: u8,
    },
    OutOfWork,
    OutOfStack,
    InvalidEntry,
}

#[inline]
pub fn val_peel(v: Val) -> Val {
    (v & HIGH) | ((v & !HIGH) >> 1)
}

#[inline]
pub fn val_wrap(v: Val, n: u32, w: u32) -> Val {
    (v & HIGH) | (((v & !HIGH) << n) & !HIGH) | (w as u64)
}

#[inline]
pub fn encode_kept_cell(cell_idx: u64) -> Val {
    ((2 * (cell_idx + WINDOW)) << ROW) | UNIT
}

#[inline]
pub fn encode_run_cell(birth_idx: u64) -> Val {
    ((2 * (RUN_BASE_CELL + birth_idx + WINDOW)) << ROW) | UNIT
}

/// Cell reference decoded from a `Val`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CellRef {
    None,
    Kept(u64),
    Run(u64),
}

#[inline]
pub fn val_cell_ref(v: Val) -> CellRef {
    if (v & HIGH) == 0 || (v & ROW2) != 0 {
        return CellRef::None;
    }
    let word_num = v >> ROW;
    let half = word_num >> 1;
    if word_num < RUN_BASE_WORD {
        CellRef::Kept(half - WINDOW)
    } else {
        CellRef::Run(half - RUN_BASE_CELL - WINDOW)
    }
}

/// Two-region NanoBend heap: permanent ref-counted kept cells + fast bump-allocated run arena
/// with exact far-read hot-page ring tracking.
pub struct Heap {
    /// Permanent kept cells (1-indexed; slot 0 is unused sentinel).
    pub kept: Vec<[u64; 2]>,
    pub kept_refs: Vec<u32>,
    pub kept_size: Vec<u64>,
    pub kept_free: Vec<u32>,

    /// Contiguous virtual arena of `[u64; 2]` run cells (mmap-backed, zero SIGSEGV).
    pub run_arena: MmapArena,
    pub run_cap_cells: u64,
    /// Number of cells born in the current run (`BUMP = RUN_BASE_WORD + 2 * run_born`).
    pub run_born: u64,

    /// Explicit NanoBend call/value stack (mmap-backed, zero host-stack recursion).
    pub flow_arena: MmapArena,
    pub flow_cap_words: usize,

    /// Page hotness flags (`flags[page + 1] == 1` iff page is hot; `flags[0]` unused dummy).
    pub flags: Vec<u8>,
    /// FIFO ring of 256 hot `page + 1` identifiers.
    pub ring: [u32; HOT],
    pub ring_pos: u64,
}

/// Fixed history-independent unpaid cell slack (`2^17 = 131_072` cells above `fuel`), strictly
/// dominating `lower_file`'s `<= 65_536` unpaid-cell invariant across every `< 64 KiB` NanoBend file.
pub const MAX_UNPAID_CELL_SLACK: u64 = 131_072;

/// Default run-heap cell capacity (`2^29 + 262_144` 16-byte cells ≈ 8 GiB lazy virtual `mmap`,
/// `MAP_NORESERVE`, 0 untouched physical RSS — covering worst-case multi-call `run_born + BLOCK_WORK + slack`
/// inside any `2^28`-work transaction with zero mid-Tx `mmap` reallocation).
pub const DEFAULT_RUN_CELLS: u64 = (1u64 << 29) + 262_144;

/// Fixed history-independent active NanoBend call/value stack ceiling (`2^30` `u64` words = `2^33` bytes = 8 GiB,
/// matching `SPEC.md` §2 identically across fresh and long-running `IncrementalJit` nodes).
pub const FLOW_LIMIT_WORDS: usize = 1usize << 30;

/// Fixed virtual frame-slack guard above `flow_limit` (`2^18 = 262_144` `u64` words = 2 MiB `MAP_NORESERVE`),
/// strictly dominating `max_slot + 16` for every valid `< 64 KiB` NanoBend file.
pub const MAX_FRAME_SLACK_WORDS: usize = 262_144;

/// Minimum `flow_words` required for non-empty stack execution (`<= MIN_FLOW_WORDS` returns `OutOfStack`).
pub const MIN_FLOW_WORDS: usize = 4096;

/// Default NanoBend call/value stack capacity (`FLOW_LIMIT_WORDS + MAX_FRAME_SLACK_WORDS` `u64` words
/// ≈ 8 GiB lazy virtual `mmap` with zero untouched physical RSS).
pub const DEFAULT_FLOW_WORDS: usize = FLOW_LIMIT_WORDS + MAX_FRAME_SLACK_WORDS;

/// Hard safety ceiling on run-heap capacity (`2^30` 16-byte cells = 16 GiB virtual `mmap`),
/// preventing `(cap as usize) * 16` wraparound or unbounded `flags` allocation.
pub const MAX_RUN_CELLS: u64 = 1u64 << 30;

/// Hard safety ceiling on NanoBend call/value stack capacity (`2^31` `u64` words = 16 GiB virtual
/// `mmap`), preventing `flow_words * 8` wraparound.
pub const MAX_FLOW_WORDS: usize = 1usize << 31;

impl Heap {
    /// Default arena capacities:
    /// - Run heap: `2^29 + 262_144` cells (demand-paged virtual `mmap`, 0 untouched RSS)
    /// - Flow stack: `2^30 + 262_144` `u64` words (demand-paged virtual `mmap`, 0 untouched RSS)
    pub fn new() -> Self {
        Self::with_run_capacity(DEFAULT_RUN_CELLS, DEFAULT_FLOW_WORDS)
    }

    /// Fallible constructor enforcing checked byte sizes and safe virtual arena ceilings.
    pub fn try_with_run_capacity(run_cells: u64, flow_words: usize) -> Result<Self, String> {
        if run_cells > MAX_RUN_CELLS {
            return Err(format!(
                "run_cells ({run_cells}) exceeds MAX_RUN_CELLS ({MAX_RUN_CELLS})"
            ));
        }
        if flow_words > MAX_FLOW_WORDS {
            return Err(format!(
                "flow_words ({flow_words}) exceeds MAX_FLOW_WORDS ({MAX_FLOW_WORDS})"
            ));
        }
        let run_bytes = usize::try_from(run_cells)
            .ok()
            .and_then(|c| c.checked_mul(16))
            .ok_or_else(|| "run_cells byte size overflow".to_string())?;
        let flow_mmap_words = flow_words.saturating_add(MAX_FRAME_SLACK_WORDS);
        let flow_bytes = flow_mmap_words
            .checked_mul(8)
            .ok_or_else(|| "flow_words byte size overflow".to_string())?;
        let num_pages = usize::try_from(run_cells / CELL_PAGE)
            .ok()
            .and_then(|p| p.checked_add(2))
            .ok_or_else(|| "num_pages overflow".to_string())?;
        let run_arena = MmapArena::new(run_bytes).map_err(|e| format!("mmap run heap: {e}"))?;
        let flow_arena = MmapArena::new(flow_bytes).map_err(|e| format!("mmap flow stack: {e}"))?;
        Ok(Self {
            kept: vec![[0, 0]],
            kept_refs: vec![0],
            kept_size: vec![0],
            kept_free: Vec::new(),
            run_arena,
            run_cap_cells: run_cells,
            run_born: 0,
            flow_arena,
            flow_cap_words: flow_words,
            flags: vec![0u8; num_pages],
            ring: [0u32; HOT],
            ring_pos: 0,
        })
    }

    pub fn with_run_capacity(run_cells: u64, flow_words: usize) -> Self {
        Self::try_with_run_capacity(run_cells, flow_words)
            .unwrap_or_else(|e| panic!("Heap::with_run_capacity: {e}"))
    }

    /// History-independent active stack word ceiling for native JIT execution (`None` if undersized).
    /// Always leaves `>= MAX_FRAME_SLACK_WORDS` mapped words above the returned limit in `self.flow_arena`.
    #[inline]
    pub fn flow_limit_words(&self) -> Option<usize> {
        if self.flow_cap_words <= MIN_FLOW_WORDS {
            None
        } else if self.flow_cap_words >= DEFAULT_FLOW_WORDS {
            Some(self.flow_cap_words - MAX_FRAME_SLACK_WORDS)
        } else {
            Some(self.flow_cap_words - MIN_FLOW_WORDS)
        }
    }

    /// Try to ensure the run arena can hold at least `needed_cells` cells, copying any live
    /// `0..self.run_born` cells into the new `MmapArena` when `self.run_born > 0`.
    /// Returns `false` only when `needed_cells > MAX_RUN_CELLS`; panics on host virtual-memory exhaustion
    /// rather than forging a consensus verdict.
    pub fn try_ensure_run_capacity(&mut self, needed_cells: u64) -> bool {
        if needed_cells <= self.run_cap_cells {
            return true;
        }
        if needed_cells > MAX_RUN_CELLS {
            return false;
        }
        let cap = needed_cells
            .checked_next_power_of_two()
            .unwrap_or(needed_cells)
            .min(MAX_RUN_CELLS);
        let run_bytes = usize::try_from(cap)
            .ok()
            .and_then(|c| c.checked_mul(16))
            .expect("MAX_RUN_CELLS byte size fits in usize");
        let num_pages = usize::try_from(cap / CELL_PAGE)
            .ok()
            .and_then(|p| p.checked_add(2))
            .expect("MAX_RUN_CELLS page count fits in usize");
        let new_arena = MmapArena::new(run_bytes)
            .unwrap_or_else(|e| panic!("Heap::try_ensure_run_capacity mmap({run_bytes}B) failed: {e}"));
        if self.run_born > 0 {
            assert!(
                self.run_born <= self.run_cap_cells,
                "run_born exceeds run_cap_cells"
            );
            let live_words = usize::try_from(self.run_born)
                .ok()
                .and_then(|n| n.checked_mul(2))
                .expect("live run words fit in usize");
            unsafe {
                core::ptr::copy_nonoverlapping(
                    self.run_arena.as_ptr().cast::<u64>(),
                    new_arena.as_mut_ptr().cast::<u64>(),
                    live_words,
                );
            }
        }
        self.run_arena = new_arena;
        self.run_cap_cells = cap;
        self.flags.resize(num_pages, 0);
        true
    }

    /// Ensure run arena can hold at least `needed_cells` cells, preserving any live run cells.
    pub fn ensure_run_capacity(&mut self, needed_cells: u64) {
        assert!(
            self.try_ensure_run_capacity(needed_cells),
            "Heap::ensure_run_capacity failed for needed_cells={needed_cells} (max={MAX_RUN_CELLS})"
        );
    }

    #[inline]
    pub fn run_ptr(&self) -> *mut [u64; 2] {
        self.run_arena.as_mut_ptr().cast::<[u64; 2]>()
    }

    #[inline]
    pub fn run_hp_offset(&self) -> usize {
        let base = self.run_arena.as_mut_ptr() as usize;
        let bias = ((RUN_BASE_CELL + WINDOW) * 16) as usize;
        base.wrapping_sub(bias)
    }

    #[inline]
    pub fn bump_word(&self) -> u64 {
        RUN_BASE_WORD + 2 * self.run_born
    }

    #[inline]
    pub fn set_bump_word(&mut self, bp: u64) {
        debug_assert!(bp >= RUN_BASE_WORD && (bp & 1) == 0);
        self.run_born = (bp - RUN_BASE_WORD) / 2;
    }

    /// Fallible run-cell allocation growing the arena up to [`MAX_RUN_CELLS`] when needed.
    #[inline]
    pub fn try_alloc_run_pair(&mut self, a: Val, b: Val) -> Option<Val> {
        let r = self.run_born;
        if r >= self.run_cap_cells {
            let needed = r.checked_add(1)?;
            if !self.try_ensure_run_capacity(needed) {
                return None;
            }
        }
        self.run_born = r + 1;
        unsafe {
            *self.run_ptr().add(r as usize) = [a, b];
        }
        Some(encode_run_cell(r))
    }

    /// Allocate one fresh run cell `[a, b]` and return its `Val` (growing up to [`MAX_RUN_CELLS`]).
    #[inline]
    pub fn alloc_run_pair(&mut self, a: Val, b: Val) -> Val {
        self.try_alloc_run_pair(a, b)
            .unwrap_or_else(|| panic!("run heap capacity exceeded (born={})", self.run_born))
    }

    /// Raw read of a cell without charging work (used by node/ledger outside a NanoBend run).
    #[inline]
    pub fn read_cell_raw(&self, v: Val) -> [u64; 2] {
        match val_cell_ref(v) {
            CellRef::Kept(k) => self.kept[k as usize],
            CellRef::Run(r) => unsafe { *self.run_ptr().add(r as usize) },
            CellRef::None => panic!("read_cell_raw on value with no cell: {v:#x}"),
        }
    }

    /// Priced read of a cell during a NanoBend run, enforcing exact `KEPT_WORK` (128) and
    /// the far-read hot-page rule (`WINDOW = 2^18`, `CELL_PAGE = 1024`, `HOT = 256`,
    /// `COLD_WORK = 256` against `cold_left`).
    #[inline]
    pub fn read_cell_priced(
        &mut self,
        v: Val,
        fuel: &mut u64,
        cold_left: &mut u64,
    ) -> Result<[u64; 2], ()> {
        match val_cell_ref(v) {
            CellRef::Kept(k) => {
                if *fuel < KEPT_WORK {
                    *fuel = 0;
                    return Err(());
                }
                *fuel -= KEPT_WORK;
                Ok(self.kept[k as usize])
            }
            CellRef::Run(r) => {
                if self.run_born - r >= WINDOW {
                    let page_id = ((r / CELL_PAGE) + 1) as usize;
                    if self.flags[page_id] == 0 {
                        if *cold_left < COLD_WORK {
                            *cold_left = 0;
                            *fuel = 0;
                            return Err(());
                        }
                        *cold_left -= COLD_WORK;
                        let slot = (self.ring_pos & ((HOT as u64) - 1)) as usize;
                        self.ring_pos += 1;
                        let evicted = self.ring[slot] as usize;
                        self.flags[evicted] = 0;
                        self.ring[slot] = page_id as u32;
                        self.flags[page_id] = 1;
                    }
                }
                Ok(unsafe { *self.run_ptr().add(r as usize) })
            }
            CellRef::None => panic!("read_cell_priced on value with no cell: {v:#x}"),
        }
    }

    /// Box a full 20-sign chain (`hand_box` in `nanobend.c`), returning `None` if `MAX_RUN_CELLS` exceeded.
    #[inline]
    pub fn try_hand_box(&mut self, v: Val) -> Option<Val> {
        if (v & HIGH) != 0 {
            self.try_alloc_run_pair(v, 0)
        } else {
            Some(ROW2 | ((v ^ FULL) << (ROW + 1)) | UNIT)
        }
    }

    /// Box a full 20-sign chain (`hand_box` in `nanobend.c`).
    #[inline]
    pub fn hand_box(&mut self, v: Val) -> Val {
        self.try_hand_box(v)
            .unwrap_or_else(|| panic!("run heap capacity exceeded in hand_box"))
    }

    /// Read the chain stored in a box (raw, outside a run).
    #[inline]
    pub fn val_rest_raw(&self, v: Val) -> Val {
        if (v & ROW2) != 0 {
            FULL | ((v >> (ROW + 1)) & (FULL - 1))
        } else {
            self.read_cell_raw(v)[0]
        }
    }

    /// Read the chain stored in a box (priced during a run).
    #[inline]
    pub fn val_rest_priced(
        &mut self,
        v: Val,
        fuel: &mut u64,
        cold_left: &mut u64,
    ) -> Result<Val, ()> {
        if (v & ROW2) != 0 {
            Ok(FULL | ((v >> (ROW + 1)) & (FULL - 1)))
        } else {
            Ok(self.read_cell_priced(v, fuel, cold_left)?[0])
        }
    }

    /// Fallible `val_signs` returning `None` if `MAX_RUN_CELLS` is exceeded.
    #[inline]
    pub fn try_val_signs(&mut self, mut v: Val, w: u32, mut n: u32) -> Option<Val> {
        while n > 0 {
            n -= 1;
            if (v & FULL) != 0 {
                v = self.try_hand_box(v)?;
            }
            v = val_wrap(v, 1, (w >> n) & 1);
        }
        Some(v)
    }

    /// Wrap `v` under `n` signs encoded in `w` (bit 0 = outermost sign, bit `n-1` = innermost).
    #[inline]
    pub fn val_signs(&mut self, v: Val, w: u32, n: u32) -> Val {
        self.try_val_signs(v, w, n)
            .unwrap_or_else(|| panic!("run heap capacity exceeded in val_signs"))
    }

    /// Node helper: construct a pair in the run arena (`val_pair`).
    #[inline]
    pub fn val_pair(&mut self, a: Val, b: Val) -> Val {
        self.alloc_run_pair(a, b)
    }

    /// Node helper: wrap `v` of type `ty` under 1 sign (`0` = `-`, `1` = `+`) (`val_sign`).
    #[inline]
    pub fn val_sign(&mut self, mut v: Val, ty: u32, side: u32, book: &Book, body_types: &[TypeNode]) -> Val {
        if book.get_type(ty, body_types).tag == TypeTag::U64 {
            v = self.alloc_run_pair(v, 0);
        } else if (v & FULL) != 0 {
            v = self.hand_box(v);
        }
        val_wrap(v, 1, side)
    }

    /// Node helper: peel outermost sign from `*v` of sum type `ty` and return its side (`val_side`).
    #[inline]
    pub fn val_side(&self, v: &mut Val, ty: u32, book: &Book, body_types: &[TypeNode]) -> u32 {
        let side = (*v & 1) as u32;
        let w = val_peel(*v);
        let tnode = book.get_type(ty, body_types);
        let sub_ty = if side != 0 { tnode.b } else { tnode.a };
        let tag = book.get_type(sub_ty, body_types).tag;
        *v = if tag == TypeTag::U64 {
            self.read_cell_raw(w)[0]
        } else if tag == TypeTag::Sum && (w & !HIGH) == UNIT {
            self.val_rest_raw(w)
        } else {
            w
        };
        side
    }

    #[inline]
    pub fn val_fst(&self, v: Val) -> Val {
        self.read_cell_raw(v)[0]
    }

    #[inline]
    pub fn val_snd(&self, v: Val) -> Val {
        self.read_cell_raw(v)[1]
    }

    #[inline]
    pub fn val_open(&self, v: Val) -> (Val, Val) {
        let c = self.read_cell_raw(v);
        (c[0], c[1])
    }

    /// Forget all run cells and reset hot-page flags (`heap_back`).
    pub fn heap_back(&mut self) {
        self.run_born = 0;
        if self.ring_pos != 0 {
            let used = (self.ring_pos as usize).min(HOT);
            for slot in &mut self.ring[..used] {
                let p = *slot as usize;
                if p != 0 {
                    self.flags[p] = 0;
                    *slot = 0;
                }
            }
            self.ring_pos = 0;
        }
    }

    /// Cell tree size of a kept value (`val_size`).
    #[inline]
    pub fn val_size(&self, v: Val) -> u64 {
        match val_cell_ref(v) {
            CellRef::Kept(k) => self.kept_size[k as usize] & (WORD0_BIT - 1),
            _ => 0,
        }
    }

    /// Increment reference count on a kept value (`val_hold`).
    #[inline]
    pub fn val_hold(&mut self, v: Val) -> Val {
        if let CellRef::Kept(k) = val_cell_ref(v) {
            self.kept_refs[k as usize] += 1;
        }
        v
    }

    #[inline]
    fn cell_lose(&mut self, k: u64) {
        if k != 0 {
            let r = &mut self.kept_refs[k as usize];
            *r -= 1;
            if *r == KEPT_REF_FLAG {
                self.kept_free.push(k as u32);
            }
        }
    }

    /// Decrement reference count on a kept value after forgetting run cells (`val_lose`).
    pub fn val_lose(&mut self, v: Val) {
        self.heap_back();
        if let CellRef::Kept(k) = val_cell_ref(v) {
            self.cell_lose(k);
        }
    }

    /// Decode what cell `v` of type `ty` points to, matching `nanobend.c` `val_in`.
    fn val_in(&self, mut v: Val, mut ty: u32, book: &Book, body_types: &[TypeNode]) -> (CellRef, u32) {
        let mut t = book.get_type(ty, body_types);
        let cref = val_cell_ref(v);
        if !t.tag.has_cells() || cref == CellRef::None {
            return (CellRef::None, 0);
        }
        while t.tag == TypeTag::Sum && (v & !HIGH) != UNIT {
            ty = if (v & 1) != 0 { t.b } else { t.a };
            v = val_peel(v);
            t = book.get_type(ty, body_types);
        }
        let kind = if t.tag == TypeTag::Sum {
            ty | BOX_TYPE_FLAG
        } else if t.tag == TypeTag::And {
            ty
        } else {
            0
        };
        (val_cell_ref(v), kind)
    }

    /// Type of word `i` (`0` or `1`) of cell `cell` with kind `k` (`word_type` in `nanobend.c`).
    fn word_type(k: u32, cell: [u64; 2], i: usize, book: &Book, body_types: &[TypeNode]) -> u32 {
        let ty = if (k & BOX_TYPE_FLAG) != 0 {
            if i != 0 {
                0
            } else {
                k & !BOX_TYPE_FLAG
            }
        } else if k == 0 {
            0
        } else if i == 0 {
            book.get_type(k, body_types).a
        } else if k == book.open_pair && k != 0 {
            book.type_stat(cell[0])
        } else {
            book.get_type(k, body_types).b
        };
        if ty == 0 || book.get_type(ty, body_types).tag == TypeTag::U64 {
            0
        } else {
            ty
        }
    }

    /// Charge `KEEP_WORK` (256) per new run cell reachable from `v` of type `ty` (`val_pay`).
    pub fn val_pay(
        &self,
        v: Val,
        ty: u32,
        book: &Book,
        body_types: &[TypeNode],
        fuel: &mut u64,
    ) -> Result<(), ()> {
        let mut stack = vec![self.val_in(v, ty, book, body_types)];
        while let Some((cref, k)) = stack.pop() {
            if let CellRef::Run(r) = cref {
                if *fuel < KEEP_WORK {
                    *fuel = 0;
                    return Err(());
                }
                *fuel -= KEEP_WORK;
                let cell = unsafe { *self.run_ptr().add(r as usize) };
                for i in 0..2 {
                    let wt = Self::word_type(k, cell, i, book, body_types);
                    if wt != 0 {
                        stack.push(self.val_in(cell[i], wt, book, body_types));
                    }
                }
            }
        }
        Ok(())
    }

    /// Copy all run cells reachable from `*v` of type `ty` into the kept heap,
    /// compute exact tree cell sizes, forget the run heap, and return `val_size(*v)` (`val_keep`).
    pub fn val_keep(&mut self, v: &mut Val, ty: u32, book: &Book, body_types: &[TypeNode]) -> u64 {
        enum Task {
            VisitRoot(u32),
            VisitWord { kept_cell: usize, word_idx: usize, ty: u32 },
            FinishSize { kept_cell: usize },
        }

        let mut root_val = *v;
        let mut stack = vec![Task::VisitRoot(ty)];

        while let Some(task) = stack.pop() {
            match task {
                Task::FinishSize { kept_cell } => {
                    let cell = self.kept[kept_cell];
                    let flags = self.kept_size[kept_cell];
                    let mut sz = 1u64;
                    if (flags & WORD0_BIT) != 0 {
                        sz = sz.saturating_add(self.val_size(cell[0]));
                    }
                    if (flags & WORD1_BIT) != 0 {
                        sz = sz.saturating_add(self.val_size(cell[1]));
                    }
                    self.kept_size[kept_cell] |= sz.min(SIZE_MOST);
                }
                Task::VisitRoot(t) => {
                    let (cref, k) = self.val_in(root_val, t, book, body_types);
                    match cref {
                        CellRef::None => {}
                        CellRef::Kept(old_k) => {
                            self.kept_refs[old_k as usize] += 1;
                        }
                        CellRef::Run(r) => {
                            let new_k = self.alloc_kept_from_run(r);
                            root_val = (encode_kept_cell(new_k as u64) ^ UNIT) | (root_val & !HIGH);
                            let cell = self.kept[new_k];
                            stack.push(Task::FinishSize { kept_cell: new_k });
                            for i in 0..2 {
                                let wt = Self::word_type(k, cell, i, book, body_types);
                                if wt != 0 {
                                    self.kept_size[new_k] |= if i == 0 { WORD0_BIT } else { WORD1_BIT };
                                    stack.push(Task::VisitWord {
                                        kept_cell: new_k,
                                        word_idx: i,
                                        ty: wt,
                                    });
                                }
                            }
                        }
                    }
                }
                Task::VisitWord {
                    kept_cell,
                    word_idx,
                    ty: t,
                } => {
                    let cur = self.kept[kept_cell][word_idx];
                    let (cref, k) = self.val_in(cur, t, book, body_types);
                    match cref {
                        CellRef::None => {}
                        CellRef::Kept(old_k) => {
                            self.kept_refs[old_k as usize] += 1;
                        }
                        CellRef::Run(r) => {
                            let new_k = self.alloc_kept_from_run(r);
                            self.kept[kept_cell][word_idx] =
                                (encode_kept_cell(new_k as u64) ^ UNIT) | (cur & !HIGH);
                            let cell = self.kept[new_k];
                            stack.push(Task::FinishSize { kept_cell: new_k });
                            for i in 0..2 {
                                let wt = Self::word_type(k, cell, i, book, body_types);
                                if wt != 0 {
                                    self.kept_size[new_k] |= if i == 0 { WORD0_BIT } else { WORD1_BIT };
                                    stack.push(Task::VisitWord {
                                        kept_cell: new_k,
                                        word_idx: i,
                                        ty: wt,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }

        *v = root_val;
        self.heap_back();
        if self.val_in(*v, ty, book, body_types).0 != CellRef::None {
            self.val_size(*v)
        } else {
            0
        }
    }

    fn alloc_kept_from_run(&mut self, r: u64) -> usize {
        let src = unsafe { *self.run_ptr().add(r as usize) };
        if let Some(reused) = self.kept_free.pop() {
            let k = reused as usize;
            let prev_cell = self.kept[k];
            let prev_flags = self.kept_size[k];
            if (prev_flags & WORD0_BIT) != 0 {
                if let CellRef::Kept(c) = val_cell_ref(prev_cell[0]) {
                    self.cell_lose(c);
                }
            }
            if (prev_flags & WORD1_BIT) != 0 {
                if let CellRef::Kept(c) = val_cell_ref(prev_cell[1]) {
                    self.cell_lose(c);
                }
            }
            self.kept[k] = src;
            self.kept_refs[k] = KEPT_REF_FLAG | 1;
            self.kept_size[k] = 0;
            k
        } else {
            let k = self.kept.len();
            self.kept.push(src);
            self.kept_refs.push(KEPT_REF_FLAG | 1);
            self.kept_size.push(0);
            k
        }
    }

    /// Render a value of type `ty` as canonical NanoBend text (`val_show` / `SPEC.md` §10).
    pub fn val_show(&self, mut v: Val, mut ty: u32, book: &Book, body_types: &[TypeNode], max_len: usize) -> String {
        let mut out = String::new();
        let mut stack: Vec<(Val, u32)> = Vec::new();
        loop {
            if out.len() >= max_len {
                break;
            }
            let t = book.get_type(ty, body_types);
            match t.tag {
                TypeTag::Sum => {
                    if (v & !HIGH) == UNIT {
                        v = self.val_rest_raw(v);
                    }
                    let side = (v & 1) as u32;
                    out.push(if side != 0 { '+' } else { '-' });
                    ty = if side != 0 { t.b } else { t.a };
                    v = val_peel(v);
                    if book.get_type(ty, body_types).tag == TypeTag::U64 {
                        v = self.read_cell_raw(v)[0];
                    }
                    continue;
                }
                TypeTag::And => {
                    let cell = self.read_cell_raw(v);
                    out.push('(');
                    stack.push((0, 0)); // closing ')'
                    stack.push((cell[1], t.b));
                    v = cell[0];
                    ty = t.a;
                    continue;
                }
                TypeTag::U64 => {
                    let s = v.to_string();
                    for ch in s.chars() {
                        if out.len() >= max_len {
                            break;
                        }
                        out.push(ch);
                    }
                }
                _ => {
                    out.push('$');
                }
            }
            loop {
                match stack.pop() {
                    None => return out,
                    Some((_, 0)) => {
                        if out.len() < max_len {
                            out.push(')');
                        }
                    }
                    Some((nv, nt)) => {
                        if out.len() < max_len {
                            out.push(',');
                        }
                        v = nv;
                        ty = nt;
                        break;
                    }
                }
            }
        }
        out
    }
}

impl Default for Heap {
    fn default() -> Self {
        Self::new()
    }
}
