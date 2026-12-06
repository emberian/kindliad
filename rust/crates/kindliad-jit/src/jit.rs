//! Unified 1-pass native JIT compiler & execution session (`JitContext`, reach-cost tracking,
//! W^X publishing, and execution on `aarch64` / `x86_64`).

use std::collections::{HashMap, HashSet};

use crate::emit_aarch64::compile_aarch64;
use crate::emit_x86_64::compile_x86_64;
use crate::jit_mem::JitCodeBuffer;
use crate::lower::{lower_file, IrFile};
use crate::runtime::{Heap, Val, Verdict, MAX_RUN_CELLS};
use crate::types::{Book, BookMark, LoadedFile, REACH_BYTE, REACH_WORK};

const BODY_FUN_ID_BIT: u32 = 1 << 30;

pub const VERDICT_OK: u64 = 0;
pub const VERDICT_OUT_OF_WORK: u64 = 1;
pub const VERDICT_OUT_OF_STACK: u64 = 2;
pub const VERDICT_NO_ARM: u64 = 3;
pub const VERDICT_INVALID_ENTRY: u64 = 4;

/// `#[repr(C)]` execution context shared between Rust and native JIT code.
#[repr(C)]
pub struct JitContext {
    pub flow_base: *mut u64,            // +0
    pub flow_limit: *mut u64,           // +8
    pub run_hp: usize,                  // +16
    pub kept_ptr: *const u64,           // +24
    pub flags_ptr: *mut u8,             // +32
    pub ring_ptr: *mut u32,             // +40
    pub ring_pos: u64,                  // +48
    pub bump: u64,                      // +56
    pub fuel: u64,                      // +64
    pub left: u64,                      // +72
    pub verdict: u64,                   // +80
    pub halt_fun: u64,                  // +88
    pub halt_side: u64,                 // +96
    pub arg0: u64,                      // +104
    pub result: u64,                    // +112
    pub book_dispatch_ptr: *const usize, // +120
    pub book_dispatch_len: u64,         // +128
}

pub const CTX_OFF_FLOW_BASE: u32 = 0;
pub const CTX_OFF_FLOW_LIMIT: u32 = 8;
pub const CTX_OFF_RUN_HP: u32 = 16;
pub const CTX_OFF_KEPT_PTR: u32 = 24;
pub const CTX_OFF_FLAGS_PTR: u32 = 32;
pub const CTX_OFF_RING_PTR: u32 = 40;
pub const CTX_OFF_RING_POS: u32 = 48;
pub const CTX_OFF_BUMP: u32 = 56;
pub const CTX_OFF_FUEL: u32 = 64;
pub const CTX_OFF_LEFT: u32 = 72;
pub const CTX_OFF_VERDICT: u32 = 80;
pub const CTX_OFF_HALT_FUN: u32 = 88;
pub const CTX_OFF_HALT_SIDE: u32 = 96;
pub const CTX_OFF_ARG0: u32 = 104;
pub const CTX_OFF_RESULT: u32 = 112;
pub const CTX_OFF_BOOK_DISPATCH: u32 = 120;
pub const CTX_OFF_BOOK_DISPATCH_LEN: u32 = 128;

// Compile-time verification of JitContext field offsets
const _: () = {
    assert!(core::mem::offset_of!(JitContext, flow_base) == CTX_OFF_FLOW_BASE as usize);
    assert!(core::mem::offset_of!(JitContext, flow_limit) == CTX_OFF_FLOW_LIMIT as usize);
    assert!(core::mem::offset_of!(JitContext, run_hp) == CTX_OFF_RUN_HP as usize);
    assert!(core::mem::offset_of!(JitContext, kept_ptr) == CTX_OFF_KEPT_PTR as usize);
    assert!(core::mem::offset_of!(JitContext, flags_ptr) == CTX_OFF_FLAGS_PTR as usize);
    assert!(core::mem::offset_of!(JitContext, ring_ptr) == CTX_OFF_RING_PTR as usize);
    assert!(core::mem::offset_of!(JitContext, ring_pos) == CTX_OFF_RING_POS as usize);
    assert!(core::mem::offset_of!(JitContext, bump) == CTX_OFF_BUMP as usize);
    assert!(core::mem::offset_of!(JitContext, fuel) == CTX_OFF_FUEL as usize);
    assert!(core::mem::offset_of!(JitContext, left) == CTX_OFF_LEFT as usize);
    assert!(core::mem::offset_of!(JitContext, verdict) == CTX_OFF_VERDICT as usize);
    assert!(core::mem::offset_of!(JitContext, halt_fun) == CTX_OFF_HALT_FUN as usize);
    assert!(core::mem::offset_of!(JitContext, halt_side) == CTX_OFF_HALT_SIDE as usize);
    assert!(core::mem::offset_of!(JitContext, arg0) == CTX_OFF_ARG0 as usize);
    assert!(core::mem::offset_of!(JitContext, result) == CTX_OFF_RESULT as usize);
    assert!(
        core::mem::offset_of!(JitContext, book_dispatch_ptr) == CTX_OFF_BOOK_DISPATCH as usize
    );
    assert!(
        core::mem::offset_of!(JitContext, book_dispatch_len)
            == CTX_OFF_BOOK_DISPATCH_LEN as usize
    );
};

#[allow(clippy::too_many_arguments)]
fn run_native_entry(
    tramp_ptr: *const u8,
    entry_ptr: *const u8,
    book_dispatch: &[usize],
    max_frame_slots: usize,
    max_alloc_slack: u64,
    book_fun_names: &[String],
    body_fun_names: &[String],
    arg: Val,
    heap: &mut Heap,
    fuel: u64,
    cold_left: u64,
) -> Verdict {
    let slack = max_alloc_slack.max(65_536);
    let Some(needed) = heap
        .run_born
        .checked_add(fuel)
        .and_then(|x| x.checked_add(slack))
        .filter(|&n| n <= MAX_RUN_CELLS)
    else {
        return Verdict::OutOfWork;
    };
    if !heap.try_ensure_run_capacity(needed) {
        return Verdict::OutOfWork;
    }
    let reserve = max_frame_slots.max(4096).saturating_add(16);
    if heap.flow_cap_words <= reserve {
        return Verdict::OutOfStack;
    }
    let flow_base = heap.flow_arena.as_mut_ptr().cast::<u64>();
    let flow_limit = unsafe { flow_base.add(heap.flow_cap_words - reserve) };

    let mut ctx = JitContext {
        flow_base,
        flow_limit,
        run_hp: heap.run_hp_offset(),
        kept_ptr: heap.kept.as_ptr().cast::<u64>(),
        flags_ptr: heap.flags.as_mut_ptr(),
        ring_ptr: heap.ring.as_mut_ptr(),
        ring_pos: heap.ring_pos,
        bump: heap.bump_word(),
        fuel,
        left: cold_left,
        verdict: VERDICT_OK,
        halt_fun: 0,
        halt_side: 0,
        arg0: arg,
        result: 0,
        book_dispatch_ptr: book_dispatch.as_ptr(),
        book_dispatch_len: book_dispatch.len() as u64,
    };

    let tramp: extern "C" fn(*mut JitContext, *const u8) =
        unsafe { core::mem::transmute(tramp_ptr) };

    tramp(&mut ctx, entry_ptr);

    heap.set_bump_word(ctx.bump);
    heap.ring_pos = ctx.ring_pos;

    match ctx.verdict {
        VERDICT_OK => Verdict::Ok {
            value: ctx.result,
            fuel_left: ctx.fuel,
            cold_left: ctx.left,
        },
        VERDICT_OUT_OF_WORK => Verdict::OutOfWork,
        VERDICT_OUT_OF_STACK => Verdict::OutOfStack,
        VERDICT_INVALID_ENTRY => Verdict::InvalidEntry,
        VERDICT_NO_ARM => {
            let raw_id = ctx.halt_fun;
            let name = if (raw_id & (BODY_FUN_ID_BIT as u64)) != 0 {
                let idx = (raw_id & !(BODY_FUN_ID_BIT as u64)) as usize;
                body_fun_names
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| format!("body_fun#{idx}"))
            } else {
                book_fun_names
                    .get(raw_id as usize)
                    .cloned()
                    .unwrap_or_else(|| format!("fun#{raw_id}"))
            };
            Verdict::NoArm {
                fun_name: name,
                side: ctx.halt_side as u8,
            }
        }
        _ => Verdict::InvalidEntry,
    }
}

/// A compiled native JIT bundle ready to execute functions in `body` and any reached `Book` files.
pub struct CompiledJit {
    code_buf: JitCodeBuffer,
    trampoline_off: usize,
    body_entries: Vec<usize>,
    book_entries: HashMap<u32, usize>,
    book_dispatch: Vec<usize>,
    valid_entry_offs: Vec<usize>,
    max_frame_slots: usize,
    max_alloc_slack: u64,
    fun_names: Vec<String>,
    pub code_bytes: usize,
}

impl CompiledJit {
    /// Collect transitive Book file dependencies starting from `seed_entries`, paying exact
    /// `REACH_WORK + REACH_BYTE * file.text.len()` from `fuel` once per file.
    pub fn reach_book_files(
        book: &Book,
        reached: &mut HashSet<usize>,
        seed_entries: &[u32],
        fuel: &mut u64,
    ) -> Result<Vec<usize>, ()> {
        let mut queue: Vec<u32> = seed_entries.to_vec();
        let mut newly_reached = Vec::new();
        while let Some(entry_id) = queue.pop() {
            let Some(file_idx) = book.file_of_entry(entry_id) else {
                continue;
            };
            if reached.contains(&file_idx) {
                continue;
            }
            let bf = &book.files[file_idx];
            let cost = REACH_WORK + REACH_BYTE * (bf.byte_len as u64);
            if *fuel < cost {
                *fuel = 0;
                return Err(());
            }
            *fuel -= cost;
            reached.insert(file_idx);
            newly_reached.push(file_idx);
            for &dep in &bf.parsed.book_deps {
                queue.push(dep);
            }
        }
        Ok(newly_reached)
    }

    /// Compile `body` (optional) and all Book files in `reached_files` in one single linear pass
    /// to native machine code (W^X protected + icache invalidated).
    pub fn compile(
        book: &Book,
        body: Option<&LoadedFile>,
        reached_files: &[usize],
    ) -> Result<Self, String> {
        let mut ir_files: Vec<IrFile> = Vec::new();
        let mut fun_names: Vec<String> = Vec::new();
        let mut book_map: Vec<(u32, usize, usize)> = Vec::new();

        let body_slot = if let Some(b) = body {
            let base = fun_names.len() as u32;
            let ir = lower_file(book, b, base);
            for f in &ir.funs {
                fun_names.push(f.name.clone());
            }
            let idx = ir_files.len();
            ir_files.push(ir);
            Some(idx)
        } else {
            None
        };

        for &bf_idx in reached_files {
            let bf = &book.files[bf_idx];
            let base = fun_names.len() as u32;
            let ir = lower_file(book, &bf.parsed, base);
            for f in &ir.funs {
                fun_names.push(f.name.clone());
            }
            let fi = ir_files.len();
            ir_files.push(ir);

            // Map every non-alias Book entry in this file to `(book_id, fi, fun_idx)`
            let end_def = if bf_idx + 1 < book.files.len() {
                book.files[bf_idx + 1].book_start
            } else {
                book.defs.len() as u32
            };
            for bid in bf.book_start..end_def {
                let d = &book.defs[bid as usize];
                if d.alias_type == 0 {
                    book_map.push((bid, fi, d.fun_idx as usize));
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        let (bytes, trampoline_off, file_entries, book_entries) = {
            let unit = compile_aarch64(&ir_files, &book_map)?;
            (
                unit.bytes,
                unit.trampoline_off,
                unit.file_entries,
                unit.book_entries,
            )
        };

        #[cfg(target_arch = "x86_64")]
        let (bytes, trampoline_off, file_entries, book_entries) = {
            let unit = compile_x86_64(&ir_files, &book_map)?;
            (
                unit.bytes,
                unit.trampoline_off,
                unit.file_entries,
                unit.book_entries,
            )
        };

        let code_bytes = bytes.len();
        let mut code_buf =
            JitCodeBuffer::new(code_bytes.max(16384)).map_err(|e| format!("jit mmap: {e}"))?;
        code_buf
            .publish(&bytes)
            .map_err(|e| format!("jit publish: {e}"))?;

        let mut max_frame_slots: usize = 4096;
        let mut max_alloc_slack: u64 = 65_536;
        for ir_file in &ir_files {
            for fun in &ir_file.funs {
                let slots = (fun.max_slot as usize).saturating_add(4);
                if slots > max_frame_slots {
                    max_frame_slots = slots;
                }
                if (fun.max_unpaid_cells as u64) > max_alloc_slack {
                    max_alloc_slack = fun.max_unpaid_cells as u64;
                }
            }
        }

        let max_bid = book_entries.keys().copied().max().map_or(0, |m| m as usize + 1);
        let dispatch_len = book.defs.len().max(max_bid);
        let mut book_dispatch = vec![0usize; dispatch_len];
        let base_addr = code_buf.base_ptr() as usize;
        for (&bid, &off) in &book_entries {
            book_dispatch[bid as usize] = base_addr.wrapping_add(off);
        }

        let body_entries = match body_slot {
            Some(idx) => file_entries[idx].iter().map(|&(b, _)| b).collect(),
            None => Vec::new(),
        };

        let mut valid_entry_offs: Vec<usize> =
            Vec::with_capacity(body_entries.len().saturating_add(book_entries.len()));
        valid_entry_offs.extend(body_entries.iter().copied());
        valid_entry_offs.extend(book_entries.values().copied());
        valid_entry_offs.sort_unstable();
        valid_entry_offs.dedup();

        Ok(Self {
            code_buf,
            trampoline_off,
            body_entries,
            book_entries,
            book_dispatch,
            valid_entry_offs,
            max_frame_slots,
            max_alloc_slack,
            fun_names,
            code_bytes,
        })
    }

    #[inline]
    pub fn body_entry_offset(&self, fun_idx: usize) -> Option<usize> {
        self.body_entries.get(fun_idx).copied()
    }

    #[inline]
    pub fn book_entry_offset(&self, book_id: u32) -> Option<usize> {
        self.book_entries.get(&book_id).copied()
    }

    /// Execute compiled native code starting at `entry_off` on `arg` with exact `fuel` and
    /// `cold_left` limits against `heap`.
    pub fn run(
        &self,
        entry_off: usize,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
    ) -> Verdict {
        if self.valid_entry_offs.binary_search(&entry_off).is_err() {
            return Verdict::InvalidEntry;
        }
        let tramp_ptr = unsafe { self.code_buf.base_ptr().add(self.trampoline_off) };
        let entry_ptr = unsafe { self.code_buf.base_ptr().add(entry_off) };
        run_native_entry(
            tramp_ptr,
            entry_ptr,
            &self.book_dispatch,
            self.max_frame_slots,
            self.max_alloc_slack,
            &self.fun_names,
            &[],
            arg,
            heap,
            fuel,
            cold_left,
        )
    }
}

struct CompiledFileUnit {
    code_buf: JitCodeBuffer,
    trampoline_off: usize,
    entry_offs: Vec<usize>,
}

fn compile_single_ir_unit_reusing(
    ir: &IrFile,
    reuse_buf: Option<JitCodeBuffer>,
) -> Result<(CompiledFileUnit, usize), String> {
    #[cfg(target_arch = "aarch64")]
    let (bytes, trampoline_off, file_entries) = {
        let unit = compile_aarch64(std::slice::from_ref(ir), &[])?;
        (unit.bytes, unit.trampoline_off, unit.file_entries)
    };

    #[cfg(target_arch = "x86_64")]
    let (bytes, trampoline_off, file_entries) = {
        let unit = compile_x86_64(std::slice::from_ref(ir), &[])?;
        (unit.bytes, unit.trampoline_off, unit.file_entries)
    };

    let code_bytes = bytes.len();
    let mut code_buf = match reuse_buf {
        Some(buf) if buf.capacity() >= code_bytes => buf,
        _ => JitCodeBuffer::new(code_bytes.max(16384)).map_err(|e| format!("jit mmap: {e}"))?,
    };
    code_buf
        .publish(&bytes)
        .map_err(|e| format!("jit publish: {e}"))?;
    let entry_offs = file_entries[0].iter().map(|&(b, _)| b).collect();
    Ok((
        CompiledFileUnit {
            code_buf,
            trampoline_off,
            entry_offs,
        },
        code_bytes,
    ))
}

struct BookCompiledEntry {
    file_idx: usize,
    book_start: u32,
    book_end: u32,
    fun_names_end: usize,
    max_frame_slots: usize,
    max_alloc_slack: u64,
    code_bytes: usize,
    unit: CompiledFileUnit,
}

/// True `O(|code|)` incremental native JIT session (`JitEngine.Claim.linearCompileOnMachine`):
/// compiles `body` at most once per Tx (reusing its W^X buffer across Txs via [`Self::reset_for_next_tx`])
/// and compiles each newly reached `BookFile` at most once across Txs (supporting rollback via
/// [`Self::truncate_to_book_mark`]), dispatching cross-file `@N` calls indirectly through `book_dispatch`.
pub struct IncrementalJit {
    body_unit: Option<CompiledFileUnit>,
    cached_body_buf: Option<JitCodeBuffer>,
    book_units: Vec<BookCompiledEntry>,
    compiled_book_files: HashSet<usize>,
    book_dispatch: Vec<usize>,
    book_fun_names: Vec<String>,
    body_fun_names: Vec<String>,
    book_max_frame_slots: usize,
    book_max_alloc_slack: u64,
    body_max_frame_slots: usize,
    body_max_alloc_slack: u64,
    book_code_bytes: usize,
    body_code_bytes: usize,
    pub body_compile_count: usize,
    pub book_file_compile_count: usize,
    pub total_code_bytes: usize,
}

impl Default for IncrementalJit {
    fn default() -> Self {
        Self::new()
    }
}

impl IncrementalJit {
    pub fn new() -> Self {
        Self {
            body_unit: None,
            cached_body_buf: None,
            book_units: Vec::new(),
            compiled_book_files: HashSet::new(),
            book_dispatch: Vec::new(),
            book_fun_names: Vec::new(),
            body_fun_names: Vec::new(),
            book_max_frame_slots: 4096,
            book_max_alloc_slack: 65_536,
            body_max_frame_slots: 4096,
            body_max_alloc_slack: 65_536,
            book_code_bytes: 0,
            body_code_bytes: 0,
            body_compile_count: 0,
            book_file_compile_count: 0,
            total_code_bytes: 0,
        }
    }

    fn ir_limits(ir: &IrFile) -> (usize, u64) {
        let mut max_slots: usize = 4096;
        let mut max_slack: u64 = 65_536;
        for fun in &ir.funs {
            let slots = (fun.max_slot as usize).saturating_add(4);
            if slots > max_slots {
                max_slots = slots;
            }
            if (fun.max_unpaid_cells as u64) > max_slack {
                max_slack = fun.max_unpaid_cells as u64;
            }
        }
        (max_slots, max_slack)
    }

    /// Clear transient per-Tx `body` code (retaining its executable buffer for zero-`mmap` reuse
    /// on the next Tx) while keeping all compiled `Book` units and `book_dispatch` intact.
    pub fn reset_for_next_tx(&mut self) {
        if let Some(unit) = self.body_unit.take() {
            let keep_new = self
                .cached_body_buf
                .as_ref()
                .is_none_or(|old| unit.code_buf.capacity() >= old.capacity());
            if keep_new {
                self.cached_body_buf = Some(unit.code_buf);
            }
        }
        self.body_fun_names.clear();
        self.body_max_frame_slots = 4096;
        self.body_max_alloc_slack = 65_536;
        self.body_code_bytes = 0;
        self.total_code_bytes = self.book_code_bytes;
    }

    /// Roll back compiled `Book` units and `book_dispatch` entries added after `mark` (matching
    /// [`Book::undo`]).
    pub fn truncate_to_book_mark(&mut self, mark: BookMark) {
        let max_defs = mark.defs as usize;
        if self.book_dispatch.len() > max_defs {
            self.book_dispatch.truncate(max_defs);
        }
        let max_files = mark.files as usize;
        let mut any_dropped = false;
        let mut idx = 0usize;
        while idx < self.book_units.len() {
            if self.book_units[idx].file_idx >= max_files {
                let removed = self.book_units.remove(idx);
                self.compiled_book_files.remove(&removed.file_idx);
                for bid in removed.book_start..removed.book_end {
                    if let Some(slot) = self.book_dispatch.get_mut(bid as usize) {
                        *slot = 0;
                    }
                }
                any_dropped = true;
            } else {
                idx += 1;
            }
        }
        if any_dropped {
            let names_end = self
                .book_units
                .last()
                .map_or(0, |last| last.fun_names_end);
            self.book_fun_names.truncate(names_end);
            self.book_max_frame_slots = 4096;
            self.book_max_alloc_slack = 65_536;
            self.book_code_bytes = 0;
            for entry in &self.book_units {
                if entry.max_frame_slots > self.book_max_frame_slots {
                    self.book_max_frame_slots = entry.max_frame_slots;
                }
                if entry.max_alloc_slack > self.book_max_alloc_slack {
                    self.book_max_alloc_slack = entry.max_alloc_slack;
                }
                self.book_code_bytes = self.book_code_bytes.saturating_add(entry.code_bytes);
            }
            self.total_code_bytes = self.book_code_bytes.saturating_add(self.body_code_bytes);
        }
    }

    /// Compile `body` if not already compiled in this session (`<= 1` compilation per Tx).
    pub fn ensure_body_compiled(&mut self, book: &Book, body: &LoadedFile) -> Result<(), String> {
        if self.body_unit.is_some() {
            return Ok(());
        }
        let ir = lower_file(book, body, BODY_FUN_ID_BIT);
        self.body_fun_names.clear();
        for fun in &ir.funs {
            self.body_fun_names.push(fun.name.clone());
        }
        let (max_slots, max_slack) = Self::ir_limits(&ir);
        self.body_max_frame_slots = max_slots;
        self.body_max_alloc_slack = max_slack;
        let reuse = self.cached_body_buf.take();
        let (unit, code_bytes) = compile_single_ir_unit_reusing(&ir, reuse)?;
        self.body_compile_count += 1;
        self.body_code_bytes = code_bytes;
        self.total_code_bytes = self.book_code_bytes.saturating_add(self.body_code_bytes);
        self.body_unit = Some(unit);
        Ok(())
    }

    /// Compile `book.files[file_idx]` if not already compiled in this session (`<= 1` compilation
    /// per reached `BookFile`), populating `self.book_dispatch[bid]` with absolute native entry
    /// pointers without touching unreached Book definitions.
    pub fn ensure_book_file_compiled(
        &mut self,
        book: &Book,
        file_idx: usize,
    ) -> Result<(), String> {
        if self.compiled_book_files.contains(&file_idx) {
            return Ok(());
        }
        let bf = book
            .files
            .get(file_idx)
            .ok_or_else(|| format!("missing BookFile index {file_idx}"))?;
        let base = self.book_fun_names.len() as u32;
        let ir = lower_file(book, &bf.parsed, base);
        for fun in &ir.funs {
            self.book_fun_names.push(fun.name.clone());
        }
        let fun_names_end = self.book_fun_names.len();
        let (max_slots, max_slack) = Self::ir_limits(&ir);
        if max_slots > self.book_max_frame_slots {
            self.book_max_frame_slots = max_slots;
        }
        if max_slack > self.book_max_alloc_slack {
            self.book_max_alloc_slack = max_slack;
        }
        let (unit, code_bytes) = compile_single_ir_unit_reusing(&ir, None)?;

        let end_def = if file_idx + 1 < book.files.len() {
            book.files[file_idx + 1].book_start
        } else {
            book.defs.len() as u32
        };
        if self.book_dispatch.len() < end_def as usize {
            self.book_dispatch.resize(end_def as usize, 0);
        }
        let base_addr = unit.code_buf.base_ptr() as usize;
        for bid in bf.book_start..end_def {
            let d = &book.defs[bid as usize];
            if d.alias_type == 0 {
                let entry_off = *unit
                    .entry_offs
                    .get(d.fun_idx as usize)
                    .ok_or_else(|| format!("missing fun_idx {} in BookFile {file_idx}", d.fun_idx))?;
                self.book_dispatch[bid as usize] = base_addr.wrapping_add(entry_off);
            }
        }

        self.compiled_book_files.insert(file_idx);
        self.book_file_compile_count += 1;
        self.book_code_bytes = self.book_code_bytes.saturating_add(code_bytes);
        self.total_code_bytes = self.book_code_bytes.saturating_add(self.body_code_bytes);
        self.book_units.push(BookCompiledEntry {
            file_idx,
            book_start: bf.book_start,
            book_end: end_def,
            fun_names_end,
            max_frame_slots: max_slots,
            max_alloc_slack: max_slack,
            code_bytes,
            unit,
        });
        Ok(())
    }

    /// Execute function `fun_idx` of the compiled `body`.
    pub fn run_body(
        &self,
        fun_idx: usize,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
    ) -> Verdict {
        let Some(unit) = self.body_unit.as_ref() else {
            return Verdict::InvalidEntry;
        };
        let Some(&entry_off) = unit.entry_offs.get(fun_idx) else {
            return Verdict::InvalidEntry;
        };
        let tramp_ptr = unsafe { unit.code_buf.base_ptr().add(unit.trampoline_off) };
        let entry_ptr = unsafe { unit.code_buf.base_ptr().add(entry_off) };
        run_native_entry(
            tramp_ptr,
            entry_ptr,
            &self.book_dispatch,
            self.book_max_frame_slots.max(self.body_max_frame_slots),
            self.book_max_alloc_slack.max(self.body_max_alloc_slack),
            &self.book_fun_names,
            &self.body_fun_names,
            arg,
            heap,
            fuel,
            cold_left,
        )
    }

    /// Execute compiled Book entry `book_id` via `self.book_dispatch`.
    pub fn run_book(
        &self,
        book_id: u32,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
    ) -> Verdict {
        let Some(&abs_entry) = self
            .book_dispatch
            .get(book_id as usize)
            .filter(|&&addr| addr != 0)
        else {
            return Verdict::InvalidEntry;
        };
        let Some(tramp_unit) = self
            .body_unit
            .as_ref()
            .or_else(|| self.book_units.first().map(|e| &e.unit))
        else {
            return Verdict::InvalidEntry;
        };
        let tramp_ptr = unsafe { tramp_unit.code_buf.base_ptr().add(tramp_unit.trampoline_off) };
        run_native_entry(
            tramp_ptr,
            abs_entry as *const u8,
            &self.book_dispatch,
            self.book_max_frame_slots.max(self.body_max_frame_slots),
            self.book_max_alloc_slack.max(self.body_max_alloc_slack),
            &self.book_fun_names,
            &self.body_fun_names,
            arg,
            heap,
            fuel,
            cold_left,
        )
    }
}

/// Also expose both architecture compilers directly for cross-architecture encoding tests.
pub fn compile_both_arches_for_test(
    book: &Book,
    lf: &LoadedFile,
) -> (Vec<u8>, Vec<u8>) {
    let ir = lower_file(book, lf, 0);
    let arm = compile_aarch64(std::slice::from_ref(&ir), &[]).expect("compile_aarch64");
    let x86 = compile_x86_64(std::slice::from_ref(&ir), &[]).expect("compile_x86_64");
    (arm.bytes, x86.bytes)
}
