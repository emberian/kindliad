//! Unified 1-pass native JIT compiler & execution session (`JitContext`, reach-cost tracking,
//! W^X publishing, and execution on `aarch64` / `x86_64`).

use std::collections::{HashMap, HashSet};

use kindliad_sha3::SpecMode;

use crate::emit_aarch64::compile_aarch64;
#[cfg(target_arch = "aarch64")]
use crate::emit_aarch64::{compile_aarch64_with_options, host_has_aarch64_pmull};
use crate::emit_x86_64::compile_x86_64;
#[cfg(target_arch = "x86_64")]
use crate::emit_x86_64::{compile_x86_64_with_options, host_has_x86_64_pclmulqdq};
use crate::jit_mem::JitCodeBuffer;
use crate::lower::{lower_file, IrFile};
use crate::runtime::{
    exec_rollup_intrinsic, Heap, RunInputSlices, Val, Verdict, MAX_FRAME_SLACK_WORDS,
    MAX_RUN_CELLS, MAX_UNPAID_CELL_SLACK,
};
use crate::types::{
    Book, BookMark, LoadedFile, RollupIntrinsic, BOOK_SHA3_64, REACH_BYTE, REACH_WORK,
};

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
    pub calldata_ptr: *const u8,        // +136
    pub calldata_len: u64,              // +144
    pub witness_ptr: *const u8,         // +152
    pub witness_len: u64,               // +160
    pub heap_ptr: *mut Heap,            // +168
    pub intrinsic_fn: usize,            // +176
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
pub const CTX_OFF_CALLDATA_PTR: u32 = 136;
pub const CTX_OFF_CALLDATA_LEN: u32 = 144;
pub const CTX_OFF_WITNESS_PTR: u32 = 152;
pub const CTX_OFF_WITNESS_LEN: u32 = 160;
pub const CTX_OFF_HEAP_PTR: u32 = 168;
pub const CTX_OFF_INTRINSIC_FN: u32 = 176;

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
    assert!(core::mem::offset_of!(JitContext, calldata_ptr) == CTX_OFF_CALLDATA_PTR as usize);
    assert!(core::mem::offset_of!(JitContext, calldata_len) == CTX_OFF_CALLDATA_LEN as usize);
    assert!(core::mem::offset_of!(JitContext, witness_ptr) == CTX_OFF_WITNESS_PTR as usize);
    assert!(core::mem::offset_of!(JitContext, witness_len) == CTX_OFF_WITNESS_LEN as usize);
    assert!(core::mem::offset_of!(JitContext, heap_ptr) == CTX_OFF_HEAP_PTR as usize);
    assert!(core::mem::offset_of!(JitContext, intrinsic_fn) == CTX_OFF_INTRINSIC_FN as usize);
};

extern "C" fn jit_rollup_intrinsic_bridge(
    ctx: *mut JitContext,
    intrinsic_id: u64,
    arg: Val,
) -> Val {
    let ctx = unsafe { &mut *ctx };
    let Some(intr) = RollupIntrinsic::from_u64(intrinsic_id) else {
        ctx.verdict = VERDICT_INVALID_ENTRY;
        ctx.fuel = 0;
        return 0;
    };
    let heap = unsafe { &mut *ctx.heap_ptr };
    heap.set_bump_word(ctx.bump);
    heap.ring_pos = ctx.ring_pos;
    let calldata = if ctx.calldata_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(ctx.calldata_ptr, ctx.calldata_len as usize) }
    };
    let witness = if ctx.witness_len == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(ctx.witness_ptr, ctx.witness_len as usize) }
    };
    let inputs = RunInputSlices::new(calldata, witness);
    let mut fuel = ctx.fuel;
    let mut cold_left = ctx.left;
    let res = exec_rollup_intrinsic(intr, arg, heap, &mut fuel, &mut cold_left, inputs);
    ctx.run_hp = heap.run_hp_offset();
    ctx.bump = heap.bump_word();
    ctx.ring_pos = heap.ring_pos;
    ctx.flags_ptr = heap.flags.as_mut_ptr();
    ctx.fuel = fuel;
    ctx.left = cold_left;
    match res {
        Ok(v) => v,
        Err(()) => {
            ctx.verdict = VERDICT_OUT_OF_WORK;
            ctx.fuel = 0;
            0
        }
    }
}

fn assert_ir_slack_bounds(ir: &IrFile) {
    for fun in &ir.funs {
        let frame_slots = (fun.max_slot as usize).saturating_add(16);
        assert!(
            frame_slots <= MAX_FRAME_SLACK_WORDS,
            "compiled function `{}` frame_slots ({frame_slots}) exceeds MAX_FRAME_SLACK_WORDS ({MAX_FRAME_SLACK_WORDS})",
            fun.name
        );
        assert!(
            (fun.max_unpaid_cells as u64) <= MAX_UNPAID_CELL_SLACK,
            "compiled function `{}` max_unpaid_cells ({}) exceeds MAX_UNPAID_CELL_SLACK ({MAX_UNPAID_CELL_SLACK})",
            fun.name,
            fun.max_unpaid_cells
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn run_native_entry<F>(
    tramp_ptr: *const u8,
    entry_ptr: *const u8,
    book_dispatch: &[usize],
    resolve_halt_name: F,
    arg: Val,
    heap: &mut Heap,
    fuel: u64,
    cold_left: u64,
    inputs: RunInputSlices<'_>,
) -> Verdict
where
    F: FnOnce(u64) -> String,
{
    let Some(needed) = heap
        .run_born
        .checked_add(fuel)
        .and_then(|x| x.checked_add(MAX_UNPAID_CELL_SLACK))
        .filter(|&n| n <= MAX_RUN_CELLS)
    else {
        return Verdict::OutOfWork;
    };
    if !heap.try_ensure_run_capacity(needed) {
        return Verdict::OutOfWork;
    }
    let Some(limit_words) = heap.flow_limit_words() else {
        return Verdict::OutOfStack;
    };
    let flow_base = heap.flow_arena.as_mut_ptr().cast::<u64>();
    let flow_limit = unsafe { flow_base.add(limit_words) };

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
        calldata_ptr: inputs.calldata.as_ptr(),
        calldata_len: inputs.calldata.len() as u64,
        witness_ptr: inputs.witness.as_ptr(),
        witness_len: inputs.witness.len() as u64,
        heap_ptr: heap as *mut Heap,
        intrinsic_fn: jit_rollup_intrinsic_bridge as *const () as usize,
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
        VERDICT_NO_ARM => Verdict::NoArm {
            fun_name: resolve_halt_name(ctx.halt_fun),
            side: ctx.halt_side as u8,
        },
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
        #[cfg(target_arch = "aarch64")]
        let use_hw_clmul = host_has_aarch64_pmull();
        #[cfg(target_arch = "x86_64")]
        let use_hw_clmul = host_has_x86_64_pclmulqdq();
        Self::compile_with_hw_clmul(book, body, reached_files, use_hw_clmul)
    }

    /// Compile with explicit hardware carryless-multiply toggle (`true` ONLY when host CPU supports
    /// `FEAT_PMULL` / `PCLMULQDQ`+`SSE4.1`; `false` forces the constant-time scalar ISA fallback).
    pub fn compile_with_hw_clmul(
        book: &Book,
        body: Option<&LoadedFile>,
        reached_files: &[usize],
        use_hw_clmul: bool,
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
                if d.alias_type == 0 && d.intrinsic.is_none() {
                    book_map.push((bid, fi, d.fun_idx as usize));
                }
            }
        }

        #[cfg(target_arch = "aarch64")]
        let (bytes, trampoline_off, intrinsic_offs, file_entries, mut book_entries) = {
            let unit = compile_aarch64_with_options(
                &ir_files,
                &book_map,
                use_hw_clmul && host_has_aarch64_pmull(),
            )?;
            (
                unit.bytes,
                unit.trampoline_off,
                unit.intrinsic_offs,
                unit.file_entries,
                unit.book_entries,
            )
        };

        #[cfg(target_arch = "x86_64")]
        let (bytes, trampoline_off, intrinsic_offs, file_entries, mut book_entries) = {
            let unit = compile_x86_64_with_options(
                &ir_files,
                &book_map,
                use_hw_clmul && host_has_x86_64_pclmulqdq(),
            )?;
            (
                unit.bytes,
                unit.trampoline_off,
                unit.intrinsic_offs,
                unit.file_entries,
                unit.book_entries,
            )
        };

        if book.spec_mode == SpecMode::Rollup {
            for (i, &off) in intrinsic_offs.iter().enumerate() {
                book_entries.insert(BOOK_SHA3_64 + i as u32, off);
            }
        }

        let code_bytes = bytes.len();
        let mut code_buf =
            JitCodeBuffer::new(code_bytes.max(16384)).map_err(|e| format!("jit mmap: {e}"))?;
        code_buf
            .publish(&bytes)
            .map_err(|e| format!("jit publish: {e}"))?;

        for ir_file in &ir_files {
            assert_ir_slack_bounds(ir_file);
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
    /// `cold_left` limits against `heap` (empty input slices).
    pub fn run(
        &self,
        entry_off: usize,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
    ) -> Verdict {
        self.run_with_inputs(entry_off, arg, heap, fuel, cold_left, RunInputSlices::EMPTY)
    }

    /// Execute compiled native code with active immutable `(calldata, witness)` input slices.
    pub fn run_with_inputs(
        &self,
        entry_off: usize,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
        inputs: RunInputSlices<'_>,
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
            |raw_id| {
                self.fun_names
                    .get(raw_id as usize)
                    .cloned()
                    .unwrap_or_else(|| format!("fun#{raw_id}"))
            },
            arg,
            heap,
            fuel,
            cold_left,
            inputs,
        )
    }
}

struct CompiledFileUnit {
    code_buf: JitCodeBuffer,
    trampoline_off: usize,
    intrinsic_offs: [usize; 4],
    entry_offs: Vec<usize>,
    fun_names: Vec<String>,
}

fn compile_single_ir_unit_reusing(
    ir: &IrFile,
    reuse_buf: Option<JitCodeBuffer>,
) -> Result<(CompiledFileUnit, usize), String> {
    assert_ir_slack_bounds(ir);
    #[cfg(target_arch = "aarch64")]
    let (bytes, trampoline_off, intrinsic_offs, file_entries) = {
        let unit = compile_aarch64(std::slice::from_ref(ir), &[])?;
        (
            unit.bytes,
            unit.trampoline_off,
            unit.intrinsic_offs,
            unit.file_entries,
        )
    };

    #[cfg(target_arch = "x86_64")]
    let (bytes, trampoline_off, intrinsic_offs, file_entries) = {
        let unit = compile_x86_64(std::slice::from_ref(ir), &[])?;
        (
            unit.bytes,
            unit.trampoline_off,
            unit.intrinsic_offs,
            unit.file_entries,
        )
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
    let fun_names = ir.funs.iter().map(|f| f.name.clone()).collect();
    Ok((
        CompiledFileUnit {
            code_buf,
            trampoline_off,
            intrinsic_offs,
            entry_offs,
            fun_names,
        },
        code_bytes,
    ))
}

struct BookCompiledEntry {
    file_idx: usize,
    book_start: u32,
    book_end: u32,
    fun_id_start: u32,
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
    rollup_intrinsics_unit: Option<CompiledFileUnit>,
    book_units: Vec<BookCompiledEntry>,
    compiled_book_files: HashSet<usize>,
    book_dispatch: Vec<usize>,
    next_book_fun_id: u32,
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
            rollup_intrinsics_unit: None,
            book_units: Vec::new(),
            compiled_book_files: HashSet::new(),
            book_dispatch: Vec::new(),
            next_book_fun_id: 0,
            book_code_bytes: 0,
            body_code_bytes: 0,
            body_compile_count: 0,
            book_file_compile_count: 0,
            total_code_bytes: 0,
        }
    }

    fn install_rollup_dispatch_from_unit(&mut self) {
        if let Some(unit) = self.rollup_intrinsics_unit.as_ref() {
            let need = (BOOK_SHA3_64 as usize) + 4;
            if self.book_dispatch.len() < need {
                self.book_dispatch.resize(need, 0);
            }
            let base = unit.code_buf.base_ptr() as usize;
            for (i, &off) in unit.intrinsic_offs.iter().enumerate() {
                self.book_dispatch[(BOOK_SHA3_64 as usize) + i] = base.wrapping_add(off);
            }
        }
    }

    /// Ensure built-in [`SpecMode::Rollup`] intrinsic stubs (`@4..@7`) are compiled and wired into
    /// `book_dispatch` (compiled at most once per `IncrementalJit`, immune to Tx resets/rollbacks).
    pub fn ensure_rollup_intrinsics(&mut self, book: &Book) -> Result<(), String> {
        if book.spec_mode != SpecMode::Rollup {
            return Ok(());
        }
        if self.rollup_intrinsics_unit.is_none() {
            let empty_ir = IrFile { funs: Vec::new() };
            let (unit, _code_bytes) = compile_single_ir_unit_reusing(&empty_ir, None)?;
            self.rollup_intrinsics_unit = Some(unit);
        }
        self.install_rollup_dispatch_from_unit();
        Ok(())
    }

    /// Number of retained function-name entries across compiled `Book` units (zero stale names after rollback).
    pub fn cached_book_fun_name_count(&self) -> usize {
        self.book_units.iter().map(|e| e.unit.fun_names.len()).sum()
    }

    fn resolve_halt_name(&self, raw_id: u64) -> String {
        if (raw_id & (BODY_FUN_ID_BIT as u64)) != 0 {
            let idx = (raw_id & !(BODY_FUN_ID_BIT as u64)) as usize;
            self.body_unit
                .as_ref()
                .and_then(|u| u.fun_names.get(idx))
                .cloned()
                .unwrap_or_else(|| format!("body_fun#{idx}"))
        } else {
            if let Ok(id32) = u32::try_from(raw_id) {
                for entry in &self.book_units {
                    if let Some(rel) = id32.checked_sub(entry.fun_id_start) {
                        if let Some(name) = entry.unit.fun_names.get(rel as usize) {
                            return name.clone();
                        }
                    }
                }
            }
            format!("fun#{raw_id}")
        }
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
            self.book_code_bytes = 0;
            for entry in &self.book_units {
                self.book_code_bytes = self.book_code_bytes.saturating_add(entry.code_bytes);
            }
            self.total_code_bytes = self.book_code_bytes.saturating_add(self.body_code_bytes);
        }
        if self.rollup_intrinsics_unit.is_some() && max_defs >= (BOOK_SHA3_64 as usize) + 4 {
            self.install_rollup_dispatch_from_unit();
        }
    }

    /// Compile `body` if not already compiled in this session (`<= 1` compilation per Tx).
    pub fn ensure_body_compiled(&mut self, book: &Book, body: &LoadedFile) -> Result<(), String> {
        self.ensure_rollup_intrinsics(book)?;
        if self.body_unit.is_some() {
            return Ok(());
        }
        let ir = lower_file(book, body, BODY_FUN_ID_BIT);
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
        self.ensure_rollup_intrinsics(book)?;
        if self.compiled_book_files.contains(&file_idx) {
            return Ok(());
        }
        let bf = book
            .files
            .get(file_idx)
            .ok_or_else(|| format!("missing BookFile index {file_idx}"))?;
        let fun_id_start = self.next_book_fun_id;
        let ir = lower_file(book, &bf.parsed, fun_id_start);
        let fun_count = u32::try_from(ir.funs.len()).expect("ir.funs.len() fits in u32");
        let next_id = fun_id_start
            .checked_add(fun_count)
            .filter(|&n| n < BODY_FUN_ID_BIT)
            .expect("IncrementalJit book fun_id space exhausted");
        let (unit, code_bytes) = compile_single_ir_unit_reusing(&ir, None)?;
        self.next_book_fun_id = next_id;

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
            if d.alias_type == 0 && d.intrinsic.is_none() {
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
            fun_id_start,
            code_bytes,
            unit,
        });
        Ok(())
    }

    /// Execute function `fun_idx` of the compiled `body` (empty input slices).
    pub fn run_body(
        &self,
        fun_idx: usize,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
    ) -> Verdict {
        self.run_body_with_inputs(fun_idx, arg, heap, fuel, cold_left, RunInputSlices::EMPTY)
    }

    /// Execute function `fun_idx` of the compiled `body` with active `(calldata, witness)` slices.
    pub fn run_body_with_inputs(
        &self,
        fun_idx: usize,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
        inputs: RunInputSlices<'_>,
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
            |raw_id| self.resolve_halt_name(raw_id),
            arg,
            heap,
            fuel,
            cold_left,
            inputs,
        )
    }

    /// Execute compiled Book entry `book_id` via `self.book_dispatch` (empty input slices).
    pub fn run_book(
        &self,
        book_id: u32,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
    ) -> Verdict {
        self.run_book_with_inputs(book_id, arg, heap, fuel, cold_left, RunInputSlices::EMPTY)
    }

    /// Execute compiled Book entry `book_id` via `self.book_dispatch` with active `(calldata, witness)` slices.
    pub fn run_book_with_inputs(
        &self,
        book_id: u32,
        arg: Val,
        heap: &mut Heap,
        fuel: u64,
        cold_left: u64,
        inputs: RunInputSlices<'_>,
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
            .or(self.rollup_intrinsics_unit.as_ref())
        else {
            return Verdict::InvalidEntry;
        };
        let tramp_ptr = unsafe { tramp_unit.code_buf.base_ptr().add(tramp_unit.trampoline_off) };
        run_native_entry(
            tramp_ptr,
            abs_entry as *const u8,
            &self.book_dispatch,
            |raw_id| self.resolve_halt_name(raw_id),
            arg,
            heap,
            fuel,
            cold_left,
            inputs,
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
