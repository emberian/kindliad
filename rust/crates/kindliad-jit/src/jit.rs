//! Unified 1-pass native JIT compiler & execution session (`JitContext`, reach-cost tracking,
//! W^X publishing, and execution on `aarch64` / `x86_64`).

use std::collections::{HashMap, HashSet};

use crate::emit_aarch64::compile_aarch64;
use crate::emit_x86_64::compile_x86_64;
use crate::jit_mem::JitCodeBuffer;
use crate::lower::{lower_file, IrFile};
use crate::runtime::{Heap, Val, Verdict, MAX_RUN_CELLS};
use crate::types::{Book, LoadedFile, REACH_BYTE, REACH_WORK};

pub const VERDICT_OK: u64 = 0;
pub const VERDICT_OUT_OF_WORK: u64 = 1;
pub const VERDICT_OUT_OF_STACK: u64 = 2;
pub const VERDICT_NO_ARM: u64 = 3;

/// `#[repr(C)]` execution context shared between Rust and native JIT code.
#[repr(C)]
pub struct JitContext {
    pub flow_base: *mut u64,    // +0
    pub flow_limit: *mut u64,   // +8
    pub run_hp: usize,          // +16
    pub kept_ptr: *const u64,   // +24
    pub flags_ptr: *mut u8,     // +32
    pub ring_ptr: *mut u32,     // +40
    pub ring_pos: u64,          // +48
    pub bump: u64,              // +56
    pub fuel: u64,              // +64
    pub left: u64,              // +72
    pub verdict: u64,           // +80
    pub halt_fun: u64,          // +88
    pub halt_side: u64,         // +96
    pub arg0: u64,              // +104
    pub result: u64,            // +112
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
};

/// A compiled native JIT bundle ready to execute functions in `body` and any reached `Book` files.
pub struct CompiledJit {
    code_buf: JitCodeBuffer,
    trampoline_off: usize,
    body_entries: Vec<usize>,
    book_entries: HashMap<u32, usize>,
    valid_entry_offs: Vec<usize>,
    max_frame_slots: usize,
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
        for ir_file in &ir_files {
            for fun in &ir_file.funs {
                let slots = (fun.max_slot as usize).saturating_add(4);
                if slots > max_frame_slots {
                    max_frame_slots = slots;
                }
            }
        }

        let body_entries = match body_slot {
            Some(idx) => file_entries[idx].iter().map(|&(b, _)| b).collect(),
            None => Vec::new(),
        };

        let mut valid_entry_offs: Vec<usize> =
            Vec::with_capacity(body_entries.len() + book_entries.len());
        valid_entry_offs.extend(body_entries.iter().copied());
        valid_entry_offs.extend(book_entries.values().copied());
        valid_entry_offs.sort_unstable();
        valid_entry_offs.dedup();

        Ok(Self {
            code_buf,
            trampoline_off,
            body_entries,
            book_entries,
            valid_entry_offs,
            max_frame_slots,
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
        // A < 65,536-byte function can execute up to ~32,768 allocations before hitting Pay.
        let Some(needed) = heap
            .run_born
            .checked_add(fuel)
            .and_then(|x| x.checked_add(65_536))
            .filter(|&n| n <= MAX_RUN_CELLS)
        else {
            return Verdict::OutOfWork;
        };
        if !heap.try_ensure_run_capacity(needed) {
            return Verdict::OutOfWork;
        }
        let reserve = self.max_frame_slots.max(4096).saturating_add(16);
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
        };

        let tramp_ptr = unsafe { self.code_buf.base_ptr().add(self.trampoline_off) };
        let entry_ptr = unsafe { self.code_buf.base_ptr().add(entry_off) };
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
            VERDICT_NO_ARM => {
                let name = self
                    .fun_names
                    .get(ctx.halt_fun as usize)
                    .cloned()
                    .unwrap_or_else(|| format!("fun#{}", ctx.halt_fun));
                Verdict::NoArm {
                    fun_name: name,
                    side: ctx.halt_side as u8,
                }
            }
            _ => Verdict::InvalidEntry,
        }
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
