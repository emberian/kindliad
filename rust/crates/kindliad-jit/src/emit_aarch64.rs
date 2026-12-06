//! 1-pass native `aarch64` (ARM64) template JIT emitter for NanoBend IR.
//!
//! Register ABI during NanoBend execution:
//! - `x19` (`CTX`):      `*mut JitContext`
//! - `x20` (`FP`):       explicit arena frame pointer (`[FP, #0]` = return LR, `[FP, #8*s]` = slot `s`)
//! - `x21` (`HP`):       `ctx.run_hp` (`HP + 8 * word_num == &run_heap[r]`)
//! - `x22` (`FL`):       remaining work fuel
//! - `x23` (`BP`):       bump word counter `2 * (RUN_BASE_CELL + born)`
//! - `x24` (`FLOW_LIM`): explicit stack upper limit (signal-free `OutOfStack` check)
//! - `x25`:              reserved / unused scratch callee-saved
//! - `x26` (`EXIT`):     address of epilogue (exit trampoline)
//! - `x27` (`RT_OLD`):   address of native slow-read routine (kept cells + far-read working set)
//! - `x28` (`RT_SIGNS`): address of native sign-chain boxing routine
//! - `x9..x15, x3..x7`:  12 direct-mapped fast slot registers for slots `1..=12`
//! - `x0, x1, x2, x8, x16, x17`: scratch registers (never hold cached slots)
//!
//! Zero host-stack recursion, zero mid-run C helper calls, zero `SIGSEGV` handlers.

use std::collections::HashMap;

use crate::jit::{
    CTX_OFF_ARG0, CTX_OFF_BOOK_DISPATCH, CTX_OFF_BOOK_DISPATCH_LEN, CTX_OFF_BUMP,
    CTX_OFF_CALLDATA_LEN, CTX_OFF_CALLDATA_PTR, CTX_OFF_FLAGS_PTR, CTX_OFF_FLOW_BASE,
    CTX_OFF_FLOW_LIMIT, CTX_OFF_FUEL, CTX_OFF_HALT_FUN, CTX_OFF_HALT_SIDE, CTX_OFF_INTRINSIC_FN,
    CTX_OFF_KEPT_PTR, CTX_OFF_LEFT, CTX_OFF_RESULT, CTX_OFF_RING_POS, CTX_OFF_RING_PTR,
    CTX_OFF_RUN_HP, CTX_OFF_VERDICT, CTX_OFF_WITNESS_LEN, CTX_OFF_WITNESS_PTR,
    VERDICT_INVALID_ENTRY, VERDICT_NO_ARM, VERDICT_OK, VERDICT_OUT_OF_STACK, VERDICT_OUT_OF_WORK,
};
use crate::lower::{IrFile, IrFun, IrOp, IrTarget};
use crate::runtime::{CELL_PAGE, COLD_WORK, FULL, HOT, KEPT_WORK, ROW, ROW2, RUN_BASE_CELL, WINDOW};
use crate::types::Op;

const X0: u32 = 0;
const X1: u32 = 1;
const X2: u32 = 2;
const X8: u32 = 8;
const X16: u32 = 16;
const X17: u32 = 17;
const CTX: u32 = 19;
const FP: u32 = 20;
const HP: u32 = 21;
const FL: u32 = 22;
const BP: u32 = 23;
const FLOW_LIM: u32 = 24;
const EXIT_REG: u32 = 26;
const RT_OLD_REG: u32 = 27;
const RT_SIGNS_REG: u32 = 28;
const LR: u32 = 30;
const SP_ZR: u32 = 31;

/// Direct-mapped slot registers for slots `1..=12`.
const SLOT_REGS: [u32; 12] = [9, 10, 11, 12, 13, 14, 15, 3, 4, 5, 6, 7];

// Condition codes (ARM64)
const COND_EQ: u32 = 0;
const COND_NE: u32 = 1;
const COND_HS: u32 = 2;
const COND_LO: u32 = 3;
const COND_MI: u32 = 4;
const COND_HI: u32 = 8;
const COND_LS: u32 = 9;

/// Compiled code image produced by the 1-pass `aarch64` emitter.
pub struct Aarch64CompiledUnit {
    pub bytes: Vec<u8>,
    /// Byte offset of `extern "C" fn(ctx: *mut JitContext, entry_offset: usize)`.
    pub trampoline_off: usize,
    /// Byte offsets of native built-in Rollup intrinsic stubs (`@4..@7`).
    pub intrinsic_offs: [usize; 4],
    /// `(boxed_entry_off, unboxed_entry_off)` for each function in each compiled file.
    pub file_entries: Vec<Vec<(usize, usize)>>,
    /// Map from `BookDef` index to its compiled boxed entry byte offset.
    pub book_entries: HashMap<u32, usize>,
}

struct Aarch64Asm {
    buf: Vec<u8>,
    oow_label: usize,
    oos_label: usize,
    invalid_entry_label: usize,
    use_hw_clmul: bool,
}

#[inline]
pub fn host_has_aarch64_pmull() -> bool {
    #[cfg(target_arch = "aarch64")]
    {
        std::arch::is_aarch64_feature_detected!("pmull")
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        false
    }
}

impl Aarch64Asm {
    fn new(use_hw_clmul: bool) -> Self {
        Self {
            buf: Vec::with_capacity(16384),
            oow_label: 0,
            oos_label: 0,
            invalid_entry_label: 0,
            use_hw_clmul,
        }
    }

    #[inline]
    fn here(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    fn emit(&mut self, word: u32) -> usize {
        let off = self.buf.len();
        self.buf.extend_from_slice(&word.to_le_bytes());
        off
    }

    #[inline]
    fn patch_branch(&mut self, site: usize, target: usize) -> Result<(), String> {
        let mut w = u32::from_le_bytes(self.buf[site..site + 4].try_into().unwrap());
        let diff = (target as isize - site as isize) >> 2;
        let wide = ((w >> 26) & 31) == 5; // B / BL
        let is_tbz = ((w >> 25) & 63) == 27; // TBZ / TBNZ
        let bits = if wide {
            26
        } else if is_tbz {
            14
        } else {
            19
        };
        let shift = if wide { 0 } else { 5 };
        let mask = ((1u32 << bits) - 1) << shift;
        let max_signed = 1isize << (bits - 1);
        if diff < -max_signed || diff >= max_signed {
            return Err(format!(
                "aarch64 branch out of range: diff={diff}, bits={bits}"
            ));
        }
        w = (w & !mask) | (((diff as u32) << shift) & mask);
        self.buf[site..site + 4].copy_from_slice(&w.to_le_bytes());
        Ok(())
    }

    #[inline]
    fn mov(&mut self, d: u32, s: u32) {
        if d != s {
            self.emit(0xAA00_03E0 | (s << 16) | d);
        }
    }

    #[inline]
    fn mov_imm(&mut self, d: u32, k: u64) {
        let mut op = 0xD280_0000u32; // MOVZ
        for i in 0..4u32 {
            let part = ((k >> (16 * i)) & 0xFFFF) as u32;
            if part != 0 || (i == 3 && op == 0xD280_0000) {
                self.emit(op | (i << 21) | (part << 5) | d);
                op = 0xF280_0000; // MOVK
            }
        }
    }

    #[inline]
    fn ldr_u64(&mut self, d: u32, base: u32, byte_off: u32) {
        debug_assert!(byte_off % 8 == 0);
        let idx = byte_off / 8;
        if idx < 4096 {
            self.emit(0xF940_0000 | (idx << 10) | (base << 5) | d);
        } else {
            self.mov_imm(X8, byte_off as u64);
            self.emit(0xF860_6800 | (X8 << 16) | (base << 5) | d);
        }
    }

    #[inline]
    fn str_u64(&mut self, s: u32, base: u32, byte_off: u32) {
        debug_assert!(byte_off % 8 == 0);
        let idx = byte_off / 8;
        if idx < 4096 {
            self.emit(0xF900_0000 | (idx << 10) | (base << 5) | s);
        } else {
            self.mov_imm(X8, byte_off as u64);
            self.emit(0xF820_6800 | (X8 << 16) | (base << 5) | s);
        }
    }

    #[inline]
    fn ldp_pair(&mut self, a: u32, b: u32, base: u32) {
        self.emit(0xA940_0000 | (b << 10) | (base << 5) | a);
    }

    #[inline]
    fn stp_pair(&mut self, a: u32, b: u32, base: u32) {
        self.emit(0xA900_0000 | (b << 10) | (base << 5) | a);
    }

    #[inline]
    fn ldp_off(&mut self, a: u32, b: u32, base: u32, byte_off: u32) {
        debug_assert!(byte_off % 8 == 0 && byte_off <= 504);
        let imm7 = (byte_off / 8) & 0x7F;
        self.emit(0xA940_0000 | (imm7 << 15) | (b << 10) | (base << 5) | a);
    }

    #[inline]
    fn stp_off(&mut self, a: u32, b: u32, base: u32, byte_off: u32) {
        debug_assert!(byte_off % 8 == 0 && byte_off <= 504);
        let imm7 = (byte_off / 8) & 0x7F;
        self.emit(0xA900_0000 | (imm7 << 15) | (b << 10) | (base << 5) | a);
    }

    #[inline]
    fn add_imm(&mut self, d: u32, s: u32, k: u64) {
        if k == 0 {
            self.mov(d, s);
            return;
        }
        if k < 4096 {
            self.emit(0x9100_0000 | ((k as u32) << 10) | (s << 5) | d);
        } else if (k >> 24) == 0 {
            let hi = (k >> 12) as u32;
            let lo = (k & 4095) as u32;
            self.emit(0x9140_0000 | (hi << 10) | (s << 5) | d);
            if lo != 0 {
                self.emit(0x9100_0000 | (lo << 10) | (d << 5) | d);
            }
        } else {
            self.mov_imm(X8, k);
            self.emit(0x8B00_0000 | (X8 << 16) | (s << 5) | d);
        }
    }

    #[inline]
    fn sub_imm(&mut self, d: u32, s: u32, k: u64) {
        if k == 0 {
            self.mov(d, s);
            return;
        }
        if k < 4096 {
            self.emit(0xD100_0000 | ((k as u32) << 10) | (s << 5) | d);
        } else if (k >> 24) == 0 {
            let hi = (k >> 12) as u32;
            let lo = (k & 4095) as u32;
            self.emit(0xD140_0000 | (hi << 10) | (s << 5) | d);
            if lo != 0 {
                self.emit(0xD100_0000 | (lo << 10) | (d << 5) | d);
            }
        } else {
            self.mov_imm(X8, k);
            self.emit(0xCB00_0000 | (X8 << 16) | (s << 5) | d);
        }
    }

    #[inline]
    fn subs_imm(&mut self, d: u32, s: u32, k: u64) {
        if k < 4096 {
            self.emit(0xF100_0000 | ((k as u32) << 10) | (s << 5) | d);
        } else {
            self.mov_imm(X8, k);
            self.emit(0xEB00_0000 | (X8 << 16) | (s << 5) | d);
        }
    }

    #[inline]
    fn cmp_reg(&mut self, a: u32, b: u32) {
        self.emit(0xEB00_001F | (b << 16) | (a << 5));
    }

    #[inline]
    fn cmp_imm(&mut self, a: u32, k: u64) {
        if k < 4096 {
            self.emit(0xF100_001F | ((k as u32) << 10) | (a << 5));
        } else {
            self.mov_imm(X8, k);
            self.cmp_reg(a, X8);
        }
    }

    #[inline]
    fn lsr_imm(&mut self, d: u32, s: u32, shift: u32) {
        self.emit(0xD340_FC00 | (shift << 16) | (s << 5) | d);
    }

    #[inline]
    fn lsl_imm(&mut self, d: u32, s: u32, shift: u32) {
        if shift == 0 {
            self.mov(d, s);
        } else {
            let immr = (64 - shift) & 63;
            let imms = 63 - shift;
            self.emit(0xD340_0000 | (immr << 16) | (imms << 10) | (s << 5) | d);
        }
    }

    /// `UBFX Xd, Xn, #lsb, #width` (extract `width` bits starting at `lsb`).
    #[inline]
    fn ubfx(&mut self, d: u32, s: u32, lsb: u32, width: u32) {
        let imms = lsb + width - 1;
        self.emit(0xD340_0000 | (lsb << 16) | (imms << 10) | (s << 5) | d);
    }

    /// `BFI Xd, Xn, #0, #width` (insert low `width` bits of `s` into low `width` bits of `d`).
    #[inline]
    fn bfi_low(&mut self, d: u32, s: u32, width: u32) {
        self.emit(0xB340_0000 | ((width - 1) << 10) | (s << 5) | d);
    }

    #[inline]
    fn b(&mut self) -> usize {
        self.emit(0x1400_0000)
    }

    #[inline]
    fn bl(&mut self) -> usize {
        self.emit(0x9400_0000)
    }

    #[inline]
    fn b_cond(&mut self, cond: u32) -> usize {
        self.emit(0x5400_0000 | cond)
    }

    #[inline]
    fn b_cond_skip_one(&mut self, cond: u32) {
        self.emit(0x5400_0000 | (2 << 5) | cond);
    }

    #[inline]
    fn cbz(&mut self, r: u32) -> usize {
        self.emit(0xB400_0000 | r)
    }

    #[inline]
    fn cbnz(&mut self, r: u32) -> usize {
        self.emit(0xB500_0000 | r)
    }

    #[inline]
    fn cbz_skip_one(&mut self, r: u32) {
        self.emit(0xB400_0000 | (2 << 5) | r);
    }

    #[inline]
    fn cbnz_skip_one(&mut self, r: u32) {
        self.emit(0xB500_0000 | (2 << 5) | r);
    }

    #[inline]
    fn tbz(&mut self, r: u32, bit: u32) -> usize {
        self.emit(0x3600_0000 | ((bit >> 5) << 31) | ((bit & 31) << 19) | r)
    }

    #[inline]
    fn tbnz(&mut self, r: u32, bit: u32) -> usize {
        self.emit(0x3700_0000 | ((bit >> 5) << 31) | ((bit & 31) << 19) | r)
    }

    #[inline]
    fn tbz_skip_one(&mut self, r: u32, bit: u32) {
        self.emit(0x3600_0000 | ((bit >> 5) << 31) | ((bit & 31) << 19) | (2 << 5) | r);
    }

    #[inline]
    fn tbnz_skip_one(&mut self, r: u32, bit: u32) {
        self.emit(0x3700_0000 | ((bit >> 5) << 31) | ((bit & 31) << 19) | (2 << 5) | r);
    }

    #[inline]
    fn br(&mut self, r: u32) {
        self.emit(0xD61F_0000 | (r << 5));
    }

    #[inline]
    fn blr(&mut self, r: u32) {
        self.emit(0xD63F_0000 | (r << 5));
    }

    #[inline]
    fn ret(&mut self) {
        self.emit(0xD65F_03C0);
    }

    /// `ADR Xd, #imm` (PC-relative address within +-1 MiB).
    #[inline]
    fn adr(&mut self, d: u32) -> usize {
        self.emit(0x1000_0000 | d)
    }

    fn patch_adr(&mut self, site: usize, target: usize) -> Result<(), String> {
        let mut w = u32::from_le_bytes(self.buf[site..site + 4].try_into().unwrap());
        let diff_isize = target as isize - site as isize;
        if !(-(1isize << 20)..(1isize << 20)).contains(&diff_isize) {
            return Err(format!("aarch64 ADR out of range: diff={diff_isize}"));
        }
        let diff = diff_isize as i32;
        let immlo = ((diff as u32) & 3) << 29;
        let immhi = (((diff as u32) >> 2) & 0x7FFFF) << 5;
        w = (w & 0x9F00_001F) | immlo | immhi;
        self.buf[site..site + 4].copy_from_slice(&w.to_le_bytes());
        Ok(())
    }

    // ---- Direct-mapped slot helpers ----

    #[inline]
    fn slot_reg(slot: u32) -> Option<u32> {
        if slot >= 1 && (slot as usize) <= SLOT_REGS.len() {
            Some(SLOT_REGS[(slot - 1) as usize])
        } else {
            None
        }
    }

    /// Load slot `s` into its dedicated register or into `tmp` if spilled (`s > 12`).
    #[inline]
    fn load_slot(&mut self, s: u32, tmp: u32) -> u32 {
        if let Some(r) = Self::slot_reg(s) {
            r
        } else {
            self.ldr_u64(tmp, FP, 8 * s);
            tmp
        }
    }

    /// Destination register for slot `s` (dedicated register or `tmp`).
    #[inline]
    fn dst_slot(&self, s: u32, tmp: u32) -> u32 {
        Self::slot_reg(s).unwrap_or(tmp)
    }

    /// Commit `r` to slot `s` (no-op if `r` is already `s`'s dedicated register).
    #[inline]
    fn store_slot(&mut self, s: u32, r: u32) {
        if let Some(dr) = Self::slot_reg(s) {
            self.mov(dr, r);
        } else {
            self.str_u64(r, FP, 8 * s);
        }
    }

    /// Emit `FL -= work` with direct not-taken 19-bit `b.lo` when within ±1 MiB, falling back
    /// to `b.hs +8; b oow_label` (26-bit ±128 MiB) for >1 MiB multi-file code units.
    fn emit_spend(&mut self, work: u64) -> Result<(), String> {
        if work == 0 {
            return Ok(());
        }
        self.subs_imm(FL, FL, work);
        let diff = (self.oow_label as isize - self.here() as isize) >> 2;
        if (-(1isize << 18)..(1isize << 18)).contains(&diff) {
            let br = self.b_cond(COND_LO);
            self.patch_branch(br, self.oow_label)
        } else {
            self.emit(0x5400_0000 | (2 << 5) | COND_HS);
            let br = self.b();
            self.patch_branch(br, self.oow_label)
        }
    }

    /// Resolve `IrTarget::Book(bid)` into `X16` via `ctx.book_dispatch_ptr` / `ctx.book_dispatch_len`,
    /// branching via 26-bit `b` to `self.invalid_entry_label` if out-of-bounds or null (`0`).
    /// Clobbers only `X16` and `X17` (preserves `LR` and all `SLOT_REGS`).
    fn emit_load_book_target(&mut self, bid: u32) -> Result<(), String> {
        self.ldr_u64(X16, CTX, CTX_OFF_BOOK_DISPATCH_LEN);
        self.mov_imm(X17, bid as u64);
        self.cmp_reg(X17, X16);
        self.emit(0x5400_0000 | (2 << 5) | COND_LO);
        let bad_len = self.b();
        self.patch_branch(bad_len, self.invalid_entry_label)?;

        self.ldr_u64(X16, CTX, CTX_OFF_BOOK_DISPATCH);
        // LDR X16, [X16, X17, LSL #3]
        self.emit(0xF860_7800 | (X17 << 16) | (X16 << 5) | X16);
        // CBNZ X16, +8
        self.emit(0xB500_0000 | (2 << 5) | X16);
        let bad_null = self.b();
        self.patch_branch(bad_null, self.invalid_entry_label)
    }

    /// Emit fast-path fresh cell pointer resolution into `X16`, calling `RT_OLD_REG` if old/kept.
    /// Input `val_reg` must NOT be `X16` or `X17`.
    fn emit_cell_ptr(&mut self, val_reg: u32) -> Result<(), String> {
        self.lsr_imm(X16, val_reg, ROW);
        self.cmp_reg(BP, X16);
        let fast = self.b_cond(COND_LO);
        // Slow path (old run cell or kept cell)
        self.mov(X17, LR);
        self.mov(X16, val_reg);
        self.blr(RT_OLD_REG);
        self.mov(LR, X17);
        let done = self.b();
        // Fast path: X16 = HP + (word_num << 3)
        let fast_at = self.here();
        self.patch_branch(fast, fast_at)?;
        self.emit(0x8B00_0000 | (X16 << 16) | (3 << 10) | (HP << 5) | X16);
        let done_at = self.here();
        self.patch_branch(done, done_at)
    }

    /// Emit prologue containing:
    /// 1. `oow_label` (OutOfWork exit)
    /// 2. `oos_label` (OutOfStack exit)
    /// 3. `epilogue_ok` (common save-state & return to Rust)
    /// 4. `rt_read_old` (native kept + far-read working-set resolver)
    /// 5. `rt_signs` (native sign-chain boxing loop)
    /// 6. `trampoline` (`extern "C" fn(ctx: *mut JitContext, entry_ptr: *const u8)`)
    fn emit_runtime(&mut self) -> Result<(usize, [usize; 4]), String> {
        // ---- Shared epilogue ----
        // Expects `ctx.verdict` already set (`VERDICT_OK` on normal return, or set by error path).
        let epilogue_common = self.here();
        // Store result (X0), bump (BP), fuel (FL) back into JitContext
        self.str_u64(X0, CTX, CTX_OFF_RESULT);
        self.str_u64(BP, CTX, CTX_OFF_BUMP);
        self.str_u64(FL, CTX, CTX_OFF_FUEL);
        // Restore callee-saved x19..x28, x29, x30 and return to Rust!
        // Stack frame allocated in trampoline: 96 bytes (6 pairs of registers)
        for i in 0..5u32 {
            let r1 = 19 + 2 * i;
            let r2 = 20 + 2 * i;
            let imm7 = (2 * (i + 1)) & 0x7F; // +16, +32, +48, +64, +80
            self.emit(0xA940_0000 | (imm7 << 15) | (r2 << 10) | (SP_ZR << 5) | r1);
        }
        // LDP x29, x30, [sp], #96
        self.emit(0xA8C6_7BFD);
        self.ret();

        // ---- OutOfWork exit ----
        self.oow_label = self.here();
        self.mov_imm(X1, VERDICT_OUT_OF_WORK);
        self.str_u64(X1, CTX, CTX_OFF_VERDICT);
        self.mov_imm(FL, 0);
        self.br(EXIT_REG);

        // ---- OutOfStack exit ----
        self.oos_label = self.here();
        self.mov_imm(X1, VERDICT_OUT_OF_STACK);
        self.str_u64(X1, CTX, CTX_OFF_VERDICT);
        self.mov_imm(FL, 0);
        self.br(EXIT_REG);

        // ---- InvalidEntry exit ----
        self.invalid_entry_label = self.here();
        self.mov_imm(X1, VERDICT_INVALID_ENTRY);
        self.str_u64(X1, CTX, CTX_OFF_VERDICT);
        self.mov_imm(FL, 0);
        self.br(EXIT_REG);

        // ---- RT_READ_OLD ----
        // Input: X16 = Val. Output: X16 = cell_ptr (`*const [u64; 2]`).
        // Clobbers: X0, X1, X2, X8, X16. Preserves: X3..X7, X9..X15, X17, X19..X28, LR.
        let rt_read_old = self.here();
        self.lsr_imm(X16, X16, ROW); // X16 = word_num
        // Bit 32 of word_num is 0 iff kept cell (< RUN_BASE_WORD = 1<<32).
        let is_kept = self.tbz(X16, 32);

        // Old run cell path:
        // page = ((word_num - 2*(RUN_BASE_CELL + WINDOW)) >> 11); page_id = page + 1
        let run_bias = 2 * (RUN_BASE_CELL + WINDOW);
        self.mov_imm(X0, run_bias);
        self.emit(0xCB00_0000 | (X0 << 16) | (X16 << 5) | X2); // sub x2, x16, x0
        self.lsr_imm(X2, X2, (2 * CELL_PAGE).trailing_zeros()); // x2 = page
        self.add_imm(X2, X2, 1); // x2 = page_id (1-based)
        self.ldr_u64(X8, CTX, CTX_OFF_FLAGS_PTR);
        // LDRB w1, [x8, x2]
        self.emit(0x3860_6800 | (X2 << 16) | (X8 << 5) | X1);
        let already_hot = self.cbnz(X1);

        // Cold read! Charge COLD_WORK from ctx.left
        self.ldr_u64(X1, CTX, CTX_OFF_LEFT);
        self.subs_imm(X1, X1, COLD_WORK);
        let cold_oow = self.b_cond(COND_LO);
        self.patch_branch(cold_oow, self.oow_label)?;
        self.str_u64(X1, CTX, CTX_OFF_LEFT);

        // FIFO ring eviction (HOT = 256)
        self.ldr_u64(X0, CTX, CTX_OFF_RING_PTR);
        self.ldr_u64(X1, CTX, CTX_OFF_RING_POS);
        self.add_imm(X8, X1, 1);
        self.str_u64(X8, CTX, CTX_OFF_RING_POS);
        // x1 = x1 & 255  (AND x1, x1, #0xff -> immr=0, imms=7, N=1: 0x92401C00)
        debug_assert_eq!(HOT, 256);
        self.emit(0x9240_1C00 | (X1 << 5) | X1);
        // LDR w8, [x0, x1, LSL #2]  (evicted page_id)
        self.emit(0xB860_7800 | (X1 << 16) | (X0 << 5) | X8);
        // STR w2, [x0, x1, LSL #2]  (install new page_id)
        self.emit(0xB820_7800 | (X1 << 16) | (X0 << 5) | X2);
        // Reload flags_ptr into X0, clear flags[evicted], set flags[page_id] = 1
        self.ldr_u64(X0, CTX, CTX_OFF_FLAGS_PTR);
        // STRB wzr, [x0, x8]
        self.emit(0x3820_6800 | (X8 << 16) | (X0 << 5) | SP_ZR);
        self.mov_imm(X1, 1);
        // STRB w1, [x0, x2]
        self.emit(0x3820_6800 | (X2 << 16) | (X0 << 5) | X1);

        let hot_done = self.here();
        self.patch_branch(already_hot, hot_done)?;
        // X16 = HP + (word_num << 3)
        self.emit(0x8B00_0000 | (X16 << 16) | (3 << 10) | (HP << 5) | X16);
        self.ret();

        // Kept cell path: charge KEPT_WORK from FL, return kept_ptr + 8 * (word_num - 2*WINDOW)
        let kept_at = self.here();
        self.patch_branch(is_kept, kept_at)?;
        self.subs_imm(FL, FL, KEPT_WORK);
        let kept_oow = self.b_cond(COND_LO);
        self.patch_branch(kept_oow, self.oow_label)?;
        self.mov_imm(X0, 2 * WINDOW);
        self.emit(0xCB00_0000 | (X0 << 16) | (X16 << 5) | X16); // sub x16, x16, x0
        self.ldr_u64(X0, CTX, CTX_OFF_KEPT_PTR);
        self.emit(0x8B00_0000 | (X16 << 16) | (3 << 10) | (X0 << 5) | X16);
        self.ret();

        // ---- RT_SIGNS ----
        // Input: X0 = Val, X1 = w (signs), X2 = n (1..=16). Output: X0 = wrapped Val.
        // Clobbers: X0, X1, X2, X8, X16. Preserves: X3..X7, X9..X15, X17, X19..X28, LR.
        let rt_signs = self.here();
        let signs_loop = self.here();
        self.sub_imm(X2, X2, 1);
        let no_box = self.tbz(X0, 20); // FULL = 1 << 20
        // hand_box(X0): if (X0 >> 21) == 0 -> ROW2 inline box over $, else alloc run cell
        self.lsr_imm(X8, X0, ROW);
        let box_cell = self.cbnz(X8);
        // ROW2 inline box: X0 = ROW2 | ((X0 ^ FULL) << 22) | 1
        self.mov_imm(X8, FULL);
        self.emit(0xCA00_0000 | (X8 << 16) | (X0 << 5) | X0); // eor x0, x0, x8
        self.lsl_imm(X0, X0, ROW + 1);
        self.mov_imm(X8, ROW2 | 1);
        self.emit(0xAA00_0000 | (X8 << 16) | (X0 << 5) | X0); // orr x0, x0, x8
        let after_box1 = self.b();

        let box_cell_at = self.here();
        self.patch_branch(box_cell, box_cell_at)?;
        // Allocate run cell [X0, 0]
        self.mov_imm(X8, 2 * WINDOW);
        self.emit(0x8B00_0000 | (X8 << 16) | (BP << 5) | X8); // x8 = BP + 2*WINDOW
        self.add_imm(BP, BP, 2);
        self.emit(0x8B00_0000 | (X8 << 16) | (3 << 10) | (HP << 5) | X16); // cell_ptr
        self.stp_pair(X0, SP_ZR, X16);
        self.lsl_imm(X0, X8, ROW);
        self.add_imm(X0, X0, 1);

        let no_box_at = self.here();
        self.patch_branch(no_box, no_box_at)?;
        self.patch_branch(after_box1, no_box_at)?;
        // val_wrap(X0, 1, (X1 >> X2) & 1)
        self.emit(0x9AC0_2400 | (X2 << 16) | (X1 << 5) | X8); // lsrv x8, x1, x2
        self.emit(0x9240_0000 | (X8 << 5) | X8); // and x8, x8, #1
        self.ubfx(X16, X0, 0, ROW);
        self.lsl_imm(X16, X16, 1);
        self.emit(0xAA00_0000 | (X8 << 16) | (X16 << 5) | X16); // orr x16, x16, x8
        self.bfi_low(X0, X16, ROW);
        let loop_back = self.cbnz(X2);
        self.patch_branch(loop_back, signs_loop)?;
        self.ret();

        // ---- Entry Trampoline ----
        // Signature: `extern "C" fn(ctx: *mut JitContext, entry_ptr: *const u8)`
        // X0 = ctx, X1 = entry_ptr
        let trampoline_off = self.here();
        // STP x29, x30, [sp, #-96]!
        self.emit(0xA9BA_7BFD);
        // Save x19..x28
        for i in 0..5u32 {
            let r1 = 19 + 2 * i;
            let r2 = 20 + 2 * i;
            let imm7 = (2 * (i + 1)) & 0x7F;
            self.emit(0xA900_0000 | (imm7 << 15) | (r2 << 10) | (SP_ZR << 5) | r1);
        }
        self.mov(CTX, X0);
        self.mov(X16, X1); // entry_ptr
        self.ldr_u64(FP, CTX, CTX_OFF_FLOW_BASE);
        self.ldr_u64(FLOW_LIM, CTX, CTX_OFF_FLOW_LIMIT);
        self.ldr_u64(HP, CTX, CTX_OFF_RUN_HP);
        self.ldr_u64(BP, CTX, CTX_OFF_BUMP);
        self.ldr_u64(FL, CTX, CTX_OFF_FUEL);

        // Pin EXIT_REG, RT_OLD_REG, RT_SIGNS_REG via PC-relative ADR
        let adr_exit = self.adr(EXIT_REG);
        self.patch_adr(adr_exit, epilogue_common)?;
        let adr_old = self.adr(RT_OLD_REG);
        self.patch_adr(adr_old, rt_read_old)?;
        let adr_signs = self.adr(RT_SIGNS_REG);
        self.patch_adr(adr_signs, rt_signs)?;

        // Load initial argument into slot 1 (`SLOT_REGS[0]` = x9)
        self.ldr_u64(SLOT_REGS[0], CTX, CTX_OFF_ARG0);
        // Call entry function!
        self.blr(X16);
        // Normal return: set VERDICT_OK and fall into epilogue_common
        self.mov_imm(X1, VERDICT_OK);
        self.str_u64(X1, CTX, CTX_OFF_VERDICT);
        self.br(EXIT_REG);

        // ---- Rollup Built-in Intrinsic Stubs (`@4..@7`) ----
        // Entry ABI: `SLOT_REGS[0]` (`x9`) = boxed `arg`, `LR` = caller return address.
        let mut intrinsic_offs = [0usize; 4];
        let mut stub_jumps = [0usize; 4];
        for i in 0..4usize {
            intrinsic_offs[i] = self.here();
            self.mov_imm(X1, i as u64);
            stub_jumps[i] = self.b();
        }
        let rt_rollup_intrinsic = self.here();
        for site in stub_jumps {
            self.patch_branch(site, rt_rollup_intrinsic)?;
        }
        // STP x29, x30, [sp, #-16]!  (save LR with 16-byte stack alignment)
        self.emit(0xA9BF_7BFD);
        self.str_u64(BP, CTX, CTX_OFF_BUMP);
        self.str_u64(FL, CTX, CTX_OFF_FUEL);
        self.mov(X0, CTX);
        // X1 already holds intrinsic_id (0..=3)
        self.mov(X2, SLOT_REGS[0]);
        self.ldr_u64(X16, CTX, CTX_OFF_INTRINSIC_FN);
        self.blr(X16);
        // LDP x29, x30, [sp], #16  (restore LR & sp BEFORE checking verdict!)
        self.emit(0xA8C1_7BFD);
        self.ldr_u64(HP, CTX, CTX_OFF_RUN_HP);
        self.ldr_u64(BP, CTX, CTX_OFF_BUMP);
        self.ldr_u64(FL, CTX, CTX_OFF_FUEL);
        self.ldr_u64(X1, CTX, CTX_OFF_VERDICT);
        self.cbz_skip_one(X1);
        self.br(EXIT_REG);
        self.ret();

        Ok((trampoline_off, intrinsic_offs))
    }

    fn emit_opr(&mut self, op: Op, d: u32, x: u32, y: u32) {
        match op {
            Op::Add => {
                self.emit(0x8B00_0000 | (y << 16) | (x << 5) | d);
            }
            Op::Sub => {
                self.emit(0xCB00_0000 | (y << 16) | (x << 5) | d);
            }
            Op::Mlh => {
                self.emit(0x9BC0_7C00 | (y << 16) | (x << 5) | d);
            }
            Op::Mul => {
                self.emit(0x9B00_7C00 | (y << 16) | (x << 5) | d);
            }
            Op::Div => {
                // ARM64 UDIV returns 0 on division by 0!
                self.emit(0x9AC0_0800 | (y << 16) | (x << 5) | d);
            }
            Op::Mod => {
                self.cmp_imm(y, 0);
                self.emit(0x9AC0_0800 | (y << 16) | (x << 5) | X16); // udiv x16, x, y
                // MSUB d, x16, y, x  (d = x - x16 * y)
                self.emit(0x9B00_8000 | (y << 16) | (x << 10) | (X16 << 5) | d);
                // CSEL d, d, xzr, NE
                self.emit(0x9A80_0000 | (SP_ZR << 16) | (COND_NE << 12) | (d << 5) | d);
            }
            Op::And => {
                self.emit(0x8A00_0000 | (y << 16) | (x << 5) | d);
            }
            Op::Ior => {
                self.emit(0xAA00_0000 | (y << 16) | (x << 5) | d);
            }
            Op::Xor => {
                self.emit(0xCA00_0000 | (y << 16) | (x << 5) | d);
            }
            Op::Shl => {
                self.cmp_imm(y, 64);
                self.emit(0x9AC0_2000 | (y << 16) | (x << 5) | d); // lslv
                self.emit(0x9A80_0000 | (SP_ZR << 16) | (COND_LO << 12) | (d << 5) | d);
            }
            Op::Shr => {
                self.cmp_imm(y, 64);
                self.emit(0x9AC0_2400 | (y << 16) | (x << 5) | d); // lsrv
                self.emit(0x9A80_0000 | (SP_ZR << 16) | (COND_LO << 12) | (d << 5) | d);
            }
            Op::Eql => {
                self.cmp_reg(x, y);
                self.mov_imm(d, 2);
                self.emit(0x9A80_0400 | (d << 16) | (COND_NE << 12) | (d << 5) | d);
            }
            Op::Lth => {
                self.cmp_reg(x, y);
                self.mov_imm(d, 2);
                self.emit(0x9A80_0400 | (d << 16) | (COND_HS << 12) | (d << 5) | d);
            }
            Op::Clm => {
                if self.use_hw_clmul {
                    // fmov d0, x; fmov d1, y; pmull v0.1q, v0.1d, v1.1d; fmov d, d0
                    self.emit(0x9E67_0000 | (x << 5));
                    self.emit(0x9E67_0000 | (y << 5) | 1);
                    self.emit(0x0EE1_E000);
                    self.emit(0x9E66_0000 | d);
                } else {
                    // Constant-time 64-step base ARMv8.0-A scalar fallback (`P1-1`).
                    self.mov(X16, x);
                    self.mov(X17, y);
                    self.mov_imm(X1, 0);
                    self.mov_imm(X2, 64);
                    let loop_at = self.here();
                    // eor x8, x1, x16
                    self.emit(0xCA00_0000 | (X16 << 16) | (X1 << 5) | X8);
                    // tst x17, #1  (ands xzr, x17, #1)
                    self.emit(0xF240_001F | (X17 << 5));
                    // csel x1, x8, x1, NE
                    self.emit(0x9A80_0000 | (X1 << 16) | (COND_NE << 12) | (X8 << 5) | X1);
                    self.lsl_imm(X16, X16, 1);
                    self.lsr_imm(X17, X17, 1);
                    self.sub_imm(X2, X2, 1);
                    let back = self.cbnz(X2);
                    self.patch_branch(back, loop_at).unwrap();
                    self.mov(d, X1);
                }
            }
            Op::Clh => {
                if self.use_hw_clmul {
                    // fmov d0, x; fmov d1, y; pmull v0.1q, v0.1d, v1.1d; umov d, v0.d[1]
                    self.emit(0x9E67_0000 | (x << 5));
                    self.emit(0x9E67_0000 | (y << 5) | 1);
                    self.emit(0x0EE1_E000);
                    self.emit(0x4E18_3C00 | d);
                } else {
                    // Constant-time 63-step base ARMv8.0-A scalar fallback (`P1-1`):
                    // clmul_hi(x, y) = XOR_{m=1..63} ((y >> (64 - m)) & 1) * (x >> m).
                    self.lsr_imm(X16, x, 1);
                    self.mov(X17, y);
                    self.mov_imm(X1, 0);
                    self.mov_imm(X2, 63);
                    let loop_at = self.here();
                    // eor x8, x1, x16
                    self.emit(0xCA00_0000 | (X16 << 16) | (X1 << 5) | X8);
                    // cmp x17, #0  (sets N = bit 63 of x17)
                    self.cmp_imm(X17, 0);
                    // csel x1, x8, x1, MI
                    self.emit(0x9A80_0000 | (X1 << 16) | (COND_MI << 12) | (X8 << 5) | X1);
                    self.lsr_imm(X16, X16, 1);
                    self.lsl_imm(X17, X17, 1);
                    self.sub_imm(X2, X2, 1);
                    let back = self.cbnz(X2);
                    self.patch_branch(back, loop_at).unwrap();
                    self.mov(d, X1);
                }
            }
            Op::Rdb => {
                // Zero-copy inline bounds-checked (calldata, witness) word read (`[buf_sel ~@ idx]`).
                // Save inputs before touching `d`, `X1`, `X8`, `X16`, `X17` (`X1` is never `d` or a `SLOT_REG`).
                self.mov(X16, x); // buf_sel
                self.mov(X17, y); // idx
                let check_wit = self.cbnz(X16);
                // buf_sel == 0 -> calldata
                self.ldr_u64(X16, CTX, CTX_OFF_CALLDATA_PTR);
                self.ldr_u64(X8, CTX, CTX_OFF_CALLDATA_LEN);
                let have_slice_cd = self.b();

                let check_wit_at = self.here();
                self.patch_branch(check_wit, check_wit_at).unwrap();
                self.cmp_imm(X16, 1);
                let bad_sel = self.b_cond(COND_NE);
                // buf_sel == 1 -> witness
                self.ldr_u64(X16, CTX, CTX_OFF_WITNESS_PTR);
                self.ldr_u64(X8, CTX, CTX_OFF_WITNESS_LEN);

                let have_slice_at = self.here();
                self.patch_branch(have_slice_cd, have_slice_at).unwrap();
                // idx == u64::MAX  <=>  idx.wrapping_add(1) == 0
                self.add_imm(d, X17, 1);
                let is_len_query = self.cbz(d);
                // Guard idx * 8 overflow: reject (idx >> 61) != 0
                self.lsr_imm(d, X17, 61);
                let idx_ovf = self.cbnz(d);
                // byte_off = idx << 3; reject if byte_off >= len
                self.lsl_imm(X17, X17, 3);
                self.cmp_reg(X17, X8);
                let oob = self.b_cond(COND_HS);
                // X8 = rem = len - byte_off; X16 = ptr + byte_off
                self.emit(0xCB00_0000 | (X17 << 16) | (X8 << 5) | X8);
                self.emit(0x8B00_0000 | (X17 << 16) | (X16 << 5) | X16);
                self.cmp_imm(X8, 8);
                let is_tail = self.b_cond(COND_LO);
                // Fast 8-byte unaligned LE load
                self.ldr_u64(d, X16, 0);
                let done_fast = self.b();

                // Partial 1..7 byte LE zero-padded tail loop
                let tail_at = self.here();
                self.patch_branch(is_tail, tail_at).unwrap();
                self.mov_imm(d, 0);
                self.mov_imm(X17, 0); // bit shift
                let tail_loop = self.here();
                // LDRB W1, [X16, #0]
                self.emit(0x3940_0000 | (X16 << 5) | X1);
                // LSLV X1, X1, X17
                self.emit(0x9AC0_2000 | (X17 << 16) | (X1 << 5) | X1);
                // ORR d, d, X1
                self.emit(0xAA00_0000 | (X1 << 16) | (d << 5) | d);
                self.add_imm(X16, X16, 1);
                self.add_imm(X17, X17, 8);
                self.subs_imm(X8, X8, 1);
                let loop_back = self.b_cond(COND_NE);
                self.patch_branch(loop_back, tail_loop).unwrap();
                let done_tail = self.b();

                let ret_len_at = self.here();
                self.patch_branch(is_len_query, ret_len_at).unwrap();
                self.mov(d, X8);
                let done_len = self.b();

                let ret_zero_at = self.here();
                self.patch_branch(bad_sel, ret_zero_at).unwrap();
                self.patch_branch(idx_ovf, ret_zero_at).unwrap();
                self.patch_branch(oob, ret_zero_at).unwrap();
                self.mov_imm(d, 0);

                let done_at = self.here();
                self.patch_branch(done_fast, done_at).unwrap();
                self.patch_branch(done_tail, done_at).unwrap();
                self.patch_branch(done_len, done_at).unwrap();
            }
        }
    }

    #[inline]
    fn emit_intra_cond_branch(
        &mut self,
        cond: u32,
        short_19: bool,
        lbl: u32,
        branch_patches: &mut Vec<(usize, u32)>,
    ) {
        if short_19 {
            let site = self.b_cond(cond);
            branch_patches.push((site, lbl));
        } else {
            self.b_cond_skip_one(cond ^ 1);
            let site = self.b();
            branch_patches.push((site, lbl));
        }
    }

    #[inline]
    fn emit_intra_zero_branch(
        &mut self,
        reg: u32,
        on_nonzero: bool,
        short_19: bool,
        lbl: u32,
        branch_patches: &mut Vec<(usize, u32)>,
    ) {
        if short_19 {
            let site = if on_nonzero {
                self.cbnz(reg)
            } else {
                self.cbz(reg)
            };
            branch_patches.push((site, lbl));
        } else {
            if on_nonzero {
                self.cbz_skip_one(reg);
            } else {
                self.cbnz_skip_one(reg);
            }
            let site = self.b();
            branch_patches.push((site, lbl));
        }
    }

    fn emit_fun(
        &mut self,
        file_idx: usize,
        fun: &IrFun,
        call_patches: &mut Vec<(usize, usize, IrTarget)>,
    ) -> Result<(usize, usize), String> {
        let short_tbz = fun.ops.len() <= 400;
        let short_19 = fun.ops.len() <= 8192;
        let fn_start = self.buf.len();
        let calls_start = call_patches.len();
        match self.emit_fun_with_branches(file_idx, fun, call_patches, short_tbz, short_19) {
            Ok(pair) => Ok(pair),
            Err(_) if short_tbz || short_19 => {
                self.buf.truncate(fn_start);
                call_patches.truncate(calls_start);
                self.emit_fun_with_branches(file_idx, fun, call_patches, false, false)
            }
            Err(e) => Err(e),
        }
    }

    fn emit_fun_with_branches(
        &mut self,
        file_idx: usize,
        fun: &IrFun,
        call_patches: &mut Vec<(usize, usize, IrTarget)>,
        short_tbz: bool,
        short_19: bool,
    ) -> Result<(usize, usize), String> {
        let boxed_entry = self.here();
        let mut unboxed_entry = boxed_entry;
        let mut label_offsets: HashMap<u32, usize> = HashMap::new();
        let mut branch_patches: Vec<(usize, u32)> = Vec::new();

        for (op_idx, op) in fun.ops.iter().enumerate() {
            if op_idx == fun.unboxed_op_idx {
                if op_idx > 0 {
                    while (self.here() & 31) != 0 {
                        self.emit(0xD503_201F); // NOP (32-byte align hot 8-wide fetch packet)
                    }
                }
                unboxed_entry = self.here();
            }
            match *op {
                IrOp::Label(lbl) => {
                    label_offsets.insert(lbl, self.here());
                }
                IrOp::MatBranch {
                    slot,
                    branch_on_side,
                    else_label,
                } => {
                    let r = self.load_slot(slot, X0);
                    if short_tbz {
                        let site = if branch_on_side != 0 {
                            self.tbnz(r, 0)
                        } else {
                            self.tbz(r, 0)
                        };
                        branch_patches.push((site, else_label));
                    } else {
                        if branch_on_side != 0 {
                            self.tbz_skip_one(r, 0);
                        } else {
                            self.tbnz_skip_one(r, 0);
                        }
                        let site = self.b();
                        branch_patches.push((site, else_label));
                    }
                }
                IrOp::CmpBranchRR {
                    op,
                    lhs,
                    rhs,
                    branch_on_true,
                    target_label,
                } => {
                    let rx = self.load_slot(lhs, X1);
                    let ry = self.load_slot(rhs, X2);
                    self.cmp_reg(rx, ry);
                    let cond = match (op, branch_on_true) {
                        (Op::Eql, true) => COND_EQ,
                        (Op::Eql, false) => COND_NE,
                        (Op::Lth, true) => COND_LO,
                        (Op::Lth, false) => COND_HS,
                        _ => unreachable!(),
                    };
                    self.emit_intra_cond_branch(cond, short_19, target_label, &mut branch_patches);
                }
                IrOp::CmpBranchRI {
                    op,
                    lhs,
                    imm,
                    branch_on_true,
                    target_label,
                } => {
                    let rx = self.load_slot(lhs, X1);
                    if op == Op::Eql && imm == 0 {
                        self.emit_intra_zero_branch(
                            rx,
                            !branch_on_true,
                            short_19,
                            target_label,
                            &mut branch_patches,
                        );
                    } else if op == Op::Lth && imm == 0 {
                        if !branch_on_true {
                            let site = self.b();
                            branch_patches.push((site, target_label));
                        }
                    } else {
                        self.cmp_imm(rx, imm);
                        let cond = match (op, branch_on_true) {
                            (Op::Eql, true) => COND_EQ,
                            (Op::Eql, false) => COND_NE,
                            (Op::Lth, true) => COND_LO,
                            (Op::Lth, false) => COND_HS,
                            _ => unreachable!(),
                        };
                        self.emit_intra_cond_branch(
                            cond,
                            short_19,
                            target_label,
                            &mut branch_patches,
                        );
                    }
                }
                IrOp::CmpBranchIR {
                    op,
                    imm,
                    rhs,
                    branch_on_true,
                    target_label,
                } => {
                    let ry = self.load_slot(rhs, X2);
                    if imm == 0 && (op == Op::Lth || op == Op::Eql) {
                        let on_nonzero = if op == Op::Lth {
                            branch_on_true
                        } else {
                            !branch_on_true
                        };
                        self.emit_intra_zero_branch(
                            ry,
                            on_nonzero,
                            short_19,
                            target_label,
                            &mut branch_patches,
                        );
                    } else {
                        self.cmp_imm(ry, imm);
                        let cond = match (op, branch_on_true) {
                            (Op::Eql, true) => COND_EQ,
                            (Op::Eql, false) => COND_NE,
                            (Op::Lth, true) => COND_HI,
                            (Op::Lth, false) => COND_LS,
                            _ => unreachable!(),
                        };
                        self.emit_intra_cond_branch(
                            cond,
                            short_19,
                            target_label,
                            &mut branch_patches,
                        );
                    }
                }
                IrOp::MatPeel { slot, check_box } => {
                    let r = self.load_slot(slot, X0);
                    // val_peel(r): shift low ROW bits right by 1, preserving bits 21..63
                    self.ubfx(X1, r, 1, ROW - 1);
                    self.bfi_low(r, X1, ROW);
                    if check_box {
                        // If low ROW bits == UNIT (1), i.e., (X1 >> 1) == 0 -> unbox!
                        self.cmp_imm(X1, 1);
                        let not_box = self.b_cond(COND_NE);
                        // Check ROW2 (bit 62)
                        let is_cell_box = self.tbz(r, 62);
                        // ROW2 inline box: r = FULL | ((r >> 22) & (FULL - 1))
                        self.ubfx(X1, r, ROW + 1, 20);
                        self.mov_imm(X2, FULL);
                        self.emit(0xAA00_0000 | (X2 << 16) | (X1 << 5) | r);
                        let after_unbox = self.b();
                        // Heap cell box
                        let cell_at = self.here();
                        self.patch_branch(is_cell_box, cell_at)?;
                        self.emit_cell_ptr(r)?;
                        self.ldr_u64(r, X16, 0);
                        let done_at = self.here();
                        self.patch_branch(not_box, done_at)?;
                        self.patch_branch(after_unbox, done_at)?;
                    }
                    self.store_slot(slot, r);
                }
                IrOp::MatOpenU64 { slot } => {
                    let r = self.load_slot(slot, X0);
                    self.emit_cell_ptr(r)?;
                    let d = self.dst_slot(slot, X0);
                    self.ldr_u64(d, X16, 0);
                    self.store_slot(slot, d);
                }
                IrOp::Get { src, dst_a, dst_b } => {
                    let r = self.load_slot(src, X0);
                    self.emit_cell_ptr(r)?;
                    let da = self.dst_slot(dst_a, X1);
                    let db = self.dst_slot(dst_b, X2);
                    // Avoid clobbering base X16 (da, db are never X16)
                    self.ldp_pair(da, db, X16);
                    self.store_slot(dst_a, da);
                    self.store_slot(dst_b, db);
                }
                IrOp::One { dst, row_word } => {
                    let d = self.dst_slot(dst, X0);
                    self.mov_imm(d, row_word as u64);
                    self.store_slot(dst, d);
                }
                IrOp::Inj {
                    slot,
                    w,
                    n,
                    is_u64,
                } => {
                    if is_u64 {
                        // Box U64 into a fresh run cell [v, 0] with row `w | (1 << n)`
                        let v = self.load_slot(slot, X0);
                        self.mov_imm(X8, 2 * WINDOW);
                        self.emit(0x8B00_0000 | (X8 << 16) | (BP << 5) | X1); // x1 = BP + 2*WINDOW
                        self.add_imm(BP, BP, 2);
                        self.emit(0x8B00_0000 | (X1 << 16) | (3 << 10) | (HP << 5) | X16);
                        self.stp_pair(v, SP_ZR, X16);
                        let d = self.dst_slot(slot, X0);
                        self.mov_imm(d, (w | (1u32 << n)) as u64);
                        self.emit(0xAA00_0000 | (X1 << 16) | (ROW << 10) | (d << 5) | d);
                        self.store_slot(slot, d);
                    } else {
                        let r = self.load_slot(slot, X0);
                        // Check if any of bits (ROW - n .. ROW) is set -> overflow into RT_SIGNS!
                        self.ubfx(X1, r, ROW - n, n);
                        let overflow = self.cbnz(X1);
                        // Fast inline wrap: low ROW bits = ((r & mask) << n) | w
                        self.ubfx(X1, r, 0, ROW - n);
                        self.lsl_imm(X1, X1, n);
                        self.add_imm(X1, X1, w as u64);
                        self.bfi_low(r, X1, ROW);
                        let done = self.b();

                        let ov_at = self.here();
                        self.patch_branch(overflow, ov_at)?;
                        self.mov(X17, LR);
                        self.mov(X0, r);
                        self.mov_imm(X1, w as u64);
                        self.mov_imm(X2, n as u64);
                        self.blr(RT_SIGNS_REG);
                        self.mov(LR, X17);
                        self.mov(r, X0);

                        let done_at = self.here();
                        self.patch_branch(done, done_at)?;
                        self.store_slot(slot, r);
                    }
                }
                IrOp::Tup { lhs, rhs, row_word } => {
                    let va = self.load_slot(lhs, X0);
                    let vb = self.load_slot(rhs, X1);
                    self.mov_imm(X8, 2 * WINDOW);
                    self.emit(0x8B00_0000 | (X8 << 16) | (BP << 5) | X2); // word_num
                    self.add_imm(BP, BP, 2);
                    self.emit(0x8B00_0000 | (X2 << 16) | (3 << 10) | (HP << 5) | X16);
                    self.stp_pair(va, vb, X16);
                    let d = self.dst_slot(lhs, X0);
                    self.mov_imm(d, row_word as u64);
                    self.emit(0xAA00_0000 | (X2 << 16) | (ROW << 10) | (d << 5) | d);
                    self.store_slot(lhs, d);
                }
                IrOp::Mov { dst, src } => {
                    if dst != src {
                        let r = self.load_slot(src, X0);
                        self.store_slot(dst, r);
                    }
                }
                IrOp::Lit { dst, val } => {
                    let d = self.dst_slot(dst, X0);
                    self.mov_imm(d, val);
                    self.store_slot(dst, d);
                }
                IrOp::OprRR { op, dst, lhs, rhs } => {
                    let rx = self.load_slot(lhs, X1);
                    let ry = self.load_slot(rhs, X2);
                    let rd = self.dst_slot(dst, X0);
                    self.emit_opr(op, rd, rx, ry);
                    self.store_slot(dst, rd);
                }
                IrOp::OprRI { op, dst, lhs, imm } => {
                    let rx = self.load_slot(lhs, X1);
                    let rd = self.dst_slot(dst, X0);
                    match op {
                        Op::Add => self.add_imm(rd, rx, imm),
                        Op::Sub => self.sub_imm(rd, rx, imm),
                        Op::Shl if imm >= 64 => self.mov_imm(rd, 0),
                        Op::Shl => self.lsl_imm(rd, rx, imm as u32),
                        Op::Shr if imm >= 64 => self.mov_imm(rd, 0),
                        Op::Shr => self.lsr_imm(rd, rx, imm as u32),
                        Op::Eql => {
                            self.cmp_imm(rx, imm);
                            self.mov_imm(rd, 2);
                            self.emit(0x9A80_0400 | (rd << 16) | (COND_NE << 12) | (rd << 5) | rd);
                        }
                        Op::Lth => {
                            self.cmp_imm(rx, imm);
                            self.mov_imm(rd, 2);
                            self.emit(0x9A80_0400 | (rd << 16) | (COND_HS << 12) | (rd << 5) | rd);
                        }
                        _ => {
                            self.mov_imm(X2, imm);
                            self.emit_opr(op, rd, rx, X2);
                        }
                    }
                    self.store_slot(dst, rd);
                }
                IrOp::OprIR { op, dst, imm, rhs } => {
                    let ry = self.load_slot(rhs, X2);
                    let rd = self.dst_slot(dst, X0);
                    let rx = if imm == 0 && !op.is_rollup_only() {
                        SP_ZR
                    } else {
                        self.mov_imm(X1, imm);
                        X1
                    };
                    self.emit_opr(op, rd, rx, ry);
                    self.store_slot(dst, rd);
                }
                IrOp::Pay { work } => {
                    self.emit_spend(work)?;
                }
                IrOp::BumpCells { cells } => {
                    self.add_imm(BP, BP, 2 * (cells as u64));
                }
                IrOp::Call {
                    target,
                    up,
                    arity,
                    ret_slot,
                } => {
                    // 1. Save LR and caller's live register slots 1..=min(up, 12) using paired STP
                    let save_caller = up.min(SLOT_REGS.len() as u32) as usize;
                    let mut saved_regs = [0u32; 13];
                    saved_regs[0] = LR;
                    saved_regs[1..=save_caller].copy_from_slice(&SLOT_REGS[..save_caller]);
                    let cnt = save_caller + 1;
                    let mut k = 0usize;
                    while k + 1 < cnt {
                        self.stp_off(saved_regs[k], saved_regs[k + 1], FP, (8 * k) as u32);
                        k += 2;
                    }
                    if k < cnt {
                        self.str_u64(saved_regs[k], FP, (8 * k) as u32);
                    }

                    // 2. Move child's register arguments 1..=min(arity, 12) directly before advancing FP
                    let load_args = arity.min(SLOT_REGS.len() as u32);
                    if up > 0 {
                        for j in 1..=load_args {
                            let src_slot = up + j;
                            let dst_reg = SLOT_REGS[(j - 1) as usize];
                            if let Some(src_reg) = Self::slot_reg(src_slot) {
                                self.mov(dst_reg, src_reg);
                            } else {
                                self.ldr_u64(dst_reg, FP, 8 * src_slot);
                            }
                        }
                    }

                    // 3. Advance explicit FP frame and check explicit stack ceiling
                    self.add_imm(FP, FP, 8 * (up as u64));
                    self.cmp_reg(FP, FLOW_LIM);
                    let oos_diff = (self.oos_label as isize - self.here() as isize) >> 2;
                    if (-(1isize << 18)..(1isize << 18)).contains(&oos_diff) {
                        let oos = self.b_cond(COND_HS);
                        self.patch_branch(oos, self.oos_label)?;
                    } else {
                        self.b_cond_skip_one(COND_LO);
                        let oos = self.b();
                        self.patch_branch(oos, self.oos_label)?;
                    }

                    // 4. Direct BL to local target, or indirect BLR via `ctx.book_dispatch_ptr`
                    match target {
                        IrTarget::Local { .. } => {
                            let call_site = self.bl();
                            call_patches.push((call_site, file_idx, target));
                        }
                        IrTarget::Book(bid) => {
                            self.emit_load_book_target(bid)?;
                            self.blr(X16);
                        }
                    }

                    // 5. Restore FP, LR, and caller's live register slots 1..=min(up, 12) using paired LDP
                    self.sub_imm(FP, FP, 8 * (up as u64));
                    let mut k = 0usize;
                    while k + 1 < cnt {
                        self.ldp_off(saved_regs[k], saved_regs[k + 1], FP, (8 * k) as u32);
                        k += 2;
                    }
                    if k < cnt {
                        self.ldr_u64(saved_regs[k], FP, (8 * k) as u32);
                    }
                    self.store_slot(ret_slot, X0);
                }
                IrOp::TailCall { target, work, .. } => {
                    self.emit_spend(work)?;
                    match target {
                        IrTarget::Local { .. } => {
                            let jump_site = self.b();
                            call_patches.push((jump_site, file_idx, target));
                        }
                        IrTarget::Book(bid) => {
                            self.emit_load_book_target(bid)?;
                            self.br(X16);
                        }
                    }
                }
                IrOp::Ret { slot, work } => {
                    let r = self.load_slot(slot, X0);
                    self.mov(X0, r);
                    self.emit_spend(work)?;
                    self.ret();
                }
                IrOp::RetOne { row_word, work } => {
                    self.mov_imm(X0, row_word as u64);
                    self.emit_spend(work)?;
                    self.ret();
                }
                IrOp::Halt { fun_id, side, work } => {
                    self.emit_spend(work)?;
                    self.mov_imm(X1, VERDICT_NO_ARM);
                    self.str_u64(X1, CTX, CTX_OFF_VERDICT);
                    self.mov_imm(X1, fun_id as u64);
                    self.str_u64(X1, CTX, CTX_OFF_HALT_FUN);
                    self.mov_imm(X1, side as u64);
                    self.str_u64(X1, CTX, CTX_OFF_HALT_SIDE);
                    self.mov_imm(FL, 0);
                    self.br(EXIT_REG);
                }
            }
        }

        if fun.unboxed_op_idx == fun.ops.len() {
            unboxed_entry = self.here();
        }

        for (site, lbl) in branch_patches {
            let target = *label_offsets
                .get(&lbl)
                .ok_or_else(|| format!("missing aarch64 branch label {lbl}"))?;
            self.patch_branch(site, target)?;
        }

        Ok((boxed_entry, unboxed_entry))
    }
}

/// Compile a slice of lowered files (`files`) plus their `(book_entry_id, file_idx, fun_idx)`
/// mapping in a single linear pass directly to native `aarch64` machine code.
pub fn compile_aarch64(
    files: &[IrFile],
    book_map: &[(u32, usize, usize)],
) -> Result<Aarch64CompiledUnit, String> {
    compile_aarch64_with_options(files, book_map, host_has_aarch64_pmull())
}

pub fn compile_aarch64_with_options(
    files: &[IrFile],
    book_map: &[(u32, usize, usize)],
    use_hw_clmul: bool,
) -> Result<Aarch64CompiledUnit, String> {
    let mut asm = Aarch64Asm::new(use_hw_clmul);
    let (trampoline_off, intrinsic_offs) = asm.emit_runtime()?;

    let mut file_entries: Vec<Vec<(usize, usize)>> = Vec::with_capacity(files.len());
    let mut call_patches: Vec<(usize, usize, IrTarget)> = Vec::new();

    for (fi, ir_file) in files.iter().enumerate() {
        let mut entries = Vec::with_capacity(ir_file.funs.len());
        for fun in &ir_file.funs {
            let pair = asm.emit_fun(fi, fun, &mut call_patches)?;
            entries.push(pair);
        }
        file_entries.push(entries);
    }

    let mut book_entries = HashMap::new();
    for &(book_id, fi, fun_i) in book_map {
        book_entries.insert(book_id, file_entries[fi][fun_i].0);
    }

    for (site, fi, target) in call_patches {
        let dst = match target {
            IrTarget::Local { fun_idx, unboxed } => {
                let (b, u) = file_entries[fi][fun_idx as usize];
                if unboxed { u } else { b }
            }
            IrTarget::Book(_) => unreachable!("Book calls dispatch indirectly via JitContext"),
        };
        asm.patch_branch(site, dst)?;
    }

    Ok(Aarch64CompiledUnit {
        bytes: asm.buf,
        trampoline_off,
        intrinsic_offs,
        file_entries,
        book_entries,
    })
}
