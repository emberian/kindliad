//! 1-pass native `x86_64` template JIT emitter for NanoBend IR.
//!
//! Register ABI during NanoBend execution (System V AMD64):
//! - `rbx` (`CTX`):  `*mut JitContext`
//! - `r12` (`FP`):   explicit arena frame pointer (`[r12 + 0]` = return addr, `[r12 + 8*s]` = slot `s`)
//! - `r13` (`HP`):   `ctx.run_hp` (`HP + 8 * word_num == &run_heap[r]`)
//! - `r14` (`FL`):   remaining work fuel
//! - `r15` (`BP`):   bump word counter `2 * (RUN_BASE_CELL + born)`
//! - `r8..r11`:      4 direct-mapped fast slot registers for slots `1..=4`
//! - `rax, rcx, rdx, rsi, rdi`: scratch registers (never hold cached slots)
//!
//! Host `rsp` is NEVER mutated during NanoBend recursion: every call writes its return
//! address explicitly to `[r12 + 0]` and jumps directly, closing `SPEC.md` Gap 2 & Gap 4.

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

const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RBX: u8 = 3; // CTX
const RBP: u8 = 5;
const RSI: u8 = 6;
const RDI: u8 = 7;
const R8: u8 = 8;
const R9: u8 = 9;
const R10: u8 = 10;
const R11: u8 = 11;
const R12: u8 = 12; // FP
const R13: u8 = 13; // HP
const R14: u8 = 14; // FL
const R15: u8 = 15; // BP

const SLOT_REGS: [u8; 4] = [R8, R9, R10, R11];

// x86_64 Jcc condition codes (second byte after 0x0F is 0x80 | cc)
const CC_B: u8 = 0x2; // unsigned <  (CF=1)
const CC_AE: u8 = 0x3; // unsigned >= (CF=0)
const CC_E: u8 = 0x4; // ==          (ZF=1)
const CC_NE: u8 = 0x5; // !=          (ZF=0)
const CC_BE: u8 = 0x6; // unsigned <= (CF=1 || ZF=1)
const CC_A: u8 = 0x7; // unsigned >  (CF=0 && ZF=0)

/// Compiled code image produced by the 1-pass `x86_64` emitter.
pub struct X86CompiledUnit {
    pub bytes: Vec<u8>,
    pub trampoline_off: usize,
    /// Byte offsets of native built-in Rollup intrinsic stubs (`@4..@7`).
    pub intrinsic_offs: [usize; 4],
    pub file_entries: Vec<Vec<(usize, usize)>>,
    pub book_entries: HashMap<u32, usize>,
}

struct X86Asm {
    buf: Vec<u8>,
    epilogue_off: usize,
    oow_off: usize,
    oos_off: usize,
    invalid_entry_off: usize,
    rt_old_off: usize,
    rt_signs_off: usize,
    use_hw_clmul: bool,
}

#[inline]
pub fn host_has_x86_64_pclmulqdq() -> bool {
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("pclmulqdq")
            && std::arch::is_x86_feature_detected!("sse4.1")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

impl X86Asm {
    fn new(use_hw_clmul: bool) -> Self {
        Self {
            buf: Vec::with_capacity(16384),
            epilogue_off: 0,
            oow_off: 0,
            oos_off: 0,
            invalid_entry_off: 0,
            rt_old_off: 0,
            rt_signs_off: 0,
            use_hw_clmul,
        }
    }

    #[inline]
    fn here(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    fn b(&mut self, byte: u8) {
        self.buf.push(byte);
    }

    #[inline]
    fn u32_le(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn u64_le(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    #[inline]
    fn rex(&mut self, w: bool, r: u8, x: u8, b: u8) {
        let mut v = 0x40u8;
        if w {
            v |= 8;
        }
        if (r & 8) != 0 {
            v |= 4;
        }
        if (x & 8) != 0 {
            v |= 2;
        }
        if (b & 8) != 0 {
            v |= 1;
        }
        self.b(v);
    }

    #[inline]
    fn modrm_rr(&mut self, reg: u8, rm: u8) {
        self.b(0xC0 | ((reg & 7) << 3) | (rm & 7));
    }

    /// Emit `[base + disp32]` ModRM (+ SIB when `base & 7 == 4`, e.g., `rsp`/`r12`).
    #[inline]
    fn modrm_mem_disp32(&mut self, reg: u8, base: u8, disp: i32) {
        if disp == 0 && (base & 7) != 5 {
            if (base & 7) == 4 {
                self.b(((reg & 7) << 3) | 4);
                self.b(0x24);
            } else {
                self.b(((reg & 7) << 3) | (base & 7));
            }
        } else if (-128..=127).contains(&disp) {
            if (base & 7) == 4 {
                self.b(0x40 | ((reg & 7) << 3) | 4);
                self.b(0x24);
            } else {
                self.b(0x40 | ((reg & 7) << 3) | (base & 7));
            }
            self.b(disp as i8 as u8);
        } else {
            if (base & 7) == 4 {
                self.b(0x80 | ((reg & 7) << 3) | 4);
                self.b(0x24);
            } else {
                self.b(0x80 | ((reg & 7) << 3) | (base & 7));
            }
            self.u32_le(disp as u32);
        }
    }

    /// Emit `[base + index*scale + disp]` ModRM + SIB (`scale` = 0,1,2,3 for 1,2,4,8).
    #[inline]
    fn modrm_sib(&mut self, reg: u8, base: u8, idx: u8, scale: u8, disp: i32) {
        debug_assert!((idx & 7) != 4);
        if disp == 0 && (base & 7) != 5 {
            self.b(((reg & 7) << 3) | 4);
            self.b((scale << 6) | ((idx & 7) << 3) | (base & 7));
        } else if (-128..=127).contains(&disp) {
            self.b(0x40 | ((reg & 7) << 3) | 4);
            self.b((scale << 6) | ((idx & 7) << 3) | (base & 7));
            self.b(disp as i8 as u8);
        } else {
            self.b(0x80 | ((reg & 7) << 3) | 4);
            self.b((scale << 6) | ((idx & 7) << 3) | (base & 7));
            self.u32_le(disp as u32);
        }
    }

    #[inline]
    fn mov_rr(&mut self, d: u8, s: u8) {
        if d != s {
            self.rex(true, d, 0, s);
            self.b(0x8B);
            self.modrm_rr(d, s);
        }
    }

    #[inline]
    fn mov_imm64(&mut self, d: u8, k: u64) {
        if k == 0 {
            self.rex(false, d, 0, d);
            self.b(0x31);
            self.modrm_rr(d, d);
        } else if k <= u32::MAX as u64 {
            if (d & 8) != 0 {
                self.b(0x41);
            }
            self.b(0xB8 | (d & 7));
            self.u32_le(k as u32);
        } else {
            self.rex(true, 0, 0, d);
            self.b(0xB8 | (d & 7));
            self.u64_le(k);
        }
    }

    #[inline]
    fn ldr_u64(&mut self, d: u8, base: u8, disp: i32) {
        self.rex(true, d, 0, base);
        self.b(0x8B);
        self.modrm_mem_disp32(d, base, disp);
    }

    #[inline]
    fn str_u64(&mut self, s: u8, base: u8, disp: i32) {
        self.rex(true, s, 0, base);
        self.b(0x89);
        self.modrm_mem_disp32(s, base, disp);
    }

    #[inline]
    fn add_rr(&mut self, d: u8, s: u8) {
        self.rex(true, d, 0, s);
        self.b(0x03);
        self.modrm_rr(d, s);
    }

    #[inline]
    fn sub_rr(&mut self, d: u8, s: u8) {
        self.rex(true, d, 0, s);
        self.b(0x2B);
        self.modrm_rr(d, s);
    }

    #[inline]
    fn add_imm(&mut self, d: u8, k: i32) {
        if k == 0 {
            return;
        }
        self.rex(true, 0, 0, d);
        if (-128..=127).contains(&k) {
            self.b(0x83);
            self.modrm_rr(0, d);
            self.b(k as i8 as u8);
        } else {
            self.b(0x81);
            self.modrm_rr(0, d);
            self.u32_le(k as u32);
        }
    }

    #[inline]
    fn sub_imm(&mut self, d: u8, k: i32) {
        if k == 0 {
            return;
        }
        self.rex(true, 0, 0, d);
        if (-128..=127).contains(&k) {
            self.b(0x83);
            self.modrm_rr(5, d);
            self.b(k as i8 as u8);
        } else {
            self.b(0x81);
            self.modrm_rr(5, d);
            self.u32_le(k as u32);
        }
    }

    #[inline]
    fn cmp_rr(&mut self, a: u8, b: u8) {
        self.rex(true, a, 0, b);
        self.b(0x3B);
        self.modrm_rr(a, b);
    }

    #[inline]
    fn test_rr(&mut self, a: u8, b: u8) {
        self.rex(true, a, 0, b);
        self.b(0x85);
        self.modrm_rr(a, b);
    }

    #[inline]
    fn cmp_imm32(&mut self, a: u8, k: i32) {
        self.rex(true, 0, 0, a);
        if (-128..=127).contains(&k) {
            self.b(0x83);
            self.modrm_rr(7, a);
            self.b(k as i8 as u8);
        } else {
            self.b(0x81);
            self.modrm_rr(7, a);
            self.u32_le(k as u32);
        }
    }

    #[inline]
    fn shl_imm(&mut self, d: u8, k: u8) {
        if k > 0 {
            self.rex(true, 0, 0, d);
            self.b(0xC1);
            self.modrm_rr(4, d);
            self.b(k);
        }
    }

    #[inline]
    fn shr_imm(&mut self, d: u8, k: u8) {
        if k > 0 {
            self.rex(true, 0, 0, d);
            self.b(0xC1);
            self.modrm_rr(5, d);
            self.b(k);
        }
    }

    #[inline]
    fn and_rr(&mut self, d: u8, s: u8) {
        self.rex(true, d, 0, s);
        self.b(0x23);
        self.modrm_rr(d, s);
    }

    #[inline]
    fn or_rr(&mut self, d: u8, s: u8) {
        self.rex(true, d, 0, s);
        self.b(0x0B);
        self.modrm_rr(d, s);
    }

    #[inline]
    fn xor_rr(&mut self, d: u8, s: u8) {
        self.rex(true, d, 0, s);
        self.b(0x33);
        self.modrm_rr(d, s);
    }

    #[inline]
    fn bt_imm(&mut self, r: u8, bit: u8) {
        self.rex(true, 0, 0, r);
        self.b(0x0F);
        self.b(0xBA);
        self.modrm_rr(4, r);
        self.b(bit);
    }

    /// Emit `jmp rel32`, returning the offset of the `rel32` field (4 bytes).
    #[inline]
    fn jmp_placeholder(&mut self) -> usize {
        self.b(0xE9);
        let site = self.here();
        self.u32_le(0);
        site
    }

    /// Emit `jcc rel32`, returning the offset of the `rel32` field (4 bytes).
    #[inline]
    fn jcc_placeholder(&mut self, cc: u8) -> usize {
        self.b(0x0F);
        self.b(0x80 | cc);
        let site = self.here();
        self.u32_le(0);
        site
    }

    /// Emit `lea reg, [rip + rel32]`, returning the offset of the `rel32` field.
    #[inline]
    fn lea_rip_placeholder(&mut self, dst: u8) -> usize {
        self.rex(true, dst, 0, 0);
        self.b(0x8D);
        self.b(((dst & 7) << 3) | 5);
        let site = self.here();
        self.u32_le(0);
        site
    }

    #[inline]
    fn patch_rel32(&mut self, rel_site: usize, target: usize) -> Result<(), String> {
        let next_ip = rel_site + 4;
        let diff = target as isize - next_ip as isize;
        let rel =
            i32::try_from(diff).map_err(|_| format!("x86_64 rel32 out of range: diff={diff}"))?;
        self.buf[rel_site..rel_site + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }

    #[inline]
    fn jmp_to(&mut self, target: usize) -> Result<(), String> {
        let s = self.jmp_placeholder();
        self.patch_rel32(s, target)
    }

    #[inline]
    fn jcc_to(&mut self, cc: u8, target: usize) -> Result<(), String> {
        let s = self.jcc_placeholder(cc);
        self.patch_rel32(s, target)
    }

    #[inline]
    fn push_r(&mut self, r: u8) {
        if (r & 8) != 0 {
            self.b(0x41);
        }
        self.b(0x50 | (r & 7));
    }

    #[inline]
    fn pop_r(&mut self, r: u8) {
        if (r & 8) != 0 {
            self.b(0x41);
        }
        self.b(0x58 | (r & 7));
    }

    #[inline]
    fn slot_reg(s: u32) -> Option<u8> {
        if s >= 1 && (s as usize) <= SLOT_REGS.len() {
            Some(SLOT_REGS[(s - 1) as usize])
        } else {
            None
        }
    }

    #[inline]
    fn load_slot(&mut self, s: u32, tmp: u8) -> u8 {
        if let Some(r) = Self::slot_reg(s) {
            r
        } else {
            self.ldr_u64(tmp, R12, (8 * s) as i32);
            tmp
        }
    }

    #[inline]
    fn dst_slot(&self, s: u32, tmp: u8) -> u8 {
        Self::slot_reg(s).unwrap_or(tmp)
    }

    #[inline]
    fn store_slot(&mut self, s: u32, r: u8) {
        if let Some(dr) = Self::slot_reg(s) {
            self.mov_rr(dr, r);
        } else {
            self.str_u64(r, R12, (8 * s) as i32);
        }
    }

    fn emit_spend(&mut self, work: u64) -> Result<(), String> {
        if work == 0 {
            return Ok(());
        }
        if work <= i32::MAX as u64 {
            self.sub_imm(R14, work as i32);
        } else {
            self.mov_imm64(RAX, work);
            self.sub_rr(R14, RAX);
        }
        self.jcc_to(CC_B, self.oow_off)
    }

    /// Resolve `IrTarget::Book(bid)` into `RAX` via `ctx.book_dispatch_ptr` / `ctx.book_dispatch_len`,
    /// jumping to `self.invalid_entry_off` if out-of-bounds or null (`0`).
    /// Clobbers only `RAX` and `RDX` (preserves `R8..R11`, `RBX`, `R12..R15`).
    fn emit_load_book_target(&mut self, bid: u32) -> Result<(), String> {
        self.ldr_u64(RDX, RBX, CTX_OFF_BOOK_DISPATCH_LEN as i32);
        self.mov_imm64(RAX, bid as u64);
        self.cmp_rr(RAX, RDX);
        self.jcc_to(CC_AE, self.invalid_entry_off)?;

        self.ldr_u64(RDX, RBX, CTX_OFF_BOOK_DISPATCH as i32);
        // mov rax, qword ptr [rdx + rax*8]
        self.rex(true, RAX, RAX, RDX);
        self.b(0x8B);
        self.modrm_sib(RAX, RDX, RAX, 3, 0);

        // test rax, rax -> je invalid_entry_off
        self.rex(true, RAX, 0, RAX);
        self.b(0x85);
        self.modrm_rr(RAX, RAX);
        self.jcc_to(CC_E, self.invalid_entry_off)
    }

    /// Resolve `val_reg` to cell pointer in `RDI`, jumping to `rt_old_off` if old or kept.
    fn emit_cell_ptr(&mut self, val_reg: u8) -> Result<(), String> {
        self.mov_rr(RDI, val_reg);
        self.shr_imm(RDI, ROW as u8);
        self.cmp_rr(R15, RDI); // BP >= word_num?
        let fast = self.jcc_placeholder(CC_B);
        // Slow path: pass return address in RCX (never touches host rsp!), input Val in RDI
        self.mov_rr(RDI, val_reg);
        let ret_lea = self.lea_rip_placeholder(RCX);
        self.jmp_to(self.rt_old_off)?;
        let after_slow = self.here();
        self.patch_rel32(ret_lea, after_slow)?;
        let done = self.jmp_placeholder();
        // Fast path: RDI = HP + RDI * 8
        let fast_at = self.here();
        self.patch_rel32(fast, fast_at)?;
        self.rex(true, RDI, RDI, R13);
        self.b(0x8D);
        self.modrm_sib(RDI, R13, RDI, 3, 0);
        let done_at = self.here();
        self.patch_rel32(done, done_at)
    }

    fn emit_runtime(&mut self) -> Result<(usize, [usize; 4]), String> {
        // ---- Common epilogue ----
        self.epilogue_off = self.here();
        self.str_u64(RAX, RBX, CTX_OFF_RESULT as i32);
        self.str_u64(R15, RBX, CTX_OFF_BUMP as i32);
        self.str_u64(R14, RBX, CTX_OFF_FUEL as i32);
        self.pop_r(R15);
        self.pop_r(R14);
        self.pop_r(R13);
        self.pop_r(R12);
        self.pop_r(RBP);
        self.pop_r(RBX);
        self.b(0xC3); // ret to Rust

        // ---- OutOfWork ----
        self.oow_off = self.here();
        self.mov_imm64(RAX, VERDICT_OUT_OF_WORK);
        self.str_u64(RAX, RBX, CTX_OFF_VERDICT as i32);
        self.mov_imm64(R14, 0);
        self.jmp_to(self.epilogue_off)?;

        // ---- OutOfStack ----
        self.oos_off = self.here();
        self.mov_imm64(RAX, VERDICT_OUT_OF_STACK);
        self.str_u64(RAX, RBX, CTX_OFF_VERDICT as i32);
        self.mov_imm64(R14, 0);
        self.jmp_to(self.epilogue_off)?;

        // ---- InvalidEntry ----
        self.invalid_entry_off = self.here();
        self.mov_imm64(RAX, VERDICT_INVALID_ENTRY);
        self.str_u64(RAX, RBX, CTX_OFF_VERDICT as i32);
        self.mov_imm64(R14, 0);
        self.jmp_to(self.epilogue_off)?;

        // ---- RT_READ_OLD (input RDI = Val, return addr in RCX; output RDI = cell_ptr) ----
        // Clobbers: RAX, RDX, RSI, RDI. Preserves: R8..R11, RCX, RBX, R12..R15.
        self.rt_old_off = self.here();
        self.shr_imm(RDI, ROW as u8); // word_num
        self.bt_imm(RDI, 32);
        let is_kept = self.jcc_placeholder(CC_B); // CF=0 -> kept? wait: BT sets CF=bit; JNC (CC_AE) when bit==0!
        // Fix: use CC_AE (JAE/JNC) when bit 32 == 0!
        self.buf[is_kept - 1] = 0x80 | CC_AE;

        // Old run cell:
        let run_bias = 2 * (RUN_BASE_CELL + WINDOW);
        self.mov_imm64(RAX, run_bias);
        self.mov_rr(RDX, RDI);
        self.sub_rr(RDX, RAX);
        self.shr_imm(RDX, (2 * CELL_PAGE).trailing_zeros() as u8);
        self.add_imm(RDX, 1); // rdx = page_id
        self.ldr_u64(RSI, RBX, CTX_OFF_FLAGS_PTR as i32);
        // cmp byte ptr [rsi + rdx], 0
        self.rex(false, 0, RDX, RSI);
        self.b(0x80);
        self.modrm_sib(7, RSI, RDX, 0, 0);
        self.b(0);
        let hot = self.jcc_placeholder(CC_NE);

        // Cold read: charge COLD_WORK from ctx.left
        self.ldr_u64(RAX, RBX, CTX_OFF_LEFT as i32);
        self.sub_imm(RAX, COLD_WORK as i32);
        self.jcc_to(CC_B, self.oow_off)?;
        self.str_u64(RAX, RBX, CTX_OFF_LEFT as i32);

        // FIFO ring eviction
        self.ldr_u64(RSI, RBX, CTX_OFF_RING_PTR as i32);
        self.ldr_u64(RAX, RBX, CTX_OFF_RING_POS as i32);
        // inc ctx.ring_pos
        self.mov_rr(RBP, RAX); // temp RBP (saved in trampoline, unused during run)
        self.add_imm(RBP, 1);
        self.str_u64(RBP, RBX, CTX_OFF_RING_POS as i32);
        // rax = rax & 255
        self.rex(true, 0, 0, RAX);
        self.b(0x81);
        self.modrm_rr(4, RAX);
        self.u32_le((HOT - 1) as u32);
        // mov ebp, dword ptr [rsi + rax*4]  (evicted page_id, zero-extended to rbp)
        self.rex(false, RBP, RAX, RSI);
        self.b(0x8B);
        self.modrm_sib(RBP, RSI, RAX, 2, 0);
        // mov dword ptr [rsi + rax*4], edx  (install new page_id)
        self.rex(false, RDX, RAX, RSI);
        self.b(0x89);
        self.modrm_sib(RDX, RSI, RAX, 2, 0);
        // flags[evicted] = 0; flags[page_id] = 1
        self.ldr_u64(RSI, RBX, CTX_OFF_FLAGS_PTR as i32);
        self.rex(false, 0, RBP, RSI);
        self.b(0xC6);
        self.modrm_sib(0, RSI, RBP, 0, 0);
        self.b(0);
        self.rex(false, 0, RDX, RSI);
        self.b(0xC6);
        self.modrm_sib(0, RSI, RDX, 0, 0);
        self.b(1);

        let hot_at = self.here();
        self.patch_rel32(hot, hot_at)?;
        // rdi = HP + rdi*8
        self.rex(true, RDI, RDI, R13);
        self.b(0x8D);
        self.modrm_sib(RDI, R13, RDI, 3, 0);
        // jmp rcx
        self.b(0xFF);
        self.modrm_rr(4, RCX);

        // Kept cell path:
        let kept_at = self.here();
        self.patch_rel32(is_kept, kept_at)?;
        self.sub_imm(R14, KEPT_WORK as i32);
        self.jcc_to(CC_B, self.oow_off)?;
        self.sub_imm(RDI, (2 * WINDOW) as i32);
        self.ldr_u64(RSI, RBX, CTX_OFF_KEPT_PTR as i32);
        self.rex(true, RDI, RDI, RSI);
        self.b(0x8D);
        self.modrm_sib(RDI, RSI, RDI, 3, 0);
        self.b(0xFF);
        self.modrm_rr(4, RCX);

        // ---- RT_SIGNS (input RAX = Val, RDX = w, RCX = n, return addr in RBP; output RAX = Val) ----
        // Preserves R8..R11, RBX, R12..R15.
        self.rt_signs_off = self.here();
        let signs_loop = self.here();
        self.sub_imm(RCX, 1);
        self.bt_imm(RAX, 20); // FULL = 1 << 20
        let no_box = self.jcc_placeholder(CC_AE); // CF=0 -> not full
        // hand_box(RAX)
        self.mov_rr(RSI, RAX);
        self.shr_imm(RSI, ROW as u8);
        self.cmp_imm32(RSI, 0);
        let box_cell = self.jcc_placeholder(CC_NE);
        // ROW2 inline box
        self.mov_imm64(RSI, FULL);
        self.xor_rr(RAX, RSI);
        self.shl_imm(RAX, (ROW + 1) as u8);
        self.mov_imm64(RSI, ROW2 | 1);
        self.or_rr(RAX, RSI);
        let after_box = self.jmp_placeholder();

        let box_cell_at = self.here();
        self.patch_rel32(box_cell, box_cell_at)?;
        self.mov_rr(RSI, R15);
        self.add_imm(RSI, (2 * WINDOW) as i32);
        self.add_imm(R15, 2);
        // [HP + RSI*8] = RAX, [HP + RSI*8 + 8] = 0
        self.rex(true, RDI, RSI, R13);
        self.b(0x8D);
        self.modrm_sib(RDI, R13, RSI, 3, 0);
        self.str_u64(RAX, RDI, 0);
        self.mov_imm64(RAX, 0);
        self.str_u64(RAX, RDI, 8);
        self.mov_rr(RAX, RSI);
        self.shl_imm(RAX, ROW as u8);
        self.add_imm(RAX, 1);

        let no_box_at = self.here();
        self.patch_rel32(no_box, no_box_at)?;
        self.patch_rel32(after_box, no_box_at)?;
        // Wrap 1 sign: bit = (RDX >> RCX) & 1
        self.mov_rr(RSI, RDX);
        self.rex(true, 0, 0, RSI);
        self.b(0xD3);
        self.modrm_rr(5, RSI); // shr rsi, cl
        self.rex(true, 0, 0, RSI);
        self.b(0x83);
        self.modrm_rr(4, RSI);
        self.b(1); // and rsi, 1
        // low = ((rax & ((1<<21)-1)) << 1) | bit
        self.mov_imm64(RDI, (1u64 << ROW) - 1);
        self.mov_rr(RDI, RAX);
        self.rex(true, 0, 0, RDI);
        self.b(0x81);
        self.modrm_rr(4, RDI);
        self.u32_le((1u32 << ROW) - 1);
        self.shl_imm(RDI, 1);
        self.or_rr(RDI, RSI);
        // rax = (rax & HIGH) | rdi
        self.shr_imm(RAX, ROW as u8);
        self.shl_imm(RAX, ROW as u8);
        self.or_rr(RAX, RDI);
        self.cmp_imm32(RCX, 0);
        self.jcc_to(CC_NE, signs_loop)?;
        // jmp rbp
        self.b(0xFF);
        self.modrm_rr(4, RBP);

        // ---- Entry Trampoline: extern "C" fn(ctx: *mut JitContext /*rdi*/, entry: *const u8 /*rsi*/) ----
        let trampoline_off = self.here();
        self.push_r(RBX);
        self.push_r(RBP);
        self.push_r(R12);
        self.push_r(R13);
        self.push_r(R14);
        self.push_r(R15);
        self.mov_rr(RBX, RDI); // CTX
        self.mov_rr(RDI, RSI); // entry_ptr
        self.ldr_u64(R12, RBX, CTX_OFF_FLOW_BASE as i32);
        self.ldr_u64(R13, RBX, CTX_OFF_RUN_HP as i32);
        self.ldr_u64(R14, RBX, CTX_OFF_FUEL as i32);
        self.ldr_u64(R15, RBX, CTX_OFF_BUMP as i32);
        self.ldr_u64(SLOT_REGS[0], RBX, CTX_OFF_ARG0 as i32);
        // Write return address (`after_root`) into [R12 + 0] and jump to entry_ptr (zero rsp push!)
        let root_ret_lea = self.lea_rip_placeholder(RAX);
        self.str_u64(RAX, R12, 0);
        self.b(0xFF);
        self.modrm_rr(4, RDI); // jmp rdi

        let after_root = self.here();
        self.patch_rel32(root_ret_lea, after_root)?;
        self.mov_imm64(RDX, VERDICT_OK);
        self.str_u64(RDX, RBX, CTX_OFF_VERDICT as i32);
        self.jmp_to(self.epilogue_off)?;

        // ---- Rollup Built-in Intrinsic Stubs (`@4..@7`) ----
        // Entry ABI: `SLOT_REGS[0]` (`R8`) = boxed `arg`, `[R12 + 0]` = return address.
        // Note: `rsp % 16 == 8` inside JIT execution (8B call ret + 6*8B pushes), so subtract 8
        // before `call rax` for 16-byte System V AMD64 stack alignment and restore before exit!
        let mut intrinsic_offs = [0usize; 4];
        let mut stub_jmps = [0usize; 4];
        for i in 0..4usize {
            intrinsic_offs[i] = self.here();
            self.mov_imm64(RSI, i as u64);
            stub_jmps[i] = self.jmp_placeholder();
        }
        let rt_rollup_intrinsic = self.here();
        for site in stub_jmps {
            self.patch_rel32(site, rt_rollup_intrinsic)?;
        }
        self.str_u64(R15, RBX, CTX_OFF_BUMP as i32);
        self.str_u64(R14, RBX, CTX_OFF_FUEL as i32);
        self.mov_rr(RDI, RBX);
        // RSI already holds intrinsic_id (0..=3)
        self.mov_rr(RDX, SLOT_REGS[0]);
        self.ldr_u64(RAX, RBX, CTX_OFF_INTRINSIC_FN as i32);
        // sub rsp, 8
        self.rex(true, 0, 0, 4);
        self.b(0x83);
        self.modrm_rr(5, 4);
        self.b(8);
        // call rax
        self.b(0xFF);
        self.modrm_rr(2, RAX);
        // add rsp, 8 (restore rsp BEFORE checking verdict / epilogue jump!)
        self.rex(true, 0, 0, 4);
        self.b(0x83);
        self.modrm_rr(0, 4);
        self.b(8);
        self.ldr_u64(R13, RBX, CTX_OFF_RUN_HP as i32);
        self.ldr_u64(R15, RBX, CTX_OFF_BUMP as i32);
        self.ldr_u64(R14, RBX, CTX_OFF_FUEL as i32);
        self.ldr_u64(RDX, RBX, CTX_OFF_VERDICT as i32);
        self.test_rr(RDX, RDX);
        self.jcc_to(CC_NE, self.epilogue_off)?;
        // jmp qword ptr [r12 + 0] (RAX already holds return Val)
        self.rex(false, 0, 0, R12);
        self.b(0xFF);
        self.modrm_mem_disp32(4, R12, 0);

        Ok((trampoline_off, intrinsic_offs))
    }

    fn emit_opr(&mut self, op: Op, d: u8, x: u8, y: u8) {
        match op {
            Op::Add => {
                if d == y && d != x {
                    self.mov_rr(RAX, x);
                    self.add_rr(RAX, y);
                    self.mov_rr(d, RAX);
                } else {
                    self.mov_rr(d, x);
                    self.add_rr(d, y);
                }
            }
            Op::Sub => {
                if d == y && d != x {
                    self.mov_rr(RAX, x);
                    self.sub_rr(RAX, y);
                    self.mov_rr(d, RAX);
                } else {
                    self.mov_rr(d, x);
                    self.sub_rr(d, y);
                }
            }
            Op::Mul => {
                if d == y && d != x {
                    self.mov_rr(RAX, x);
                    self.rex(true, RAX, 0, y);
                    self.b(0x0F);
                    self.b(0xAF);
                    self.modrm_rr(RAX, y);
                    self.mov_rr(d, RAX);
                } else {
                    self.mov_rr(d, x);
                    self.rex(true, d, 0, y);
                    self.b(0x0F);
                    self.b(0xAF);
                    self.modrm_rr(d, y);
                }
            }
            Op::Mlh => {
                self.mov_rr(RAX, x);
                self.rex(true, 0, 0, y);
                self.b(0xF7);
                self.modrm_rr(4, y); // mul y -> rdx:rax
                self.mov_rr(d, RDX);
            }
            Op::Div | Op::Mod => {
                self.mov_rr(RSI, y);
                self.mov_imm64(RAX, 0);
                self.mov_imm64(RDX, 0);
                self.cmp_imm32(RSI, 0);
                let skip = self.jcc_placeholder(CC_E);
                self.mov_rr(RAX, x);
                self.rex(true, 0, 0, RSI);
                self.b(0xF7);
                self.modrm_rr(6, RSI); // div rsi -> rax=q, rdx=r
                let done = self.here();
                let _ = self.patch_rel32(skip, done);
                self.mov_rr(d, if op == Op::Div { RAX } else { RDX });
            }
            Op::And => {
                self.mov_rr(RAX, x);
                self.and_rr(RAX, y);
                self.mov_rr(d, RAX);
            }
            Op::Ior => {
                self.mov_rr(RAX, x);
                self.or_rr(RAX, y);
                self.mov_rr(d, RAX);
            }
            Op::Xor => {
                self.mov_rr(RAX, x);
                self.xor_rr(RAX, y);
                self.mov_rr(d, RAX);
            }
            Op::Shl | Op::Shr => {
                self.mov_rr(RCX, y);
                self.mov_rr(RAX, x);
                self.rex(true, 0, 0, RAX);
                self.b(0xD3);
                self.modrm_rr(if op == Op::Shl { 4 } else { 5 }, RAX);
                self.mov_imm64(RDX, 0);
                self.cmp_imm32(RCX, 64);
                // cmovae rax, rdx
                self.rex(true, RAX, 0, RDX);
                self.b(0x0F);
                self.b(0x43);
                self.modrm_rr(RAX, RDX);
                self.mov_rr(d, RAX);
            }
            Op::Eql | Op::Lth => {
                self.cmp_rr(x, y);
                let setcc = if op == Op::Eql { 0x94 } else { 0x92 };
                self.b(0x0F);
                self.b(setcc);
                self.modrm_rr(0, RAX); // setcc al (does not touch x/y, reads flags from cmp_rr)
                // movzx eax, al (zero-extends al -> rax)
                self.b(0x0F);
                self.b(0xB6);
                self.modrm_rr(RAX, RAX);
                self.add_imm(RAX, 2);
                self.mov_rr(d, RAX);
            }
            Op::Clm | Op::Clh => {
                if self.use_hw_clmul {
                    // movq xmm0, x
                    self.b(0x66);
                    self.rex(true, 0, 0, x);
                    self.b(0x0F);
                    self.b(0x6E);
                    self.modrm_rr(0, x);
                    // movq xmm1, y
                    self.b(0x66);
                    self.rex(true, 0, 0, y);
                    self.b(0x0F);
                    self.b(0x6E);
                    self.modrm_rr(1, y);
                    // pclmulqdq xmm0, xmm1, 0x00
                    self.buf
                        .extend_from_slice(&[0x66, 0x0F, 0x3A, 0x44, 0xC1, 0x00]);
                    if op == Op::Clm {
                        // movq d, xmm0
                        self.b(0x66);
                        self.rex(true, 0, 0, d);
                        self.b(0x0F);
                        self.b(0x7E);
                        self.modrm_rr(0, d);
                    } else {
                        // pextrq d, xmm0, 1
                        self.b(0x66);
                        self.rex(true, 0, 0, d);
                        self.b(0x0F);
                        self.b(0x3A);
                        self.b(0x16);
                        self.modrm_rr(0, d);
                        self.b(0x01);
                    }
                } else {
                    // Constant-time base x86-64 scalar carryless mul fallback (`P1-1`).
                    self.mov_rr(RDI, x);
                    self.mov_rr(RSI, y);
                    if op == Op::Clh {
                        self.shr_imm(RDI, 1);
                    }
                    self.mov_imm64(RAX, 0);
                    self.mov_imm64(RCX, if op == Op::Clm { 64 } else { 63 });
                    let loop_at = self.here();
                    self.mov_rr(RDX, RAX);
                    self.xor_rr(RDX, RDI);
                    self.bt_imm(RSI, if op == Op::Clm { 0 } else { 63 });
                    // cmovb rax, rdx  (move if CF == 1)
                    self.rex(true, RAX, 0, RDX);
                    self.b(0x0F);
                    self.b(0x42);
                    self.modrm_rr(RAX, RDX);
                    if op == Op::Clm {
                        self.shl_imm(RDI, 1);
                        self.shr_imm(RSI, 1);
                    } else {
                        self.shr_imm(RDI, 1);
                        self.shl_imm(RSI, 1);
                    }
                    self.sub_imm(RCX, 1);
                    self.jcc_to(CC_NE, loop_at).unwrap();
                    self.mov_rr(d, RAX);
                }
            }
            Op::Rdb => {
                // Zero-copy inline bounds-checked (calldata, witness) word read (`[buf_sel ~@ idx]`).
                // Save inputs first (`x` is never `RAX`, `y` is never `RDX`).
                self.mov_rr(RAX, x); // buf_sel
                self.mov_rr(RDX, y); // idx
                self.test_rr(RAX, RAX);
                let check_wit = self.jcc_placeholder(CC_NE);
                // buf_sel == 0 -> calldata
                self.ldr_u64(RDI, RBX, CTX_OFF_CALLDATA_PTR as i32);
                self.ldr_u64(RSI, RBX, CTX_OFF_CALLDATA_LEN as i32);
                let have_slice_cd = self.jmp_placeholder();

                let check_wit_at = self.here();
                self.patch_rel32(check_wit, check_wit_at).unwrap();
                self.cmp_imm32(RAX, 1);
                let bad_sel = self.jcc_placeholder(CC_NE);
                // buf_sel == 1 -> witness
                self.ldr_u64(RDI, RBX, CTX_OFF_WITNESS_PTR as i32);
                self.ldr_u64(RSI, RBX, CTX_OFF_WITNESS_LEN as i32);

                let have_slice_at = self.here();
                self.patch_rel32(have_slice_cd, have_slice_at).unwrap();
                // idx == u64::MAX -> return len
                self.cmp_imm32(RDX, -1);
                let is_len_query = self.jcc_placeholder(CC_E);
                // Guard idx * 8 overflow: reject (idx >> 61) != 0
                self.mov_rr(RAX, RDX);
                self.shr_imm(RAX, 61);
                self.test_rr(RAX, RAX);
                let idx_ovf = self.jcc_placeholder(CC_NE);
                // byte_off = idx << 3; reject if byte_off >= len
                self.shl_imm(RDX, 3);
                self.cmp_rr(RDX, RSI);
                let oob = self.jcc_placeholder(CC_AE);
                // RSI = rem = len - byte_off; RDI = ptr + byte_off
                self.sub_rr(RSI, RDX);
                self.add_rr(RDI, RDX);
                self.cmp_imm32(RSI, 8);
                let is_tail = self.jcc_placeholder(CC_B);
                // Fast 8-byte unaligned LE load
                self.ldr_u64(RAX, RDI, 0);
                let done_fast = self.jmp_placeholder();

                // Partial 1..7 byte LE zero-padded tail loop
                let tail_at = self.here();
                self.patch_rel32(is_tail, tail_at).unwrap();
                self.mov_imm64(RAX, 0);
                self.mov_imm64(RCX, 0); // bit shift
                let tail_loop = self.here();
                // movzx rdx, byte ptr [rdi]
                self.rex(true, RDX, 0, RDI);
                self.b(0x0F);
                self.b(0xB6);
                self.modrm_mem_disp32(RDX, RDI, 0);
                // shl rdx, cl
                self.rex(true, 0, 0, RDX);
                self.b(0xD3);
                self.modrm_rr(4, RDX);
                self.or_rr(RAX, RDX);
                self.add_imm(RDI, 1);
                self.add_imm(RCX, 8);
                self.sub_imm(RSI, 1);
                self.jcc_to(CC_NE, tail_loop).unwrap();
                let done_tail = self.jmp_placeholder();

                let ret_len_at = self.here();
                self.patch_rel32(is_len_query, ret_len_at).unwrap();
                self.mov_rr(RAX, RSI);
                let done_len = self.jmp_placeholder();

                let ret_zero_at = self.here();
                self.patch_rel32(bad_sel, ret_zero_at).unwrap();
                self.patch_rel32(idx_ovf, ret_zero_at).unwrap();
                self.patch_rel32(oob, ret_zero_at).unwrap();
                self.mov_imm64(RAX, 0);

                let done_at = self.here();
                self.patch_rel32(done_fast, done_at).unwrap();
                self.patch_rel32(done_tail, done_at).unwrap();
                self.patch_rel32(done_len, done_at).unwrap();
                self.mov_rr(d, RAX);
            }
        }
    }

    fn emit_fun(
        &mut self,
        file_idx: usize,
        fun: &IrFun,
        call_patches: &mut Vec<(usize, usize, IrTarget)>,
    ) -> Result<(usize, usize), String> {
        let boxed_entry = self.here();
        let mut unboxed_entry = boxed_entry;
        let mut label_offsets: HashMap<u32, usize> = HashMap::new();
        let mut branch_patches: Vec<(usize, u32)> = Vec::new();

        for (op_idx, op) in fun.ops.iter().enumerate() {
            if op_idx == fun.unboxed_op_idx {
                if op_idx > 0 {
                    while (self.here() & 15) != 0 {
                        self.b(0x90); // NOP (16-byte align hot unboxed loop entry)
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
                    let r = self.load_slot(slot, RAX);
                    self.bt_imm(r, 0);
                    let site = self.jcc_placeholder(if branch_on_side != 0 { CC_B } else { CC_AE });
                    branch_patches.push((site, else_label));
                }
                IrOp::CmpBranchRR {
                    op,
                    lhs,
                    rhs,
                    branch_on_true,
                    target_label,
                } => {
                    let rx = self.load_slot(lhs, RDI);
                    let ry = self.load_slot(rhs, RSI);
                    self.cmp_rr(rx, ry);
                    let cc = match (op, branch_on_true) {
                        (Op::Eql, true) => CC_E,
                        (Op::Eql, false) => CC_NE,
                        (Op::Lth, true) => CC_B,
                        (Op::Lth, false) => CC_AE,
                        _ => unreachable!(),
                    };
                    let site = self.jcc_placeholder(cc);
                    branch_patches.push((site, target_label));
                }
                IrOp::CmpBranchRI {
                    op,
                    lhs,
                    imm,
                    branch_on_true,
                    target_label,
                } => {
                    let rx = self.load_slot(lhs, RDI);
                    if op == Op::Eql && imm == 0 {
                        self.test_rr(rx, rx);
                        let site = self.jcc_placeholder(if branch_on_true { CC_E } else { CC_NE });
                        branch_patches.push((site, target_label));
                    } else if op == Op::Lth && imm == 0 {
                        if !branch_on_true {
                            let site = self.jmp_placeholder();
                            branch_patches.push((site, target_label));
                        }
                    } else {
                        if let Ok(simm) = i32::try_from(imm as i64) {
                            self.cmp_imm32(rx, simm);
                        } else {
                            self.mov_imm64(RSI, imm);
                            self.cmp_rr(rx, RSI);
                        }
                        let cc = match (op, branch_on_true) {
                            (Op::Eql, true) => CC_E,
                            (Op::Eql, false) => CC_NE,
                            (Op::Lth, true) => CC_B,
                            (Op::Lth, false) => CC_AE,
                            _ => unreachable!(),
                        };
                        let site = self.jcc_placeholder(cc);
                        branch_patches.push((site, target_label));
                    }
                }
                IrOp::CmpBranchIR {
                    op,
                    imm,
                    rhs,
                    branch_on_true,
                    target_label,
                } => {
                    let ry = self.load_slot(rhs, RSI);
                    if imm == 0 && (op == Op::Lth || op == Op::Eql) {
                        self.test_rr(ry, ry);
                        let on_nonzero = if op == Op::Lth {
                            branch_on_true
                        } else {
                            !branch_on_true
                        };
                        let site = self.jcc_placeholder(if on_nonzero { CC_NE } else { CC_E });
                        branch_patches.push((site, target_label));
                    } else if let Ok(simm) = i32::try_from(imm as i64) {
                        self.cmp_imm32(ry, simm);
                        let cc = match (op, branch_on_true) {
                            (Op::Eql, true) => CC_E,
                            (Op::Eql, false) => CC_NE,
                            (Op::Lth, true) => CC_A,
                            (Op::Lth, false) => CC_BE,
                            _ => unreachable!(),
                        };
                        let site = self.jcc_placeholder(cc);
                        branch_patches.push((site, target_label));
                    } else {
                        self.mov_imm64(RDI, imm);
                        self.cmp_rr(RDI, ry);
                        let cc = match (op, branch_on_true) {
                            (Op::Eql, true) => CC_E,
                            (Op::Eql, false) => CC_NE,
                            (Op::Lth, true) => CC_B,
                            (Op::Lth, false) => CC_AE,
                            _ => unreachable!(),
                        };
                        let site = self.jcc_placeholder(cc);
                        branch_patches.push((site, target_label));
                    }
                }
                IrOp::MatPeel { slot, check_box } => {
                    let r = self.load_slot(slot, RAX);
                    // Peel low ROW bits by 1 while keeping bits 21..63
                    self.mov_rr(RDX, r);
                    self.rex(true, 0, 0, RDX);
                    self.b(0x81);
                    self.modrm_rr(4, RDX);
                    self.u32_le((1u32 << ROW) - 1);
                    self.shr_imm(RDX, 1);
                    self.shr_imm(r, ROW as u8);
                    self.shl_imm(r, ROW as u8);
                    self.or_rr(r, RDX);
                    if check_box {
                        self.cmp_imm32(RDX, 1);
                        let not_box = self.jcc_placeholder(CC_NE);
                        self.bt_imm(r, 62);
                        let is_cell = self.jcc_placeholder(CC_AE);
                        // ROW2 inline box
                        self.shr_imm(r, (ROW + 1) as u8);
                        self.rex(true, 0, 0, r);
                        self.b(0x81);
                        self.modrm_rr(4, r);
                        self.u32_le((FULL - 1) as u32);
                        self.mov_imm64(RDX, FULL);
                        self.or_rr(r, RDX);
                        let after = self.jmp_placeholder();
                        let cell_at = self.here();
                        self.patch_rel32(is_cell, cell_at)?;
                        self.emit_cell_ptr(r)?;
                        self.ldr_u64(r, RDI, 0);
                        let done_at = self.here();
                        self.patch_rel32(not_box, done_at)?;
                        self.patch_rel32(after, done_at)?;
                    }
                    self.store_slot(slot, r);
                }
                IrOp::MatOpenU64 { slot } => {
                    let r = self.load_slot(slot, RAX);
                    self.emit_cell_ptr(r)?;
                    let d = self.dst_slot(slot, RAX);
                    self.ldr_u64(d, RDI, 0);
                    self.store_slot(slot, d);
                }
                IrOp::Get { src, dst_a, dst_b } => {
                    let r = self.load_slot(src, RAX);
                    self.emit_cell_ptr(r)?;
                    let da = self.dst_slot(dst_a, RAX);
                    let db = self.dst_slot(dst_b, RDX);
                    self.ldr_u64(da, RDI, 0);
                    self.ldr_u64(db, RDI, 8);
                    self.store_slot(dst_a, da);
                    self.store_slot(dst_b, db);
                }
                IrOp::One { dst, row_word } => {
                    let d = self.dst_slot(dst, RAX);
                    self.mov_imm64(d, row_word as u64);
                    self.store_slot(dst, d);
                }
                IrOp::Inj {
                    slot,
                    w,
                    n,
                    is_u64,
                } => {
                    if is_u64 {
                        let v = self.load_slot(slot, RAX);
                        self.mov_rr(RSI, R15);
                        self.add_imm(RSI, (2 * WINDOW) as i32);
                        self.add_imm(R15, 2);
                        self.rex(true, RDI, RSI, R13);
                        self.b(0x8D);
                        self.modrm_sib(RDI, R13, RSI, 3, 0);
                        self.str_u64(v, RDI, 0);
                        self.mov_imm64(RDX, 0);
                        self.str_u64(RDX, RDI, 8);
                        self.shl_imm(RSI, ROW as u8);
                        self.mov_imm64(RDX, (w | (1u32 << n)) as u64);
                        self.or_rr(RSI, RDX);
                        self.store_slot(slot, RSI);
                    } else {
                        let r = self.load_slot(slot, RAX);
                        // Test bits (ROW - n .. ROW)
                        let mask = ((1u32 << n) - 1) << (ROW - n);
                        self.mov_rr(RDX, r);
                        self.rex(false, 0, 0, RDX);
                        self.b(0xF7);
                        self.modrm_rr(0, RDX);
                        self.u32_le(mask);
                        let ov = self.jcc_placeholder(CC_NE);
                        // Fast inline wrap
                        self.mov_rr(RDX, r);
                        self.rex(true, 0, 0, RDX);
                        self.b(0x81);
                        self.modrm_rr(4, RDX);
                        self.u32_le((1u32 << (ROW - n)) - 1);
                        self.shl_imm(RDX, n as u8);
                        self.add_imm(RDX, w as i32);
                        self.shr_imm(r, ROW as u8);
                        self.shl_imm(r, ROW as u8);
                        self.or_rr(r, RDX);
                        let done = self.jmp_placeholder();

                        let ov_at = self.here();
                        self.patch_rel32(ov, ov_at)?;
                        self.mov_rr(RAX, r);
                        self.mov_imm64(RDX, w as u64);
                        self.mov_imm64(RCX, n as u64);
                        let ret_lea = self.lea_rip_placeholder(RBP);
                        self.jmp_to(self.rt_signs_off)?;
                        let after_signs = self.here();
                        self.patch_rel32(ret_lea, after_signs)?;
                        self.mov_rr(r, RAX);

                        let done_at = self.here();
                        self.patch_rel32(done, done_at)?;
                        self.store_slot(slot, r);
                    }
                }
                IrOp::Tup { lhs, rhs, row_word } => {
                    let va = self.load_slot(lhs, RAX);
                    let vb = self.load_slot(rhs, RDX);
                    self.mov_rr(RSI, R15);
                    self.add_imm(RSI, (2 * WINDOW) as i32);
                    self.add_imm(R15, 2);
                    self.rex(true, RDI, RSI, R13);
                    self.b(0x8D);
                    self.modrm_sib(RDI, R13, RSI, 3, 0);
                    self.str_u64(va, RDI, 0);
                    self.str_u64(vb, RDI, 8);
                    self.shl_imm(RSI, ROW as u8);
                    self.mov_imm64(RDX, row_word as u64);
                    self.or_rr(RSI, RDX);
                    self.store_slot(lhs, RSI);
                }
                IrOp::Mov { dst, src } => {
                    if dst != src {
                        let r = self.load_slot(src, RAX);
                        self.store_slot(dst, r);
                    }
                }
                IrOp::Lit { dst, val } => {
                    let d = self.dst_slot(dst, RAX);
                    self.mov_imm64(d, val);
                    self.store_slot(dst, d);
                }
                IrOp::OprRR { op, dst, lhs, rhs } => {
                    let rx = self.load_slot(lhs, RDI);
                    let ry = self.load_slot(rhs, RSI);
                    let rd = self.dst_slot(dst, RAX);
                    self.emit_opr(op, rd, rx, ry);
                    self.store_slot(dst, rd);
                }
                IrOp::OprRI { op, dst, lhs, imm } => {
                    let rx = self.load_slot(lhs, RDI);
                    let rd = self.dst_slot(dst, RAX);
                    match op {
                        Op::Add if i32::try_from(imm as i64).is_ok() => {
                            self.mov_rr(rd, rx);
                            self.add_imm(rd, imm as i64 as i32);
                        }
                        Op::Sub if i32::try_from(imm as i64).is_ok() => {
                            self.mov_rr(rd, rx);
                            self.sub_imm(rd, imm as i64 as i32);
                        }
                        Op::Shl if imm >= 64 => {
                            self.mov_imm64(rd, 0);
                        }
                        Op::Shl => {
                            self.mov_rr(rd, rx);
                            self.shl_imm(rd, imm as u8);
                        }
                        Op::Shr if imm >= 64 => {
                            self.mov_imm64(rd, 0);
                        }
                        Op::Shr => {
                            self.mov_rr(rd, rx);
                            self.shr_imm(rd, imm as u8);
                        }
                        _ => {
                            self.mov_imm64(RSI, imm);
                            self.emit_opr(op, rd, rx, RSI);
                        }
                    }
                    self.store_slot(dst, rd);
                }
                IrOp::OprIR { op, dst, imm, rhs } => {
                    let ry = self.load_slot(rhs, RSI);
                    let rd = self.dst_slot(dst, RAX);
                    self.mov_imm64(RDI, imm);
                    self.emit_opr(op, rd, RDI, ry);
                    self.store_slot(dst, rd);
                }
                IrOp::Pay { work } => {
                    self.emit_spend(work)?;
                }
                IrOp::BumpCells { cells } => {
                    self.add_imm(R15, (2 * cells) as i32);
                }
                IrOp::Call {
                    target,
                    up,
                    arity,
                    ret_slot,
                } => {
                    // 1. Spill only caller's live register slots 1..=min(up, 4) to explicit FP frame
                    let save_caller = up.min(SLOT_REGS.len() as u32);
                    for s in 1..=save_caller {
                        self.str_u64(SLOT_REGS[(s - 1) as usize], R12, (8 * s) as i32);
                    }
                    // 2. Move child's register arguments 1..=min(arity, 4) directly before advancing R12
                    let load_args = arity.min(SLOT_REGS.len() as u32);
                    if up > 0 {
                        for j in 1..=load_args {
                            let src_slot = up + j;
                            let dst_reg = SLOT_REGS[(j - 1) as usize];
                            if let Some(src_reg) = Self::slot_reg(src_slot) {
                                self.mov_rr(dst_reg, src_reg);
                            } else {
                                self.ldr_u64(dst_reg, R12, (8 * src_slot) as i32);
                            }
                        }
                    }
                    // 3. Advance explicit FP frame and check ctx.flow_limit (zero host rsp mutation!)
                    self.add_imm(R12, (8 * up) as i32);
                    self.ldr_u64(RAX, RBX, CTX_OFF_FLOW_LIMIT as i32);
                    self.cmp_rr(R12, RAX);
                    self.jcc_to(CC_AE, self.oos_off)?;
                    // 4. Store return address into [R12 + 0] and jump to local or indirect Book target
                    let ret_lea = self.lea_rip_placeholder(RAX);
                    self.str_u64(RAX, R12, 0);
                    match target {
                        IrTarget::Local { .. } => {
                            let site = self.jmp_placeholder();
                            call_patches.push((site, file_idx, target));
                        }
                        IrTarget::Book(bid) => {
                            self.emit_load_book_target(bid)?;
                            // jmp rax
                            self.b(0xFF);
                            self.modrm_rr(4, RAX);
                        }
                    }
                    let after_call = self.here();
                    self.patch_rel32(ret_lea, after_call)?;
                    // 5. Restore FP and caller's live slots 1..=min(up, 4)
                    self.sub_imm(R12, (8 * up) as i32);
                    for s in 1..=save_caller {
                        self.ldr_u64(SLOT_REGS[(s - 1) as usize], R12, (8 * s) as i32);
                    }
                    self.store_slot(ret_slot, RAX);
                }
                IrOp::TailCall { target, work, .. } => {
                    self.emit_spend(work)?;
                    match target {
                        IrTarget::Local { .. } => {
                            let site = self.jmp_placeholder();
                            call_patches.push((site, file_idx, target));
                        }
                        IrTarget::Book(bid) => {
                            self.emit_load_book_target(bid)?;
                            // jmp rax
                            self.b(0xFF);
                            self.modrm_rr(4, RAX);
                        }
                    }
                }
                IrOp::Ret { slot, work } => {
                    let r = self.load_slot(slot, RAX);
                    self.mov_rr(RAX, r);
                    self.emit_spend(work)?;
                    // jmp qword ptr [r12 + 0]
                    self.rex(false, 0, 0, R12);
                    self.b(0xFF);
                    self.modrm_mem_disp32(4, R12, 0);
                }
                IrOp::RetOne { row_word, work } => {
                    self.mov_imm64(RAX, row_word as u64);
                    self.emit_spend(work)?;
                    self.rex(false, 0, 0, R12);
                    self.b(0xFF);
                    self.modrm_mem_disp32(4, R12, 0);
                }
                IrOp::Halt { fun_id, side, work } => {
                    self.emit_spend(work)?;
                    self.mov_imm64(RAX, VERDICT_NO_ARM);
                    self.str_u64(RAX, RBX, CTX_OFF_VERDICT as i32);
                    self.mov_imm64(RAX, fun_id as u64);
                    self.str_u64(RAX, RBX, CTX_OFF_HALT_FUN as i32);
                    self.mov_imm64(RAX, side as u64);
                    self.str_u64(RAX, RBX, CTX_OFF_HALT_SIDE as i32);
                    self.mov_imm64(R14, 0);
                    self.jmp_to(self.epilogue_off)?;
                }
            }
        }

        if fun.unboxed_op_idx == fun.ops.len() {
            unboxed_entry = self.here();
        }

        for (site, lbl) in branch_patches {
            let target = *label_offsets
                .get(&lbl)
                .ok_or_else(|| format!("missing x86_64 branch label {lbl}"))?;
            self.patch_rel32(site, target)?;
        }

        Ok((boxed_entry, unboxed_entry))
    }
}

/// Compile a slice of lowered files (`files`) plus their `(book_entry_id, file_idx, fun_idx)`
/// mapping in a single linear pass directly to native `x86_64` machine code.
pub fn compile_x86_64(
    files: &[IrFile],
    book_map: &[(u32, usize, usize)],
) -> Result<X86CompiledUnit, String> {
    compile_x86_64_with_options(files, book_map, host_has_x86_64_pclmulqdq())
}

pub fn compile_x86_64_with_options(
    files: &[IrFile],
    book_map: &[(u32, usize, usize)],
    use_hw_clmul: bool,
) -> Result<X86CompiledUnit, String> {
    let mut asm = X86Asm::new(use_hw_clmul);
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
        asm.patch_rel32(site, dst)?;
    }

    Ok(X86CompiledUnit {
        bytes: asm.buf,
        trampoline_off,
        intrinsic_offs,
        file_entries,
        book_entries,
    })
}
