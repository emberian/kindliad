//! 1-pass `O(|code|)` linear lowering of NanoBend definitions into slot-based IR micro-ops
//! shared by the `aarch64` and `x86_64` native template JIT backends (no inlining).

use crate::check::head_walk;
use crate::types::{Book, CallTarget, LoadedFile, Op, TermKind, TypeNode, TypeTag, VarMark};

/// Target of a compiled jump or call inside a compilation unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrTarget {
    /// Local function `fun_idx` at either boxed (`unboxed = false`) or unboxed (`unboxed = true`) entry.
    Local { fun_idx: u32, unboxed: bool },
    /// Global Book entry `book_id` (always boxed entry).
    Book(u32),
}

/// Linear 1-pass slot-machine IR instructions emitted directly to native machine code.
#[derive(Clone, Debug)]
pub enum IrOp {
    /// Label target for forward branches inside a function.
    Label(u32),
    /// Branch to `else_label` if bit 0 of `slot` equals `branch_on_side` (`0` or `1`).
    MatBranch {
        slot: u32,
        branch_on_side: u8,
        else_label: u32,
    },
    /// Peel 1 sign off `slot` (`val_peel`), and if `check_box` (payload is `Sum`) and row == `UNIT`,
    /// unbox via `ROW2` or cell read.
    MatPeel { slot: u32, check_box: bool },
    /// Read a `U64` value out of its sign-boxed cell into `slot`.
    MatOpenU64 { slot: u32 },
    /// Open pair in `src` into slots `dst_a` and `dst_b`.
    Get { src: u32, dst_a: u32, dst_b: u32 },
    /// Write constant sign-wrapped `$` (`row_word`) into `dst`.
    One { dst: u32, row_word: u32 },
    /// Wrap `slot` under `n` signs (`w`); if `is_u64`, box in a new run cell first.
    Inj {
        slot: u32,
        w: u32,
        n: u32,
        is_u64: bool,
    },
    /// Allocate pair `(lhs, rhs)` in a fresh run cell with sign row `row_word`, store into `lhs`.
    Tup {
        lhs: u32,
        rhs: u32,
        row_word: u32,
    },
    /// Copy/move `src` into `dst`.
    Mov { dst: u32, src: u32 },
    /// Load 64-bit literal `val` into `dst`.
    Lit { dst: u32, val: u64 },
    /// Binary `U64` op `dst = lhs op rhs`.
    OprRR {
        op: Op,
        dst: u32,
        lhs: u32,
        rhs: u32,
    },
    /// Binary `U64` op `dst = lhs op imm`.
    OprRI {
        op: Op,
        dst: u32,
        lhs: u32,
        imm: u64,
    },
    /// Binary `U64` op `dst = imm op rhs`.
    OprIR {
        op: Op,
        dst: u32,
        imm: u64,
        rhs: u32,
    },
    /// Charge `work` interactions from `FL` (or exit `OutOfWork`).
    Pay { work: u64 },
    /// Advance `BP` (`run_born`) by `cells` virtual unboxed spine pairs (`2 * cells` words).
    BumpCells { cells: u32 },
    /// Non-tail call: child frame starts at `up` slots above current `FP`, with `arity` argument
    /// slots already placed at `up + 1 ..= up + arity`; store return value into `ret_slot`.
    Call {
        target: IrTarget,
        up: u32,
        arity: u32,
        ret_slot: u32,
    },
    /// Tail call: pay `work`, reuse current `FP` with `arity` arguments already in `1 ..= arity`,
    /// jump to `target`.
    TailCall {
        target: IrTarget,
        work: u64,
        arity: u32,
    },
    /// Pay `work` and return value in `slot`.
    Ret { slot: u32, work: u64 },
    /// Pay `work` and return constant sign-wrapped `$`.
    RetOne { row_word: u32, work: u64 },
    /// Pay `work` and halt with `Verdict::NoArm`.
    Halt {
        fun_id: u32,
        side: u8,
        work: u64,
    },
}

/// Lowered IR for one function or constant.
#[derive(Clone, Debug)]
pub struct IrFun {
    pub name: String,
    pub fun_id: u32,
    pub is_const: bool,
    pub shape_pairs: u32,
    /// Index in `ops` where the unboxed entry begins (right after shape `Get`s).
    pub unboxed_op_idx: usize,
    pub max_slot: u32,
    /// Exact upper bound on run-heap cells allocated (`Tup` + `Inj`) along any path before hitting
    /// a `Pay` / `Call` / `TailCall` / `Ret` / `RetOne` / `Halt` boundary (`<= 65_536`).
    pub max_unpaid_cells: u32,
    pub ops: Vec<IrOp>,
}

/// Lowered IR for an entire NanoBend file.
#[derive(Clone, Debug)]
pub struct IrFile {
    pub funs: Vec<IrFun>,
}

struct LowerVar {
    mark: VarMark,
    rem_uses: u32,
    slot: u32,
}

#[derive(Clone)]
struct LowerPath {
    todo: Vec<u32>,
    free_slots: Vec<u32>,
    top: u32,
    vars_len: usize,
    itrs: u64,
    way: u32,
}

struct FunLower<'a> {
    book: &'a Book,
    lf: &'a LoadedFile,
    fun_id: u32,
    ops: Vec<IrOp>,
    vars: Vec<LowerVar>,
    next_label: u32,
    max_slot: u32,
}

impl<'a> FunLower<'a> {
    fn body_types(&self) -> &'a [TypeNode] {
        &self.lf.body_types
    }

    #[inline]
    fn note_slot(&mut self, s: u32) {
        if s > self.max_slot {
            self.max_slot = s;
        }
    }

    #[inline]
    fn alloc_label(&mut self) -> u32 {
        let l = self.next_label;
        self.next_label += 1;
        l
    }

    fn alloc_slot(&mut self, p: &mut LowerPath) -> u32 {
        let s = if let Some(c) = p.free_slots.pop() {
            c
        } else {
            let t = p.top;
            p.top += 1;
            t
        };
        self.note_slot(s);
        s
    }

    fn push_free_slot(p: &mut LowerPath, c: u32) {
        if p.way == 0 || c >= p.way || p.free_slots.last().copied().unwrap_or(0) < p.way {
            p.free_slots.push(c);
        }
    }

    fn drop_free_slots_above(p: &mut LowerPath, from: u32, mark_len: usize) {
        while p.free_slots.len() > mark_len && p.free_slots.last().copied().unwrap_or(0) >= from {
            p.free_slots.pop();
        }
    }

    /// Parallel slot-move scheduler (`moves_emit` in `nanobend.c`), moving `src[i] -> from + i`.
    fn emit_parallel_moves(&mut self, from: u32, src: &mut [u32], p: &mut LowerPath) {
        let n = src.len();
        let mut by = vec![n; n];
        for j in 0..n {
            if src[j] >= from && (src[j] - from) < n as u32 && src[j] != from + j as u32 {
                by[(src[j] - from) as usize] = j;
            }
        }
        for i in 0..(2 * n) {
            let mut j = i % n;
            if by[j] < n {
                if i < n {
                    continue;
                }
                let tmp = p.top;
                p.top += 1;
                self.note_slot(tmp);
                self.ops.push(IrOp::Mov {
                    dst: tmp,
                    src: from + j as u32,
                });
                src[by[j]] = tmp;
                by[j] = n;
            }
            while j < n && src[j] != from + j as u32 {
                let d = from + j as u32;
                let s = src[j];
                self.note_slot(d);
                self.note_slot(s);
                self.ops.push(IrOp::Mov { dst: d, src: s });
                src[j] = d;
                if s >= from && (s - from) < n as u32 {
                    j = (s - from) as usize;
                    by[j] = n;
                } else {
                    break;
                }
            }
        }
    }

    fn lower_opr(&mut self, op: Op, a_id: u32, b_id: u32, p: &mut LowerPath) -> u32 {
        let a_kind = &self.lf.terms[a_id as usize].kind;
        let b_kind = &self.lf.terms[b_id as usize].kind;
        let lit = if matches!(b_kind, TermKind::Num { .. }) {
            1
        } else if matches!(a_kind, TermKind::Num { .. }) {
            0
        } else {
            2
        };
        p.itrs += 1 + u64::from(lit < 2);

        let terms_ab = [a_id, b_id];
        let mut slots = [0u32; 2];
        let mut taken = [0u8; 2]; // 0 = shared kept, 1 = consumed non-body, 2 = consumed body temp

        for i in 0..2 {
            let k = &self.lf.terms[terms_ab[i] as usize].kind;
            if i != lit && !matches!(k, TermKind::Var { .. }) {
                slots[i] = self.lower_term(terms_ab[i], p);
                taken[i] = if matches!(k, TermKind::Cal { .. }) {
                    1
                } else {
                    2
                };
            }
        }
        for i in 0..2 {
            if let TermKind::Var { var_idx } = self.lf.terms[terms_ab[i] as usize].kind {
                let v = &mut self.vars[var_idx as usize];
                slots[i] = v.slot;
                let is_last = if v.mark != VarMark::Any {
                    true
                } else {
                    v.rem_uses -= 1;
                    v.rem_uses == 0
                };
                taken[i] = u8::from(is_last);
                if !is_last {
                    p.itrs += 1;
                }
            }
        }

        let pick = usize::from(taken[1] != 0 && (taken[0] == 0 || taken[1] < taken[0]));
        let dst = if op.is_cmp() {
            let t = p.top;
            p.top += 1;
            self.note_slot(t);
            t
        } else if taken[pick] != 0 {
            slots[pick]
        } else {
            self.alloc_slot(p)
        };
        self.note_slot(dst);

        match lit {
            1 => {
                let TermKind::Num { val } = self.lf.terms[b_id as usize].kind else {
                    unreachable!()
                };
                self.ops.push(IrOp::OprRI {
                    op,
                    dst,
                    lhs: slots[0],
                    imm: val,
                });
            }
            0 => {
                let TermKind::Num { val } = self.lf.terms[a_id as usize].kind else {
                    unreachable!()
                };
                self.ops.push(IrOp::OprIR {
                    op,
                    dst,
                    imm: val,
                    rhs: slots[1],
                });
            }
            _ => {
                self.ops.push(IrOp::OprRR {
                    op,
                    dst,
                    lhs: slots[0],
                    rhs: slots[1],
                });
            }
        }

        for i in 0..2 {
            if taken[i] == 2 && slots[i] != dst {
                Self::push_free_slot(p, slots[i]);
            }
        }
        dst
    }

    fn lower_call(
        &mut self,
        target: CallTarget,
        arg: u32,
        p: &mut LowerPath,
        tail: bool,
    ) -> u32 {
        let mark_len = if tail { 0 } else { p.free_slots.len() };
        let up = if tail {
            0
        } else {
            let u = p.top;
            p.top += 1;
            self.note_slot(u);
            u
        };
        let old_way = p.way;
        if p.way == 0 {
            p.way = up;
        }

        let unbox_plan = match target {
            CallTarget::Local(fid) if arg != 0 => {
                let shape = &self.lf.funs[fid as usize].shape;
                if shape.pair_count() > 0 {
                    head_walk(shape, &self.lf.terms, Some(arg))
                } else {
                    None
                }
            }
            _ => None,
        };

        let (ir_target, pair_count, arity, mut src_slots): (IrTarget, usize, u32, Vec<u32>) =
            if let Some((at, of, _pair_slots, pc)) = unbox_plan {
                let ar = (2 * pc + 1) as u32;
                let mut src: Vec<u32> = (0..ar).map(|i| up + 1 + i).collect();
                if self.book.spec_mode == crate::SpecMode::KindeliaC {
                    p.itrs += (pc as u64) + u64::from(!tail);
                }
                // Evaluate all parts in left-to-right order (including the last)
                let last_idx = at.len() - 1;
                for i in 0..last_idx {
                    if at[i] != 0 {
                        src[(at[i] - 1) as usize] = self.lower_term(of[i], p);
                    }
                }
                if p.top <= up + ar {
                    p.top = up + ar + 1;
                    self.note_slot(p.top);
                }
                if at[last_idx] != 0 {
                    src[(at[last_idx] - 1) as usize] = self.lower_term(of[last_idx], p);
                }
                if self.book.spec_mode == crate::SpecMode::Kindliad {
                    p.itrs += (pc as u64) + u64::from(!tail);
                }
                let CallTarget::Local(fid) = target else { unreachable!() };
                (
                    IrTarget::Local {
                        fun_idx: fid,
                        unboxed: true,
                    },
                    pc,
                    ar,
                    src,
                )
            } else {
                if self.book.spec_mode == crate::SpecMode::KindeliaC {
                    p.itrs += u64::from(!tail);
                }
                let ir_t = match target {
                    CallTarget::Local(fid) => IrTarget::Local {
                        fun_idx: fid,
                        unboxed: false,
                    },
                    CallTarget::Book(bid) => IrTarget::Book(bid),
                };
                if arg != 0 {
                    let s = self.lower_term(arg, p);
                    if self.book.spec_mode == crate::SpecMode::Kindliad {
                        p.itrs += u64::from(!tail);
                    }
                    if p.top <= up + 1 {
                        p.top = up + 2;
                        self.note_slot(p.top);
                    }
                    (ir_t, 0, 1, vec![s])
                } else {
                    if self.book.spec_mode == crate::SpecMode::Kindliad {
                        p.itrs += u64::from(!tail);
                    }
                    if p.top <= up + 1 {
                        p.top = up + 2;
                        self.note_slot(p.top);
                    }
                    (ir_t, 0, 0, Vec::new())
                }
            };

        Self::drop_free_slots_above(p, p.way, mark_len);
        p.way = old_way;

        if !src_slots.is_empty() {
            self.emit_parallel_moves(up + 1, &mut src_slots, p);
        }
        self.note_slot(up + arity);

        if tail {
            if self.book.spec_mode == crate::SpecMode::Kindliad && pair_count > 0 {
                if p.itrs > 0 {
                    self.ops.push(IrOp::Pay { work: p.itrs });
                    p.itrs = 0;
                }
                self.ops.push(IrOp::BumpCells {
                    cells: pair_count as u32,
                });
            }
            self.ops.push(IrOp::TailCall {
                target: ir_target,
                work: p.itrs,
                arity,
            });
            p.itrs = 0;
            1
        } else {
            if p.itrs > 0 {
                self.ops.push(IrOp::Pay { work: p.itrs });
                p.itrs = 0;
            }
            if self.book.spec_mode == crate::SpecMode::Kindliad && pair_count > 0 {
                self.ops.push(IrOp::BumpCells {
                    cells: pair_count as u32,
                });
            }
            let ret_slot = up + 1;
            self.note_slot(ret_slot);
            self.ops.push(IrOp::Call {
                target: ir_target,
                up,
                arity,
                ret_slot,
            });
            // Reclaim slots above ret_slot cleanly
            p.top = ret_slot + 1;
            ret_slot
        }
    }

    fn lower_term(&mut self, t: u32, p: &mut LowerPath) -> u32 {
        let mut m_id = t;
        let mut w = 0u32;
        let mut n = 0u32;
        while n < 16 {
            if let TermKind::Inj { side, inner } = self.lf.terms[m_id as usize].kind {
                w |= (side as u32) << n;
                n += 1;
                m_id = inner;
            } else {
                break;
            }
        }
        p.itrs += n as u64;
        let m_ty = self.lf.terms[m_id as usize].ty;
        let s = match self.lf.terms[m_id as usize].kind {
            TermKind::One => {
                let dst = p.top;
                p.top += 1;
                self.note_slot(dst);
                self.ops.push(IrOp::One {
                    dst,
                    row_word: w | (1u32 << n),
                });
                return dst;
            }
            TermKind::Tup { a, b } => {
                p.itrs += 1;
                let sa = self.lower_term(a, p);
                let sb = self.lower_term(b, p);
                self.ops.push(IrOp::Tup {
                    lhs: sa,
                    rhs: sb,
                    row_word: w | (1u32 << n),
                });
                return sa;
            }
            TermKind::Var { var_idx } => {
                let v = &mut self.vars[var_idx as usize];
                let vs = v.slot;
                if v.mark == VarMark::Any {
                    v.rem_uses -= 1;
                    if v.rem_uses > 0 {
                        p.itrs += 1;
                        let dst = p.top;
                        p.top += 1;
                        self.note_slot(dst);
                        self.ops.push(IrOp::Mov { dst, src: vs });
                        dst
                    } else {
                        vs
                    }
                } else {
                    vs
                }
            }
            TermKind::Inj { .. } => self.lower_term(m_id, p),
            TermKind::Num { val } => {
                p.itrs += 1;
                let dst = self.alloc_slot(p);
                self.ops.push(IrOp::Lit { dst, val });
                dst
            }
            TermKind::Opr { op, a, b } => self.lower_opr(op, a, b, p),
            TermKind::Cal { target, arg } => self.lower_call(target, arg, p, false),
            _ => unreachable!(),
        };
        if n > 0 {
            let is_u64 = self.book.get_type(m_ty, self.body_types()).tag == TypeTag::U64;
            self.ops.push(IrOp::Inj {
                slot: s,
                w,
                n,
                is_u64,
            });
        }
        s
    }

    fn lower_tree(&mut self, mut t: u32, mut p: LowerPath) {
        loop {
            let term_kind = self.lf.terms[t as usize].kind.clone();
            match term_kind {
                TermKind::Lam { mark, body, .. } => {
                    let s = p.todo.pop().unwrap();
                    p.itrs += 1;
                    if mark == VarMark::Erase {
                        let mut left = 1usize;
                        let mut cur_s = s;
                        while left > 0 {
                            left -= 1;
                            if cur_s == 0 {
                                left += 2;
                            }
                            if left > 0 {
                                cur_s = p.todo.pop().unwrap();
                            }
                        }
                    }
                    self.vars.truncate(p.vars_len);
                    self.vars.push(LowerVar {
                        mark,
                        rem_uses: 0,
                        slot: s,
                    });
                    p.vars_len += 1;
                    t = body;
                }
                TermKind::Uni { body } => {
                    let _ = p.todo.pop().unwrap();
                    p.itrs += 1;
                    t = body;
                }
                TermKind::Get { body } => {
                    let s = p.todo.pop().unwrap();
                    p.itrs += 1;
                    if s != 0 {
                        let sa = p.top;
                        let sb = p.top + 1;
                        p.top += 2;
                        self.note_slot(sb);
                        self.ops.push(IrOp::Get {
                            src: s,
                            dst_a: sa,
                            dst_b: sb,
                        });
                        p.todo.push(sb);
                        p.todo.push(sa);
                        p.free_slots.push(s);
                    }
                    t = body;
                }
                TermKind::Mat { neg, pos } => {
                    let s = p.todo.pop().unwrap();
                    p.itrs += 1;
                    let arm_pos_label = self.alloc_label();
                    // Branch on side == 1 to `arm_pos_label`, fall through to `-:` arm
                    self.ops.push(IrOp::MatBranch {
                        slot: s,
                        branch_on_side: 1,
                        else_label: arm_pos_label,
                    });
                    let arms = [(0u8, neg), (1u8, pos)];
                    for (idx, &(side, arm)) in arms.iter().enumerate() {
                        if idx == 1 {
                            self.ops.push(IrOp::Label(arm_pos_label));
                        }
                        if arm == 0 {
                            self.ops.push(IrOp::Halt {
                                fun_id: self.fun_id,
                                side,
                                work: p.itrs,
                            });
                            continue;
                        }
                        let mut p_arm = p.clone();
                        p_arm.todo.push(s);
                        let arm_term = &self.lf.terms[arm as usize];
                        let is_erase = matches!(
                            arm_term.kind,
                            TermKind::Lam {
                                mark: VarMark::Erase,
                                ..
                            }
                        );
                        if !is_erase {
                            let ty_tag = self.book.get_type(arm_term.ty, self.body_types()).tag;
                            if ty_tag == TypeTag::U64 {
                                self.ops.push(IrOp::MatOpenU64 { slot: s });
                            } else if matches!(
                                arm_term.kind,
                                TermKind::Lam { .. } | TermKind::Mat { .. }
                            ) {
                                self.ops.push(IrOp::MatPeel {
                                    slot: s,
                                    check_box: ty_tag == TypeTag::Sum,
                                });
                            }
                        }
                        self.lower_tree(arm, p_arm);
                    }
                    return;
                }
                _ => break,
            }
        }

        // Body expression: initialize `λ+x.` remaining use counts
        self.vars.truncate(p.vars_len);
        for &(var_idx, uses) in &self.lf.body_uses[t as usize] {
            self.vars[var_idx as usize].rem_uses = uses;
        }

        match self.lf.terms[t as usize].kind {
            TermKind::Cal { target, arg } => {
                self.lower_call(target, arg, &mut p, true);
            }
            _ => {
                let before_len = self.ops.len();
                let s = self.lower_term(t, &mut p);
                if self.ops.len() > before_len {
                    if let Some(IrOp::One { dst, row_word }) = self.ops.last() {
                        if *dst == s {
                            let rw = *row_word;
                            self.ops.pop();
                            self.ops.push(IrOp::RetOne {
                                row_word: rw,
                                work: p.itrs,
                            });
                            return;
                        }
                    }
                }
                self.ops.push(IrOp::Ret {
                    slot: s,
                    work: p.itrs,
                });
            }
        }
    }
}

/// Lower an entire `LoadedFile` into 1-pass linear IR (`O(|code|)`).
pub fn lower_file(book: &Book, lf: &LoadedFile, fun_id_base: u32) -> IrFile {
    let mut funs = Vec::with_capacity(lf.funs.len());
    for (idx, fdef) in lf.funs.iter().enumerate() {
        let (at, _of, pair_slots, pair_count) = head_walk(&fdef.shape, &lf.terms, None).unwrap();
        let n = 2 * pair_count;
        let mut fl = FunLower {
            book,
            lf,
            fun_id: fun_id_base + idx as u32,
            ops: Vec::new(),
            vars: Vec::new(),
            next_label: 0,
            max_slot: (n + 1) as u32,
        };
        // Boxed entry: open all pairs of the function's shape in preorder!
        for (k, &pslot) in pair_slots.iter().enumerate() {
            let da = (2 * k + 2) as u32;
            let db = (2 * k + 3) as u32;
            fl.note_slot(db);
            fl.ops.push(IrOp::Get {
                src: pslot,
                dst_a: da,
                dst_b: db,
            });
        }
        let unboxed_op_idx = fl.ops.len();

        let mut free_slots = Vec::new();
        for &ps in pair_slots.iter().rev() {
            free_slots.push(ps);
        }
        let todo: Vec<u32> = if fdef.arg_type == 0 {
            Vec::new()
        } else {
            at.into_iter().rev().collect()
        };
        let path = LowerPath {
            todo,
            free_slots,
            top: (n + 2) as u32,
            vars_len: 0,
            itrs: 0,
            way: 0,
        };
        fl.lower_tree(fdef.tree, path);

        // Linear-time verification of:
        // 1. `max_unpaid_cells <= 65_536`: `lower_tree` is a loop-free DAG whose leaf arms emit
        //    straight-line expression ops ending in `Pay`/`Call`/`TailCall`/`Ret`/`RetOne`/`Halt`,
        //    and each `Tup` or `Inj` (`n <= 16`) allocates at most 1 run cell before a `Pay`.
        // 2. `max_slot <= 2 * lf.terms.len() + 8`: substantiates D2's slot-per-work stack bound.
        let mut cur_unpaid: u32 = 0;
        let mut max_unpaid_cells: u32 = 0;
        let mut max_alloc_ops: usize = 0;
        for op in &fl.ops {
            match op {
                IrOp::Tup { .. } | IrOp::Inj { .. } => {
                    max_alloc_ops += 1;
                    cur_unpaid = cur_unpaid.saturating_add(1);
                    if cur_unpaid > max_unpaid_cells {
                        max_unpaid_cells = cur_unpaid;
                    }
                }
                IrOp::BumpCells { cells } => {
                    max_alloc_ops += *cells as usize;
                    cur_unpaid = cur_unpaid.saturating_add(*cells);
                    if cur_unpaid > max_unpaid_cells {
                        max_unpaid_cells = cur_unpaid;
                    }
                }
                IrOp::Pay { .. }
                | IrOp::Call { .. }
                | IrOp::TailCall { .. }
                | IrOp::Ret { .. }
                | IrOp::RetOne { .. }
                | IrOp::Halt { .. } => {
                    cur_unpaid = 0;
                }
                _ => {}
            }
        }
        assert!(
            max_alloc_ops <= 65_536 && max_unpaid_cells <= 65_536,
            "lower_file unpaid cell bound exceeded: max_alloc_ops={max_alloc_ops}, max_unpaid_cells={max_unpaid_cells}"
        );
        debug_assert!(
            fl.max_slot as usize <= 2 * lf.terms.len() + 8,
            "lower_file slot bound exceeded: max_slot={}, terms={}",
            fl.max_slot,
            lf.terms.len()
        );

        funs.push(IrFun {
            name: fdef.name.clone(),
            fun_id: fun_id_base + idx as u32,
            is_const: fdef.arg_type == 0,
            shape_pairs: pair_count as u32,
            unboxed_op_idx,
            max_slot: fl.max_slot,
            max_unpaid_cells,
            ops: fl.ops,
        });
    }
    IrFile { funs }
}
