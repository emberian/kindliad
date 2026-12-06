//! 1-pass `O(|code|)` linear lowering of NanoBend definitions into slot-based IR micro-ops
//! shared by the `aarch64` and `x86_64` native template JIT backends, with reach-metered
//! tail-dispatcher + single-expression helper specialization and fused `CmpBranch` emission.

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
    /// Fused comparison + branch: jump to `target_label` if `(lhs op rhs) == branch_on_true`.
    CmpBranchRR {
        op: Op,
        lhs: u32,
        rhs: u32,
        branch_on_true: bool,
        target_label: u32,
    },
    /// Fused comparison + branch with right immediate: jump to `target_label` if `(lhs op imm) == branch_on_true`.
    CmpBranchRI {
        op: Op,
        lhs: u32,
        imm: u64,
        branch_on_true: bool,
        target_label: u32,
    },
    /// Fused comparison + branch with left immediate: jump to `target_label` if `(imm op rhs) == branch_on_true`.
    CmpBranchIR {
        op: Op,
        imm: u64,
        rhs: u32,
        branch_on_true: bool,
        target_label: u32,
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
    seen_first: bool,
    slot: u32,
}

#[derive(Clone)]
struct LowerPath {
    todo: Vec<u32>,
    free_slots: Vec<u32>,
    top: u32,
    vars_base: usize,
    vars_len: usize,
    itrs: u64,
    caller_itrs: u64,
    caller_bump_cells: u32,
    expr_bump_cells: u32,
    inline_stack: [u32; 4],
    inline_depth: u8,
    fun_id: u32,
    way: u32,
}

impl LowerPath {
    #[inline]
    fn has_active_fid(&self, fid: u32) -> bool {
        let len = (self.inline_depth as usize) + 1;
        self.inline_stack[..len].contains(&fid)
    }
}

/// Count AST nodes in `root` up to `limit`, detecting `TermKind::Mat` and `TermKind::Cal`.
fn count_terms_info(lf: &LoadedFile, root: u32, limit: usize) -> Option<(usize, bool, bool)> {
    let mut stack = Vec::with_capacity(16);
    if root != 0 {
        stack.push(root);
    }
    let mut count = 0usize;
    let mut has_mat = false;
    let mut has_cal = false;
    while let Some(t) = stack.pop() {
        count += 1;
        if count > limit {
            return None;
        }
        match lf.terms[t as usize].kind {
            TermKind::Var { .. } | TermKind::One | TermKind::Num { .. } => {}
            TermKind::Inj { inner, .. } => stack.push(inner),
            TermKind::Tup { a, b } | TermKind::Opr { a, b, .. } => {
                stack.push(b);
                stack.push(a);
            }
            TermKind::Cal { arg, .. } => {
                has_cal = true;
                if arg != 0 {
                    stack.push(arg);
                }
            }
            TermKind::Lam { body, .. } | TermKind::Uni { body } | TermKind::Get { body } => {
                stack.push(body);
            }
            TermKind::Mat { neg, pos } => {
                has_mat = true;
                if pos != 0 {
                    stack.push(pos);
                }
                if neg != 0 {
                    stack.push(neg);
                }
            }
        }
    }
    Some((count, has_mat, has_cal))
}

/// Check if `fdef.tree` only destructures unboxed `0` shape pairs, `Lam`, and `Uni` (zero `Mat`,
/// zero heap-reading `Get`), returning `Some(body_term_id)` if so.
fn single_expr_unboxed_body(lf: &LoadedFile, fdef_idx: usize) -> Option<u32> {
    let fdef = &lf.funs[fdef_idx];
    if fdef.arg_type == 0 {
        return None;
    }
    let (at, _, _, _) = head_walk(&fdef.shape, &lf.terms, None)?;
    let mut todo_is_val: Vec<bool> = at.into_iter().rev().map(|c| c != 0).collect();
    let mut t = fdef.tree;
    loop {
        match lf.terms[t as usize].kind {
            TermKind::Lam { mark, body, .. } => {
                let is_val = todo_is_val.pop()?;
                if mark == VarMark::Erase {
                    let mut left = 1usize;
                    let mut cur = is_val;
                    while left > 0 {
                        left -= 1;
                        if !cur {
                            left += 2;
                        }
                        if left > 0 {
                            cur = todo_is_val.pop()?;
                        }
                    }
                }
                t = body;
            }
            TermKind::Uni { body } => {
                let _ = todo_is_val.pop()?;
                t = body;
            }
            TermKind::Get { body } => {
                let is_val = todo_is_val.pop()?;
                if is_val {
                    return None;
                }
                t = body;
            }
            TermKind::Mat { .. } => return None,
            _ => break,
        }
    }
    if todo_is_val.is_empty() {
        Some(t)
    } else {
        None
    }
}

/// Bounded `O(1)` check for whether an arm contains a call (`TermKind::Cal`) within `limit` nodes.
fn arm_has_call(lf: &LoadedFile, arm: u32, limit: usize) -> bool {
    if arm == 0 {
        return false;
    }
    let mut stack = Vec::with_capacity(16);
    stack.push(arm);
    let mut visited = 0usize;
    while let Some(t) = stack.pop() {
        visited += 1;
        if visited > limit {
            return false;
        }
        match lf.terms[t as usize].kind {
            TermKind::Cal { .. } => return true,
            TermKind::Var { .. } | TermKind::One | TermKind::Num { .. } => {}
            TermKind::Inj { inner, .. } => stack.push(inner),
            TermKind::Tup { a, b } | TermKind::Opr { a, b, .. } => {
                stack.push(b);
                stack.push(a);
            }
            TermKind::Lam { body, .. } | TermKind::Uni { body } | TermKind::Get { body } => {
                stack.push(body);
            }
            TermKind::Mat { neg, pos } => {
                if pos != 0 {
                    stack.push(pos);
                }
                if neg != 0 {
                    stack.push(neg);
                }
            }
        }
    }
    false
}

#[inline]
fn arm_discards_matched_slot(lf: &LoadedFile, arm: u32) -> bool {
    arm == 0
        || matches!(
            lf.terms[arm as usize].kind,
            TermKind::Uni { .. }
                | TermKind::Lam {
                    mark: VarMark::Erase,
                    ..
                }
        )
}

struct FunLower<'a> {
    book: &'a Book,
    lf: &'a LoadedFile,
    fun_id_base: u32,
    dispatcher_costs: &'a [Option<usize>],
    single_expr_helpers: &'a [Option<(usize, u32)>],
    inline_ops_rem: &'a mut usize,
    inlined_terms: usize,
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
        let is_kindliad = self.book.spec_mode == crate::SpecMode::Kindliad;
        let a_kind = self.lf.terms[a_id as usize].kind.clone();
        let b_kind = self.lf.terms[b_id as usize].kind.clone();
        let lit = if matches!(b_kind, TermKind::Num { .. }) {
            1
        } else if matches!(a_kind, TermKind::Num { .. }) {
            0
        } else {
            2
        };

        let terms_ab = [a_id, b_id];
        let mut slots = [0u32; 2];
        let mut taken = [0u8; 2]; // 0 = shared kept, 1 = consumed non-body, 2 = consumed body temp

        if is_kindliad {
            match lit {
                1 => {
                    if let TermKind::Var { var_idx } = a_kind {
                        let v = &mut self.vars[p.vars_base + var_idx as usize];
                        slots[0] = v.slot;
                        let is_last = if v.mark != VarMark::Any {
                            true
                        } else {
                            if !v.seen_first {
                                v.seen_first = true;
                            } else {
                                p.itrs += 1;
                            }
                            v.rem_uses -= 1;
                            v.rem_uses == 0
                        };
                        taken[0] = u8::from(is_last);
                    } else {
                        slots[0] = self.lower_term(a_id, p);
                        taken[0] = if matches!(a_kind, TermKind::Cal { .. }) {
                            1
                        } else {
                            2
                        };
                    }
                    // Charge right-hand Num literal (+1) and operator (+1) AFTER `a` finishes
                    p.itrs += 2;
                }
                0 => {
                    // Charge left-hand Num literal (+1) BEFORE evaluating `b`
                    p.itrs += 1;
                    if let TermKind::Var { var_idx } = b_kind {
                        let v = &mut self.vars[p.vars_base + var_idx as usize];
                        slots[1] = v.slot;
                        let is_last = if v.mark != VarMark::Any {
                            true
                        } else {
                            if !v.seen_first {
                                v.seen_first = true;
                            } else {
                                p.itrs += 1;
                            }
                            v.rem_uses -= 1;
                            v.rem_uses == 0
                        };
                        taken[1] = u8::from(is_last);
                    } else {
                        slots[1] = self.lower_term(b_id, p);
                        taken[1] = if matches!(b_kind, TermKind::Cal { .. }) {
                            1
                        } else {
                            2
                        };
                    }
                    // Charge operator (+1) AFTER `b` finishes
                    p.itrs += 1;
                }
                _ => {
                    let deferred_a_var = if let TermKind::Var { var_idx } = a_kind {
                        let v = &mut self.vars[p.vars_base + var_idx as usize];
                        slots[0] = v.slot;
                        if v.mark == VarMark::Any {
                            if !v.seen_first {
                                v.seen_first = true;
                            } else {
                                p.itrs += 1;
                            }
                        }
                        Some(var_idx)
                    } else {
                        slots[0] = self.lower_term(a_id, p);
                        taken[0] = if matches!(a_kind, TermKind::Cal { .. }) {
                            1
                        } else {
                            2
                        };
                        None
                    };

                    if let TermKind::Var { var_idx } = b_kind {
                        let v = &mut self.vars[p.vars_base + var_idx as usize];
                        slots[1] = v.slot;
                        let is_last = if v.mark != VarMark::Any {
                            true
                        } else {
                            if !v.seen_first {
                                v.seen_first = true;
                            } else {
                                p.itrs += 1;
                            }
                            v.rem_uses -= 1;
                            v.rem_uses == 0
                        };
                        taken[1] = u8::from(is_last);
                    } else {
                        slots[1] = self.lower_term(b_id, p);
                        taken[1] = if matches!(b_kind, TermKind::Cal { .. }) {
                            1
                        } else {
                            2
                        };
                    }

                    if let Some(va) = deferred_a_var {
                        let v = &mut self.vars[p.vars_base + va as usize];
                        let is_last = if v.mark != VarMark::Any {
                            true
                        } else {
                            v.rem_uses -= 1;
                            v.rem_uses == 0
                        };
                        taken[0] = u8::from(is_last);
                    }
                    // Charge operator (+1) AFTER both `a` and `b` finish
                    p.itrs += 1;
                }
            }
        } else {
            p.itrs += 1 + u64::from(lit < 2);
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
                    let v = &mut self.vars[p.vars_base + var_idx as usize];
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

    #[inline]
    fn can_spend_inline(&self, cost: usize) -> bool {
        *self.inline_ops_rem >= cost && self.inlined_terms + cost <= 16_384
    }

    #[inline]
    fn spend_inline(&mut self, cost: usize) {
        *self.inline_ops_rem -= cost;
        self.inlined_terms += cost;
    }

    #[inline]
    fn flush_caller_boundary(&mut self, p: &mut LowerPath) {
        if p.caller_itrs > 0 {
            self.ops.push(IrOp::Pay {
                work: p.caller_itrs,
            });
            p.caller_itrs = 0;
        }
        if p.caller_bump_cells > 0 {
            self.ops.push(IrOp::BumpCells {
                cells: p.caller_bump_cells,
            });
            p.caller_bump_cells = 0;
        }
    }

    #[inline]
    fn flush_expr_bump(&mut self, p: &mut LowerPath) {
        if p.expr_bump_cells > 0 {
            self.ops.push(IrOp::BumpCells {
                cells: p.expr_bump_cells,
            });
            p.expr_bump_cells = 0;
        }
    }

    fn is_pure_expr(&self, t: u32, max_depth: u32, allow_helper_call: bool) -> bool {
        if max_depth == 0 {
            return false;
        }
        let mut n = 0u32;
        let mut m_id = t;
        while n < 16 {
            if let TermKind::Inj { inner, .. } = self.lf.terms[m_id as usize].kind {
                n += 1;
                m_id = inner;
            } else {
                break;
            }
        }
        if n > 0 {
            return matches!(self.lf.terms[m_id as usize].kind, TermKind::One);
        }
        match self.lf.terms[t as usize].kind {
            TermKind::Var { .. } | TermKind::One | TermKind::Num { .. } => true,
            TermKind::Opr { a, b, .. } => {
                self.is_pure_expr(a, max_depth - 1, allow_helper_call)
                    && self.is_pure_expr(b, max_depth - 1, allow_helper_call)
            }
            TermKind::Cal {
                target: CallTarget::Local(fid),
                arg,
            } if allow_helper_call && arg != 0 && self.can_spend_inline(2048) => {
                let Some((_, body_t)) = self.single_expr_helpers[fid as usize] else {
                    return false;
                };
                if !self.is_pure_expr(body_t, max_depth - 1, false) {
                    return false;
                }
                let shape = &self.lf.funs[fid as usize].shape;
                let Some((at, of, _, _)) = head_walk(shape, &self.lf.terms, Some(arg)) else {
                    return false;
                };
                at.iter().zip(of.iter()).all(|(&slot, &part)| {
                    slot == 0 || self.is_pure_expr(part, max_depth - 1, allow_helper_call)
                })
            }
            _ => false,
        }
    }

    fn is_pure_arm_body(&self, t: u32, p: &LowerPath) -> bool {
        let allow_helper = p.inline_depth < 3;
        if let TermKind::Cal { target, arg } = self.lf.terms[t as usize].kind {
            if arg == 0 {
                return true;
            }
            if let CallTarget::Local(fid) = target {
                let shape = &self.lf.funs[fid as usize].shape;
                if shape.pair_count() > 0 {
                    if let Some((at, of, _, _)) = head_walk(shape, &self.lf.terms, Some(arg)) {
                        return at.iter().zip(of.iter()).all(|(&slot, &part)| {
                            slot == 0 || self.is_pure_expr(part, 16, allow_helper)
                        });
                    }
                }
            }
            self.is_pure_expr(arg, 16, allow_helper)
        } else {
            self.is_pure_expr(t, 16, allow_helper)
        }
    }

    /// Try to fuse a dead-slot `Opr{RR,RI,IR}` (`Op::Eql | Op::Lth`, `dst == s`) near the end of
    /// `self.ops` directly with `MatBranch { slot: s, branch_on_side, else_label }` in `O(1)`.
    fn try_fuse_cmp_branch(
        &mut self,
        s: u32,
        branch_on_side: u8,
        target_label: u32,
        p: &LowerPath,
    ) -> bool {
        if s == 0 || self.ops.is_empty() {
            return false;
        }
        let len = self.ops.len();
        let min_k = len.saturating_sub(4);
        let mut found_k = None;
        for k in (min_k..len).rev() {
            match self.ops[k] {
                IrOp::OprRR { op, dst, .. }
                | IrOp::OprRI { op, dst, .. }
                | IrOp::OprIR { op, dst, .. }
                    if op.is_cmp() && dst == s =>
                {
                    found_k = Some(k);
                    break;
                }
                IrOp::Lit { dst, .. } | IrOp::One { dst, .. } if dst != s => {}
                IrOp::Mov { dst, src } if dst != s && src != s => {}
                IrOp::OprRR { dst, lhs, rhs, .. } if dst != s && lhs != s && rhs != s => {}
                IrOp::OprRI { dst, lhs, .. } if dst != s && lhs != s => {}
                IrOp::OprIR { dst, rhs, .. } if dst != s && rhs != s => {}
                _ => break,
            }
        }
        let Some(k) = found_k else {
            return false;
        };
        if p.todo.contains(&s)
            || self.vars[p.vars_base..p.vars_len]
                .iter()
                .any(|v| v.mark != VarMark::Erase && v.slot == s)
        {
            return false;
        }
        let (in_a, in_b) = match self.ops[k] {
            IrOp::OprRR { lhs, rhs, .. } => (Some(lhs), Some(rhs)),
            IrOp::OprRI { lhs, .. } => (Some(lhs), None),
            IrOp::OprIR { rhs, .. } => (None, Some(rhs)),
            _ => unreachable!(),
        };
        for op_after in &self.ops[k + 1..len] {
            let written = match *op_after {
                IrOp::Lit { dst, .. }
                | IrOp::One { dst, .. }
                | IrOp::Mov { dst, .. }
                | IrOp::OprRR { dst, .. }
                | IrOp::OprRI { dst, .. }
                | IrOp::OprIR { dst, .. } => dst,
                _ => return false,
            };
            if Some(written) == in_a || Some(written) == in_b {
                return false;
            }
        }
        let branch_on_true = branch_on_side != 0;
        let fused = match self.ops.remove(k) {
            IrOp::OprRR { op, lhs, rhs, .. } => IrOp::CmpBranchRR {
                op,
                lhs,
                rhs,
                branch_on_true,
                target_label,
            },
            IrOp::OprRI { op, lhs, imm, .. } => IrOp::CmpBranchRI {
                op,
                lhs,
                imm,
                branch_on_true,
                target_label,
            },
            IrOp::OprIR { op, imm, rhs, .. } => IrOp::CmpBranchIR {
                op,
                imm,
                rhs,
                branch_on_true,
                target_label,
            },
            _ => unreachable!(),
        };
        self.ops.push(fused);
        true
    }

    fn lower_call(
        &mut self,
        target: CallTarget,
        arg: u32,
        p: &mut LowerPath,
        tail: bool,
    ) -> u32 {
        // Reach-metered local specialization (Gap 26 safe: `O(reach_work)` per-file cap, DAG depth <= 3):
        if p.inline_depth < 3 && arg != 0 {
            if let CallTarget::Local(fid) = target {
                if !p.has_active_fid(fid) {
                    if tail {
                        let tail_cost = self.dispatcher_costs[fid as usize]
                            .or_else(|| self.single_expr_helpers[fid as usize].map(|(c, _)| c));
                        if let Some(cost) = tail_cost {
                            if self.can_spend_inline(cost) {
                                let shape = &self.lf.funs[fid as usize].shape;
                                if let Some((at, of, _pair_slots, pc)) =
                                    head_walk(shape, &self.lf.terms, Some(arg))
                                {
                                    self.spend_inline(cost);
                                    if self.book.spec_mode == crate::SpecMode::KindeliaC {
                                        p.itrs += pc as u64;
                                    }
                                    let mut leaf_slots = vec![0u32; at.len()];
                                    for i in 0..at.len() {
                                        if at[i] != 0 {
                                            leaf_slots[i] = self.lower_term(of[i], p);
                                        }
                                    }
                                    if self.book.spec_mode == crate::SpecMode::Kindliad {
                                        p.itrs += pc as u64;
                                    }
                                    let mut next_todo = Vec::with_capacity(at.len());
                                    for i in (0..at.len()).rev() {
                                        if at[i] == 0 {
                                            next_todo.push(0);
                                        } else {
                                            next_todo.push(leaf_slots[i]);
                                        }
                                    }
                                    let add_bump =
                                        if self.book.spec_mode == crate::SpecMode::Kindliad {
                                            pc as u32
                                        } else {
                                            0
                                        };
                                    let new_depth = p.inline_depth + 1;
                                    let mut next_stack = p.inline_stack;
                                    next_stack[new_depth as usize] = fid;
                                    let p_inlined = LowerPath {
                                        todo: next_todo,
                                        free_slots: p.free_slots.clone(),
                                        top: p.top,
                                        vars_base: p.vars_len,
                                        vars_len: p.vars_len,
                                        itrs: 0,
                                        caller_itrs: p.itrs,
                                        caller_bump_cells: p.caller_bump_cells
                                            + p.expr_bump_cells
                                            + add_bump,
                                        expr_bump_cells: 0,
                                        inline_stack: next_stack,
                                        inline_depth: new_depth,
                                        fun_id: self.fun_id_base + fid,
                                        way: 0,
                                    };
                                    p.itrs = 0;
                                    p.caller_bump_cells = 0;
                                    p.expr_bump_cells = 0;
                                    self.lower_tree(self.lf.funs[fid as usize].tree, p_inlined);
                                    return 1;
                                }
                            }
                        }
                    } else if let Some((cost, body_t)) = self.single_expr_helpers[fid as usize] {
                        if self.can_spend_inline(cost) {
                            let shape = &self.lf.funs[fid as usize].shape;
                            if let Some((at, of, _pair_slots, pc)) =
                                head_walk(shape, &self.lf.terms, Some(arg))
                            {
                                self.spend_inline(cost);
                                if self.book.spec_mode == crate::SpecMode::KindeliaC {
                                    p.itrs += (pc as u64) + 1;
                                }
                                let mut leaf_slots = vec![0u32; at.len()];
                                for i in 0..at.len() {
                                    if at[i] != 0 {
                                        leaf_slots[i] = self.lower_term(of[i], p);
                                    }
                                }
                                if self.book.spec_mode == crate::SpecMode::Kindliad {
                                    p.itrs += (pc as u64) + 1;
                                }
                                let add_bump =
                                    if self.book.spec_mode == crate::SpecMode::Kindliad {
                                        pc as u32
                                    } else {
                                        0
                                    };
                                if self.is_pure_expr(body_t, 16, false) {
                                    p.expr_bump_cells += add_bump;
                                } else {
                                    if p.itrs > 0 {
                                        self.ops.push(IrOp::Pay { work: p.itrs });
                                        p.itrs = 0;
                                    }
                                    let bump = p.expr_bump_cells + add_bump;
                                    p.expr_bump_cells = 0;
                                    if bump > 0 {
                                        self.ops.push(IrOp::BumpCells { cells: bump });
                                    }
                                }
                                let mut sub_todo = Vec::with_capacity(at.len());
                                for i in (0..at.len()).rev() {
                                    if at[i] == 0 {
                                        sub_todo.push(0);
                                    } else {
                                        sub_todo.push(leaf_slots[i]);
                                    }
                                }
                                let saved_vars_base = p.vars_base;
                                let saved_vars_len = p.vars_len;
                                let saved_depth = p.inline_depth;
                                let saved_stack = p.inline_stack;
                                p.vars_base = saved_vars_len;
                                p.inline_depth += 1;
                                p.inline_stack[p.inline_depth as usize] = fid;

                                let mut cur = self.lf.funs[fid as usize].tree;
                                loop {
                                    match self.lf.terms[cur as usize].kind {
                                        TermKind::Lam { mark, body, .. } => {
                                            let s = sub_todo.pop().unwrap();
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
                                                        cur_s = sub_todo.pop().unwrap();
                                                    }
                                                }
                                            }
                                            self.vars.truncate(p.vars_len);
                                            self.vars.push(LowerVar {
                                                mark,
                                                rem_uses: 0,
                                                seen_first: false,
                                                slot: s,
                                            });
                                            p.vars_len += 1;
                                            cur = body;
                                        }
                                        TermKind::Uni { body } => {
                                            let _ = sub_todo.pop().unwrap();
                                            p.itrs += 1;
                                            cur = body;
                                        }
                                        TermKind::Get { body } => {
                                            let s = sub_todo.pop().unwrap();
                                            debug_assert_eq!(s, 0);
                                            p.itrs += 1;
                                            cur = body;
                                        }
                                        _ => {
                                            debug_assert_eq!(cur, body_t);
                                            break;
                                        }
                                    }
                                }
                                self.vars.truncate(p.vars_len);
                                for v in &mut self.vars[p.vars_base..p.vars_len] {
                                    v.rem_uses = 0;
                                    v.seen_first = false;
                                }
                                for &(var_idx, uses) in &self.lf.body_uses[body_t as usize] {
                                    self.vars[p.vars_base + var_idx as usize].rem_uses = uses;
                                }
                                let ret_s = self.lower_term(body_t, p);

                                p.vars_base = saved_vars_base;
                                p.vars_len = saved_vars_len;
                                p.inline_depth = saved_depth;
                                p.inline_stack = saved_stack;
                                self.vars.truncate(saved_vars_len);
                                return ret_s;
                            }
                        }
                    }
                }
            }
        }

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
            if pair_count > 0 && self.ops.len() >= 3 {
                self.try_eliminate_tail_temp_mov(arity);
            }
            debug_assert_eq!(p.caller_itrs, 0);
            let total_bump = p.caller_bump_cells
                + p.expr_bump_cells
                + if self.book.spec_mode == crate::SpecMode::Kindliad {
                    pair_count as u32
                } else {
                    0
                };
            p.caller_bump_cells = 0;
            p.expr_bump_cells = 0;
            if total_bump > 0 {
                if p.itrs > 0 {
                    self.ops.push(IrOp::Pay { work: p.itrs });
                    p.itrs = 0;
                }
                self.ops.push(IrOp::BumpCells { cells: total_bump });
            }
            self.ops.push(IrOp::TailCall {
                target: ir_target,
                work: p.itrs,
                arity,
            });
            p.itrs = 0;
            1
        } else {
            let total_pay = p.caller_itrs + p.itrs;
            p.caller_itrs = 0;
            p.itrs = 0;
            if total_pay > 0 {
                self.ops.push(IrOp::Pay { work: total_pay });
            }
            let total_bump = p.caller_bump_cells
                + p.expr_bump_cells
                + if self.book.spec_mode == crate::SpecMode::Kindliad {
                    pair_count as u32
                } else {
                    0
                };
            p.caller_bump_cells = 0;
            p.expr_bump_cells = 0;
            if total_bump > 0 {
                self.ops.push(IrOp::BumpCells { cells: total_bump });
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

    /// Eliminate anti-dependence temp `Mov { dst: d, src: t }` before an unboxed `TailCall`:
    /// if `[op_a(dst = t), op_b(dst = b_dst), Mov { dst: d, src: t }]` has `t == 1 || t > arity`
    /// (dead at `unboxed_entry`), `op_a` and `op_b` are pure and independent (`op_b` doesn't read
    /// `t`, `op_a` doesn't read `b_dst`, `b_dst != d`, `b_dst != t`), commute to `[op_b, op_a(dst = d)]`.
    fn try_eliminate_tail_temp_mov(&mut self, arity: u32) {
        #[inline]
        fn pure_dst_and_reads(op: &IrOp) -> Option<(u32, Option<u32>, Option<u32>)> {
            match *op {
                IrOp::Lit { dst, .. } | IrOp::One { dst, .. } => Some((dst, None, None)),
                IrOp::OprRR { dst, lhs, rhs, .. } => Some((dst, Some(lhs), Some(rhs))),
                IrOp::OprRI { dst, lhs, .. } => Some((dst, Some(lhs), None)),
                IrOp::OprIR { dst, rhs, .. } => Some((dst, None, Some(rhs))),
                _ => None,
            }
        }
        let len = self.ops.len();
        let IrOp::Mov { dst: d, src: t } = self.ops[len - 1] else {
            return;
        };
        if !(t == 1 || t > arity) || d == t {
            return;
        }
        let Some((a_dst, a_r1, a_r2)) = pure_dst_and_reads(&self.ops[len - 3]) else {
            return;
        };
        let Some((b_dst, b_r1, b_r2)) = pure_dst_and_reads(&self.ops[len - 2]) else {
            return;
        };
        if a_dst != t
            || b_dst == d
            || b_dst == t
            || b_r1 == Some(t)
            || b_r2 == Some(t)
            || a_r1 == Some(b_dst)
            || a_r2 == Some(b_dst)
        {
            return;
        }
        self.ops.pop(); // remove Mov
        let mut op_a = self.ops.remove(len - 3);
        match &mut op_a {
            IrOp::Lit { dst, .. }
            | IrOp::One { dst, .. }
            | IrOp::OprRR { dst, .. }
            | IrOp::OprRI { dst, .. }
            | IrOp::OprIR { dst, .. } => *dst = d,
            _ => unreachable!(),
        }
        self.ops.push(op_a);
    }

    fn lower_term(&mut self, t: u32, p: &mut LowerPath) -> u32 {
        let is_kindliad = self.book.spec_mode == crate::SpecMode::Kindliad;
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
        if !is_kindliad {
            p.itrs += n as u64;
        }
        let m_ty = self.lf.terms[m_id as usize].ty;
        let s = match self.lf.terms[m_id as usize].kind {
            TermKind::One => {
                if is_kindliad {
                    p.itrs += n as u64;
                }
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
                if !is_kindliad {
                    p.itrs += 1;
                }
                let sa = self.lower_term(a, p);
                let sb = self.lower_term(b, p);
                if is_kindliad {
                    p.itrs += 1 + (n as u64);
                }
                debug_assert_eq!(p.caller_bump_cells, 0);
                self.flush_expr_bump(p);
                self.ops.push(IrOp::Tup {
                    lhs: sa,
                    rhs: sb,
                    row_word: w | (1u32 << n),
                });
                return sa;
            }
            TermKind::Var { var_idx } => {
                let v = &mut self.vars[p.vars_base + var_idx as usize];
                let vs = v.slot;
                if v.mark == VarMark::Any {
                    if is_kindliad {
                        if !v.seen_first {
                            v.seen_first = true;
                        } else {
                            p.itrs += 1;
                        }
                    }
                    v.rem_uses -= 1;
                    if v.rem_uses > 0 {
                        if !is_kindliad {
                            p.itrs += 1;
                        }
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
            if is_kindliad {
                p.itrs += n as u64;
            }
            debug_assert_eq!(p.caller_bump_cells, 0);
            self.flush_expr_bump(p);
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
                        seen_first: false,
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
                        self.flush_caller_boundary(&mut p);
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
                    let fallthrough_pos = pos != 0
                        && (neg == 0
                            || (arm_has_call(self.lf, pos, 32)
                                && !arm_has_call(self.lf, neg, 32)));
                    let other_label = self.alloc_label();
                    let (branch_on_side, arms) = if fallthrough_pos {
                        (0u8, [(1u8, pos), (0u8, neg)])
                    } else {
                        (1u8, [(0u8, neg), (1u8, pos)])
                    };
                    let can_discard_slot = arm_discards_matched_slot(self.lf, neg)
                        && arm_discards_matched_slot(self.lf, pos);
                    if !(can_discard_slot
                        && self.try_fuse_cmp_branch(s, branch_on_side, other_label, &p))
                    {
                        self.ops.push(IrOp::MatBranch {
                            slot: s,
                            branch_on_side,
                            else_label: other_label,
                        });
                    }
                    for (idx, &(side, arm)) in arms.iter().enumerate() {
                        if idx == 1 {
                            self.ops.push(IrOp::Label(other_label));
                        }
                        if arm == 0 {
                            if p.caller_bump_cells > 0 {
                                let mut p_halt = p.clone();
                                self.flush_caller_boundary(&mut p_halt);
                                self.ops.push(IrOp::Halt {
                                    fun_id: p_halt.fun_id,
                                    side,
                                    work: p_halt.itrs,
                                });
                            } else {
                                self.ops.push(IrOp::Halt {
                                    fun_id: p.fun_id,
                                    side,
                                    work: p.caller_itrs + p.itrs,
                                });
                            }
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
                                self.flush_caller_boundary(&mut p_arm);
                                self.ops.push(IrOp::MatOpenU64 { slot: s });
                            } else if matches!(
                                arm_term.kind,
                                TermKind::Lam { .. } | TermKind::Mat { .. }
                            ) {
                                let check_box = ty_tag == TypeTag::Sum;
                                if check_box {
                                    self.flush_caller_boundary(&mut p_arm);
                                }
                                self.ops.push(IrOp::MatPeel { slot: s, check_box });
                            }
                        }
                        self.lower_tree(arm, p_arm);
                    }
                    return;
                }
                _ => break,
            }
        }

        // Body expression: either coalesce pure arm with deferred caller work or flush caller boundary
        if p.inline_depth > 0 {
            if self.is_pure_arm_body(t, &p) {
                p.itrs += p.caller_itrs;
                p.caller_itrs = 0;
            } else {
                self.flush_caller_boundary(&mut p);
            }
        }

        // Initialize `λ+x.` remaining use counts (relative to `p.vars_base`)
        self.vars.truncate(p.vars_len);
        for v in &mut self.vars[p.vars_base..p.vars_len] {
            v.rem_uses = 0;
            v.seen_first = false;
        }
        for &(var_idx, uses) in &self.lf.body_uses[t as usize] {
            self.vars[p.vars_base + var_idx as usize].rem_uses = uses;
        }

        match self.lf.terms[t as usize].kind {
            TermKind::Cal { target, arg } => {
                self.lower_call(target, arg, &mut p, true);
            }
            _ => {
                let before_len = self.ops.len();
                let s = self.lower_term(t, &mut p);
                let mut ret_one_rw = None;
                if self.ops.len() > before_len {
                    if let Some(IrOp::One { dst, row_word }) = self.ops.last() {
                        if *dst == s {
                            ret_one_rw = Some(*row_word);
                            self.ops.pop();
                        }
                    }
                }
                let total_ret_bump = p.caller_bump_cells + p.expr_bump_cells;
                if total_ret_bump > 0 {
                    if p.itrs > 0 {
                        self.ops.push(IrOp::Pay { work: p.itrs });
                        p.itrs = 0;
                    }
                    self.ops.push(IrOp::BumpCells {
                        cells: total_ret_bump,
                    });
                    p.caller_bump_cells = 0;
                    p.expr_bump_cells = 0;
                }
                if let Some(rw) = ret_one_rw {
                    self.ops.push(IrOp::RetOne {
                        row_word: rw,
                        work: p.itrs,
                    });
                } else {
                    self.ops.push(IrOp::Ret {
                        slot: s,
                        work: p.itrs,
                    });
                }
            }
        }
    }
}

/// Lower an entire `LoadedFile` into 1-pass linear IR (`O(|code|)`).
pub fn lower_file(book: &Book, lf: &LoadedFile, fun_id_base: u32) -> IrFile {
    let mut dispatcher_costs = Vec::with_capacity(lf.funs.len());
    let mut single_expr_helpers = Vec::with_capacity(lf.funs.len());
    for (idx, fdef) in lf.funs.iter().enumerate() {
        if fdef.arg_type == 0 {
            dispatcher_costs.push(None);
            single_expr_helpers.push(None);
            continue;
        }
        match count_terms_info(lf, fdef.tree, 64) {
            Some((cnt, true, _)) => {
                dispatcher_costs.push(Some(cnt));
                single_expr_helpers.push(None);
            }
            Some((cnt, false, false)) if cnt <= 48 => {
                dispatcher_costs.push(None);
                single_expr_helpers.push(single_expr_unboxed_body(lf, idx).map(|b| (cnt, b)));
            }
            _ => {
                dispatcher_costs.push(None);
                single_expr_helpers.push(None);
            }
        }
    }
    // Reach-metered per-file inlining expansion budget (`SPEC.md` §13 Gap 26):
    let mut inline_ops_rem: usize = 512usize.saturating_add(lf.byte_len.saturating_mul(4));

    let mut funs = Vec::with_capacity(lf.funs.len());
    for (idx, fdef) in lf.funs.iter().enumerate() {
        let (at, _of, pair_slots, pair_count) = head_walk(&fdef.shape, &lf.terms, None).unwrap();
        let n = 2 * pair_count;
        let fun_id = fun_id_base + idx as u32;
        let mut fl = FunLower {
            book,
            lf,
            fun_id_base,
            dispatcher_costs: &dispatcher_costs,
            single_expr_helpers: &single_expr_helpers,
            inline_ops_rem: &mut inline_ops_rem,
            inlined_terms: 0,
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
            vars_base: 0,
            vars_len: 0,
            itrs: 0,
            caller_itrs: 0,
            caller_bump_cells: 0,
            expr_bump_cells: 0,
            inline_stack: [idx as u32, 0, 0, 0],
            inline_depth: 0,
            fun_id,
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
            fl.max_slot as usize <= 2 * (lf.terms.len() + fl.inlined_terms) + 8,
            "lower_file slot bound exceeded: max_slot={}, terms={}, inlined={}",
            fl.max_slot,
            lf.terms.len(),
            fl.inlined_terms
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
