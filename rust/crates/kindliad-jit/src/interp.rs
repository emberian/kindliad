//! Direct AST Reference Interpreter for NanoBend (`SPEC.md` section 6).
//!
//! Uses an explicit heap-allocated frame stack (zero host recursion), deterministic
//! left-to-right evaluation, exact `head_shape` unboxing/opening, exact work & `λ+x.`
//! sharing accounting, and exact kept-cell + far-read working-set pricing.

use crate::check::head_walk;
use crate::runtime::{
    exec_rollup_intrinsic, val_peel, val_wrap, Heap, RunInputSlices, Val, Verdict, FULL, HIGH,
    MAX_RUN_CELLS, MAX_UNPAID_CELL_SLACK, UNIT,
};
use crate::types::{Book, CallTarget, LoadedFile, Op, TermKind, TypeNode, TypeTag, VarMark};

/// Consensus-aligned ceiling on active non-tail `Frame` entries in the AST reference interpreter:
/// `Kindliad/NanoBend/Eval.lean` proves `peakStack <= spent + 1 <= BLOCK_WORK + 1 = 2^28 + 1`,
/// so `(1 << 28) + 2` never truncates any valid `2^28`-work recursion while remaining host-stack-free.
pub const MAX_CALL_DEPTH: usize = (1usize << 28) + 2;

#[derive(Clone, Copy)]
enum FileRef {
    Body,
    BookFile(usize),
}

enum Cont {
    /// Building a tuple: left finished, now evaluate right `b`, then wrap with `(w, n)` signs.
    TupLeft {
        b: u32,
        w: u32,
        n: u32,
    },
    /// Building a tuple: both `a_val` and right finished, allocate pair with `(w, n)` signs.
    TupRight {
        a_val: Val,
        w: u32,
        n: u32,
    },
    /// Wrap result in `n` signs `w` (type `inner_ty`).
    WrapInj {
        w: u32,
        n: u32,
        inner_ty: u32,
    },
    /// Evaluating binary op: left finished, now evaluate `b` (or immediate `b_lit`).
    OprLeft {
        op: Op,
        b_term: u32,
        b_var: Option<u32>,
    },
    /// Evaluating binary op: both sides done.
    OprRight {
        op: Op,
        a_val: Val,
    },
    /// Evaluating binary op with right literal (after left finishes).
    OprLitR {
        op: Op,
        rhs: u64,
    },
    /// Evaluating binary op with left literal (after right finishes).
    OprLitL {
        op: Op,
        lhs: u64,
    },
    /// Evaluating multi-part argument list for a call (tail or non-tail).
    CallArgs {
        target: CallTarget,
        tail: bool,
        unboxed: bool,
        pair_count: usize,
        /// Remaining `(slot_idx, term_id)` parts to evaluate in order.
        remaining: Vec<(usize, u32)>,
        /// Collected slot values indexed by `slot_idx`.
        vals: Vec<Val>,
        /// Target slot for the expression currently being evaluated.
        cur_slot: usize,
        /// Pending work accumulated before this call (for non-tail `PAY`).
        pending_work: u64,
    },
}

struct Frame {
    file: FileRef,
    fun_idx: usize,
    vars: Vec<(Val, VarMark, u32, bool)>,
    pending_work: u64,
    conts: Vec<Cont>,
}

#[inline]
fn read_var_priced(
    vars: &mut [(Val, VarMark, u32, bool)],
    var_idx: u32,
    pending_work: &mut u64,
    is_kindliad: bool,
) -> Val {
    let (v, mark, rem, seen_first) = &mut vars[var_idx as usize];
    if *mark == VarMark::Any {
        if is_kindliad {
            if !*seen_first {
                *seen_first = true;
            } else {
                *pending_work += 1;
            }
            *rem = rem.saturating_sub(1);
        } else {
            *rem -= 1;
            if *rem > 0 {
                *pending_work += 1;
            }
        }
    }
    *v
}

/// Evaluate a NanoBend function (in `body` if `book_entry` is `None`, or `Book[entry]`) on `arg`
/// with exact `fuel` and `cold_left` limits (empty `(calldata, witness)` input slices).
#[allow(clippy::too_many_arguments)]
pub fn eval_function(
    book: &Book,
    body: Option<&LoadedFile>,
    book_entry: Option<u32>,
    fun_idx_in_body: Option<usize>,
    arg: Option<Val>,
    heap: &mut Heap,
    fuel: u64,
    cold_left: u64,
) -> Verdict {
    eval_function_with_inputs(
        book,
        body,
        book_entry,
        fun_idx_in_body,
        arg,
        heap,
        fuel,
        cold_left,
        RunInputSlices::EMPTY,
    )
}

/// Evaluate a NanoBend function with active immutable `(calldata, witness)` input slices
/// (`[buf_sel ~@ idx]` and `@5`/`@7` in [`crate::SpecMode::Rollup`]).
#[allow(clippy::too_many_arguments)]
pub fn eval_function_with_inputs(
    book: &Book,
    body: Option<&LoadedFile>,
    book_entry: Option<u32>,
    fun_idx_in_body: Option<usize>,
    arg: Option<Val>,
    heap: &mut Heap,
    mut fuel: u64,
    mut cold_left: u64,
    inputs: RunInputSlices<'_>,
) -> Verdict {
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
    let (init_file, init_fun) = if let Some(entry) = book_entry {
        let Some(d) = book.defs.get(entry as usize) else {
            return Verdict::InvalidEntry;
        };
        if d.alias_type != 0 {
            return Verdict::InvalidEntry;
        }
        if let Some(intr) = d.intrinsic {
            let Some(a) = arg else {
                return Verdict::InvalidEntry;
            };
            return match exec_rollup_intrinsic(intr, a, heap, &mut fuel, &mut cold_left, inputs) {
                Ok(value) => Verdict::Ok {
                    value,
                    fuel_left: fuel,
                    cold_left,
                },
                Err(()) => Verdict::OutOfWork,
            };
        }
        (FileRef::BookFile(d.file_idx as usize), d.fun_idx as usize)
    } else {
        let Some(b) = body else {
            return Verdict::InvalidEntry;
        };
        let Some(fi) = fun_idx_in_body else {
            return Verdict::InvalidEntry;
        };
        if fi >= b.funs.len() {
            return Verdict::InvalidEntry;
        }
        (FileRef::Body, fi)
    };

    let get_file = |f: FileRef| -> &LoadedFile {
        match f {
            FileRef::Body => body.expect("body file"),
            FileRef::BookFile(i) => &book.files[i].parsed,
        }
    };
    let get_body_types = |f: FileRef| -> &[TypeNode] {
        match f {
            FileRef::Body => &body.expect("body file").body_types,
            FileRef::BookFile(_) => &[],
        }
    };

    let max_call_depth = (heap.flow_cap_words / 4).min(MAX_CALL_DEPTH);
    if max_call_depth == 0 {
        return Verdict::OutOfStack;
    }
    let mut call_stack: Vec<Frame> = Vec::new();
    let mut frame = Frame {
        file: init_file,
        fun_idx: init_fun,
        vars: Vec::new(),
        pending_work: 0,
        conts: Vec::new(),
    };
    let mut slots: Vec<Val> = Vec::new();

    // Initial boxed entry arguments
    let mut entry_vals: Vec<Val> = match arg {
        Some(v) => vec![v],
        None => Vec::new(),
    };
    let mut entry_unboxed = false;

    'enter_fn: loop {
        let lf = get_file(frame.file);
        let btypes = get_body_types(frame.file);
        let fdef = &lf.funs[frame.fun_idx];
        let shape = &fdef.shape;
        let (at, _of, pair_slots, pair_count) = head_walk(shape, &lf.terms, None).unwrap();

        // Slot storage for pattern matching (`1`-indexed slots like `nanobend.c`), bounded to
        // actual entry + `Get` slot usage without retaining bloated tail-call capacity.
        let init_slots_len = (2 * pair_count + 2).max(entry_vals.len() + 1);
        slots.clear();
        slots.resize(init_slots_len, 0);
        let max_slot_cap = (2 * lf.terms.len() + 8).max(init_slots_len);
        if slots.capacity() > max_slot_cap * 2 {
            slots.shrink_to(max_slot_cap);
        }
        if entry_unboxed {
            for (i, &v) in entry_vals.iter().enumerate() {
                slots[i + 1] = v;
            }
        } else if !entry_vals.is_empty() {
            slots[1] = entry_vals[0];
            // Open all pairs of the function's shape on boxed entry (matching `fun_emit`!)
            for (k, &pslot) in pair_slots.iter().enumerate() {
                let Ok(cell) = heap.read_cell_priced(slots[pslot as usize], &mut fuel, &mut cold_left) else {
                    return Verdict::OutOfWork;
                };
                slots[2 * k + 2] = cell[0];
                slots[2 * k + 3] = cell[1];
            }
        }

        // Build `todo` stack of slot indices (0 means shape-unpacked pair whose children follow!)
        let mut todo: Vec<u32> = at.into_iter().rev().collect();
        if fdef.arg_type == 0 {
            todo.clear();
        }
        frame.vars.clear();
        frame.pending_work = 0;

        // Walk λ pattern tree down to body expression
        let mut cur_t = fdef.tree;
        loop {
            let term = &lf.terms[cur_t as usize];
            if !term.is_lam_tree() {
                break;
            }
            match &term.kind {
                TermKind::Lam { mark, body: next, .. } => {
                    let s = todo.pop().unwrap();
                    frame.pending_work += 1;
                    if *mark == VarMark::Erase {
                        // Drop unpacked pair parts if s == 0
                        let mut left = 1usize;
                        let mut cur_s = s;
                        while left > 0 {
                            left -= 1;
                            if cur_s == 0 {
                                left += 2;
                            }
                            if left > 0 {
                                cur_s = todo.pop().unwrap();
                            }
                        }
                        frame.vars.push((0, *mark, 0, false));
                    } else {
                        frame.vars.push((slots[s as usize], *mark, 0, false));
                    }
                    cur_t = *next;
                }
                TermKind::Uni { body: next } => {
                    let _ = todo.pop().unwrap();
                    frame.pending_work += 1;
                    cur_t = *next;
                }
                TermKind::Get { body: next } => {
                    let s = todo.pop().unwrap();
                    frame.pending_work += 1;
                    if s != 0 {
                        let Ok(cell) = heap.read_cell_priced(slots[s as usize], &mut fuel, &mut cold_left) else {
                            return Verdict::OutOfWork;
                        };
                        let sa = slots.len() as u32;
                        slots.push(cell[0]);
                        let sb = slots.len() as u32;
                        slots.push(cell[1]);
                        todo.push(sb);
                        todo.push(sa);
                    }
                    cur_t = *next;
                }
                TermKind::Mat { neg, pos } => {
                    let s = todo.pop().unwrap();
                    frame.pending_work += 1;
                    let v = slots[s as usize];
                    let side = (v & 1) as u8;
                    let arm = if side == 0 { *neg } else { *pos };
                    if arm == 0 {
                        // Pay work accumulated before halting with NoArm
                        if fuel < frame.pending_work {
                            return Verdict::OutOfWork;
                        }
                        return Verdict::NoArm {
                            fun_name: fdef.name.clone(),
                            side,
                        };
                    }
                    let arm_term = &lf.terms[arm as usize];
                    let is_erase_arm = matches!(
                        arm_term.kind,
                        TermKind::Lam {
                            mark: VarMark::Erase,
                            ..
                        }
                    );
                    if !is_erase_arm {
                        let arm_ty_tag = book.get_type(arm_term.ty, btypes).tag;
                        if arm_ty_tag == TypeTag::U64 {
                            let Ok(cell) = heap.read_cell_priced(v, &mut fuel, &mut cold_left) else {
                                return Verdict::OutOfWork;
                            };
                            slots[s as usize] = cell[0];
                        } else if matches!(arm_term.kind, TermKind::Lam { .. } | TermKind::Mat { .. }) {
                            let peeled = val_peel(v);
                            if arm_ty_tag == TypeTag::Sum && (peeled & !HIGH) == UNIT {
                                let Ok(unboxed) = heap.val_rest_priced(peeled, &mut fuel, &mut cold_left) else {
                                    return Verdict::OutOfWork;
                                };
                                slots[s as usize] = unboxed;
                            } else {
                                slots[s as usize] = peeled;
                            }
                        }
                    }
                    todo.push(s);
                    cur_t = arm;
                }
                _ => unreachable!(),
            }
        }

        // Load per-body `λ+x.` use counts (exact match to `body_uses` in `nanobend.c`)
        for &(var_idx, uses) in &lf.body_uses[cur_t as usize] {
            frame.vars[var_idx as usize].2 = uses;
        }

        // Evaluate body expression `cur_t` (with tail-call detection on top-level `Cal`)
        let is_kindliad = book.spec_mode.is_kindliad_semantics();
        let mut expr_t = cur_t;
        let mut is_tail_pos = true;

        'eval_expr: loop {
            let lf = get_file(frame.file);
            let btypes = get_body_types(frame.file);

            // Coalesce up to 16 consecutive `Inj` nodes (matching `term_emit`!)
            let mut m_id = expr_t;
            let mut w = 0u32;
            let mut n = 0u32;
            while n < 16 {
                if let TermKind::Inj { side, inner } = lf.terms[m_id as usize].kind {
                    w |= (side as u32) << n;
                    n += 1;
                    m_id = inner;
                } else {
                    break;
                }
            }
            if n > 0 {
                is_tail_pos = false;
                if !is_kindliad {
                    frame.pending_work += n as u64;
                }
            }
            let m = &lf.terms[m_id as usize];

            let val_opt: Option<Val>;

            match &m.kind {
                TermKind::One => {
                    if is_kindliad {
                        frame.pending_work += n as u64;
                    }
                    val_opt = Some((w | (1u32 << n)) as u64);
                }
                TermKind::Tup { a, b } => {
                    if !is_kindliad {
                        frame.pending_work += 1;
                    }
                    frame.conts.push(Cont::TupLeft { b: *b, w, n });
                    expr_t = *a;
                    is_tail_pos = false;
                    continue 'eval_expr;
                }
                TermKind::Var { var_idx } => {
                    let mut out = read_var_priced(
                        &mut frame.vars,
                        *var_idx,
                        &mut frame.pending_work,
                        is_kindliad,
                    );
                    if n > 0 {
                        if is_kindliad {
                            frame.pending_work += n as u64;
                        }
                        let Some(wrapped) = apply_inj(heap, out, w, n, m.ty, book, btypes) else {
                            return Verdict::OutOfWork;
                        };
                        out = wrapped;
                    }
                    val_opt = Some(out);
                }
                TermKind::Inj { .. } => {
                    // More than 16 nested signs: push outer wrap and recurse on inner chain.
                    frame.conts.push(Cont::WrapInj {
                        w,
                        n,
                        inner_ty: m.ty,
                    });
                    expr_t = m_id;
                    is_tail_pos = false;
                    continue 'eval_expr;
                }
                TermKind::Num { val } => {
                    frame.pending_work += 1;
                    let mut out = *val;
                    if n > 0 {
                        if is_kindliad {
                            frame.pending_work += n as u64;
                        }
                        let Some(wrapped) =
                            apply_inj(heap, out, w, n, book.u64_type, book, btypes)
                        else {
                            return Verdict::OutOfWork;
                        };
                        out = wrapped;
                    }
                    val_opt = Some(out);
                }
                TermKind::Opr { op, a, b } => {
                    let op = *op;
                    let a_id = *a;
                    let b_id = *b;
                    let a_kind = &lf.terms[a_id as usize].kind;
                    let b_kind = &lf.terms[b_id as usize].kind;
                    let lit_side = if matches!(b_kind, TermKind::Num { .. }) {
                        1
                    } else if matches!(a_kind, TermKind::Num { .. }) {
                        0
                    } else {
                        2
                    };
                    if !is_kindliad {
                        frame.pending_work += 1 + u64::from(lit_side < 2);
                    }
                    if n > 0 {
                        frame.conts.push(Cont::WrapInj {
                            w,
                            n,
                            inner_ty: m.ty,
                        });
                    }
                    match lit_side {
                        1 => {
                            let TermKind::Num { val: rhs } = *b_kind else { unreachable!() };
                            if let TermKind::Var { var_idx } = *a_kind {
                                let av = read_var_priced(
                                    &mut frame.vars,
                                    var_idx,
                                    &mut frame.pending_work,
                                    is_kindliad,
                                );
                                if is_kindliad {
                                    frame.pending_work += 2;
                                }
                                val_opt = Some(op.eval_with_inputs(av, rhs, inputs));
                            } else {
                                frame.conts.push(Cont::OprLitR { op, rhs });
                                expr_t = a_id;
                                is_tail_pos = false;
                                continue 'eval_expr;
                            }
                        }
                        0 => {
                            let TermKind::Num { val: lhs } = *a_kind else { unreachable!() };
                            if is_kindliad {
                                frame.pending_work += 1;
                            }
                            if let TermKind::Var { var_idx } = *b_kind {
                                let bv = read_var_priced(
                                    &mut frame.vars,
                                    var_idx,
                                    &mut frame.pending_work,
                                    is_kindliad,
                                );
                                if is_kindliad {
                                    frame.pending_work += 1;
                                }
                                val_opt = Some(op.eval_with_inputs(lhs, bv, inputs));
                            } else {
                                frame.conts.push(Cont::OprLitL { op, lhs });
                                expr_t = b_id;
                                is_tail_pos = false;
                                continue 'eval_expr;
                            }
                        }
                        _ => {
                            match (a_kind, b_kind) {
                                (TermKind::Var { var_idx: va }, TermKind::Var { var_idx: vb }) => {
                                    let (va, vb) = (*va, *vb);
                                    let av = read_var_priced(
                                        &mut frame.vars,
                                        va,
                                        &mut frame.pending_work,
                                        is_kindliad,
                                    );
                                    let bv = read_var_priced(
                                        &mut frame.vars,
                                        vb,
                                        &mut frame.pending_work,
                                        is_kindliad,
                                    );
                                    if is_kindliad {
                                        frame.pending_work += 1;
                                    }
                                    val_opt = Some(op.eval_with_inputs(av, bv, inputs));
                                }
                                (TermKind::Var { var_idx: va }, _) => {
                                    let va = *va;
                                    let av = read_var_priced(
                                        &mut frame.vars,
                                        va,
                                        &mut frame.pending_work,
                                        is_kindliad,
                                    );
                                    frame.conts.push(Cont::OprRight { op, a_val: av });
                                    expr_t = b_id;
                                    is_tail_pos = false;
                                    continue 'eval_expr;
                                }
                                (_, TermKind::Var { var_idx: vb }) => {
                                    let vb = *vb;
                                    frame.conts.push(Cont::OprLeft {
                                        op,
                                        b_term: 0,
                                        b_var: Some(vb),
                                    });
                                    expr_t = a_id;
                                    is_tail_pos = false;
                                    continue 'eval_expr;
                                }
                                _ => {
                                    frame.conts.push(Cont::OprLeft {
                                        op,
                                        b_term: b_id,
                                        b_var: None,
                                    });
                                    expr_t = a_id;
                                    is_tail_pos = false;
                                    continue 'eval_expr;
                                }
                            }
                        }
                    }
                }
                TermKind::Cal { target, arg } => {
                    let target = *target;
                    let arg = *arg;
                    let tail = is_tail_pos;
                    if n > 0 {
                        frame.conts.push(Cont::WrapInj {
                            w,
                            n,
                            inner_ty: m.ty,
                        });
                    }
                    // Check same-file `head_walk` shape unboxing (`fdef.shape` is mode-aware).
                    let unbox_plan = match target {
                        CallTarget::Local(fid) if arg != 0 => {
                            let target_shape = &lf.funs[fid as usize].shape;
                            if target_shape.pair_count() > 0 {
                                head_walk(target_shape, &lf.terms, Some(arg))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };

                    let (unboxed, pair_count, parts): (bool, usize, Vec<(usize, u32)>) =
                        if let Some((at, of, _pair_slots, pc)) = unbox_plan {
                            let mut parts = Vec::new();
                            for (i, &slot) in at.iter().enumerate() {
                                if slot != 0 {
                                    parts.push(((slot - 1) as usize, of[i]));
                                }
                            }
                            (true, pc, parts)
                        } else if arg != 0 {
                            (false, 0, vec![(0, arg)])
                        } else {
                            (false, 0, Vec::new())
                        };

                    if parts.is_empty() {
                        // Constant call (0 arguments): pay work and jump immediately!
                        frame.pending_work += u64::from(!tail);
                        let to_pay = frame.pending_work;
                        if fuel < to_pay {
                            return Verdict::OutOfWork;
                        }
                        fuel -= to_pay;
                        frame.pending_work = 0;

                        let (next_file, next_fun) = resolve_target(book, frame.file, target);
                        entry_vals.clear();
                        entry_unboxed = false;
                        if tail {
                            frame.file = next_file;
                            frame.fun_idx = next_fun;
                            continue 'enter_fn;
                        } else {
                            if call_stack.len() + 2 > max_call_depth {
                                return Verdict::OutOfStack;
                            }
                            let caller = std::mem::replace(
                                &mut frame,
                                Frame {
                                    file: next_file,
                                    fun_idx: next_fun,
                                    vars: Vec::new(),
                                    pending_work: 0,
                                    conts: Vec::new(),
                                },
                            );
                            call_stack.push(caller);
                            continue 'enter_fn;
                        }
                    }

                    if book.spec_mode == crate::SpecMode::KindeliaC {
                        frame.pending_work += (pair_count as u64) + u64::from(!tail);
                    }

                    let num_slots = if unboxed { 2 * pair_count + 1 } else { 1 };
                    let mut iter = parts.into_iter();
                    let (first_slot, first_term) = iter.next().unwrap();
                    let remaining: Vec<(usize, u32)> = iter.rev().collect();
                    let saved_work = if tail {
                        0
                    } else {
                        std::mem::take(&mut frame.pending_work)
                    };
                    frame.conts.push(Cont::CallArgs {
                        target,
                        tail,
                        unboxed,
                        pair_count,
                        remaining,
                        vals: vec![0; num_slots],
                        cur_slot: first_slot,
                        pending_work: saved_work,
                    });
                    expr_t = first_term;
                    is_tail_pos = false;
                    continue 'eval_expr;
                }
                _ => unreachable!(),
            }

            // We have a produced value `val`: unwind continuations!
            let mut val = val_opt.unwrap();
            loop {
                match frame.conts.pop() {
                    None => {
                        if fuel < frame.pending_work {
                            return Verdict::OutOfWork;
                        }
                        fuel -= frame.pending_work;
                        if let Some(caller) = call_stack.pop() {
                            frame = caller;
                        } else {
                            return Verdict::Ok {
                                value: val,
                                fuel_left: fuel,
                                cold_left,
                            };
                        }
                    }
                    Some(Cont::TupLeft { b, w, n }) => {
                        frame.conts.push(Cont::TupRight { a_val: val, w, n });
                        expr_t = b;
                        is_tail_pos = false;
                        continue 'eval_expr;
                    }
                    Some(Cont::TupRight { a_val, w, n }) => {
                        if is_kindliad {
                            frame.pending_work += 1 + (n as u64);
                        }
                        let Some(pair) = heap.try_alloc_run_pair(a_val, val) else {
                            return Verdict::OutOfWork;
                        };
                        val = (pair & HIGH) | ((w | (1u32 << n)) as u64);
                    }
                    Some(Cont::WrapInj { w, n, inner_ty }) => {
                        if is_kindliad {
                            frame.pending_work += n as u64;
                        }
                        let btypes = get_body_types(frame.file);
                        let Some(wrapped) = apply_inj(heap, val, w, n, inner_ty, book, btypes)
                        else {
                            return Verdict::OutOfWork;
                        };
                        val = wrapped;
                    }
                    Some(Cont::OprLitR { op, rhs }) => {
                        if is_kindliad {
                            frame.pending_work += 2;
                        }
                        val = op.eval_with_inputs(val, rhs, inputs);
                    }
                    Some(Cont::OprLitL { op, lhs }) => {
                        if is_kindliad {
                            frame.pending_work += 1;
                        }
                        val = op.eval_with_inputs(lhs, val, inputs);
                    }
                    Some(Cont::OprLeft { op, b_term, b_var }) => {
                        if let Some(vb) = b_var {
                            let bv = read_var_priced(
                                &mut frame.vars,
                                vb,
                                &mut frame.pending_work,
                                is_kindliad,
                            );
                            if is_kindliad {
                                frame.pending_work += 1;
                            }
                            val = op.eval_with_inputs(val, bv, inputs);
                        } else {
                            frame.conts.push(Cont::OprRight { op, a_val: val });
                            expr_t = b_term;
                            is_tail_pos = false;
                            continue 'eval_expr;
                        }
                    }
                    Some(Cont::OprRight { op, a_val }) => {
                        if is_kindliad {
                            frame.pending_work += 1;
                        }
                        val = op.eval_with_inputs(a_val, val, inputs);
                    }
                    Some(Cont::CallArgs {
                        target,
                        tail,
                        unboxed,
                        pair_count,
                        mut remaining,
                        mut vals,
                        cur_slot,
                        pending_work,
                    }) => {
                        vals[cur_slot] = val;
                        if let Some((next_slot, next_term)) = remaining.pop() {
                            frame.conts.push(Cont::CallArgs {
                                target,
                                tail,
                                unboxed,
                                pair_count,
                                remaining,
                                vals,
                                cur_slot: next_slot,
                                pending_work,
                            });
                            expr_t = next_term;
                            is_tail_pos = false;
                            continue 'eval_expr;
                        }
                        // All argument parts evaluated! Pay accumulated work BEFORE entering callee.
                        let post_arg_work = if book.spec_mode.is_kindliad_semantics() {
                            (pair_count as u64) + u64::from(!tail)
                        } else {
                            0
                        };
                        let total_pay = pending_work + frame.pending_work + post_arg_work;
                        if fuel < total_pay {
                            return Verdict::OutOfWork;
                        }
                        fuel -= total_pay;
                        frame.pending_work = 0;

                        if unboxed
                            && pair_count > 0
                            && book.spec_mode.is_kindliad_semantics()
                        {
                            let Some(new_born) = heap.run_born.checked_add(pair_count as u64)
                            else {
                                return Verdict::OutOfWork;
                            };
                            if !heap.try_ensure_run_capacity(new_born) {
                                return Verdict::OutOfWork;
                            }
                            heap.run_born = new_born;
                        }

                        if let CallTarget::Book(bid) = target {
                            if let Some(intr) = book.defs[bid as usize].intrinsic {
                                if !tail && call_stack.len() + 2 > max_call_depth {
                                    return Verdict::OutOfStack;
                                }
                                let Ok(res) = exec_rollup_intrinsic(
                                    intr,
                                    vals[0],
                                    heap,
                                    &mut fuel,
                                    &mut cold_left,
                                    inputs,
                                ) else {
                                    return Verdict::OutOfWork;
                                };
                                val = res;
                                continue;
                            }
                        }

                        let (next_file, next_fun) = resolve_target(book, frame.file, target);
                        entry_vals = vals;
                        entry_unboxed = unboxed;
                        if tail {
                            // Outer caller remains intact on `call_stack`!
                            frame.file = next_file;
                            frame.fun_idx = next_fun;
                            continue 'enter_fn;
                        } else {
                            if call_stack.len() + 2 > max_call_depth {
                                return Verdict::OutOfStack;
                            }
                            let caller = std::mem::replace(
                                &mut frame,
                                Frame {
                                    file: next_file,
                                    fun_idx: next_fun,
                                    vars: Vec::new(),
                                    pending_work: 0,
                                    conts: Vec::new(),
                                },
                            );
                            call_stack.push(caller);
                            continue 'enter_fn;
                        }
                    }
                }
            }
        }
    }
}

#[inline]
fn resolve_target(book: &Book, cur_file: FileRef, target: CallTarget) -> (FileRef, usize) {
    match target {
        CallTarget::Local(fid) => (cur_file, fid as usize),
        CallTarget::Book(bid) => {
            let d = &book.defs[bid as usize];
            (FileRef::BookFile(d.file_idx as usize), d.fun_idx as usize)
        }
    }
}

#[inline]
fn apply_inj(
    heap: &mut Heap,
    v: Val,
    w: u32,
    n: u32,
    inner_ty: u32,
    book: &Book,
    body_types: &[TypeNode],
) -> Option<Val> {
    if book.get_type(inner_ty, body_types).tag == TypeTag::U64 {
        let boxed = heap.try_alloc_run_pair(v, 0)?;
        return Some((boxed & HIGH) | ((w | (1u32 << n)) as u64));
    }
    let shift_lim = 21 - n;
    let mask = ((1u64 << n) - 1) << shift_lim;
    if (v & mask) != 0 || (v & FULL) != 0 {
        heap.try_val_signs(v, w, n)
    } else {
        Some(val_wrap(v, n, w))
    }
}
