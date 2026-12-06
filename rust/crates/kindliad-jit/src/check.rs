//! Equi-recursive `μ`-type equality, cross-file `@N` checker, path-linearity verifier,
//! and argument shape (`head_new`) analysis matching `Kindliad/NanoBend/TypeEq.lean`
//! (`SpecMode::Kindliad`) and `clang/nanobend.c` (`SpecMode::KindeliaC`).

use kindliad_sha3::SpecMode;

use crate::types::{
    Book, CallTarget, HeadShape, LoadedFile, Term, TermKind, TypeNode, TypeTag, VarMark,
    BODY_TYPE_BIT,
};

struct TypeEq<'a> {
    book: &'a Book,
    body_types: &'a [TypeNode],
    loose: bool,
    types_from: u32,
    mode: SpecMode,
    /// Union-find parent table over types owned by the current file (0 = root).
    same: Vec<u32>,
    /// Rollback log `(own_idx, prev_val)` so a failed `equal` leaves `same` untouched.
    trail: Vec<(usize, u32)>,
}

impl<'a> TypeEq<'a> {
    fn new(
        book: &'a Book,
        body_types: &'a [TypeNode],
        loose: bool,
        types_from: u32,
        mode: SpecMode,
    ) -> Self {
        let own_len = if loose {
            body_types.len()
        } else {
            book.types.len().saturating_sub(types_from as usize)
        };
        Self {
            book,
            body_types,
            loose,
            types_from,
            mode,
            same: vec![0u32; own_len],
            trail: Vec::new(),
        }
    }

    #[inline]
    fn type_own(&self, t: u32) -> bool {
        if self.loose {
            (t & BODY_TYPE_BIT) != 0
        } else {
            (t & BODY_TYPE_BIT) == 0 && t >= self.types_from
        }
    }

    #[inline]
    fn own_idx(&self, t: u32) -> usize {
        if self.loose {
            (t & !BODY_TYPE_BIT) as usize
        } else {
            (t - self.types_from) as usize
        }
    }

    fn type_root(&mut self, t: u32) -> u32 {
        let mut root = t;
        while self.type_own(root) {
            let p = self.same[self.own_idx(root)];
            if p == 0 {
                break;
            }
            root = p;
        }
        let mut cur = t;
        while cur != root && self.type_own(cur) {
            let idx = self.own_idx(cur);
            let p = self.same[idx];
            if p == 0 {
                break;
            }
            if p != root {
                self.trail.push((idx, p));
                self.same[idx] = root;
            }
            cur = p;
        }
        root
    }

    #[inline]
    fn canonical(&mut self, mut t: u32) -> u32 {
        if self.mode.is_kindliad_semantics() && self.type_own(t) {
            let u = self.book.get_type(t, self.body_types).unroll;
            if u != 0 {
                t = u;
            }
        }
        self.type_root(t)
    }

    fn equal_inner(&mut self, a: u32, b: u32) -> bool {
        let mut stack: Vec<(u32, u32)> = Vec::with_capacity(16);
        stack.push((a, b));
        while let Some((raw_a, raw_b)) = stack.pop() {
            let ca = self.canonical(raw_a);
            let cb = self.canonical(raw_b);
            if ca == cb {
                continue;
            }
            let ta = self.book.get_type(ca, self.body_types);
            let tb = self.book.get_type(cb, self.body_types);
            if ta.tag != tb.tag {
                return false;
            }
            if !ta.tag.has_cells() {
                continue;
            }
            if self.mode == SpecMode::Rollup
                && (self.book.is_rollup_sig_type(ca) || self.book.is_rollup_sig_type(cb))
            {
                stack.push((ta.b, tb.b));
                stack.push((ta.a, tb.a));
                continue;
            }
            if !(self.type_own(ca) && self.type_own(cb)) {
                return false;
            }
            let idx = self.own_idx(ca);
            self.trail.push((idx, self.same[idx]));
            self.same[idx] = cb;
            stack.push((ta.b, tb.b));
            stack.push((ta.a, tb.a));
        }
        true
    }

    /// Coinductive equi-recursive type equality:
    /// - [`SpecMode::Kindliad`]: unfolds intra-file `μX. @N` (`unroll`) per `TypeEq.lean` while
    ///   keeping compound cross-file `@N` types nominal.
    /// - [`SpecMode::KindeliaC`]: matches `clang/nanobend.c` `type_equal` verbatim.
    fn equal(&mut self, a: u32, b: u32) -> bool {
        let mark = self.trail.len();
        let ok = self.equal_inner(a, b);
        if !ok {
            while self.trail.len() > mark {
                let (idx, prev) = self.trail.pop().unwrap();
                self.same[idx] = prev;
            }
        } else if mark == 0 {
            self.trail.clear();
        }
        ok
    }
}

struct ScopeVar {
    name: String,
    ty: u32,
    mark: VarMark,
    uses: u32,
}

struct Checker<'a> {
    eq: TypeEq<'a>,
    funs_sig: Vec<(u32, u32)>,
    terms: &'a mut [Term],
    body_uses: Vec<Vec<(u32, u32)>>,
    vars: Vec<ScopeVar>,
    once_in_scope: usize,
    touched_vars: Vec<u32>,
    term_work: Vec<(u32, u32)>,
}

impl<'a> Checker<'a> {
    fn reset_touched_vars(&mut self) {
        for &idx in &self.touched_vars {
            self.vars[idx as usize].uses = 0;
        }
        self.touched_vars.clear();
    }

    fn check_term(
        &mut self,
        root_t: u32,
        root_expected: u32,
        once_satisfied: &mut usize,
        has_bad_var_use: &mut bool,
    ) -> Result<(), String> {
        self.term_work.clear();
        self.term_work.push((root_t, root_expected));

        while let Some((t, expected)) = self.term_work.pop() {
            let line = self.terms[t as usize].line;
            self.terms[t as usize].ty = expected;
            let ty = self.eq.book.get_type(expected, self.eq.body_types);
            match self.terms[t as usize].kind {
                TermKind::Var { var_idx } => {
                    let (v_ty, mark, uses_after) = {
                        let v = &mut self.vars[var_idx as usize];
                        if v.uses == 0 {
                            self.touched_vars.push(var_idx);
                        }
                        v.uses += 1;
                        (v.ty, v.mark, v.uses)
                    };
                    match mark {
                        VarMark::Erase => *has_bad_var_use = true,
                        VarMark::Once => {
                            if uses_after == 1 {
                                *once_satisfied += 1;
                            } else if uses_after == 2 {
                                *once_satisfied -= 1;
                                *has_bad_var_use = true;
                            }
                        }
                        VarMark::Any => {}
                    }
                    if !self.eq.equal(v_ty, expected) {
                        let v_name = self.vars[var_idx as usize].name.clone();
                        return Err(format!("line {line}: {v_name} has another type"));
                    }
                }
                TermKind::One => {
                    if ty.tag != TypeTag::Top {
                        return Err(format!("line {line}: $ where the type is not ⊤"));
                    }
                }
                TermKind::Inj { side, inner } => {
                    if ty.tag != TypeTag::Sum {
                        let ch = if side != 0 { '+' } else { '-' };
                        return Err(format!("line {line}: {ch} where the type is not a sum"));
                    }
                    self.term_work
                        .push((inner, if side != 0 { ty.b } else { ty.a }));
                }
                TermKind::Tup { a, b } => {
                    if ty.tag != TypeTag::And {
                        return Err(format!("line {line}: a pair where the type is not a pair"));
                    }
                    self.term_work.push((b, ty.b));
                    self.term_work.push((a, ty.a));
                }
                TermKind::Cal { target, arg } => {
                    let (f_arg, f_ret) = match target {
                        CallTarget::Local(id) => self.funs_sig[id as usize],
                        CallTarget::Book(id) => {
                            let d = &self.eq.book.defs[id as usize];
                            if d.alias_type != 0 {
                                return Err(format!("line {line}: @{id} is not defined"));
                            }
                            (d.arg_type, d.ret_type)
                        }
                    };
                    let fmt_name = || match target {
                        CallTarget::Local(id) => format!("local#{id}"),
                        CallTarget::Book(id) => format!("@{id}"),
                    };
                    if f_ret == 0 {
                        return Err(format!("line {line}: {} is not defined", fmt_name()));
                    }
                    if arg != 0 && f_arg == 0 {
                        return Err(format!("line {line}: {} is a constant", fmt_name()));
                    }
                    if !self.eq.equal(f_ret, expected) {
                        return Err(format!("line {line}: {} gives another type", fmt_name()));
                    }
                    if arg != 0 {
                        self.term_work.push((arg, f_arg));
                    }
                }
                TermKind::Num { .. } => {
                    if ty.tag != TypeTag::U64 {
                        return Err(format!("line {line}: a number where the type is not U64"));
                    }
                }
                TermKind::Opr { op, a, b } => {
                    if op.is_cmp() {
                        let ta = self.eq.book.get_type(ty.a, self.eq.body_types).tag;
                        let tb = self.eq.book.get_type(ty.b, self.eq.body_types).tag;
                        if ty.tag != TypeTag::Sum || ta != TypeTag::Top || tb != TypeTag::Top {
                            return Err(format!(
                                "line {line}: a comparison where the type is not ⊤ | ⊤"
                            ));
                        }
                    } else if ty.tag != TypeTag::U64 {
                        return Err(format!(
                            "line {line}: an operation where the type is not U64"
                        ));
                    }
                    let u64_ty = self.eq.book.u64_type;
                    self.term_work.push((b, u64_ty));
                    self.term_work.push((a, u64_ty));
                }
                _ => return Err(format!("line {line}: unexpected λ inside expression")),
            }
        }
        Ok(())
    }

    fn check_tree(&mut self, root_t: u32, ret_type: u32, todo: &mut Vec<u32>) -> Result<(), String> {
        enum TreeStep {
            Enter(u32),
            LeaveLam { cur_ty_id: u32, was_once: bool },
            LeaveUni { cur_ty_id: u32 },
            LeaveGet { cur_ty_id: u32 },
            MatAfterNeg { pos: u32, b_ty: u32, cur_ty_id: u32 },
            MatAfterPos { cur_ty_id: u32 },
        }

        let mut steps: Vec<TreeStep> = Vec::with_capacity(32);
        steps.push(TreeStep::Enter(root_t));

        while let Some(step) = steps.pop() {
            match step {
                TreeStep::LeaveLam {
                    cur_ty_id,
                    was_once,
                } => {
                    if was_once {
                        self.once_in_scope -= 1;
                    }
                    self.vars.pop();
                    todo.push(cur_ty_id);
                }
                TreeStep::LeaveUni { cur_ty_id } => {
                    todo.push(cur_ty_id);
                }
                TreeStep::LeaveGet { cur_ty_id } => {
                    todo.pop();
                    todo.pop();
                    todo.push(cur_ty_id);
                }
                TreeStep::MatAfterNeg {
                    pos,
                    b_ty,
                    cur_ty_id,
                } => {
                    todo.pop();
                    todo.push(b_ty);
                    steps.push(TreeStep::MatAfterPos { cur_ty_id });
                    steps.push(TreeStep::Enter(pos));
                }
                TreeStep::MatAfterPos { cur_ty_id } => {
                    todo.pop();
                    todo.push(cur_ty_id);
                }
                TreeStep::Enter(t) => {
                    if t == 0 {
                        continue;
                    }
                    let line = self.terms[t as usize].line;
                    if !self.terms[t as usize].is_lam_tree() {
                        if !todo.is_empty() {
                            return Err(format!("line {line}: a body with a value still to take"));
                        }
                        self.touched_vars.clear();
                        let mut once_satisfied = 0usize;
                        let mut has_bad_var_use = false;
                        if let Err(err) = self.check_term(
                            t,
                            ret_type,
                            &mut once_satisfied,
                            &mut has_bad_var_use,
                        ) {
                            self.reset_touched_vars();
                            return Err(err);
                        }
                        if has_bad_var_use || once_satisfied != self.once_in_scope {
                            // Cold error path: report exact first Linearity violation in scope order
                            for v in &self.vars {
                                match v.mark {
                                    VarMark::Erase if v.uses != 0 => {
                                        let msg = format!(
                                            "line {line}: {} is used {} times",
                                            v.name, v.uses
                                        );
                                        self.reset_touched_vars();
                                        return Err(msg);
                                    }
                                    VarMark::Once if v.uses != 1 => {
                                        let msg = format!(
                                            "line {line}: {} is used {} times",
                                            v.name, v.uses
                                        );
                                        self.reset_touched_vars();
                                        return Err(msg);
                                    }
                                    _ => {}
                                }
                            }
                            unreachable!("linearity mismatch must fail on at least one ScopeVar");
                        }
                        let mut shared = Vec::new();
                        for &idx in &self.touched_vars {
                            let v = &mut self.vars[idx as usize];
                            let u = v.uses;
                            v.uses = 0;
                            if v.mark == VarMark::Any && u > 0 {
                                shared.push((idx, u));
                            }
                        }
                        self.touched_vars.clear();
                        self.body_uses[t as usize] = shared;
                        continue;
                    }

                    let Some(cur_ty_id) = todo.pop() else {
                        return Err(format!("line {line}: a λ with no value to take"));
                    };
                    self.terms[t as usize].ty = cur_ty_id;
                    let cur_ty = self.eq.book.get_type(cur_ty_id, self.eq.body_types);
                    match self.terms[t as usize].kind.clone() {
                        TermKind::Lam { name, mark, body } => {
                            let was_once = mark == VarMark::Once;
                            if was_once {
                                self.once_in_scope += 1;
                            }
                            self.vars.push(ScopeVar {
                                name,
                                ty: cur_ty_id,
                                mark,
                                uses: 0,
                            });
                            steps.push(TreeStep::LeaveLam {
                                cur_ty_id,
                                was_once,
                            });
                            steps.push(TreeStep::Enter(body));
                        }
                        TermKind::Uni { body } => {
                            if cur_ty.tag != TypeTag::Top {
                                todo.push(cur_ty_id);
                                return Err(format!("line {line}: λ$ where the type is not ⊤"));
                            }
                            steps.push(TreeStep::LeaveUni { cur_ty_id });
                            steps.push(TreeStep::Enter(body));
                        }
                        TermKind::Get { body } => {
                            if cur_ty.tag != TypeTag::And {
                                todo.push(cur_ty_id);
                                return Err(format!("line {line}: λ! where the type is not a pair"));
                            }
                            todo.push(cur_ty.b);
                            todo.push(cur_ty.a);
                            steps.push(TreeStep::LeaveGet { cur_ty_id });
                            steps.push(TreeStep::Enter(body));
                        }
                        TermKind::Mat { neg, pos } => {
                            if cur_ty.tag != TypeTag::Sum {
                                todo.push(cur_ty_id);
                                return Err(format!("line {line}: λ{{}} where the type is not a sum"));
                            }
                            todo.push(cur_ty.a);
                            steps.push(TreeStep::MatAfterNeg {
                                pos,
                                b_ty: cur_ty.b,
                                cur_ty_id,
                            });
                            steps.push(TreeStep::Enter(neg));
                        }
                        _ => unreachable!(),
                    }
                }
            }
        }
        Ok(())
    }
}

/// Typecheck and linearity-check every definition in `loaded` using `book.spec_mode`.
pub fn check_file(
    book: &Book,
    loaded: &mut LoadedFile,
    loose: bool,
    types_from: u32,
) -> Result<(), String> {
    check_file_with_mode(book, loaded, loose, types_from, book.spec_mode)
}

/// Typecheck and linearity-check every definition in `loaded` under explicit `mode`.
pub fn check_file_with_mode(
    book: &Book,
    loaded: &mut LoadedFile,
    loose: bool,
    types_from: u32,
    mode: SpecMode,
) -> Result<(), String> {
    let funs_sig: Vec<(u32, u32)> = loaded
        .funs
        .iter()
        .map(|f| (f.arg_type, f.ret_type))
        .collect();
    let fun_roots: Vec<(u32, u32, u32)> = loaded
        .funs
        .iter()
        .map(|f| (f.tree, f.arg_type, f.ret_type))
        .collect();
    let body_uses = vec![Vec::new(); loaded.terms.len()];
    let mut checker = Checker {
        eq: TypeEq::new(book, &loaded.body_types, loose, types_from, mode),
        funs_sig,
        terms: &mut loaded.terms,
        body_uses,
        vars: Vec::new(),
        once_in_scope: 0,
        touched_vars: Vec::new(),
        term_work: Vec::new(),
    };
    let mut todo = Vec::new();
    for (tree, arg_ty, ret_ty) in fun_roots {
        todo.clear();
        checker.vars.clear();
        checker.once_in_scope = 0;
        if arg_ty != 0 {
            todo.push(arg_ty);
        }
        checker.check_tree(tree, ret_ty, &mut todo)?;
    }
    loaded.body_uses = checker.body_uses;
    Ok(())
}

/// Compute `head_new` shape for a function tree, matching `nanobend.c` lines 3381-3443.
///
/// Marks:
/// - bit 0 (1): opened by `λ!`
/// - bit 1 (2): used whole (`λx.`, `λ+x.`, `λ$`, `λ{}`)
/// - bit 2 (4): erased (`λ-x.`)
pub fn compute_head_shape(terms: &[Term], root_tree: u32) -> HeadShape {
    #[derive(Default)]
    struct Node {
        marks: u8,
        children: Option<(usize, usize)>,
        get_term: u32,
    }

    enum WalkStep {
        Enter(u32),
        RestorePush(Option<usize>),
        RestorePop2Push(Option<usize>),
        RestorePop1Push(Option<usize>),
    }

    let mut nodes = vec![Node::default()];
    let mut todo: Vec<Option<usize>> = vec![Some(0)];
    let mut steps: Vec<WalkStep> = Vec::with_capacity(32);
    steps.push(WalkStep::Enter(root_tree));

    while let Some(step) = steps.pop() {
        match step {
            WalkStep::RestorePush(prev) => {
                todo.push(prev);
            }
            WalkStep::RestorePop2Push(prev) => {
                todo.pop();
                todo.pop();
                todo.push(prev);
            }
            WalkStep::RestorePop1Push(prev) => {
                todo.pop();
                todo.push(prev);
            }
            WalkStep::Enter(t) => {
                if todo.is_empty() || t == 0 || !terms[t as usize].is_lam_tree() {
                    continue;
                }
                let x = todo.pop().unwrap();
                match terms[t as usize].kind {
                    TermKind::Mat { neg, pos } => {
                        if !todo.is_empty() {
                            todo.push(None);
                            steps.push(WalkStep::RestorePop1Push(x));
                            if pos != 0 {
                                steps.push(WalkStep::Enter(pos));
                            }
                            if neg != 0 {
                                steps.push(WalkStep::Enter(neg));
                            }
                        } else {
                            todo.push(x);
                        }
                    }
                    TermKind::Get { body } => {
                        let pair_kids = if let Some(idx) = x {
                            if let Some(kids) = nodes[idx].children {
                                Some(kids)
                            } else {
                                let left = nodes.len();
                                nodes.push(Node::default());
                                let right = nodes.len();
                                nodes.push(Node::default());
                                nodes[idx].children = Some((left, right));
                                nodes[idx].get_term = t;
                                Some((left, right))
                            }
                        } else {
                            None
                        };
                        if let Some(idx) = x {
                            nodes[idx].marks |= 1;
                        }
                        if let Some((left, right)) = pair_kids {
                            todo.push(Some(right));
                            todo.push(Some(left));
                        } else {
                            todo.push(None);
                            todo.push(None);
                        }
                        steps.push(WalkStep::RestorePop2Push(x));
                        steps.push(WalkStep::Enter(body));
                    }
                    TermKind::Lam { mark, body, .. } => {
                        if let Some(idx) = x {
                            nodes[idx].marks |= if mark == VarMark::Erase { 4 } else { 2 };
                        }
                        steps.push(WalkStep::RestorePush(x));
                        steps.push(WalkStep::Enter(body));
                    }
                    TermKind::Uni { body } => {
                        if let Some(idx) = x {
                            nodes[idx].marks |= 2;
                        }
                        steps.push(WalkStep::RestorePush(x));
                        steps.push(WalkStep::Enter(body));
                    }
                    _ => unreachable!(),
                }
            }
        }
    }

    let mut result = Vec::new();
    let mut stack = vec![0usize];
    while let Some(idx) = stack.pop() {
        let is_shape_pair = (nodes[idx].marks & 3) == 1;
        let kids = if is_shape_pair {
            nodes[idx].children
        } else {
            None
        };
        if let Some((left, right)) = kids {
            if (nodes[idx].marks & 4) != 0 {
                nodes[left].marks = 2;
                nodes[right].marks = 2;
            }
            result.push(nodes[idx].get_term);
            stack.push(right);
            stack.push(left);
        } else {
            result.push(0);
        }
    }
    HeadShape { nodes: result }
}

/// Compute `head_new` shape for a function tree under explicit `mode`:
/// - [`SpecMode::KindeliaC`]: matches `clang/nanobend.c` `head_new` verbatim.
/// - [`SpecMode::Kindliad`]: sound rightmost-spine `D6` register unboxing preserving 100%
///   bit-for-bit `Eval.lean` equivalence (`cells_born`, `work_left`, `cold_left`, `verdict`,
///   and hot-page FIFO order):
///   1. `TermKind::Lam` always sets `marks |= 2` (even for `VarMark::Erase`, so an erased pair
///      is never eagerly opened).
///   2. `TermKind::Mat` only recurses across total `⊤ | ⊤` matches (`neg != 0 && pos != 0` on
///      `Sum(Top, Top)`), which perform zero cell reads and cannot hit `NoArm`; any other `Mat`
///      marks all remaining candidates in `todo` with `marks |= 2`.
///   3. Rightmost-spine restriction: `left` of every `TermKind::Get` gets `marks |= 2` (`None`
///      in `todo`), and any `TermKind::Get` on a non-spine (`None`) slot marks all remaining
///      candidates in `todo` with `marks |= 2` so `boxed_entry` never reorders cell reads.
pub fn compute_head_shape_with_mode(
    book: &Book,
    body_types: &[TypeNode],
    terms: &[Term],
    root_tree: u32,
    mode: SpecMode,
) -> HeadShape {
    if mode == SpecMode::KindeliaC {
        return compute_head_shape(terms, root_tree);
    }

    #[derive(Default)]
    struct Node {
        marks: u8,
        children: Option<(usize, usize)>,
        get_term: u32,
    }

    #[derive(Clone, Copy)]
    struct SpineTodo {
        slots: [Option<usize>; 2],
        len: u8,
    }

    impl SpineTodo {
        #[inline]
        fn is_empty(&self) -> bool {
            self.len == 0
        }

        #[inline]
        fn push(&mut self, v: Option<usize>) {
            debug_assert!((self.len as usize) < 2);
            self.slots[self.len as usize] = v;
            self.len += 1;
        }

        #[inline]
        fn pop(&mut self) -> Option<Option<usize>> {
            if self.len == 0 {
                None
            } else {
                self.len -= 1;
                Some(self.slots[self.len as usize])
            }
        }

        #[inline]
        fn mark_all_whole(&self, nodes: &mut [Node]) {
            for i in 0..(self.len as usize) {
                if let Some(idx) = self.slots[i] {
                    nodes[idx].marks |= 2;
                }
            }
        }
    }

    let mut nodes = vec![Node::default()];
    let init_todo = SpineTodo {
        slots: [Some(0), None],
        len: 1,
    };
    let mut worklist: Vec<(u32, SpineTodo)> = vec![(root_tree, init_todo)];

    while let Some((mut t, mut todo)) = worklist.pop() {
        while !todo.is_empty() && t != 0 && terms[t as usize].is_lam_tree() {
            let x = todo.pop().unwrap();
            match terms[t as usize].kind {
                TermKind::Mat { neg, pos } => {
                    if let Some(idx) = x {
                        nodes[idx].marks |= 2;
                    }
                    if !todo.is_empty() {
                        let mty = book.get_type(terms[t as usize].ty, body_types);
                        let is_total_bool_sum = neg != 0
                            && pos != 0
                            && mty.tag == TypeTag::Sum
                            && book.get_type(mty.a, body_types).tag == TypeTag::Top
                            && book.get_type(mty.b, body_types).tag == TypeTag::Top;
                        if is_total_bool_sum {
                            todo.push(None);
                            worklist.push((pos, todo));
                            worklist.push((neg, todo));
                        } else {
                            todo.mark_all_whole(&mut nodes);
                        }
                    }
                    break;
                }
                TermKind::Get { body } => {
                    let Some(idx) = x else {
                        todo.mark_all_whole(&mut nodes);
                        break;
                    };
                    let (_left, right) = if let Some(kids) = nodes[idx].children {
                        kids
                    } else {
                        let left = nodes.len();
                        nodes.push(Node {
                            marks: 2,
                            children: None,
                            get_term: 0,
                        });
                        let right = nodes.len();
                        nodes.push(Node::default());
                        nodes[idx].children = Some((left, right));
                        nodes[idx].get_term = t;
                        (left, right)
                    };
                    nodes[idx].marks |= 1;
                    todo.push(Some(right));
                    todo.push(None);
                    t = body;
                }
                TermKind::Lam { body, .. } | TermKind::Uni { body } => {
                    if let Some(idx) = x {
                        nodes[idx].marks |= 2;
                    }
                    t = body;
                }
                _ => unreachable!(),
            }
        }
    }

    let mut result = Vec::new();
    let mut stack = vec![0usize];
    while let Some(idx) = stack.pop() {
        let is_shape_pair = (nodes[idx].marks & 3) == 1;
        let kids = if is_shape_pair {
            nodes[idx].children
        } else {
            None
        };
        if let Some((left, right)) = kids {
            nodes[left].marks |= 2;
            result.push(nodes[idx].get_term);
            stack.push(right);
            stack.push(left);
        } else {
            result.push(0);
        }
    }
    HeadShape { nodes: result }
}

/// Walk `shape` against either an argument AST term (`Some(arg_term)`) or `None`.
///
/// Matches `nanobend.c` `head_walk`:
/// - Returns `Some((at, of, pair_slots, pair_count))` if all shape pairs match (or `arg_term` is `None`).
/// - Returns `None` if `arg_term` is `Some` and does not literally construct every pair in `shape`.
pub fn head_walk(
    shape: &HeadShape,
    terms: &[Term],
    arg_term: Option<u32>,
) -> Option<(Vec<u32>, Vec<u32>, Vec<u32>, usize)> {
    let mut todo_term = vec![arg_term.unwrap_or(0)];
    let mut todo_slot = vec![1u32];
    let mut at = Vec::with_capacity(shape.nodes.len());
    let mut of = Vec::with_capacity(shape.nodes.len());
    let mut pair_slots = Vec::new();
    let mut n = 0usize;

    for &h in &shape.nodes {
        let a = todo_term.pop().unwrap();
        let c = todo_slot.pop().unwrap();
        if h == 0 {
            of.push(a);
            at.push(c);
            continue;
        }
        if let Some(_) = arg_term {
            let TermKind::Tup { a: ta, b: tb } = terms[a as usize].kind else {
                return None;
            };
            of.push(a);
            at.push(0);
            pair_slots.push(c);
            todo_term.push(tb);
            todo_term.push(ta);
        } else {
            of.push(h);
            at.push(0);
            pair_slots.push(c);
            todo_term.push(0);
            todo_term.push(0);
        }
        todo_slot.push((2 * n + 3) as u32);
        todo_slot.push((2 * n + 2) as u32);
        n += 1;
    }

    Some((at, of, pair_slots, n))
}
