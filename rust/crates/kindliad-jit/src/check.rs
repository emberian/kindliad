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
        if !self.type_own(t) {
            return t;
        }
        let idx = self.own_idx(t);
        let p = self.same[idx];
        if p != 0 {
            let r = self.type_root(p);
            if r != p {
                self.trail.push((idx, p));
                self.same[idx] = r;
            }
            r
        } else {
            t
        }
    }

    #[inline]
    fn canonical(&mut self, mut t: u32) -> u32 {
        if self.mode == SpecMode::Kindliad && self.type_own(t) {
            let u = self.book.get_type(t, self.body_types).unroll;
            if u != 0 {
                t = u;
            }
        }
        self.type_root(t)
    }

    fn equal_inner(&mut self, a: u32, b: u32) -> bool {
        let a = self.canonical(a);
        let b = self.canonical(b);
        if a == b {
            return true;
        }
        let ta = self.book.get_type(a, self.body_types);
        let tb = self.book.get_type(b, self.body_types);
        if ta.tag != tb.tag {
            return false;
        }
        if !ta.tag.has_cells() {
            return true;
        }
        if !(self.type_own(a) && self.type_own(b)) {
            return false;
        }
        let idx = self.own_idx(a);
        self.trail.push((idx, self.same[idx]));
        self.same[idx] = b;
        self.equal_inner(ta.a, tb.a) && self.equal_inner(ta.b, tb.b)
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
}

impl<'a> Checker<'a> {
    fn check_term(&mut self, t: u32, expected: u32) -> Result<(), String> {
        let line = self.terms[t as usize].line;
        self.terms[t as usize].ty = expected;
        let ty = self.eq.book.get_type(expected, self.eq.body_types);
        match self.terms[t as usize].kind.clone() {
            TermKind::Var { var_idx } => {
                let v = &mut self.vars[var_idx as usize];
                v.uses += 1;
                let v_ty = v.ty;
                let v_name = v.name.clone();
                if !self.eq.equal(v_ty, expected) {
                    return Err(format!("line {line}: {v_name} has another type"));
                }
                Ok(())
            }
            TermKind::One => {
                if ty.tag != TypeTag::Top {
                    return Err(format!("line {line}: $ where the type is not ⊤"));
                }
                Ok(())
            }
            TermKind::Inj { side, inner } => {
                if ty.tag != TypeTag::Sum {
                    let ch = if side != 0 { '+' } else { '-' };
                    return Err(format!("line {line}: {ch} where the type is not a sum"));
                }
                self.check_term(inner, if side != 0 { ty.b } else { ty.a })
            }
            TermKind::Tup { a, b } => {
                if ty.tag != TypeTag::And {
                    return Err(format!("line {line}: a pair where the type is not a pair"));
                }
                self.check_term(a, ty.a)?;
                self.check_term(b, ty.b)
            }
            TermKind::Cal { target, arg } => {
                let (f_arg, f_ret, f_name) = match target {
                    CallTarget::Local(id) => {
                        let (a, r) = self.funs_sig[id as usize];
                        (a, r, format!("local#{id}"))
                    }
                    CallTarget::Book(id) => {
                        let d = &self.eq.book.defs[id as usize];
                        if d.alias_type != 0 {
                            return Err(format!("line {line}: @{id} is not defined"));
                        }
                        (d.arg_type, d.ret_type, format!("@{id}"))
                    }
                };
                if f_ret == 0 {
                    return Err(format!("line {line}: {f_name} is not defined"));
                }
                if arg != 0 && f_arg == 0 {
                    return Err(format!("line {line}: {f_name} is a constant"));
                }
                if !self.eq.equal(f_ret, expected) {
                    return Err(format!("line {line}: {f_name} gives another type"));
                }
                if arg != 0 {
                    self.check_term(arg, f_arg)?;
                }
                Ok(())
            }
            TermKind::Num { .. } => {
                if ty.tag != TypeTag::U64 {
                    return Err(format!("line {line}: a number where the type is not U64"));
                }
                Ok(())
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
                self.check_term(a, u64_ty)?;
                self.check_term(b, u64_ty)
            }
            _ => Err(format!("line {line}: unexpected λ inside expression")),
        }
    }

    fn check_tree(&mut self, t: u32, ret_type: u32, todo: &mut Vec<u32>) -> Result<(), String> {
        if t == 0 {
            return Ok(());
        }
        let line = self.terms[t as usize].line;
        if !self.terms[t as usize].is_lam_tree() {
            if !todo.is_empty() {
                return Err(format!("line {line}: a body with a value still to take"));
            }
            for v in &mut self.vars {
                v.uses = 0;
            }
            self.check_term(t, ret_type)?;
            let mut shared = Vec::new();
            for (idx, v) in self.vars.iter().enumerate() {
                match v.mark {
                    VarMark::Erase if v.uses != 0 => {
                        return Err(format!("line {line}: {} is used {} times", v.name, v.uses));
                    }
                    VarMark::Once if v.uses != 1 => {
                        return Err(format!("line {line}: {} is used {} times", v.name, v.uses));
                    }
                    VarMark::Any if v.uses > 0 => {
                        shared.push((idx as u32, v.uses));
                    }
                    _ => {}
                }
            }
            self.body_uses[t as usize] = shared;
            return Ok(());
        }
        let Some(cur_ty_id) = todo.pop() else {
            return Err(format!("line {line}: a λ with no value to take"));
        };
        self.terms[t as usize].ty = cur_ty_id;
        let cur_ty = self.eq.book.get_type(cur_ty_id, self.eq.body_types);
        match self.terms[t as usize].kind.clone() {
            TermKind::Lam { name, mark, body } => {
                self.vars.push(ScopeVar {
                    name,
                    ty: cur_ty_id,
                    mark,
                    uses: 0,
                });
                let res = self.check_tree(body, ret_type, todo);
                self.vars.pop();
                todo.push(cur_ty_id);
                res
            }
            TermKind::Uni { body } => {
                if cur_ty.tag != TypeTag::Top {
                    todo.push(cur_ty_id);
                    return Err(format!("line {line}: λ$ where the type is not ⊤"));
                }
                let res = self.check_tree(body, ret_type, todo);
                todo.push(cur_ty_id);
                res
            }
            TermKind::Get { body } => {
                if cur_ty.tag != TypeTag::And {
                    todo.push(cur_ty_id);
                    return Err(format!("line {line}: λ! where the type is not a pair"));
                }
                todo.push(cur_ty.b);
                todo.push(cur_ty.a);
                let res = self.check_tree(body, ret_type, todo);
                todo.pop();
                todo.pop();
                todo.push(cur_ty_id);
                res
            }
            TermKind::Mat { neg, pos } => {
                if cur_ty.tag != TypeTag::Sum {
                    todo.push(cur_ty_id);
                    return Err(format!("line {line}: λ{{}} where the type is not a sum"));
                }
                todo.push(cur_ty.a);
                let r1 = self.check_tree(neg, ret_type, todo);
                todo.pop();
                r1?;
                todo.push(cur_ty.b);
                let r2 = self.check_tree(pos, ret_type, todo);
                todo.pop();
                todo.push(cur_ty_id);
                r2
            }
            _ => unreachable!(),
        }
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
    };
    let mut todo = Vec::new();
    for (tree, arg_ty, ret_ty) in fun_roots {
        todo.clear();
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

    fn mark_walk(terms: &[Term], mut t: u32, mut todo: Vec<Option<usize>>, nodes: &mut Vec<Node>) {
        while !todo.is_empty() && terms[t as usize].is_lam_tree() {
            let x = todo.pop().unwrap();
            match terms[t as usize].kind {
                TermKind::Mat { neg, pos } => {
                    if !todo.is_empty() {
                        todo.push(None);
                        if neg != 0 {
                            mark_walk(terms, neg, todo.clone(), nodes);
                        }
                        if pos != 0 {
                            mark_walk(terms, pos, todo, nodes);
                        }
                    }
                    return;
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
                    t = body;
                }
                TermKind::Lam { mark, body, .. } => {
                    if let Some(idx) = x {
                        nodes[idx].marks |= if mark == VarMark::Erase { 4 } else { 2 };
                    }
                    t = body;
                }
                TermKind::Uni { body } => {
                    if let Some(idx) = x {
                        nodes[idx].marks |= 2;
                    }
                    t = body;
                }
                _ => unreachable!(),
            }
        }
    }

    let mut nodes = vec![Node::default()];
    mark_walk(terms, root_tree, vec![Some(0)], &mut nodes);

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

    let mut nodes = vec![Node::default()];
    let mut worklist: Vec<(u32, Vec<Option<usize>>)> = vec![(root_tree, vec![Some(0)])];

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
                            worklist.push((pos, todo.clone()));
                            worklist.push((neg, todo));
                        } else {
                            for rem in todo.iter().flatten() {
                                nodes[*rem].marks |= 2;
                            }
                        }
                    }
                    break;
                }
                TermKind::Get { body } => {
                    let Some(idx) = x else {
                        for rem in todo.iter().flatten() {
                            nodes[*rem].marks |= 2;
                        }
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
