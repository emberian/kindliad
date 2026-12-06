//! NanoBend UTF-8 lexer, recursive-descent parser, and Book loader (`SPEC.md` section 6).

use std::collections::{HashMap, HashSet};

use kindliad_sha3::SpecMode;

use crate::check::{check_file_with_mode, compute_head_shape_with_mode};
use crate::types::{
    Book, BookDef, BookFile, CallTarget, FunDef, HeadShape, LoadedFile, Op, Term, TermKind,
    TypeNode, TypeTag, VarMark, BODY_TYPE_BIT, FILE_MOST,
};

struct Parser<'a> {
    src: &'a [u8],
    pos: usize,
    cur_line: u32,
    book: &'a mut Book,
    mode: SpecMode,
    loose: bool,
    book_base: u32,
    types_from: u32,
    body_types: Vec<TypeNode>,
    aliases: HashMap<String, u32>,
    /// Local funs indexed by name -> local fun index (or placeholder while forward-referenced).
    fun_map: HashMap<String, u32>,
    funs: Vec<LocalFunSlot>,
    /// Variables currently in scope: name -> stack index (0..).
    vars_in_scope: HashMap<String, u32>,
    vars_len: u32,
    terms: Vec<Term>,
    book_deps: Vec<u32>,
    book_deps_seen: HashSet<u32>,
    /// Book entries created during this file (committed to Book if `!loose`).
    pending_book_defs: Vec<(String, u32, Option<u32>)>, // (name, alias_type, Option<local_fun_idx>)
}

struct LocalFunSlot {
    name: String,
    defined: bool,
    arg_type: u32,
    ret_type: u32,
    tree: u32,
}

impl<'a> Parser<'a> {
    fn new(src: &'a [u8], book: &'a mut Book, mode: SpecMode, loose: bool) -> Self {
        let book_base = book.defs.len() as u32;
        let types_from = book.types.len() as u32;
        let mut terms = Vec::with_capacity(src.len().min(4096) + 1);
        terms.push(Term {
            line: 0,
            kind: TermKind::One,
            ty: 0,
        });
        Self {
            src,
            pos: 0,
            cur_line: 1,
            book,
            mode,
            loose,
            book_base,
            types_from,
            body_types: Vec::new(),
            aliases: HashMap::new(),
            fun_map: HashMap::new(),
            funs: Vec::new(),
            vars_in_scope: HashMap::new(),
            vars_len: 0,
            terms,
            book_deps: Vec::new(),
            book_deps_seen: HashSet::new(),
            pending_book_defs: Vec::new(),
        }
    }

    fn line_at(&self, offset: usize) -> u32 {
        let end = offset.min(self.src.len());
        let mut line = 1u32;
        for &b in &self.src[..end] {
            if b == b'\n' {
                line += 1;
            }
        }
        line
    }

    fn fail<T>(&self, offset: usize, msg: impl Into<String>) -> Result<T, String> {
        Err(format!("line {}: {}", self.line_at(offset), msg.into()))
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn skip(&mut self) {
        loop {
            match self.peek() {
                Some(b) if b == b' ' || b.wrapping_sub(b'\t') < 5 => {
                    if b == b'\n' {
                        self.cur_line += 1;
                    }
                    self.pos += 1;
                }
                Some(b'/') if self.src.get(self.pos + 1) == Some(&b'/') => {
                    while let Some(c) = self.peek() {
                        if c == b'\n' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                _ => return,
            }
        }
    }

    fn take(&mut self, lit: &str) -> bool {
        self.skip();
        let bytes = lit.as_bytes();
        if self.src[self.pos..].starts_with(bytes) {
            self.pos += bytes.len();
            true
        } else {
            false
        }
    }

    fn need(&mut self, lit: &str) -> Result<(), String> {
        if self.take(lit) {
            Ok(())
        } else {
            self.fail(self.pos, format!("expected {lit}"))
        }
    }

    fn parse_name(&mut self) -> Result<String, String> {
        self.skip();
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start || self.src[start].is_ascii_digit() {
            return self.fail(start, "expected a name");
        }
        Ok(std::str::from_utf8(&self.src[start..self.pos])
            .unwrap()
            .to_string())
    }

    /// Parse a Book entry number immediately after `@` (no whitespace allowed between `@` and digits).
    fn parse_book_ref(&mut self) -> Result<u32, String> {
        let at = self.pos;
        if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
            return self.fail(at, "expected a number of the Book");
        }
        let start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.src[start..self.pos]).unwrap();
        let n: u64 = s
            .parse()
            .map_err(|_| format!("line {}: the Book has no entry of that number", self.line_at(at)))?;
        if n >= self.book_base as u64 {
            return self.fail(at, "the Book has no entry of that number");
        }
        Ok(n as u32)
    }

    fn alloc_type(&mut self, tag: TypeTag, a: u32, b: u32) -> u32 {
        if self.loose {
            let idx = self.body_types.len() as u32;
            self.body_types.push(TypeNode {
                tag,
                a,
                b,
                unroll: 0,
            });
            idx | BODY_TYPE_BIT
        } else {
            self.book.type_new(tag, a, b)
        }
    }

    #[inline]
    fn is_own_type(&self, id: u32) -> bool {
        if self.loose {
            (id & BODY_TYPE_BIT) != 0
        } else {
            (id & BODY_TYPE_BIT) == 0 && id >= self.types_from
        }
    }

    fn set_type(&mut self, id: u32, node: TypeNode) {
        if (id & BODY_TYPE_BIT) != 0 {
            self.body_types[(id & !BODY_TYPE_BIT) as usize] = node;
        } else {
            self.book.types[id as usize] = node;
        }
    }

    fn get_type(&self, id: u32) -> TypeNode {
        self.book.get_type(id, &self.body_types)
    }

    /// Iterative zero-host-recursion type parser (`Type ::= TypeAnd ('|' Type)?`,
    /// `TypeAnd ::= TypeAtom ('&' TypeAnd)?`).
    fn parse_type(&mut self) -> Result<u32, String> {
        enum TypeCont {
            Paren,
            Mu {
                name: String,
                t: u32,
                old: Option<u32>,
                at: usize,
            },
            AndLhs(u32),
            SumLhs(u32),
        }

        let mut conts: Vec<TypeCont> = Vec::new();

        'expect_atom: loop {
            self.skip();
            let at = self.pos;
            let mut ty: u32 = if self.src[self.pos..].starts_with("⊤".as_bytes()) {
                self.pos += "⊤".len();
                self.alloc_type(TypeTag::Top, 0, 0)
            } else if self.src[self.pos..].starts_with("⊥".as_bytes()) {
                self.pos += "⊥".len();
                self.alloc_type(TypeTag::Bot, 0, 0)
            } else if self.peek() == Some(b'(') {
                self.pos += 1;
                conts.push(TypeCont::Paren);
                continue 'expect_atom;
            } else if self.src[self.pos..].starts_with("μ".as_bytes()) {
                self.pos += "μ".len();
                let name = self.parse_name()?;
                let t = self.alloc_type(TypeTag::Nil, 0, 0);
                let old = self.aliases.insert(name.clone(), t);
                self.need(".")?;
                conts.push(TypeCont::Mu { name, t, old, at });
                continue 'expect_atom;
            } else if self.peek() == Some(b'@') {
                self.pos += 1;
                let idx = self.parse_book_ref()?;
                let def = &self.book.defs[idx as usize];
                if def.alias_type == 0 {
                    return self.fail(at, format!("unknown type @{idx}"));
                }
                def.alias_type
            } else {
                let name = self.parse_name()?;
                if let Some(&alias_ty) = self.aliases.get(&name) {
                    alias_ty
                } else if name == "U64" {
                    self.book.u64_type
                } else {
                    return self.fail(at, format!("unknown type {name}"));
                }
            };

            loop {
                if self.take("&") {
                    conts.push(TypeCont::AndLhs(ty));
                    continue 'expect_atom;
                }
                while let Some(TypeCont::AndLhs(_)) = conts.last() {
                    let Some(TypeCont::AndLhs(lhs)) = conts.pop() else {
                        unreachable!()
                    };
                    ty = self.alloc_type(TypeTag::And, lhs, ty);
                }
                if self.take("|") {
                    conts.push(TypeCont::SumLhs(ty));
                    continue 'expect_atom;
                }
                while let Some(TypeCont::SumLhs(_)) = conts.last() {
                    let Some(TypeCont::SumLhs(lhs)) = conts.pop() else {
                        unreachable!()
                    };
                    ty = self.alloc_type(TypeTag::Sum, lhs, ty);
                }
                match conts.pop() {
                    None => return Ok(ty),
                    Some(TypeCont::Paren) => {
                        self.need(")")?;
                    }
                    Some(TypeCont::Mu { name, t, old, at }) => {
                        let mut body_node = self.get_type(ty);
                        if body_node.tag != TypeTag::Nil {
                            body_node.unroll = if body_node.unroll != 0 {
                                body_node.unroll
                            } else if !self.is_own_type(ty) {
                                ty
                            } else {
                                0
                            };
                        }
                        self.set_type(t, body_node);
                        if let Some(prev) = old {
                            self.aliases.insert(name, prev);
                        } else {
                            self.aliases.remove(&name);
                        }
                        if self.get_type(t).tag == TypeTag::Nil {
                            return self.fail(at, "a fixed point of nothing");
                        }
                        ty = t;
                    }
                    Some(TypeCont::AndLhs(_) | TypeCont::SumLhs(_)) => unreachable!(),
                }
            }
        }
    }

    #[inline]
    fn alloc_term_line(&mut self, line: u32, kind: TermKind) -> u32 {
        let id = self.terms.len() as u32;
        self.terms.push(Term { line, kind, ty: 0 });
        id
    }

    fn get_or_reserve_fun(&mut self, name: &str) -> u32 {
        if let Some(&idx) = self.fun_map.get(name) {
            return idx;
        }
        let idx = self.funs.len() as u32;
        self.fun_map.insert(name.to_string(), idx);
        self.funs.push(LocalFunSlot {
            name: name.to_string(),
            defined: false,
            arg_type: 0,
            ret_type: 0,
            tree: 0,
        });
        idx
    }

    fn record_book_dep(&mut self, book_idx: u32) {
        if self.book_deps_seen.insert(book_idx) {
            self.book_deps.push(book_idx);
        }
    }

    #[inline]
    fn take_op(&mut self) -> Option<Op> {
        self.skip();
        match self.peek()? {
            b'+' => {
                self.pos += 1;
                Some(Op::Add)
            }
            b'-' => {
                self.pos += 1;
                Some(Op::Sub)
            }
            b'*' => {
                if self.mode == SpecMode::Rollup {
                    if self.src.get(self.pos + 1..self.pos + 3) == Some(b"^~") {
                        self.pos += 3;
                        return Some(Op::Clh);
                    }
                    if self.src.get(self.pos + 1) == Some(&b'~') {
                        self.pos += 2;
                        return Some(Op::Clm);
                    }
                }
                if self.src.get(self.pos + 1) == Some(&b'^') {
                    self.pos += 2;
                    Some(Op::Mlh)
                } else {
                    self.pos += 1;
                    Some(Op::Mul)
                }
            }
            b'/' => {
                self.pos += 1;
                Some(Op::Div)
            }
            b'%' => {
                self.pos += 1;
                Some(Op::Mod)
            }
            b'&' => {
                self.pos += 1;
                Some(Op::And)
            }
            b'|' => {
                self.pos += 1;
                Some(Op::Ior)
            }
            b'^' => {
                self.pos += 1;
                Some(Op::Xor)
            }
            b'<' => {
                if self.src.get(self.pos + 1) == Some(&b'<') {
                    self.pos += 2;
                    Some(Op::Shl)
                } else {
                    self.pos += 1;
                    Some(Op::Lth)
                }
            }
            b'>' if self.src.get(self.pos + 1) == Some(&b'>') => {
                self.pos += 2;
                Some(Op::Shr)
            }
            b'=' if self.src.get(self.pos + 1) == Some(&b'=') => {
                self.pos += 2;
                Some(Op::Eql)
            }
            b'~' if self.mode == SpecMode::Rollup && self.src.get(self.pos + 1) == Some(&b'@') => {
                self.pos += 2;
                Some(Op::Rdb)
            }
            _ => None,
        }
    }

    #[inline]
    fn finish_arm_sep(&mut self) -> Result<(), String> {
        if !self.take(";") {
            self.skip();
            if self.peek() != Some(b'}') {
                return self.fail(self.pos, "expected ; or }");
            }
        }
        Ok(())
    }

    /// Iterative zero-host-recursion `λ`-tree and expression parser (`O(N)` time, `O(1)` `cur_line`
    /// tracking, safe on 64 KiB deeply nested `+`/`(`/`,`/`λ{}` inputs on small worker stacks).
    fn parse_tree(&mut self) -> Result<u32, String> {
        enum AstCont {
            TreeGet {
                line: u32,
            },
            TreeUni {
                line: u32,
            },
            TreeLam {
                line: u32,
                name: String,
                mark: VarMark,
            },
            TreeMatNeg {
                line: u32,
            },
            TreeMatPos {
                line: u32,
                neg: u32,
            },
            TermInj {
                line: u32,
                side: u8,
            },
            TermOprLeft {
                line: u32,
            },
            TermOprRight {
                line: u32,
                op: Op,
                a: u32,
            },
            TupOpen {
                elem_start_line: u32,
            },
            CallOpen {
                call_line: u32,
                target: CallTarget,
                is_book_non_alias: Option<u32>,
                elem_start_line: u32,
            },
            TupLhs {
                pair_line: u32,
                a: u32,
                next_elem_start_line: u32,
            },
        }

        let mut conts: Vec<AstCont> = Vec::with_capacity(32);
        let mut in_tree = true;

        'parse_next: loop {
            if in_tree {
                self.skip();
                let at = self.pos;
                let line = self.cur_line;
                if self.src[self.pos..].starts_with("λ".as_bytes()) {
                    self.pos += "λ".len();
                    self.skip();
                    let mut mark = VarMark::Once;
                    match self.peek() {
                        Some(b'!') => {
                            self.pos += 1;
                            conts.push(AstCont::TreeGet { line });
                            continue 'parse_next;
                        }
                        Some(b'$') => {
                            self.pos += 1;
                            conts.push(AstCont::TreeUni { line });
                            continue 'parse_next;
                        }
                        Some(b'{') => {
                            self.pos += 1;
                            if self.take("-:") {
                                conts.push(AstCont::TreeMatNeg { line });
                                continue 'parse_next;
                            }
                            if self.take("+:") {
                                conts.push(AstCont::TreeMatPos { line, neg: 0 });
                                continue 'parse_next;
                            }
                            self.need("}")?;
                            return self.fail(at, "a λ{} with no arm");
                        }
                        Some(b'-') => {
                            self.pos += 1;
                            mark = VarMark::Erase;
                        }
                        Some(b'+') => {
                            self.pos += 1;
                            mark = VarMark::Any;
                        }
                        _ => {}
                    }
                    let name = self.parse_name()?;
                    if self.vars_in_scope.contains_key(&name) {
                        return self.fail(at, format!("{name} is bound twice"));
                    }
                    self.need(".")?;
                    let var_idx = self.vars_len;
                    self.vars_len += 1;
                    self.vars_in_scope.insert(name.clone(), var_idx);
                    conts.push(AstCont::TreeLam { line, name, mark });
                    continue 'parse_next;
                }
                in_tree = false;
            }

            // Term mode (`in_tree == false`)
            self.skip();
            let at = self.pos;
            let line = self.cur_line;
            let Some(c) = self.peek() else {
                return self.fail(at, "unexpected end of input");
            };
            let mut val: u32 = match c {
                b'$' => {
                    self.pos += 1;
                    self.alloc_term_line(line, TermKind::One)
                }
                b'[' => {
                    self.pos += 1;
                    conts.push(AstCont::TermOprLeft { line });
                    continue 'parse_next;
                }
                b'+' | b'-' => {
                    self.pos += 1;
                    let side = u8::from(c == b'+');
                    conts.push(AstCont::TermInj { line, side });
                    continue 'parse_next;
                }
                b'(' => {
                    self.pos += 1;
                    self.skip();
                    conts.push(AstCont::TupOpen {
                        elem_start_line: self.cur_line,
                    });
                    continue 'parse_next;
                }
                b'@' => {
                    self.pos += 1;
                    let idx = self.parse_book_ref()?;
                    let (is_alias, is_const) = {
                        let d = &self.book.defs[idx as usize];
                        (d.alias_type != 0, d.alias_type == 0 && d.arg_type == 0)
                    };
                    if self.take("(") {
                        self.skip();
                        conts.push(AstCont::CallOpen {
                            call_line: line,
                            target: CallTarget::Book(idx),
                            is_book_non_alias: (!is_alias).then_some(idx),
                            elem_start_line: self.cur_line,
                        });
                        continue 'parse_next;
                    }
                    if is_alias || !is_const {
                        return self.fail(
                            at,
                            format!("@{idx} is no variable, and no constant defined above"),
                        );
                    }
                    self.record_book_dep(idx);
                    self.alloc_term_line(
                        line,
                        TermKind::Cal {
                            target: CallTarget::Book(idx),
                            arg: 0,
                        },
                    )
                }
                b'0'..=b'9' => {
                    let hex = self.src[self.pos..].starts_with(b"0x");
                    if hex {
                        self.pos += 2;
                        let hex_start = self.pos;
                        while self.peek().is_some_and(|b| b.is_ascii_hexdigit()) {
                            self.pos += 1;
                        }
                        if self.pos == hex_start {
                            return self.fail(at, "expected a hex digit");
                        }
                        let s = std::str::from_utf8(&self.src[hex_start..self.pos]).unwrap();
                        let num = u64::from_str_radix(s, 16).map_err(|_| {
                            format!("line {}: a number past 2^64", self.line_at(at))
                        })?;
                        self.alloc_term_line(line, TermKind::Num { val: num })
                    } else {
                        let dec_start = self.pos;
                        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                            self.pos += 1;
                        }
                        let s = std::str::from_utf8(&self.src[dec_start..self.pos]).unwrap();
                        let num: u64 = s.parse().map_err(|_| {
                            format!("line {}: a number past 2^64", self.line_at(at))
                        })?;
                        self.alloc_term_line(line, TermKind::Num { val: num })
                    }
                }
                _ => {
                    let name = self.parse_name()?;
                    if let Some(&var_idx) = self.vars_in_scope.get(&name) {
                        self.alloc_term_line(line, TermKind::Var { var_idx })
                    } else if self.take("(") {
                        self.skip();
                        let fid = self.get_or_reserve_fun(&name);
                        conts.push(AstCont::CallOpen {
                            call_line: line,
                            target: CallTarget::Local(fid),
                            is_book_non_alias: None,
                            elem_start_line: self.cur_line,
                        });
                        continue 'parse_next;
                    } else if let Some(&fid) = self.fun_map.get(&name) {
                        let slot = &self.funs[fid as usize];
                        if slot.defined && slot.arg_type == 0 {
                            self.alloc_term_line(
                                line,
                                TermKind::Cal {
                                    target: CallTarget::Local(fid),
                                    arg: 0,
                                },
                            )
                        } else {
                            return self.fail(
                                at,
                                format!("{name} is no variable, and no constant defined above"),
                            );
                        }
                    } else {
                        return self.fail(
                            at,
                            format!("{name} is no variable, and no constant defined above"),
                        );
                    }
                }
            };

            // Unwind continuations with `val`
            loop {
                match conts.pop() {
                    None => return Ok(val),
                    Some(AstCont::TermInj { line, side }) => {
                        val = self.alloc_term_line(line, TermKind::Inj { side, inner: val });
                    }
                    Some(AstCont::TermOprLeft { line }) => {
                        let Some(op) = self.take_op() else {
                            return self.fail(self.pos, "expected an operation");
                        };
                        conts.push(AstCont::TermOprRight { line, op, a: val });
                        in_tree = false;
                        continue 'parse_next;
                    }
                    Some(AstCont::TermOprRight { line, op, a }) => {
                        self.need("]")?;
                        val = self.alloc_term_line(line, TermKind::Opr { op, a, b: val });
                    }
                    Some(AstCont::TupOpen { elem_start_line }) => {
                        if !self.take(")") {
                            self.need(",")?;
                            let next_start = self.cur_line;
                            conts.push(AstCont::TupOpen { elem_start_line });
                            conts.push(AstCont::TupLhs {
                                pair_line: elem_start_line,
                                a: val,
                                next_elem_start_line: next_start,
                            });
                            in_tree = false;
                            continue 'parse_next;
                        }
                    }
                    Some(AstCont::CallOpen {
                        call_line,
                        target,
                        is_book_non_alias,
                        elem_start_line,
                    }) => {
                        if self.take(")") {
                            if let Some(bid) = is_book_non_alias {
                                self.record_book_dep(bid);
                            }
                            val =
                                self.alloc_term_line(call_line, TermKind::Cal { target, arg: val });
                        } else {
                            self.need(",")?;
                            self.skip();
                            let next_start = self.cur_line;
                            conts.push(AstCont::CallOpen {
                                call_line,
                                target,
                                is_book_non_alias,
                                elem_start_line,
                            });
                            conts.push(AstCont::TupLhs {
                                pair_line: elem_start_line,
                                a: val,
                                next_elem_start_line: next_start,
                            });
                            in_tree = false;
                            continue 'parse_next;
                        }
                    }
                    Some(AstCont::TupLhs {
                        pair_line,
                        a,
                        next_elem_start_line,
                    }) => {
                        if self.take(")") {
                            val = self.alloc_term_line(pair_line, TermKind::Tup { a, b: val });
                            // Continue unwinding remaining TupLhs frames and finish the enclosing TupOpen/CallOpen!
                            while let Some(AstCont::TupLhs { .. }) = conts.last() {
                                let Some(AstCont::TupLhs {
                                    pair_line: pl,
                                    a: lhs_a,
                                    ..
                                }) = conts.pop()
                                else {
                                    unreachable!()
                                };
                                val = self.alloc_term_line(pl, TermKind::Tup { a: lhs_a, b: val });
                            }
                            match conts.pop() {
                                Some(AstCont::TupOpen { .. }) => {}
                                Some(AstCont::CallOpen {
                                    call_line,
                                    target,
                                    is_book_non_alias,
                                    ..
                                }) => {
                                    if let Some(bid) = is_book_non_alias {
                                        self.record_book_dep(bid);
                                    }
                                    val = self.alloc_term_line(
                                        call_line,
                                        TermKind::Cal { target, arg: val },
                                    );
                                }
                                _ => unreachable!(),
                            }
                        } else {
                            self.need(",")?;
                            self.skip();
                            let next_start = self.cur_line;
                            conts.push(AstCont::TupLhs {
                                pair_line,
                                a,
                                next_elem_start_line,
                            });
                            conts.push(AstCont::TupLhs {
                                pair_line: next_elem_start_line,
                                a: val,
                                next_elem_start_line: next_start,
                            });
                            in_tree = false;
                            continue 'parse_next;
                        }
                    }
                    Some(AstCont::TreeGet { line }) => {
                        val = self.alloc_term_line(line, TermKind::Get { body: val });
                    }
                    Some(AstCont::TreeUni { line }) => {
                        val = self.alloc_term_line(line, TermKind::Uni { body: val });
                    }
                    Some(AstCont::TreeLam { line, name, mark }) => {
                        self.vars_in_scope.remove(&name);
                        self.vars_len -= 1;
                        val = self.alloc_term_line(
                            line,
                            TermKind::Lam {
                                name,
                                mark,
                                body: val,
                            },
                        );
                    }
                    Some(AstCont::TreeMatNeg { line }) => {
                        self.finish_arm_sep()?;
                        if self.take("+:") {
                            conts.push(AstCont::TreeMatPos { line, neg: val });
                            in_tree = true;
                            continue 'parse_next;
                        }
                        self.need("}")?;
                        val = self.alloc_term_line(line, TermKind::Mat { neg: val, pos: 0 });
                    }
                    Some(AstCont::TreeMatPos { line, neg }) => {
                        self.finish_arm_sep()?;
                        self.need("}")?;
                        val = self.alloc_term_line(line, TermKind::Mat { neg, pos: val });
                    }
                }
            }
        }
    }

    fn parse_file(&mut self) -> Result<Option<u32>, String> {
        let mut last_fun = None;
        loop {
            self.skip();
            if self.pos >= self.src.len() {
                break;
            }
            let at = self.pos;
            let name = self.parse_name()?;
            if self.take("=") {
                if self.aliases.contains_key(&name) {
                    return self.fail(at, format!("{name} is defined twice"));
                }
                let ty = self.parse_type()?;
                self.need(";")?;
                self.aliases.insert(name.clone(), ty);
                if !self.loose {
                    self.pending_book_defs.push((name, ty, None));
                }
                continue;
            }
            self.need(":")?;
            let fid = self.get_or_reserve_fun(&name);
            if self.funs[fid as usize].defined {
                return self.fail(at, format!("{name} is defined twice"));
            }
            let first_ty = self.parse_type()?;
            let (arg_type, ret_type) = if self.take("→") {
                (first_ty, self.parse_type()?)
            } else {
                (0, first_ty)
            };
            self.need("=")?;
            let tree = self.parse_tree()?;
            self.need(";")?;
            let slot = &mut self.funs[fid as usize];
            slot.defined = true;
            slot.arg_type = arg_type;
            slot.ret_type = ret_type;
            slot.tree = tree;
            last_fun = Some(fid);
            if !self.loose {
                self.pending_book_defs.push((name, 0, Some(fid)));
            }
        }
        Ok(last_fun)
    }
}

/// Truncate raw source bytes at the first NUL (`0x00`) byte (`SPEC.md` section 6) *before* any
/// UTF-8 or token scanning, and enforce `< FILE_MOST` (`2^16`).
///
/// Arbitrary post-NUL bytes (including non-UTF-8 byte sequences) are ignored cleanly.
pub fn sanitize_source_bytes(raw: &[u8]) -> Result<&[u8], String> {
    let end = raw.iter().position(|&b| b == 0).unwrap_or(raw.len());
    if end >= FILE_MOST {
        return Err("the program is too big".to_string());
    }
    Ok(&raw[..end])
}

/// Load a file from `&str` and commit its definitions to `book` under `book.spec_mode`.
///
/// On failure, `book` is rolled back cleanly to its state prior to the call.
/// A file that adds zero definitions leaves nothing in `book.files`.
pub fn book_load(book: &mut Book, text: &str) -> Result<u32, String> {
    book_load_bytes_with_mode(book, text.as_bytes(), book.spec_mode)
}

/// Load a file from `&str` and commit its definitions to `book` under explicit `mode`.
pub fn book_load_with_mode(book: &mut Book, text: &str, mode: SpecMode) -> Result<u32, String> {
    book_load_bytes_with_mode(book, text.as_bytes(), mode)
}

/// Load a file from raw `&[u8]` (truncated at the first `0x00` byte before UTF-8/ASCII scanning)
/// and commit its definitions to `book` under `book.spec_mode`.
pub fn book_load_bytes(book: &mut Book, raw: &[u8]) -> Result<u32, String> {
    let mode = book.spec_mode;
    book_load_bytes_with_mode(book, raw, mode)
}

/// Load a file from raw `&[u8]` (truncated at the first `0x00` byte) under explicit `mode`.
pub fn book_load_bytes_with_mode(
    book: &mut Book,
    raw: &[u8],
    mode: SpecMode,
) -> Result<u32, String> {
    let clean = sanitize_source_bytes(raw)?;
    let byte_len = clean.len();
    let mark = book.mark();
    let res = (|| -> Result<LoadedFile, String> {
        let mut p = Parser::new(clean, book, mode, false);
        let last_fun = p.parse_file()?;
        // Verify all forward-referenced local calls were defined
        let mut funs = Vec::with_capacity(p.funs.len());
        for f in &p.funs {
            if !f.defined {
                return Err(format!("{} is not defined", f.name));
            }
            funs.push(FunDef {
                name: f.name.clone(),
                arg_type: f.arg_type,
                ret_type: f.ret_type,
                tree: f.tree,
                shape: HeadShape::default(),
            });
        }
        let types_from = p.types_from;
        let pending_defs = std::mem::take(&mut p.pending_book_defs);
        let mut loaded = LoadedFile {
            text: String::from_utf8_lossy(clean).into_owned(),
            byte_len,
            funs,
            terms: p.terms,
            body_uses: Vec::new(),
            book_deps: p.book_deps,
            body_types: Vec::new(),
            last_fun,
        };
        check_file_with_mode(p.book, &mut loaded, false, types_from, mode)?;
        for f in &mut loaded.funs {
            f.shape = compute_head_shape_with_mode(
                p.book,
                &loaded.body_types,
                &loaded.terms,
                f.tree,
                mode,
            );
        }
        let file_idx = p.book.files.len() as u32;
        for (name, alias_type, fun_idx) in pending_defs {
            if alias_type != 0 {
                p.book.defs.push(BookDef {
                    name,
                    alias_type,
                    arg_type: 0,
                    ret_type: 0,
                    file_idx,
                    fun_idx: 0,
                    intrinsic: None,
                });
            } else {
                let fi = fun_idx.unwrap();
                let fd = &loaded.funs[fi as usize];
                p.book.defs.push(BookDef {
                    name,
                    alias_type: 0,
                    arg_type: fd.arg_type,
                    ret_type: fd.ret_type,
                    file_idx,
                    fun_idx: fi,
                    intrinsic: None,
                });
            }
        }
        Ok(loaded)
    })();

    match res {
        Ok(loaded) => {
            let added = book.defs.len() as u32 - mark.defs;
            if added > 0 {
                let types_end = book.types.len() as u32;
                book.files.push(BookFile {
                    text: loaded.text.clone(),
                    byte_len: loaded.byte_len,
                    book_start: mark.defs,
                    types_start: mark.types,
                    types_end,
                    parsed: loaded,
                });
            } else {
                // File added no entries: restore types mark (empty file keeps nothing).
                book.undo(mark);
            }
            Ok(added)
        }
        Err(err) => {
            book.undo(mark);
            Err(err)
        }
    }
}

/// Load a transient transaction body from `&str` against `book` under `book.spec_mode`
/// without mutating `book`.
pub fn body_load(book: &mut Book, text: &str) -> Result<LoadedFile, String> {
    let mode = book.spec_mode;
    body_load_bytes_with_mode(book, text.as_bytes(), mode)
}

/// Load a transient transaction body from `&str` against `book` under explicit `mode`.
pub fn body_load_with_mode(
    book: &mut Book,
    text: &str,
    mode: SpecMode,
) -> Result<LoadedFile, String> {
    body_load_bytes_with_mode(book, text.as_bytes(), mode)
}

/// Load a transient transaction body from raw `&[u8]` (truncated at the first `0x00` byte before
/// UTF-8/ASCII scanning) against `book` under `book.spec_mode` without mutating `book`.
pub fn body_load_bytes(book: &mut Book, raw: &[u8]) -> Result<LoadedFile, String> {
    let mode = book.spec_mode;
    body_load_bytes_with_mode(book, raw, mode)
}

/// Load a transient transaction body from raw `&[u8]` (truncated at the first `0x00` byte)
/// against `book` under explicit `mode` without mutating `book`.
pub fn body_load_bytes_with_mode(
    book: &mut Book,
    raw: &[u8],
    mode: SpecMode,
) -> Result<LoadedFile, String> {
    let clean = sanitize_source_bytes(raw)?;
    let byte_len = clean.len();
    let mut p = Parser::new(clean, book, mode, true);
    let last_fun = p.parse_file()?;
    let mut funs = Vec::with_capacity(p.funs.len());
    for f in &p.funs {
        if !f.defined {
            return Err(format!("{} is not defined", f.name));
        }
        funs.push(FunDef {
            name: f.name.clone(),
            arg_type: f.arg_type,
            ret_type: f.ret_type,
            tree: f.tree,
            shape: HeadShape::default(),
        });
    }
    let mut loaded = LoadedFile {
        text: String::from_utf8_lossy(clean).into_owned(),
        byte_len,
        funs,
        terms: p.terms,
        body_uses: Vec::new(),
        book_deps: p.book_deps,
        body_types: p.body_types,
        last_fun,
    };
    check_file_with_mode(p.book, &mut loaded, true, 0, mode)?;
    for f in &mut loaded.funs {
        f.shape = compute_head_shape_with_mode(
            p.book,
            &loaded.body_types,
            &loaded.terms,
            f.tree,
            mode,
        );
    }
    Ok(loaded)
}
