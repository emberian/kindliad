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
    book: &'a mut Book,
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
    fn new(src: &'a [u8], book: &'a mut Book, loose: bool) -> Self {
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
            book,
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

    fn parse_type_atom(&mut self) -> Result<u32, String> {
        self.skip();
        let at = self.pos;
        if self.take("⊤") {
            return Ok(self.alloc_type(TypeTag::Top, 0, 0));
        }
        if self.take("⊥") {
            return Ok(self.alloc_type(TypeTag::Bot, 0, 0));
        }
        if self.take("(") {
            let t = self.parse_type()?;
            self.need(")")?;
            return Ok(t);
        }
        if self.take("μ") {
            let name = self.parse_name()?;
            let t = self.alloc_type(TypeTag::Nil, 0, 0);
            let old = self.aliases.insert(name.clone(), t);
            self.need(".")?;
            let body = self.parse_type()?;
            let mut body_node = self.get_type(body);
            if body_node.tag != TypeTag::Nil {
                body_node.unroll = if body_node.unroll != 0 {
                    body_node.unroll
                } else if !self.is_own_type(body) {
                    body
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
            return Ok(t);
        }
        if self.take("@") {
            let idx = self.parse_book_ref()?;
            let def = &self.book.defs[idx as usize];
            if def.alias_type == 0 {
                return self.fail(at, format!("unknown type @{idx}"));
            }
            return Ok(def.alias_type);
        }
        let name = self.parse_name()?;
        if let Some(&ty) = self.aliases.get(&name) {
            return Ok(ty);
        }
        if name == "U64" {
            return Ok(self.book.u64_type);
        }
        self.fail(at, format!("unknown type {name}"))
    }

    fn parse_type_and(&mut self) -> Result<u32, String> {
        let a = self.parse_type_atom()?;
        if self.take("&") {
            let b = self.parse_type_and()?;
            Ok(self.alloc_type(TypeTag::And, a, b))
        } else {
            Ok(a)
        }
    }

    fn parse_type(&mut self) -> Result<u32, String> {
        let a = self.parse_type_and()?;
        if self.take("|") {
            let b = self.parse_type()?;
            Ok(self.alloc_type(TypeTag::Sum, a, b))
        } else {
            Ok(a)
        }
    }

    fn alloc_term(&mut self, offset: usize, kind: TermKind) -> u32 {
        let id = self.terms.len() as u32;
        let line = self.line_at(offset);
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

    fn parse_term_tup(&mut self) -> Result<u32, String> {
        let start = self.pos;
        let a = self.parse_term()?;
        if self.take(")") {
            return Ok(a);
        }
        self.need(",")?;
        let b = self.parse_term_tup()?;
        Ok(self.alloc_term(start, TermKind::Tup { a, b }))
    }

    fn parse_term(&mut self) -> Result<u32, String> {
        self.skip();
        let at = self.pos;
        let Some(c) = self.peek() else {
            return self.fail(at, "unexpected end of input");
        };
        match c {
            b'$' => {
                self.pos += 1;
                Ok(self.alloc_term(at, TermKind::One))
            }
            b'[' => {
                self.pos += 1;
                let a = self.parse_term()?;
                let mut found_op = None;
                for (op, text) in Op::ALL {
                    if self.take(text) {
                        found_op = Some(op);
                        break;
                    }
                }
                let Some(op) = found_op else {
                    return self.fail(self.pos, "expected an operation");
                };
                let b = self.parse_term()?;
                self.need("]")?;
                Ok(self.alloc_term(at, TermKind::Opr { op, a, b }))
            }
            b'+' | b'-' => {
                self.pos += 1;
                let side = u8::from(c == b'+');
                let inner = self.parse_term()?;
                Ok(self.alloc_term(at, TermKind::Inj { side, inner }))
            }
            b'(' => {
                self.pos += 1;
                self.parse_term_tup()
            }
            b'@' => {
                self.pos += 1;
                let idx = self.parse_book_ref()?;
                let (is_alias, is_const) = {
                    let d = &self.book.defs[idx as usize];
                    (d.alias_type != 0, d.alias_type == 0 && d.arg_type == 0)
                };
                if self.take("(") {
                    let arg = self.parse_term_tup()?;
                    if !is_alias {
                        self.record_book_dep(idx);
                    }
                    return Ok(self.alloc_term(
                        at,
                        TermKind::Cal {
                            target: CallTarget::Book(idx),
                            arg,
                        },
                    ));
                }
                if is_alias || !is_const {
                    return self.fail(
                        at,
                        format!("@{idx} is no variable, and no constant defined above"),
                    );
                }
                self.record_book_dep(idx);
                Ok(self.alloc_term(
                    at,
                    TermKind::Cal {
                        target: CallTarget::Book(idx),
                        arg: 0,
                    },
                ))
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
                    let val = u64::from_str_radix(s, 16)
                        .map_err(|_| format!("line {}: a number past 2^64", self.line_at(at)))?;
                    Ok(self.alloc_term(at, TermKind::Num { val }))
                } else {
                    let dec_start = self.pos;
                    while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        self.pos += 1;
                    }
                    let s = std::str::from_utf8(&self.src[dec_start..self.pos]).unwrap();
                    let val: u64 = s
                        .parse()
                        .map_err(|_| format!("line {}: a number past 2^64", self.line_at(at)))?;
                    Ok(self.alloc_term(at, TermKind::Num { val }))
                }
            }
            _ => {
                let name = self.parse_name()?;
                if let Some(&var_idx) = self.vars_in_scope.get(&name) {
                    return Ok(self.alloc_term(at, TermKind::Var { var_idx }));
                }
                if self.take("(") {
                    let arg = self.parse_term_tup()?;
                    let fid = self.get_or_reserve_fun(&name);
                    return Ok(self.alloc_term(
                        at,
                        TermKind::Cal {
                            target: CallTarget::Local(fid),
                            arg,
                        },
                    ));
                }
                // Must be a constant already defined above in this file.
                if let Some(&fid) = self.fun_map.get(&name) {
                    let slot = &self.funs[fid as usize];
                    if slot.defined && slot.arg_type == 0 {
                        return Ok(self.alloc_term(
                            at,
                            TermKind::Cal {
                                target: CallTarget::Local(fid),
                                arg: 0,
                            },
                        ));
                    }
                }
                self.fail(
                    at,
                    format!("{name} is no variable, and no constant defined above"),
                )
            }
        }
    }

    fn parse_arm(&mut self, sign: &str) -> Result<u32, String> {
        if !self.take(sign) {
            return Ok(0);
        }
        let body = self.parse_tree()?;
        if !self.take(";") {
            self.skip();
            if self.peek() != Some(b'}') {
                return self.fail(self.pos, "expected ; or }");
            }
        }
        Ok(body)
    }

    fn parse_tree(&mut self) -> Result<u32, String> {
        self.skip();
        let at = self.pos;
        if !self.take("λ") {
            return self.parse_term();
        }
        self.skip();
        let mut mark = VarMark::Once;
        match self.peek() {
            Some(b'!') => {
                self.pos += 1;
                let body = self.parse_tree()?;
                return Ok(self.alloc_term(at, TermKind::Get { body }));
            }
            Some(b'$') => {
                self.pos += 1;
                let body = self.parse_tree()?;
                return Ok(self.alloc_term(at, TermKind::Uni { body }));
            }
            Some(b'{') => {
                self.pos += 1;
                let neg = self.parse_arm("-:")?;
                let pos = self.parse_arm("+:")?;
                self.need("}")?;
                if neg == 0 && pos == 0 {
                    return self.fail(at, "a λ{} with no arm");
                }
                return Ok(self.alloc_term(at, TermKind::Mat { neg, pos }));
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
        let body = self.parse_tree()?;
        self.vars_in_scope.remove(&name);
        self.vars_len -= 1;
        Ok(self.alloc_term(at, TermKind::Lam { name, mark, body }))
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
        let mut p = Parser::new(clean, book, false);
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
                });
            }
        }
        Ok(loaded)
    })();

    match res {
        Ok(loaded) => {
            let added = book.defs.len() as u32 - mark.defs;
            if added > 0 {
                book.files.push(BookFile {
                    text: loaded.text.clone(),
                    byte_len: loaded.byte_len,
                    book_start: mark.defs,
                    types_start: mark.types,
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
    let mut p = Parser::new(clean, book, true);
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
