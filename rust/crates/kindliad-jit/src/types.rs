//! Core AST, type graph, Book, and shape definitions for NanoBend (`SPEC.md` section 6).

use std::collections::HashMap;

use kindliad_sha3::SpecMode;

/// High bit marking a type node that belongs to a transient Tx body rather than the Book.
pub const BODY_TYPE_BIT: u32 = 1 << 30;

/// Maximum source size accepted by the NanoBend loader (`SPEC.md` section 2: `< 2^16`).
pub const FILE_MOST: usize = 1 << 16;

/// Work costs for reaching a Book file (`SPEC.md` section 2 & `nanobend.c`).
pub const REACH_WORK: u64 = 1 << 12;
pub const REACH_BYTE: u64 = 1 << 6;

/// Type graph node tag (matching `nanobend.c`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum TypeTag {
    Nil = 0,
    Bot = 1,
    Top = 2,
    U64 = 3,
    Sum = 4,
    And = 5,
}

impl TypeTag {
    #[inline]
    pub fn has_cells(self) -> bool {
        matches!(self, TypeTag::Sum | TypeTag::And)
    }
}

/// One node in the equi-recursive type graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeNode {
    pub tag: TypeTag,
    pub a: u32,
    pub b: u32,
    /// Non-zero when this intra-file `μ` node transparently unrolls an imported `@N`
    /// Book type (`DIVERGENCE.md` D3 / `Kindliad/NanoBend/TypeEq.lean`).
    pub unroll: u32,
}

impl TypeNode {
    pub const NIL: Self = Self {
        tag: TypeTag::Nil,
        a: 0,
        b: 0,
        unroll: 0,
    };
}

/// All 13 total `U64` binary operations in exact `nanobend.c` parse/opcode order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Op {
    Add = 0,
    Sub = 1,
    Mlh = 2,
    Mul = 3,
    Div = 4,
    Mod = 5,
    And = 6,
    Ior = 7,
    Xor = 8,
    Shl = 9,
    Shr = 10,
    Eql = 11,
    Lth = 12,
}

impl Op {
    /// Ordered table for parsing (`*^` MUST precede `*`).
    pub const ALL: [(Op, &'static str); 13] = [
        (Op::Add, "+"),
        (Op::Sub, "-"),
        (Op::Mlh, "*^"),
        (Op::Mul, "*"),
        (Op::Div, "/"),
        (Op::Mod, "%"),
        (Op::And, "&"),
        (Op::Ior, "|"),
        (Op::Xor, "^"),
        (Op::Shl, "<<"),
        (Op::Shr, ">>"),
        (Op::Eql, "=="),
        (Op::Lth, "<"),
    ];

    #[inline]
    pub fn is_cmp(self) -> bool {
        matches!(self, Op::Eql | Op::Lth)
    }

    /// Total `U64` evaluation matching `SPEC.md` section 6.
    /// Comparisons return `3` (`+$`) when true and `2` (`-$`) when false.
    #[inline]
    pub fn eval(self, a: u64, b: u64) -> u64 {
        match self {
            Op::Add => a.wrapping_add(b),
            Op::Sub => a.wrapping_sub(b),
            Op::Mlh => (((a as u128) * (b as u128)) >> 64) as u64,
            Op::Mul => a.wrapping_mul(b),
            Op::Div => {
                if b == 0 {
                    0
                } else {
                    a / b
                }
            }
            Op::Mod => {
                if b == 0 {
                    0
                } else {
                    a % b
                }
            }
            Op::And => a & b,
            Op::Ior => a | b,
            Op::Xor => a ^ b,
            Op::Shl => {
                if b >= 64 {
                    0
                } else {
                    a << b
                }
            }
            Op::Shr => {
                if b >= 64 {
                    0
                } else {
                    a >> b
                }
            }
            Op::Eql => {
                if a == b {
                    3
                } else {
                    2
                }
            }
            Op::Lth => {
                if a < b {
                    3
                } else {
                    2
                }
            }
        }
    }
}

/// Linearity annotation on a `λ` binder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum VarMark {
    Erase = 0,
    Once = 1,
    Any = 2,
}

/// Target of a call or constant mention.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallTarget {
    /// Local definition index in the current file's `funs` table.
    Local(u32),
    /// Global Book entry index (`@N`).
    Book(u32),
}

/// A NanoBend AST node (expression or `λ` pattern tree).
#[derive(Clone, Debug)]
pub enum TermKind {
    Var { var_idx: u32 },
    One,
    Inj { side: u8, inner: u32 },
    Tup { a: u32, b: u32 },
    Cal { target: CallTarget, arg: u32 },
    Num { val: u64 },
    Opr { op: Op, a: u32, b: u32 },
    Lam { name: String, mark: VarMark, body: u32 },
    Uni { body: u32 },
    Get { body: u32 },
    Mat { neg: u32, pos: u32 },
}

#[derive(Clone, Debug)]
pub struct Term {
    pub line: u32,
    pub kind: TermKind,
    pub ty: u32,
}

impl Term {
    #[inline]
    pub fn is_lam_tree(&self) -> bool {
        matches!(
            self.kind,
            TermKind::Lam { .. } | TermKind::Uni { .. } | TermKind::Get { .. } | TermKind::Mat { .. }
        )
    }
}

/// Function argument shape computed by `head_new` (matching `nanobend.c` lines 3381-3484).
///
/// Each element is `0` for a non-unboxed leaf value, or the `TermId` of the `λ!` (`Get`)
/// that takes apart a pair of the function's shape (in preorder: pair before its children).
#[derive(Clone, Debug, Default)]
pub struct HeadShape {
    pub nodes: Vec<u32>,
}

impl HeadShape {
    /// Number of pairs in this function's shape.
    #[inline]
    pub fn pair_count(&self) -> usize {
        self.nodes.iter().filter(|&&x| x != 0).count()
    }
}

/// One function or constant definition in a loaded file.
#[derive(Clone, Debug)]
pub struct FunDef {
    pub name: String,
    /// `0` (`Nil`) for a constant, otherwise the argument type ID.
    pub arg_type: u32,
    pub ret_type: u32,
    pub tree: u32,
    pub shape: HeadShape,
}

/// A parsed, typechecked, linearity-verified NanoBend file.
#[derive(Clone, Debug)]
pub struct LoadedFile {
    /// Source text (truncated at first NUL byte as per `SPEC.md`).
    pub text: String,
    /// Exact pre-NUL byte length (`< FILE_MOST`), used for `REACH_BYTE` pricing.
    pub byte_len: usize,
    /// All definitions (functions and constants) in this file, in source order.
    pub funs: Vec<FunDef>,
    /// 1-indexed flat term arena (`terms[0]` is a dummy placeholder).
    pub terms: Vec<Term>,
    /// For each body root term `t`, list of `(var_idx, use_count)` for `λ+x.` variables used.
    pub body_uses: Vec<Vec<(u32, u32)>>,
    /// Distinct Book function/constant entry IDs referenced in terms of this file.
    pub book_deps: Vec<u32>,
    /// Temporary types allocated if this is a transient body (indexed with `BODY_TYPE_BIT`).
    pub body_types: Vec<TypeNode>,
    /// Index in `funs` of the last function/constant definition in the file (if any).
    pub last_fun: Option<u32>,
}

impl LoadedFile {
    #[inline]
    pub fn term(&self, id: u32) -> &Term {
        &self.terms[id as usize]
    }
}

/// One entry in the permanent Book (`Alias` or `Def`).
#[derive(Clone, Debug)]
pub struct BookDef {
    pub name: String,
    /// Non-zero if this Book entry is a type alias.
    pub alias_type: u32,
    /// For a function: non-zero argument type; for a constant or alias: 0.
    pub arg_type: u32,
    /// For a function or constant: non-zero return type; for an alias: 0.
    pub ret_type: u32,
    /// File index in `Book.files`.
    pub file_idx: u32,
    /// Function index in `Book.files[file_idx].parsed.funs` (meaningful when `alias_type == 0`).
    pub fun_idx: u32,
}

/// One kept file in the Book.
#[derive(Clone, Debug)]
pub struct BookFile {
    pub text: String,
    pub byte_len: usize,
    pub book_start: u32,
    pub types_start: u32,
    pub types_end: u32,
    pub parsed: LoadedFile,
}

/// Rollback snapshot of the Book.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BookMark {
    pub types: u32,
    pub defs: u32,
    pub files: u32,
}

/// The global NanoBend Book: types, entries, and kept files.
#[derive(Clone, Debug)]
pub struct Book {
    /// Permanent types: `[0] = Nil`, `[1] = U64 (NUMS)`, `[2..] = genesis & Defn types`.
    pub types: Vec<TypeNode>,
    pub u64_type: u32,
    pub defs: Vec<BookDef>,
    pub files: Vec<BookFile>,
    /// Optional open pair hook used by `kindliad-node` for contract state (`TYPE_OPEN`).
    pub open_pair: u32,
    /// Active consensus specification profile (`SpecMode::Kindliad` by default).
    pub spec_mode: SpecMode,
}

impl Default for Book {
    fn default() -> Self {
        Self::new()
    }
}

impl Book {
    /// Create a fresh empty Book under [`SpecMode::Kindliad`] with `Nil` at 0 and canonical `U64` at 1.
    pub fn new() -> Self {
        Self::with_spec_mode(SpecMode::Kindliad)
    }

    /// Create a fresh empty Book configured with explicit `spec_mode`.
    pub fn with_spec_mode(spec_mode: SpecMode) -> Self {
        let types = vec![
            TypeNode::NIL,
            TypeNode {
                tag: TypeTag::U64,
                a: 0,
                b: 0,
                unroll: 0,
            },
        ];
        Self {
            types,
            u64_type: 1,
            defs: Vec::new(),
            files: Vec::new(),
            open_pair: 0,
            spec_mode,
        }
    }

    #[inline]
    pub fn mark(&self) -> BookMark {
        BookMark {
            types: self.types.len() as u32,
            defs: self.defs.len() as u32,
            files: self.files.len() as u32,
        }
    }

    #[inline]
    pub fn undo(&mut self, mark: BookMark) {
        self.types.truncate(mark.types as usize);
        self.defs.truncate(mark.defs as usize);
        self.files.truncate(mark.files as usize);
    }

    #[inline]
    pub fn type_new(&mut self, tag: TypeTag, a: u32, b: u32) -> u32 {
        let id = self.types.len() as u32;
        self.types.push(TypeNode {
            tag,
            a,
            b,
            unroll: 0,
        });
        id
    }

    #[inline]
    pub fn get_type(&self, id: u32, body_types: &[TypeNode]) -> TypeNode {
        if (id & BODY_TYPE_BIT) != 0 {
            let idx = (id & !BODY_TYPE_BIT) as usize;
            body_types.get(idx).copied().unwrap_or(TypeNode::NIL)
        } else {
            self.types.get(id as usize).copied().unwrap_or(TypeNode::NIL)
        }
    }

    /// Unroll an intra-file `μ` wrapper (`node.unroll != 0`) belonging to `file_idx` in
    /// [`SpecMode::Kindliad`], returning the underlying target type ID.
    #[inline]
    pub fn unroll_in_file(&self, mut t: u32, file_idx: u32) -> u32 {
        if self.spec_mode == SpecMode::Kindliad && (t & BODY_TYPE_BIT) == 0 {
            if let Some(f) = self.files.get(file_idx as usize) {
                for _ in 0..16 {
                    if t >= f.types_start && t < f.types_end {
                        let u = self.get_type(t, &[]).unroll;
                        if u != 0 {
                            t = u;
                            continue;
                        }
                    }
                    break;
                }
            }
        }
        t
    }

    /// Coinductive equi-recursive type equality (`Kindliad/NanoBend/TypeEq.lean` in
    /// [`SpecMode::Kindliad`]; nominal `vm.c` `type_one` in [`SpecMode::KindeliaC`]) with
    /// explicit file/body ownership scoping (`SPEC.md` §6 L236–243):
    /// - Nodes inside `own_range` (`lo..hi` without `BODY_TYPE_BIT`) or `body_types` (when
    ///   `allow_body == true`) are `is_own`: intra-scope `μ` unrollings are chased and compound
    ///   `Sum`/`And` nodes unify structurally via Hopcroft–Karp sparse union-find (`O(K α(K))`).
    /// - Compound nodes outside scope (`@0` `Hash`, `@1` `Data`, `@2` `Actn`, or types from
    ///   another `BookFile`) remain strictly nominal (`ca == cb` required).
    pub fn type_one_in_scope(
        &self,
        a: u32,
        b: u32,
        body_types: &[TypeNode],
        own_range: Option<(u32, u32)>,
        allow_body: bool,
    ) -> bool {
        let is_own = |t: u32| -> bool {
            if (t & BODY_TYPE_BIT) != 0 {
                allow_body
            } else if let Some((lo, hi)) = own_range {
                t >= lo && t < hi
            } else {
                false
            }
        };
        let canon = |mut t: u32| -> u32 {
            if self.spec_mode == SpecMode::Kindliad {
                for _ in 0..16 {
                    if !is_own(t) {
                        break;
                    }
                    let u = self.get_type(t, body_types).unroll;
                    if u != 0 {
                        t = u;
                    } else {
                        break;
                    }
                }
            }
            t
        };

        let ca = canon(a);
        let cb = canon(b);
        if ca == cb {
            return (a == 0 && b == 0) || self.get_type(ca, body_types).tag != TypeTag::Nil;
        }
        let na = self.get_type(ca, body_types);
        let nb = self.get_type(cb, body_types);
        if na.tag != nb.tag || na.tag == TypeTag::Nil {
            return false;
        }
        if !na.tag.has_cells() {
            return true;
        }
        if self.spec_mode == SpecMode::KindeliaC || !(is_own(ca) && is_own(cb)) {
            return false;
        }

        #[inline]
        fn uf_find(parent: &mut HashMap<u32, u32>, x: u32) -> u32 {
            let mut root = x;
            while let Some(&p) = parent.get(&root) {
                if p == root {
                    break;
                }
                root = p;
            }
            let mut cur = x;
            while cur != root {
                let Some(&next) = parent.get(&cur) else {
                    break;
                };
                parent.insert(cur, root);
                cur = next;
            }
            root
        }

        let mut parent: HashMap<u32, u32> = HashMap::with_capacity(16);
        let mut stack: Vec<(u32, u32)> = Vec::with_capacity(16);
        parent.insert(ca.max(cb), ca.min(cb));
        stack.push((na.a, nb.a));
        stack.push((na.b, nb.b));

        while let Some((raw_u, raw_v)) = stack.pop() {
            let cu = canon(raw_u);
            let cv = canon(raw_v);
            if cu == cv {
                if cu != 0 && self.get_type(cu, body_types).tag == TypeTag::Nil {
                    return false;
                }
                continue;
            }
            let nu = self.get_type(cu, body_types);
            let nv = self.get_type(cv, body_types);
            if nu.tag != nv.tag || nu.tag == TypeTag::Nil {
                return false;
            }
            if !nu.tag.has_cells() {
                continue;
            }
            if !(is_own(cu) && is_own(cv)) {
                return false;
            }
            let ru = uf_find(&mut parent, cu);
            let rv = uf_find(&mut parent, cv);
            if ru == rv {
                continue;
            }
            let nru = self.get_type(ru, body_types);
            let nrv = self.get_type(rv, body_types);
            if nru.tag != nrv.tag || nru.tag == TypeTag::Nil {
                return false;
            }
            parent.insert(ru.max(rv), ru.min(rv));
            stack.push((nru.a, nrv.a));
            stack.push((nru.b, nrv.b));
        }
        true
    }

    /// Scoped type equality defaulting to Tx-body ownership when `body_types` is non-empty, or
    /// strict cross-file Book nominality (`own_range = None`) when `body_types` is empty.
    #[inline]
    pub fn type_one(&self, a: u32, b: u32, body_types: &[TypeNode]) -> bool {
        self.type_one_in_scope(a, b, body_types, None, !body_types.is_empty())
    }

    /// Find the `BookFile` index containing Book entry `entry_id`.
    pub fn file_of_entry(&self, entry_id: u32) -> Option<usize> {
        let def = self.defs.get(entry_id as usize)?;
        Some(def.file_idx as usize)
    }

    /// Number of cells a `Defn` pays for what the Book keeps since `was` (`vm.c` `defn_cells`).
    #[inline]
    pub fn defn_cells(&self, numbers: u64, was: BookMark) -> u64 {
        let now = self.mark();
        numbers.div_ceil(2)
            + 2 * (now.defs - was.defs) as u64
            + (now.types - was.types) as u64
    }

    /// Contract state type `S` of a main entry `main_id` (`vm.c` `type_stat`).
    #[inline]
    pub fn type_stat(&self, main_id: u64) -> u32 {
        let arg = self.defs[main_id as usize].arg_type;
        self.types[arg as usize].a
    }
}
