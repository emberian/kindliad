//! NanoBend parser, equi-recursive `μ`-type + linearity checker, flat-arena reference
//! interpreter, and 1-pass native `aarch64` / `x86_64` template JIT (`SPEC.md` section 6).

pub mod check;
pub mod emit_aarch64;
pub mod emit_x86_64;
pub mod interp;
pub mod jit;
pub mod jit_mem;
pub mod lower;
pub mod parser;
pub mod runtime;
pub mod types;

pub use interp::{eval_function, MAX_CALL_DEPTH};
pub use jit::{CompiledJit, IncrementalJit};
pub use kindliad_sha3::SpecMode;
pub use parser::{
    body_load, body_load_bytes, body_load_bytes_with_mode, body_load_with_mode, book_load,
    book_load_bytes, book_load_bytes_with_mode, book_load_with_mode, sanitize_source_bytes,
};
pub use runtime::{
    val_peel, val_wrap, CellRef, Heap, Val, Verdict, CELL_PAGE, CHAIN, COLD_WORK,
    DEFAULT_FLOW_WORDS, DEFAULT_RUN_CELLS, FLOW_LIMIT_WORDS, FULL, HIGH, HOT, KEEP_WORK,
    KEPT_WORK, MAX_FLOW_WORDS, MAX_FRAME_SLACK_WORDS, MAX_RUN_CELLS, MAX_UNPAID_CELL_SLACK,
    MIN_FLOW_WORDS, ROW, ROW2, UNIT, WINDOW,
};
pub use types::{
    Book, BookDef, BookFile, BookMark, CallTarget, FunDef, HeadShape, LoadedFile, Op, Term,
    TermKind, TypeNode, TypeTag, VarMark, BODY_TYPE_BIT, FILE_MOST, REACH_BYTE, REACH_WORK,
};

#[cfg(test)]
mod tests;
