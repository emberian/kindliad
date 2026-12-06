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

pub use interp::{eval_function, eval_function_with_inputs, MAX_CALL_DEPTH};
pub use jit::{CompiledJit, IncrementalJit};
pub use kindliad_sha3::SpecMode;
pub use parser::{
    body_load, body_load_bytes, body_load_bytes_with_mode, body_load_with_mode, book_load,
    book_load_bytes, book_load_bytes_with_mode, book_load_with_mode, sanitize_source_bytes,
};
pub use runtime::{
    exec_rollup_intrinsic, val_peel, val_wrap, CellRef, Heap, RunInputSlices, Val, Verdict,
    CELL_PAGE, CHAIN, COLD_WORK, DEFAULT_FLOW_WORDS, DEFAULT_RUN_CELLS, FLOW_LIMIT_WORDS, FULL,
    HIGH, HOT, KEEP_WORK, KEPT_WORK, MAX_FLOW_WORDS, MAX_FRAME_SLACK_WORDS, MAX_RUN_CELLS,
    MAX_UNPAID_CELL_SLACK, MIN_FLOW_WORDS, ROW, ROW2, UNIT, WINDOW,
};
pub use types::{
    clmul_128, clmul_hi, clmul_lo, Book, BookDef, BookFile, BookMark, CallTarget, FunDef,
    HeadShape, LoadedFile, Op, RollupIntrinsic, Term, TermKind, TypeNode, TypeTag, VarMark,
    BODY_TYPE_BIT, BOOK_ACTN, BOOK_DATA, BOOK_DIGEST50, BOOK_HASH, BOOK_OCTOPUS_VERIFY50,
    BOOK_SHA3_64, BOOK_TSHAKE256_SLICE, BOOK_TSHAKE_NODE50, FILE_MOST, REACH_BYTE, REACH_WORK,
    ROLLUP_GENESIS_SOURCE,
};

#[cfg(test)]
mod tests;
