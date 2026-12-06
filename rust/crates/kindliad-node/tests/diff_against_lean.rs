//! Head-to-head differential verification between Lean 4.36 (`lake exe kindliad-eval`:
//! `Kindliad.NanoBend.evalDefWith` + `Kindliad.Ledger.applyTxDetailed` + `Kindliad.State.Trie.rootHash`)
//! and BOTH Rust execution backends (`ExecBackend::Interpreter` and 1-pass native `ExecBackend::Jit`
//! across `aarch64` / `x86_64`) under `SpecMode::Kindliad`.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

use kindliad_jit::emit_aarch64::compile_aarch64;
use kindliad_jit::emit_x86_64::compile_x86_64;
use kindliad_jit::jit::compile_both_arches_for_test;
use kindliad_jit::lower::{lower_file, IrFile};
use kindliad_jit::runtime::encode_kept_cell;
use kindliad_jit::{
    body_load_bytes, book_load_bytes, eval_function, Book, CompiledJit, Heap, LoadedFile, Val,
    Verdict,
};
use kindliad_node::{
    encode_defn_data_expr, encode_val_with_body_types, format_hash_tuple, map_none,
    single_action_body, state_put, tx_apply, vm_init, Entry, ExecBackend, SpecMode, Tx, VmTypes,
    TX_BYTES,
};
use kindliad_sha3::{hash_from_hex, hex_decode, hex_encode, sha3_256, sign_key, Hash};

struct NodeSide {
    book: Book,
    vt: VmTypes,
    heap: Heap,
    root: Val,
    backend: ExecBackend,
}

impl NodeSide {
    fn new_seeded(backend: ExecBackend, seed_addr: Hash, seed_key: Hash, seed_coin: u64) -> Self {
        let mut book = Book::with_spec_mode(SpecMode::Kindliad);
        let vt = vm_init(&mut book);
        let mut heap = Heap::with_run_capacity(1 << 20, 1 << 24);
        let mut root = map_none(&mut heap, &book, &vt);
        let mut met = 0u64;
        state_put(
            &mut heap,
            &book,
            &vt,
            &mut root,
            seed_addr,
            Entry::User {
                key: seed_key,
                coin: seed_coin,
            },
            &mut met,
        );
        heap.val_keep(&mut root, vt.map, &book, &[]);
        heap.heap_back();
        Self {
            book,
            vt,
            heap,
            root,
            backend,
        }
    }
}

/// Allocate a `CellRef::Kept` pair `[a, b]` directly on `heap` without touching `book.types`
/// or incrementing `heap.run_born`.
fn alloc_kept_u64_pair(heap: &mut Heap, a: u64, b: u64) -> Val {
    let idx = heap.kept.len() as u64;
    heap.kept.push([a, b]);
    heap.kept_refs.push((1u32 << 31) | 1);
    heap.kept_size.push(1);
    encode_kept_cell(idx)
}

fn parse_arg_spec(spec: &str, heap: &mut Heap, case_name: &str) -> Option<Val> {
    if spec == "none" {
        return None;
    }
    if spec == "inl_one" {
        return Some(2);
    }
    if spec == "inr_one" {
        return Some(3);
    }
    if let Some(rest) = spec.strip_prefix("u64:") {
        let n: u64 = rest
            .parse()
            .unwrap_or_else(|e| panic!("EVAL {case_name}: bad u64 arg_spec '{spec}': {e}"));
        return Some(n);
    }
    if let Some(rest) = spec.strip_prefix("kept_pair:") {
        let (a_str, b_str) = rest
            .split_once(':')
            .unwrap_or_else(|| panic!("EVAL {case_name}: bad kept_pair arg_spec '{spec}'"));
        let a: u64 = a_str
            .parse()
            .unwrap_or_else(|e| panic!("EVAL {case_name}: bad kept_pair lhs '{spec}': {e}"));
        let b: u64 = b_str
            .parse()
            .unwrap_or_else(|e| panic!("EVAL {case_name}: bad kept_pair rhs '{spec}': {e}"));
        return Some(alloc_kept_u64_pair(heap, a, b));
    }
    panic!("EVAL {case_name}: unsupported arg_spec '{spec}'");
}

fn parse_bool_col(s: &str, ctx: &str) -> bool {
    match s {
        "true" | "1" => true,
        "false" | "0" => false,
        other => panic!("{ctx}: invalid boolean '{other}'"),
    }
}

fn verify_both_arches_codegen(book: &Book, body: &LoadedFile, reached_files: &[usize]) {
    if book.files.len() <= 1 {
        let (arm_bytes, x86_bytes) = compile_both_arches_for_test(book, body);
        assert!(!arm_bytes.is_empty());
        assert!(!x86_bytes.is_empty());
    } else {
        let mut ir_files: Vec<IrFile> = vec![lower_file(book, body, 0)];
        let mut fun_base = body.funs.len() as u32;
        let mut book_map: Vec<(u32, usize, usize)> = Vec::new();
        for &bf_idx in reached_files {
            let bf = &book.files[bf_idx];
            let ir = lower_file(book, &bf.parsed, fun_base);
            fun_base += ir.funs.len() as u32;
            let fi = ir_files.len();
            ir_files.push(ir);
            let end_def = if bf_idx + 1 < book.files.len() {
                book.files[bf_idx + 1].book_start
            } else {
                book.defs.len() as u32
            };
            for bid in bf.book_start..end_def {
                let d = &book.defs[bid as usize];
                if d.alias_type == 0 {
                    book_map.push((bid, fi, d.fun_idx as usize));
                }
            }
        }
        let arm = compile_aarch64(&ir_files, &book_map).expect("aarch64 multi-file codegen");
        let x86 = compile_x86_64(&ir_files, &book_map).expect("x86_64 multi-file codegen");
        assert!(!arm.bytes.is_empty());
        assert!(!x86.bytes.is_empty());
    }
}

/// Parse and differentially verify a Lean TSV stream against both `ExecBackend::Interpreter`
/// and `ExecBackend::Jit` in `SpecMode::Kindliad`, returning `(eval_count, tx_count)`.
pub fn verify_lean_tsv(tsv: &str) -> (usize, usize) {
    let mut eval_count = 0usize;
    let mut tx_count = 0usize;
    let mut nodes: Option<(NodeSide, NodeSide)> = None;

    for (line_idx, raw_line) in tsv.lines().enumerate() {
        let line_no = line_idx + 1;
        let line = raw_line.trim_end_matches('\r');
        if line.trim().is_empty() || line.trim_start().starts_with('#') {
            continue;
        }
        let cols: Vec<&str> = line.split('\t').collect();
        match cols[0] {
            "EVAL" => {
                assert_eq!(
                    cols.len(),
                    11,
                    "line {line_no}: EVAL expected 11 columns, got {}: {line}",
                    cols.len()
                );
                let name = cols[1];
                let book_src_hex = cols[2];
                let body_src_hex = cols[3];
                let arg_spec = cols[4];
                let fuel: u64 = cols[5].parse().unwrap_or_else(|e| {
                    panic!("line {line_no} (EVAL {name}): invalid fuel '{}': {e}", cols[5])
                });
                let exp_verdict = cols[6];
                let exp_val_hex = cols[7].to_ascii_lowercase();

                let mut book = Book::with_spec_mode(SpecMode::Kindliad);
                let _vt = vm_init(&mut book);
                if book_src_hex != "_" && !book_src_hex.is_empty() {
                    let book_bytes = hex_decode(book_src_hex).unwrap_or_else(|| {
                        panic!("line {line_no} (EVAL {name}): invalid book_src_hex")
                    });
                    book_load_bytes(&mut book, &book_bytes).unwrap_or_else(|e| {
                        panic!("line {line_no} (EVAL {name}): book_load_bytes failed: {e}")
                    });
                }

                let body_bytes = hex_decode(body_src_hex)
                    .unwrap_or_else(|| panic!("line {line_no} (EVAL {name}): invalid body_src_hex"));
                let body = body_load_bytes(&mut book, &body_bytes).unwrap_or_else(|e| {
                    panic!("line {line_no} (EVAL {name}): body_load_bytes failed: {e}")
                });
                let last = body.last_fun.unwrap_or_else(|| {
                    panic!("line {line_no} (EVAL {name}): body defines no function/constant")
                }) as usize;

                let all_files: Vec<usize> = (0..book.files.len()).collect();
                verify_both_arches_codegen(&book, &body, &all_files);

                let jit = CompiledJit::compile(&book, Some(&body), &all_files)
                    .unwrap_or_else(|e| panic!("line {line_no} (EVAL {name}): JIT compile failed: {e}"));
                let entry_off = jit.body_entry_offset(last).unwrap();

                let mut heap_i = Heap::with_run_capacity(1 << 20, 1 << 24);
                let mut heap_j = Heap::with_run_capacity(1 << 20, 1 << 24);
                let arg_i = parse_arg_spec(arg_spec, &mut heap_i, name);
                let arg_j = parse_arg_spec(arg_spec, &mut heap_j, name);
                assert_eq!(heap_i.run_born, 0);
                assert_eq!(heap_j.run_born, 0);

                let vi = eval_function(
                    &book,
                    Some(&body),
                    None,
                    Some(last),
                    arg_i,
                    &mut heap_i,
                    fuel,
                    fuel,
                );
                let vj = jit.run(entry_off, arg_j.unwrap_or(0), &mut heap_j, fuel, fuel);
                assert_eq!(
                    vi, vj,
                    "line {line_no} (EVAL {name}): Interpreter vs Native JIT verdict mismatch"
                );

                match exp_verdict {
                    "ok" => {
                        let exp_work_left: u64 = cols[8].parse().unwrap_or_else(|e| {
                            panic!(
                                "line {line_no} (EVAL {name}): invalid work_left '{}': {e}",
                                cols[8]
                            )
                        });
                        let exp_cold_left: u64 = cols[9].parse().unwrap_or_else(|e| {
                            panic!(
                                "line {line_no} (EVAL {name}): invalid cold_left '{}': {e}",
                                cols[9]
                            )
                        });
                        let exp_cells_born: u64 = cols[10].parse().unwrap_or_else(|e| {
                            panic!(
                                "line {line_no} (EVAL {name}): invalid cells_born '{}': {e}",
                                cols[10]
                            )
                        });

                        let (
                            Verdict::Ok {
                                value: val_i,
                                fuel_left: fl_i,
                                cold_left: cl_i,
                            },
                            Verdict::Ok {
                                value: val_j,
                                fuel_left: fl_j,
                                cold_left: cl_j,
                            },
                        ) = (&vi, &vj)
                        else {
                            panic!(
                                "line {line_no} (EVAL {name}): Lean expected ok, Rust got interp={vi:?}, jit={vj:?}"
                            );
                        };

                        assert_eq!(
                            (*fl_i).min(*cl_i),
                            exp_work_left,
                            "line {line_no} (EVAL {name}): work_left mismatch"
                        );
                        assert_eq!(
                            (*fl_j).min(*cl_j),
                            exp_work_left,
                            "line {line_no} (EVAL {name}): JIT work_left mismatch"
                        );
                        assert_eq!(
                            *cl_i, exp_cold_left,
                            "line {line_no} (EVAL {name}): cold_left mismatch"
                        );
                        assert_eq!(
                            *cl_j, exp_cold_left,
                            "line {line_no} (EVAL {name}): JIT cold_left mismatch"
                        );
                        assert_eq!(
                            heap_i.run_born, exp_cells_born,
                            "line {line_no} (EVAL {name}): Interpreter cells_born mismatch"
                        );
                        assert_eq!(
                            heap_j.run_born, exp_cells_born,
                            "line {line_no} (EVAL {name}): JIT cells_born mismatch"
                        );

                        let ret_ty = body.funs[last].ret_type;
                        let mut enc_i = Vec::new();
                        encode_val_with_body_types(
                            &heap_i,
                            &book,
                            &body.body_types,
                            *val_i,
                            ret_ty,
                            &mut enc_i,
                        );
                        let mut enc_j = Vec::new();
                        encode_val_with_body_types(
                            &heap_j,
                            &book,
                            &body.body_types,
                            *val_j,
                            ret_ty,
                            &mut enc_j,
                        );
                        assert_eq!(
                            hex_encode(&enc_i),
                            exp_val_hex,
                            "line {line_no} (EVAL {name}): Interpreter encoded value mismatch"
                        );
                        assert_eq!(
                            hex_encode(&enc_j),
                            exp_val_hex,
                            "line {line_no} (EVAL {name}): JIT encoded value mismatch"
                        );
                    }
                    "no_arm" => {
                        assert!(
                            matches!(vi, Verdict::NoArm { .. }),
                            "line {line_no} (EVAL {name}): Lean expected no_arm, got {vi:?}"
                        );
                        assert!(
                            matches!(vj, Verdict::NoArm { .. }),
                            "line {line_no} (EVAL {name}): Lean expected no_arm, JIT got {vj:?}"
                        );
                    }
                    "out_of_work" => {
                        assert_eq!(
                            vi,
                            Verdict::OutOfWork,
                            "line {line_no} (EVAL {name}): Lean expected out_of_work, got {vi:?}"
                        );
                        assert_eq!(
                            vj,
                            Verdict::OutOfWork,
                            "line {line_no} (EVAL {name}): Lean expected out_of_work, JIT got {vj:?}"
                        );
                    }
                    other => {
                        panic!("line {line_no} (EVAL {name}): unknown verdict '{other}'");
                    }
                }
                eval_count += 1;
            }
            "TX_RESET" => {
                assert_eq!(
                    cols.len(),
                    4,
                    "line {line_no}: TX_RESET expected 4 columns, got {}: {line}",
                    cols.len()
                );
                let seed_addr = hash_from_hex(cols[1]).unwrap_or_else(|| {
                    panic!("line {line_no}: TX_RESET invalid seed_addr_hex '{}'", cols[1])
                });
                let seed_key = hash_from_hex(cols[2]).unwrap_or_else(|| {
                    panic!("line {line_no}: TX_RESET invalid seed_key_hex '{}'", cols[2])
                });
                let seed_coin: u64 = cols[3].parse().unwrap_or_else(|e| {
                    panic!("line {line_no}: TX_RESET invalid seed_coin '{}': {e}", cols[3])
                });
                nodes = Some((
                    NodeSide::new_seeded(ExecBackend::Interpreter, seed_addr, seed_key, seed_coin),
                    NodeSide::new_seeded(ExecBackend::Jit, seed_addr, seed_key, seed_coin),
                ));
            }
            "TX" => {
                assert_eq!(
                    cols.len(),
                    13,
                    "line {line_no}: TX expected 13 columns, got {}: {line}",
                    cols.len()
                );
                let (interp_node, jit_node) = nodes.as_mut().unwrap_or_else(|| {
                    panic!("line {line_no}: TX encountered before TX_RESET")
                });
                let name = cols[1];
                let start: u64 = cols[2].parse().unwrap_or_else(|e| {
                    panic!("line {line_no} (TX {name}): invalid start '{}': {e}", cols[2])
                });
                let level: u32 = cols[3].parse().unwrap_or_else(|e| {
                    panic!("line {line_no} (TX {name}): invalid level '{}': {e}", cols[3])
                });
                let height: u64 = cols[4].parse().unwrap_or_else(|e| {
                    panic!("line {line_no} (TX {name}): invalid height '{}': {e}", cols[4])
                });
                let tx_bytes = hex_decode(cols[5]).unwrap_or_else(|| {
                    panic!("line {line_no} (TX {name}): invalid tx_wire_hex")
                });
                let (tx, _) = Tx::decode_exact(&tx_bytes).unwrap_or_else(|| {
                    panic!("line {line_no} (TX {name}): Tx::decode_exact failed")
                });
                let exp_body_ok =
                    parse_bool_col(cols[6], &format!("line {line_no} (TX {name}) body_ok"));
                let exp_work_left: u64 = cols[7].parse().unwrap_or_else(|e| {
                    panic!(
                        "line {line_no} (TX {name}): invalid work_left '{}': {e}",
                        cols[7]
                    )
                });
                let exp_cells_before: u64 = cols[8].parse().unwrap_or_else(|e| {
                    panic!(
                        "line {line_no} (TX {name}): invalid cells_before '{}': {e}",
                        cols[8]
                    )
                });
                let exp_cells_after: u64 = cols[9].parse().unwrap_or_else(|e| {
                    panic!(
                        "line {line_no} (TX {name}): invalid cells_after '{}': {e}",
                        cols[9]
                    )
                });
                let exp_code_cells: u64 = cols[10].parse().unwrap_or_else(|e| {
                    panic!(
                        "line {line_no} (TX {name}): invalid code_cells '{}': {e}",
                        cols[10]
                    )
                });
                let exp_pre_root = cols[11].to_ascii_lowercase();
                let exp_post_root = cols[12].to_ascii_lowercase();

                let rec_i = tx_apply(
                    &mut interp_node.book,
                    &interp_node.vt,
                    &mut interp_node.heap,
                    &mut interp_node.root,
                    &tx,
                    start,
                    level,
                    height,
                    interp_node.backend,
                )
                .unwrap_or_else(|e| {
                    panic!("line {line_no} (TX {name}): Interpreter tx_apply failed: {e}")
                });

                let rec_j = tx_apply(
                    &mut jit_node.book,
                    &jit_node.vt,
                    &mut jit_node.heap,
                    &mut jit_node.root,
                    &tx,
                    start,
                    level,
                    height,
                    jit_node.backend,
                )
                .unwrap_or_else(|e| {
                    panic!("line {line_no} (TX {name}): Native JIT tx_apply failed: {e}")
                });

                assert_eq!(
                    rec_i, rec_j,
                    "line {line_no} (TX {name}): Interpreter vs Native JIT receipt mismatch"
                );
                for (label, rec) in [("Interpreter", &rec_i), ("Jit", &rec_j)] {
                    assert_eq!(
                        rec.body_ok, exp_body_ok,
                        "line {line_no} (TX {name} [{label}]): body_ok mismatch (why={})",
                        rec.why
                    );
                    assert_eq!(
                        rec.work_left, exp_work_left,
                        "line {line_no} (TX {name} [{label}]): work_left mismatch"
                    );
                    assert_eq!(
                        rec.cells_before, exp_cells_before,
                        "line {line_no} (TX {name} [{label}]): cells_before mismatch"
                    );
                    assert_eq!(
                        rec.cells_after, exp_cells_after,
                        "line {line_no} (TX {name} [{label}]): cells_after mismatch"
                    );
                    assert_eq!(
                        rec.book_cells_added, exp_code_cells,
                        "line {line_no} (TX {name} [{label}]): code_cells mismatch"
                    );
                    assert_eq!(
                        hex_encode(&rec.pre_state_root),
                        exp_pre_root,
                        "line {line_no} (TX {name} [{label}]): pre_state_root mismatch"
                    );
                    assert_eq!(
                        hex_encode(&rec.post_state_root),
                        exp_post_root,
                        "line {line_no} (TX {name} [{label}]): post_state_root mismatch"
                    );
                }
                tx_count += 1;
            }
            other => {
                panic!("line {line_no}: unknown TSV record kind '{other}': {line}");
            }
        }
    }

    (eval_count, tx_count)
}

fn find_lake_bin() -> Option<PathBuf> {
    if let Ok(out) = Command::new("lake").arg("--version").output() {
        if out.status.success() {
            return Some(PathBuf::from("lake"));
        }
    }
    if let Ok(home) = env::var("HOME") {
        let candidate = PathBuf::from(home).join(".elan/bin/lake");
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

#[test]
fn self_test_lean_tsv_harness() {
    let encode_u64_hex = |n: u64| -> String {
        let mut b = vec![1u8];
        b.extend_from_slice(&n.to_le_bytes());
        hex_encode(&b)
    };
    let encode_pair_u64_hex = |a: u64, b: u64| -> String {
        let mut out = vec![4u8, 1u8];
        out.extend_from_slice(&a.to_le_bytes());
        out.push(1u8);
        out.extend_from_slice(&b.to_le_bytes());
        hex_encode(&out)
    };

    // Build signed transactions and exact expected receipts for TX_RESET + TX self-test
    let start = 1_700_000_000u64;
    let level = 8u32;
    let sec0 = sha3_256(b"tsv-self-test-alice-0");
    let sec1 = sha3_256(b"tsv-self-test-alice-1");
    let sec2 = sha3_256(b"tsv-self-test-alice-2");
    let sec3 = sha3_256(b"tsv-self-test-alice-3");
    let alice = sign_key(sec0);
    let bob = sign_key(sha3_256(b"tsv-self-test-bob"));
    let seed_coin = 5_000_000u64;

    let mut ref_node = NodeSide::new_seeded(ExecBackend::Interpreter, alice, alice, seed_coin);

    // TX 1: Valid Send(bob, 25_000, -$)
    let send_body = single_action_body(&format!("++-({}, 25000, -$)", format_hash_tuple(bob)));
    let mut tx1 = Tx {
        from: alice,
        next: sign_key(sec1),
        fees: 1_000,
        work: 500_000,
        size: TX_BYTES + send_body.len() as u64 + 16 * 64,
        salt: 0,
        body: send_body.into_bytes(),
        sign: [0u8; 1024],
    };
    tx1.sign_with(start, level, sec0);
    let rec1 = tx_apply(
        &mut ref_node.book,
        &ref_node.vt,
        &mut ref_node.heap,
        &mut ref_node.root,
        &tx1,
        start,
        level,
        0,
        ExecBackend::Interpreter,
    )
    .unwrap();
    assert!(rec1.body_ok);

    // TX 2: Valid Defn deploying a Book function (`code_cells > 0`)
    let defn_body = single_action_body(&encode_defn_data_expr("inc : U64 → U64 = λx. [x + 1];\n"));
    let mut tx2 = Tx {
        from: alice,
        next: sign_key(sec2),
        fees: 1_500,
        work: 500_000,
        size: TX_BYTES + defn_body.len() as u64 + 16 * 64,
        salt: 0,
        body: defn_body.into_bytes(),
        sign: [0u8; 1024],
    };
    tx2.sign_with(start, level, sec1);
    let rec2 = tx_apply(
        &mut ref_node.book,
        &ref_node.vt,
        &mut ref_node.heap,
        &mut ref_node.root,
        &tx2,
        start,
        level,
        1,
        ExecBackend::Interpreter,
    )
    .unwrap();
    assert!(rec2.body_ok);
    assert!(rec2.book_cells_added > 0);

    // TX 3: Failing-body Tx (`body_ok == false`, fee still paid & key rotated!)
    let mut tx3 = Tx {
        from: alice,
        next: sign_key(sec3),
        fees: 500,
        work: 50_000,
        size: TX_BYTES + 32,
        salt: 0,
        body: b"not valid nanobend".to_vec(),
        sign: [0u8; 1024],
    };
    tx3.sign_with(start, level, sec2);
    let rec3 = tx_apply(
        &mut ref_node.book,
        &ref_node.vt,
        &mut ref_node.heap,
        &mut ref_node.root,
        &tx3,
        start,
        level,
        2,
        ExecBackend::Interpreter,
    )
    .unwrap();
    assert!(!rec3.body_ok);

    // Construct sample TSV covering all EVAL arg_specs, verdicts, D6 provenance, @N Book calls, and TXs
    let c_const = hex_encode("k : U64 = [40 + 2];".as_bytes());
    let c_u64 = hex_encode("f : U64 → U64 = λx. [x + 17];".as_bytes());
    let c_kept_open = hex_encode("f : U64 & U64 → U64 = λ! λa. λb. [a + b];".as_bytes());
    let c_kept_d6_erase = hex_encode(
        "g : (⊤ | ⊤) & (U64 & U64) → U64 = λ! λ{ -: λ-u. λ-p. 9; +: λ-u. λ! λa. λb. [a + b] };\n\
         main : U64 & U64 → U64 = λp. g((-$, p));"
            .as_bytes(),
    );
    let c_book_src =
        hex_encode("Pair = U64 & U64;\nswap : Pair → Pair = λ! λa. λb. (b, a);".as_bytes());
    let c_book_body = hex_encode("main : U64 → @3 = λx. @4((x, 99));".as_bytes());
    let c_local_pair = hex_encode("mk : U64 → U64 & U64 = λ+x. (x, [x + 1]);".as_bytes());
    let c_flip_bool =
        hex_encode("flip : ⊤ | ⊤ → ⊤ | ⊤ = λ{ -: λ$ +$; +: λ$ -$ };".as_bytes());
    let c_no_arm = hex_encode("only_pos : ⊤ | ⊤ → U64 = λ{ +: λ$ 1; };".as_bytes());

    let sample_tsv = format!(
        "# Sample Lean-to-Rust differential TSV\n\
         \n\
         EVAL\tconst_42\t_\t{c_const}\tnone\t100\tok\t{}\t97\t100\t0\n\
         EVAL\tu64_add\t_\t{c_u64}\tu64:25\t100\tok\t{}\t97\t100\t0\n\
         EVAL\tkept_pair_open\t_\t{c_kept_open}\tkept_pair:10:32\t500\tok\t{}\t368\t500\t0\n\
         EVAL\td6_lazy_kept_erase\t_\t{c_kept_d6_erase}\tkept_pair:10:32\t500\tok\t{}\t492\t500\t1\n\
         EVAL\tbook_swap_pair\t{c_book_src}\t{c_book_body}\tu64:7\t500\tok\t{}\t493\t500\t2\n\
         EVAL\tlocal_body_pair\t_\t{c_local_pair}\tu64:11\t100\tok\t{}\t95\t100\t1\n\
         EVAL\tsum_inl_flip\t_\t{c_flip_bool}\tinl_one\t100\tok\t0300\t97\t100\t0\n\
         EVAL\tsum_inr_flip\t_\t{c_flip_bool}\tinr_one\t100\tok\t0200\t97\t100\t0\n\
         EVAL\tmissing_neg_arm\t_\t{c_no_arm}\tinl_one\t100\tno_arm\t_\t0\t0\t0\n\
         EVAL\tout_of_work_add\t_\t{c_u64}\tu64:25\t2\tout_of_work\t_\t0\t0\t0\n\
         TX_RESET\t{}\t{}\t{seed_coin}\n\
         TX\tsend_bob\t{start}\t{level}\t0\t{}\ttrue\t{}\t{}\t{}\t{}\t{}\t{}\n\
         TX\tdefn_inc\t{start}\t{level}\t1\t{}\ttrue\t{}\t{}\t{}\t{}\t{}\t{}\n\
         TX\tbad_body\t{start}\t{level}\t2\t{}\tfalse\t{}\t{}\t{}\t{}\t{}\t{}\n",
        encode_u64_hex(42),
        encode_u64_hex(42),
        encode_u64_hex(42),
        encode_u64_hex(9),
        encode_pair_u64_hex(99, 7),
        encode_pair_u64_hex(11, 12),
        hex_encode(&alice),
        hex_encode(&alice),
        hex_encode(&tx1.encode()),
        rec1.work_left,
        rec1.cells_before,
        rec1.cells_after,
        rec1.book_cells_added,
        hex_encode(&rec1.pre_state_root),
        hex_encode(&rec1.post_state_root),
        hex_encode(&tx2.encode()),
        rec2.work_left,
        rec2.cells_before,
        rec2.cells_after,
        rec2.book_cells_added,
        hex_encode(&rec2.pre_state_root),
        hex_encode(&rec2.post_state_root),
        hex_encode(&tx3.encode()),
        rec3.work_left,
        rec3.cells_before,
        rec3.cells_after,
        rec3.book_cells_added,
        hex_encode(&rec3.pre_state_root),
        hex_encode(&rec3.post_state_root),
    );

    let (eval_count, tx_count) = verify_lean_tsv(&sample_tsv);
    assert_eq!(eval_count, 10);
    assert_eq!(tx_count, 3);
}

#[test]
fn diff_lean_eval_and_ledger_against_rust_interp_and_jit() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");

    let eval_bin = if let Ok(custom) = env::var("KINDLIAD_EVAL_BIN") {
        let p = PathBuf::from(custom);
        assert!(
            p.is_file(),
            "KINDLIAD_EVAL_BIN points to missing binary: {}",
            p.display()
        );
        p
    } else {
        let bin_path = repo_root.join(".lake/build/bin/kindliad-eval");
        let cli_lean = repo_root.join("Kindliad/Cli.lean");
        if !bin_path.is_file() && !cli_lean.is_file() {
            eprintln!(
                "Note: Kindliad/Cli.lean not yet merged in worktree; skipping live kindliad-eval subprocess run."
            );
            return;
        }
        let needs_build = if !bin_path.is_file() {
            true
        } else if cli_lean.is_file() {
            match (cli_lean.metadata().and_then(|m| m.modified()), bin_path.metadata().and_then(|m| m.modified())) {
                (Ok(src_t), Ok(bin_t)) => src_t > bin_t,
                _ => false,
            }
        } else {
            false
        };
        if needs_build {
            let lake = find_lake_bin()
                .expect("Kindliad/Cli.lean is present; `lake` must be installed to build kindliad-eval");
            let build_out = Command::new(&lake)
                .arg("build")
                .arg("kindliad-eval")
                .current_dir(&repo_root)
                .output()
                .expect("invoke lake build kindliad-eval");
            assert!(
                build_out.status.success(),
                "lake build kindliad-eval failed:\nstdout: {}\nstderr: {}",
                String::from_utf8_lossy(&build_out.stdout),
                String::from_utf8_lossy(&build_out.stderr)
            );
        }
        assert!(
            bin_path.is_file(),
            "expected built Lean executable at {}",
            bin_path.display()
        );
        bin_path
    };

    let out = Command::new(&eval_bin)
        .current_dir(&repo_root)
        .output()
        .expect("execute kindliad-eval");
    assert!(
        out.status.success(),
        "kindliad-eval exited with failure:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let tsv = String::from_utf8(out.stdout).expect("kindliad-eval stdout must be valid UTF-8");
    let (eval_count, tx_count) = verify_lean_tsv(&tsv);
    eprintln!(
        "[diff_against_lean] Verified {eval_count} EVAL vectors and {tx_count} TX vectors against Rust Interpreter + Native JIT"
    );
    assert!(
        eval_count >= 35,
        "expected >= 35 EVAL vectors from kindliad-eval, got {eval_count}"
    );
    assert!(
        tx_count >= 2,
        "expected >= 2 TX vectors from kindliad-eval, got {tx_count}"
    );
}
