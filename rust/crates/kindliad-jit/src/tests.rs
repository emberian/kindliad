use super::*;
use std::collections::HashSet;
use std::time::Instant;

fn run_both(src: &str, arg: Val, fuel: u64) -> (Verdict, Verdict) {
    let mut book = Book::new();
    let body = body_load(&mut book, src).expect("body_load failed");
    let last = body.last_fun.expect("no last fun") as usize;

    let mut heap_i = Heap::new();
    let vi = eval_function(
        &book,
        Some(&body),
        None,
        Some(last),
        if body.funs[last].arg_type != 0 {
            Some(arg)
        } else {
            None
        },
        &mut heap_i,
        fuel,
        fuel,
    );

    let mut heap_j = Heap::new();
    let jit = CompiledJit::compile(&book, Some(&body), &[]).expect("jit compile failed");
    let entry = jit.body_entry_offset(last).unwrap();
    let vj = jit.run(entry, arg, &mut heap_j, fuel, fuel);

    // Also ensure both architectures emit cleanly in 1 pass
    let (arm_bytes, x86_bytes) = jit::compile_both_arches_for_test(&book, &body);
    assert!(!arm_bytes.is_empty());
    assert!(!x86_bytes.is_empty());

    (vi, vj)
}

#[test]
fn parity_all_13_u64_ops_and_edge_cases() {
    let cases: &[(&str, u64, u64)] = &[
        ("f : U64 → U64 = λx. [x + 17];", 25, 42),
        ("f : U64 → U64 = λx. [x - 10];", 3, 3u64.wrapping_sub(10)),
        ("f : U64 → U64 = λx. [x * 13];", 7, 91),
        (
            "f : U64 → U64 = λx. [x *^ 0xffffffffffffffff];",
            0x8000_0000_0000_0000,
            (((0x8000_0000_0000_0000u128) * (u64::MAX as u128)) >> 64) as u64,
        ),
        ("f : U64 → U64 = λx. [x / 0];", 12345, 0),
        ("f : U64 → U64 = λx. [x / 7];", 100, 14),
        ("f : U64 → U64 = λx. [x % 0];", 12345, 0),
        ("f : U64 → U64 = λx. [x % 7];", 100, 2),
        ("f : U64 → U64 = λx. [x & 0x0f0f];", 0x1234, 0x0204),
        ("f : U64 → U64 = λx. [x | 0x0f00];", 0x1034, 0x1f34),
        ("f : U64 → U64 = λx. [x ^ 0xffff];", 0x1234, 0xedcb),
        ("f : U64 → U64 = λx. [x << 64];", 1, 0),
        ("f : U64 → U64 = λx. [x << 100];", 1, 0),
        ("f : U64 → U64 = λx. [x << 5];", 3, 96),
        ("f : U64 → U64 = λx. [x >> 64];", u64::MAX, 0),
        ("f : U64 → U64 = λx. [x >> 4];", 0x1230, 0x123),
        // Variable-shift edge cases (both operands non-literal)
        (
            "g : U64 & U64 → U64 = λ! λa. λb. [a << b]; f : U64 → U64 = λx. g(1, x);",
            64,
            0,
        ),
        (
            "g : U64 & U64 → U64 = λ! λa. λb. [a >> b]; f : U64 → U64 = λx. g(0xff, x);",
            64,
            0,
        ),
        (
            "g : U64 & U64 → U64 = λ! λa. λb. [a % b]; f : U64 → U64 = λx. g(99, x);",
            0,
            0,
        ),
        (
            "g : U64 & U64 → U64 = λ! λa. λb. [a / b]; f : U64 → U64 = λx. g(99, x);",
            0,
            0,
        ),
        // Comparisons: == and < return -$ (2) or +$ (3)
        ("f : U64 → ⊤ | ⊤ = λx. [x == 42];", 42, 3),
        ("f : U64 → ⊤ | ⊤ = λx. [x == 42];", 41, 2),
        ("f : U64 → ⊤ | ⊤ = λx. [x < 42];", 41, 3),
        ("f : U64 → ⊤ | ⊤ = λx. [x < 42];", 42, 2),
    ];

    for &(src, arg, expect) in cases {
        let (vi, vj) = run_both(src, arg, 1_000_000);
        assert_eq!(vi, vj, "interp vs JIT mismatch on: {src}");
        match vj {
            Verdict::Ok { value, .. } => assert_eq!(value, expect, "wrong value on: {src}"),
            other => panic!("expected Ok, got {other:?} on: {src}"),
        }
    }
}

#[test]
fn parity_recursion_pairs_sums_sharing_and_verdicts() {
    // 1. Tail-recursive sum 1..=100 using λ+ sharing and shape unboxing
    let sum_src = r#"
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-n. λacc. acc;
            +: λ$ λ! λ+n. λacc. loop([n - 1], [acc + n]);
        };
        loop : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));
        main : U64 → U64 = λn. loop(n, 0);
    "#;
    let (vi, vj) = run_both(sum_src, 100, 100_000);
    assert_eq!(vi, vj);
    match vj {
        Verdict::Ok { value, .. } => assert_eq!(value, 5050),
        other => panic!("expected Ok(5050), got {other:?}"),
    }

    // 2. Non-tail recursive Fibonacci(15) = 610 (tests explicit call stack + non-tail calls!)
    let fib_src = r#"
        fib_branch : (⊤ | ⊤) & U64 → U64 = λ! λ{
            -: λ$ λ+n. [fib([n - 1]) + fib([n - 2])];
            +: λ$ λn. n;
        };
        fib : U64 → U64 = λ+n. fib_branch([n < 2], n);
    "#;
    let (vi, vj) = run_both(fib_src, 15, 1_000_000);
    assert_eq!(vi, vj);
    match vj {
        Verdict::Ok { value, .. } => assert_eq!(value, 610),
        other => panic!("expected Ok(610), got {other:?}"),
    }

    // 3. Equi-recursive μ-list construction & fold (Data = μX. ⊤ | U64 & X)
    let list_src = r#"
        List = μX. ⊤ | U64 & X;
        build_go : (⊤ | ⊤) & U64 & List → List = λ! λ{
            -: λ$ λ! λ-n. λxs. xs;
            +: λ$ λ! λ+n. λxs. build([n - 1], +(n, xs));
        };
        build : U64 & List → List = λ! λ+n. λxs. build_go([0 < n], (n, xs));
        sum_list : List & U64 → U64 = λ! λ{
            -: λ$ λacc. acc;
            +: λ! λx. λxs. λacc. sum_list(xs, [acc + x]);
        };
        main : U64 → U64 = λn. sum_list(build(n, -$), 0);
    "#;
    let (vi, vj) = run_both(list_src, 50, 1_000_000);
    assert_eq!(vi, vj);
    match vj {
        Verdict::Ok { value, .. } => assert_eq!(value, 1275),
        other => panic!("expected Ok(1275), got {other:?}"),
    }

    // 4. Deep sign chain (> 20 signs -> ROW2 inline box; > 40 signs -> heap box cell!)
    let deep_sign_src = r#"
        S = μX. ⊤ | X;
        push_go : (⊤ | ⊤) & U64 & S → S = λ! λ{
            -: λ$ λ! λ-n. λs. s;
            +: λ$ λ! λn. λs. push([n - 1], +s);
        };
        push : U64 & S → S = λ! λ+n. λs. push_go([0 < n], (n, s));
        pop : S & U64 → U64 = λ! λ{
            -: λ$ λacc. acc;
            +: λs. λacc. pop(s, [acc + 1]);
        };
        main : U64 → U64 = λn. pop(push(n, -$), 0);
    "#;
    for depth in [1u64, 19, 20, 21, 40, 41, 65] {
        let (vi, vj) = run_both(deep_sign_src, depth, 1_000_000);
        assert_eq!(vi, vj, "sign chain mismatch at depth={depth}");
        match vj {
            Verdict::Ok { value, .. } => assert_eq!(value, depth),
            other => panic!("expected Ok({depth}), got {other:?}"),
        }
    }

    // 5. Missing arm verdict (`NoArm`)
    let no_arm_src = r#"
        only_pos : (⊤ | ⊤) → U64 = λ{ +: λ$ 1; };
        main : U64 → U64 = λx. only_pos([x == 99]);
    "#;
    let (vi, vj) = run_both(no_arm_src, 0, 1000);
    assert_eq!(vi, vj);
    assert!(matches!(vj, Verdict::NoArm { side: 0, .. }));

    // 6. Out of work verdict (`OutOfWork`) — exact boundary parity!
    let (vi_ok, vj_ok) = run_both(sum_src, 100, 10_000);
    let used = match (&vi_ok, &vj_ok) {
        (Verdict::Ok { fuel_left: fi, .. }, Verdict::Ok { fuel_left: fj, .. }) => {
            assert_eq!(fi, fj);
            10_000 - *fi
        }
        _ => panic!("expected Ok"),
    };
    // Exact work `used` must succeed with fuel_left == 0; `used - 1` must OutOfWork!
    let (vi_exact, vj_exact) = run_both(sum_src, 100, used);
    assert_eq!(vi_exact, vj_exact);
    assert!(matches!(vj_exact, Verdict::Ok { value: 5050, fuel_left: 0, .. }));

    let (vi_short, vj_short) = run_both(sum_src, 100, used - 1);
    assert_eq!(vi_short, vj_short);
    assert_eq!(vj_short, Verdict::OutOfWork);
}

#[test]
fn linearity_and_cross_file_type_rejection() {
    let mut book = Book::new();
    // Linear variable used twice -> refused
    assert!(body_load(&mut book, "f : U64 → U64 = λx. [x + x];").is_err());
    // Linear variable unused -> refused
    assert!(body_load(&mut book, "f : U64 → U64 = λx. 1;").is_err());
    // Erased variable used -> refused
    assert!(body_load(&mut book, "f : U64 → U64 = λ-x. x;").is_err());
    // Direct unguarded fixed point μX. X -> refused
    assert!(body_load(&mut book, "Bad = μX. X;").is_err());

    // Cross-file nominal equality: Bool defined in file 1 != local (⊤ | ⊤) in file 2!
    assert_eq!(book_load(&mut book, "Bool = ⊤ | ⊤; id : Bool → Bool = λx. x;").unwrap(), 2);
    // Calling @1 with local variable of type (⊤ | ⊤) must fail
    assert!(body_load(&mut book, "f : (⊤ | ⊤) → @0 = λx. @1(x);").is_err());
    // Calling @1 with @0 variable succeeds and executes via cross-file Book call!
    let body = body_load(&mut book, "f : @0 → @0 = λx. @1(x);").unwrap();
    let mut reached = HashSet::new();
    let mut fuel = 100_000u64;
    let new_files = CompiledJit::reach_book_files(&book, &mut reached, &body.book_deps, &mut fuel).unwrap();
    let jit = CompiledJit::compile(&book, Some(&body), &new_files).unwrap();
    let mut heap_i = Heap::new();
    let mut heap_j = Heap::new();
    let vi = eval_function(&book, Some(&body), None, Some(0), Some(3), &mut heap_i, fuel, fuel);
    let vj = jit.run(jit.body_entry_offset(0).unwrap(), 3, &mut heap_j, fuel, fuel);
    assert_eq!(vi, vj);
    assert!(matches!(vj, Verdict::Ok { value: 3, .. }));
}

#[test]
fn parity_kept_cells_and_far_reads() {
    // Test kept-cell read pricing (128 work per read!) between interpreter and JIT
    let mut book = Book::new();
    assert_eq!(book_load(&mut book, "Pair = U64 & U64;").unwrap(), 1);
    let pair_ty = book.defs[0].alias_type;
    let src = "sum_pair : @0 → U64 = λ! λa. λb. [a + b];";
    let body = body_load(&mut book, src).unwrap();

    let mut heap_i = Heap::new();
    let mut p_i = heap_i.val_pair(123, 456);
    heap_i.val_keep(&mut p_i, pair_ty, &book, &[]);

    let mut heap_j = Heap::new();
    let mut p_j = heap_j.val_pair(123, 456);
    heap_j.val_keep(&mut p_j, pair_ty, &book, &[]);

    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let vi = eval_function(&book, Some(&body), None, Some(0), Some(p_i), &mut heap_i, 1000, 1000);
    let vj = jit.run(jit.body_entry_offset(0).unwrap(), p_j, &mut heap_j, 1000, 1000);
    assert_eq!(vi, vj);
    match vj {
        Verdict::Ok {
            value, fuel_left, ..
        } => {
            assert_eq!(value, 579);
            // 128 kept read + (1 λ! + 1 λa + 1 λb + 1 +) = 132 work!
            assert_eq!(1000 - fuel_left, 132);
        }
        other => panic!("expected Ok(579), got {other:?}"),
    }

    // Far-read working-set test: allocate > WINDOW (2^18) cells in a list, then walk back!
    // With 300,000 list nodes, oldest nodes fall past WINDOW (262,144) and trigger cold page loads!
    let far_src = r#"
        List = μX. ⊤ | U64 & X;
        build_go : (⊤ | ⊤) & U64 & List → List = λ! λ{
            -: λ$ λ! λ-n. λxs. xs;
            +: λ$ λ! λ+n. λxs. build([n - 1], +(n, xs));
        };
        build : U64 & List → List = λ! λ+n. λxs. build_go([0 < n], (n, xs));
        walk : List & U64 → U64 = λ! λ{
            -: λ$ λacc. acc;
            +: λ! λx. λxs. λacc. walk(xs, [acc + x]);
        };
        main : U64 → U64 = λn. walk(build(n, -$), 0);
    "#;
    let (vi, vj) = run_both(far_src, 300_000, 100_000_000);
    assert_eq!(vi, vj);
    match vj {
        Verdict::Ok {
            value, cold_left, ..
        } => {
            assert_eq!(value, 300_000u64 * 300_001 / 2);
            // Must have charged cold page reads!
            assert!(cold_left < 100_000_000, "expected cold page reads past WINDOW");
        }
        other => panic!("expected Ok, got {other:?}"),
    }
}

#[test]
fn bench_jit_2_28_work() {
    let loop_src = r#"
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-n. λacc. acc;
            +: λ$ λ! λ+n. λacc. go([n - 1], [acc + n]);
        };
        go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));
        main : U64 → U64 = λn. go(n, 0);
    "#;
    let mut book = Book::new();
    let body = body_load(&mut book, loop_src).unwrap();
    let last = body.last_fun.unwrap() as usize;
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let entry = jit.body_entry_offset(last).unwrap();

    let block_work: u64 = 1 << 28;
    // Each iteration of `go` + `step` costs ~19 work -> 14,000,000 iters ≈ 2^28 work
    let iters: u64 = 14_000_000;
    let mut heap = Heap::new();
    // Pre-warm single stack page once so timing reflects pure JIT execution
    let _ = jit.run(entry, 1, &mut heap, block_work, block_work);
    heap.heap_back();

    let t0 = Instant::now();
    let v = jit.run(entry, iters, &mut heap, block_work, block_work);
    let dt = t0.elapsed().as_secs_f64();
    match v {
        Verdict::Ok {
            value,
            fuel_left,
            cold_left,
        } => {
            assert_eq!(value, 98_000_007_000_000);
            let work_done = block_work - fuel_left;
            assert_eq!(work_done, 266_000_017);
            assert_eq!(cold_left, block_work);
            // Exact D6 cell birth count: 1 (`main` -> `go(n, 0)`) + 3 * 14,000,000 + 2 (`go(0, acc)` -> `step`)!
            assert_eq!(heap.run_born, 3 * iters + 3);
            let work_per_sec = (work_done as f64) / dt / 1e9;
            eprintln!(
                "[kindliad-jit bench] 1-pass native JIT (SpecMode::Kindliad D6, {} virtual births): work={work_done} ({:.2}x 2^28) in {:.4}s ({:.2} Gwork/s, code={}B)",
                heap.run_born,
                (work_done as f64) / (block_work as f64),
                dt,
                work_per_sec,
                jit.code_bytes
            );
            #[cfg(all(target_arch = "aarch64", not(debug_assertions)))]
            assert!(
                dt < 0.025,
                "expected SpecMode::Kindliad 2^28-work unboxed loop < 25ms on native aarch64 release, took {:.4}s",
                dt
            );
        }
        other => panic!("expected Ok, got {other:?}"),
    }
}

#[test]
fn d3_mu_book_type_unfolding_kindliad_vs_kindelia_c() {
    // Default Book MUST be SpecMode::Kindliad.
    let mut book_k = Book::new();
    assert_eq!(book_k.spec_mode, SpecMode::Kindliad);
    let mut book_c = Book::with_spec_mode(SpecMode::KindeliaC);

    // File 0 in both Books: compound nominal type `@0` (`Pair = U64 & U64`) and recursive `@1` (`Data`).
    let prelude = "Pair = U64 & U64; Data = μZ. ⊤ | U64 & Z;";
    assert_eq!(book_load(&mut book_k, prelude).unwrap(), 2);
    assert_eq!(book_load(&mut book_c, prelude).unwrap(), 2);

    // 1. `f : (μX. @0) → @0 = λx. x;` and `g : (μY. @1) → @1 = λx. x;`:
    //    - SpecMode::Kindliad: ACCEPTED (`μ` equals its unrolling per SPEC.md §6 & TypeEq.lean!)
    //    - SpecMode::KindeliaC: REJECTED (`clang/nanobend.c` copies @N into a file-owned node != @N)
    let unfold_to_book_src = "\
        id_pair : (μX. @0) → @0 = λx. x;\n\
        id_data : (μY. @1) → @1 = λx. x;\n";
    let loaded_k = body_load(&mut book_k, unfold_to_book_src)
        .expect("SpecMode::Kindliad must unfold intra-file μX. @N to @N");
    assert!(
        body_load(&mut book_c, unfold_to_book_src).is_err(),
        "SpecMode::KindeliaC must preserve clang/nanobend.c rejection of (μX. @N) == @N"
    );

    // Execute `id_pair` in both Interpreter and Native JIT under SpecMode::Kindliad!
    let mut heap_i = Heap::new();
    let p_i = heap_i.val_pair(77, 88);
    let vi = eval_function(&book_k, Some(&loaded_k), None, Some(0), Some(p_i), &mut heap_i, 1000, 1000);
    let mut heap_j = Heap::new();
    let p_j = heap_j.val_pair(77, 88);
    let jit = CompiledJit::compile(&book_k, Some(&loaded_k), &[]).unwrap();
    let vj = jit.run(jit.body_entry_offset(0).unwrap(), p_j, &mut heap_j, 1000, 1000);
    assert!(matches!(vi, Verdict::Ok { .. }));
    assert!(matches!(vj, Verdict::Ok { .. }));
    if let (Verdict::Ok { value: out_i, fuel_left: fl_i, .. }, Verdict::Ok { value: out_j, fuel_left: fl_j, .. }) = (vi, vj) {
        assert_eq!(fl_i, fl_j);
        assert_eq!(heap_i.val_open(out_i), (77, 88));
        assert_eq!(heap_j.val_open(out_j), (77, 88));
    }

    // 2. Cross-file nominality preservation: `bad : (μX. @0) → (U64 & U64) = λx. x;`
    //    - SpecMode::Kindliad: REJECTED (compound `@0` MUST remain nominal across files —
    //      wrapping dummy `μX.` around `@0` cannot launder `@0` into structural `U64 & U64`!)
    //    - SpecMode::KindeliaC: ACCEPTED (`clang/nanobend.c` treats `μX. @0` as local `U64 & U64`)
    let launder_src = "launder : (μX. @0) → (U64 & U64) = λx. x;";
    assert!(
        body_load(&mut book_k, launder_src).is_err(),
        "SpecMode::Kindliad must keep compound @0 nominal across files under μX. @0"
    );
    assert!(
        body_load(&mut book_c, launder_src).is_ok(),
        "SpecMode::KindeliaC reproduces clang/nanobend.c structural copy quirk"
    );

    // 3. Structural shape elimination/introduction on `μX. @0` works in BOTH modes:
    let shape_src = "sum_mu_pair : (μX. @0) → U64 = λ! λa. λb. [a + b];";
    assert!(body_load(&mut book_k, shape_src).is_ok());
    assert!(body_load(&mut book_c, shape_src).is_ok());
}

#[test]
fn post_nul_non_utf8_bytes_load_cleanly_from_slice() {
    let mut book = Book::new();

    // Book file followed by NUL (0x00) and invalid UTF-8 bytes (0xFF, 0xFE, 0x80, 0xC0)
    let valid_book_prefix = b"inc : U64 \xe2\x86\x92 U64 = \xce\xbbx. [x + 1];";
    let mut raw_book = valid_book_prefix.to_vec();
    raw_book.extend_from_slice(&[0x00, 0xFF, 0xFE, 0x80, 0xC0, 0xFF]);
    assert!(
        std::str::from_utf8(&raw_book).is_err(),
        "test vector must contain invalid UTF-8 after NUL"
    );

    let added = book_load_bytes(&mut book, &raw_book)
        .expect("book_load_bytes must truncate at first 0x00 before UTF-8/ASCII scanning");
    assert_eq!(added, 1);
    assert_eq!(book.files[0].byte_len, valid_book_prefix.len());

    // Body file calling @0 followed by NUL (0x00) and raw 0xFF 0xFE garbage
    let valid_body_prefix = b"main : U64 \xe2\x86\x92 U64 = \xce\xbbx. @0(x);";
    let mut raw_body = valid_body_prefix.to_vec();
    raw_body.extend_from_slice(&[0x00, 0xFF, 0xFE, 0xFD]);
    let body = body_load_bytes(&mut book, &raw_body)
        .expect("body_load_bytes must truncate at first 0x00 before UTF-8/ASCII scanning");
    assert_eq!(body.byte_len, valid_body_prefix.len());

    let mut reached = HashSet::new();
    let mut fuel = 100_000u64;
    let files =
        CompiledJit::reach_book_files(&book, &mut reached, &body.book_deps, &mut fuel).unwrap();
    let jit = CompiledJit::compile(&book, Some(&body), &files).unwrap();
    let mut heap = Heap::new();
    let v = jit.run(jit.body_entry_offset(0).unwrap(), 41, &mut heap, fuel, fuel);
    assert!(matches!(v, Verdict::Ok { value: 42, .. }));
}

#[test]
fn heap_default_supports_above_2_24_cells_under_block_work() {
    // Default Heap::new() must cover full BLOCK_WORK = 2^28 runs without hitting a 2^24 cap.
    let heap_chk = Heap::new();
    assert!(heap_chk.run_cap_cells >= (1u64 << 28) + 4096);
    assert!(heap_chk.flow_cap_words >= (1usize << 30) + 4096);
    drop(heap_chk);

    // Allocate 8 real heap cells per iteration under SpecMode::Kindliad D6 (`iters * 8 + 3` = 48,000,003 cells,
    // > 2^24 = 16,777,216) within a single BLOCK_WORK = 2^28 native JIT run!
    let alloc_src = r#"
        Sink = (U64 & U64) & (U64 & U64);
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-n. λacc. acc;
            +: λ$ λ! λn. λacc. eat(((0, 0), (0, 0)), ([n - 1], [acc + 1]));
        };
        eat : Sink & (U64 & U64) → U64 = λ! λ-dead. λ! λn. λacc. go(n, acc);
        go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));
        main : U64 → U64 = λn. go(n, 0);
    "#;
    let mut book = Book::new();
    let body = body_load(&mut book, alloc_src).unwrap();
    let last = body.last_fun.unwrap() as usize;
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let entry = jit.body_entry_offset(last).unwrap();

    let block_work: u64 = 1 << 28;
    let iters: u64 = 6_000_000;
    let mut heap = Heap::new();
    let v = jit.run(entry, iters, &mut heap, block_work, block_work);
    match v {
        Verdict::Ok { value, .. } => {
            assert_eq!(value, iters);
            assert_eq!(heap.run_born, iters * 8 + 3);
            assert!(
                heap.run_born > (1u64 << 24),
                "expected > 2^24 cells allocated in single run, got {}",
                heap.run_born
            );
        }
        other => panic!("expected Ok on >2^24-cell run within 2^28 work, got {other:?}"),
    }
}

#[test]
fn jit_fuel_zero_tiny_heap_pre_pay_alloc_and_live_cell_resize() {
    // Build a balanced binary tree of depth 12 (`Tree = μX. U64 | X & X;`), allocating
    // (2^12 - 1) internal pair cells + 2^12 boxed-U64 leaf cells = 8,191 run cells (> 4096)
    // BEFORE hitting `IrOp::Ret` `Pay`!
    fn build_tree_expr(depth: usize) -> String {
        if depth == 0 {
            "-42".to_string()
        } else {
            let sub = build_tree_expr(depth - 1);
            format!("+({sub},{sub})")
        }
    }
    let tree_expr = build_tree_expr(12);
    let src = format!("Tree = μX. U64 | X & X;\nmain : U64 → Tree = λ-x. {tree_expr};\n");
    assert!(src.len() < FILE_MOST);

    let mut book = Book::new();
    let body = body_load(&mut book, &src).expect("body_load tree");
    let last = body.last_fun.unwrap() as usize;
    let jit = CompiledJit::compile(&book, Some(&body), &[]).expect("compile tree");
    let entry = jit.body_entry_offset(last).unwrap();

    // Tiny initial run arena (4096 cells < 8191 allocations) AND pre-existing live cell!
    let mut heap = Heap::with_run_capacity(4096, 8192);
    let sentinel = heap.alloc_run_pair(0xDEAD_BEEF_CAFE_0001, 0x1234_5678_9ABC_DEF0);
    assert_eq!(heap.run_born, 1);

    // With fuel = 0: must resize safely preserving live sentinel, execute pre-Pay allocations
    // without OOB, and return OutOfWork at Ret's Pay!
    let v_zero = jit.run(entry, 0, &mut heap, 0, 0);
    assert_eq!(v_zero, Verdict::OutOfWork);
    assert!(heap.run_cap_cells >= 65_536);
    assert_eq!(
        heap.read_cell_raw(sentinel),
        [0xDEAD_BEEF_CAFE_0001, 0x1234_5678_9ABC_DEF0],
        "live run cell must survive run_arena growth"
    );

    // Now run with sufficient fuel on another tiny heap with a live sentinel and compare with interpreter!
    let mut heap_j = Heap::with_run_capacity(4096, 8192);
    let sent_j = heap_j.alloc_run_pair(111, 222);
    let vj = jit.run(entry, 0, &mut heap_j, 100_000, 100_000);

    let mut heap_i = Heap::with_run_capacity(4096, 8192);
    let sent_i = heap_i.alloc_run_pair(111, 222);
    let vi = eval_function(&book, Some(&body), None, Some(last), Some(0), &mut heap_i, 100_000, 100_000);

    assert_eq!(heap_j.read_cell_raw(sent_j), [111, 222]);
    assert_eq!(heap_i.read_cell_raw(sent_i), [111, 222]);
    match (vi, vj) {
        (
            Verdict::Ok { value: val_i, fuel_left: fl_i, .. },
            Verdict::Ok { value: val_j, fuel_left: fl_j, .. },
        ) => {
            assert_eq!(fl_i, fl_j);
            assert_eq!(val_i, val_j);
        }
        other => panic!("expected Ok parity, got {other:?}"),
    }
}

#[test]
fn jit_invalid_entry_flow_guard_and_heap_overflow_rejection() {
    let mut book = Book::new();
    let body = body_load(&mut book, "main : U64 → U64 = λx. [x + 1];").unwrap();
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let valid_entry = jit.body_entry_offset(0).unwrap();

    let mut heap = Heap::with_run_capacity(4096, 8192);
    // Arbitrary / unaligned / out-of-range entry_off must be rejected cleanly without jumping!
    assert_eq!(jit.run(0, 5, &mut heap, 1000, 1000), Verdict::InvalidEntry);
    assert_eq!(
        jit.run(valid_entry + 4, 5, &mut heap, 1000, 1000),
        Verdict::InvalidEntry
    );
    assert_eq!(
        jit.run(usize::MAX, 5, &mut heap, 1000, 1000),
        Verdict::InvalidEntry
    );

    // Overflowing fuel (`u64::MAX` / `1 << 60`) returns OutOfWork cleanly
    assert_eq!(
        jit.run(valid_entry, 5, &mut heap, u64::MAX, 1000),
        Verdict::OutOfWork
    );
    assert_eq!(
        jit.run(valid_entry, 5, &mut heap, 1u64 << 60, 1000),
        Verdict::OutOfWork
    );

    // Undersized flow_arena (< reserve) returns OutOfStack cleanly before entering trampoline!
    let mut tiny_flow = Heap::with_run_capacity(4096, 64);
    assert_eq!(
        jit.run(valid_entry, 5, &mut tiny_flow, 1000, 1000),
        Verdict::OutOfStack
    );

    // Fallible Heap capacity overflow guards
    assert!(Heap::try_with_run_capacity(1u64 << 60, 8192).is_err());
    assert!(Heap::try_with_run_capacity(MAX_RUN_CELLS + 1, 8192).is_err());
    assert!(Heap::try_with_run_capacity(4096, MAX_FLOW_WORDS + 1).is_err());
    assert!(Heap::try_with_run_capacity(4096, usize::MAX / 4).is_err());
    assert!(!heap.try_ensure_run_capacity(1u64 << 60));
}

#[test]
#[should_panic(expected = "Heap::with_run_capacity")]
fn heap_with_run_capacity_panics_cleanly_on_overflow() {
    let _ = Heap::with_run_capacity(1u64 << 60, 8192);
}

#[test]
fn multi_file_jit_exceeding_1_2_mib_emitted_code_compiles_and_executes() {
    // Reproduces Opus P0-6: compile multiple <64 KiB Book files into a single JIT unit
    // exceeding 1.2 MiB (> ±1 MiB 19-bit ARM64 `b.cond` range from `oow_label` at offset 0)
    // and verify both `aarch64` and `x86_64` backends emit and execute cleanly!
    let mut book = Book::new();
    let num_files = 22usize;
    let funs_per_file = 60usize;

    for fi in 0..num_files {
        let mut src = String::with_capacity(60_000);
        for k in 0..funs_per_file {
            let mut expr = if k == 0 {
                if fi == 0 {
                    String::from("[x + 1]")
                } else {
                    let prev_book_entry = (fi * funs_per_file - 1) as u32;
                    // Repeat @N reference in an addition pair to also exercise O(1) book_deps dedup
                    format!("[@{prev_book_entry}(x) + 1]")
                }
            } else {
                format!("[f{}(x) + 1]", k - 1)
            };
            for step in 0..40u32 {
                let m = 1_000_003 + step;
                expr = format!("[{expr}%{m}]");
            }
            src.push_str(&format!("f{k} : U64 → U64 = λx. {expr};\n"));
        }
        assert!(
            src.len() < FILE_MOST,
            "file {fi} len {} >= FILE_MOST",
            src.len()
        );
        let added = book_load(&mut book, &src).expect("book_load large file");
        assert_eq!(added as usize, funs_per_file);
    }

    let last_book_id = (num_files * funs_per_file - 1) as u32;
    // Also test O(1) deduplication of repeated `@N` mentions in body_load
    let body_src = format!(
        "main : U64 → U64 = λ+x. [@{last_book_id}(x) + @{last_book_id}(x)];\n"
    );
    let body = body_load(&mut book, &body_src).expect("body_load");
    assert_eq!(body.book_deps, vec![last_book_id]);

    let mut reached = HashSet::new();
    let mut reach_fuel = 1u64 << 28;
    let reached_files =
        CompiledJit::reach_book_files(&book, &mut reached, &body.book_deps, &mut reach_fuel)
            .expect("reach all 22 files");
    assert_eq!(reached_files.len(), num_files);

    // Explicitly verify BOTH aarch64 and x86_64 1-pass emitters produce > 1.2 MiB without error!
    {
        let mut ir_files = vec![lower::lower_file(&book, &body, 0)];
        let mut fun_base = body.funs.len() as u32;
        let mut book_map = Vec::new();
        for &bf_idx in &reached_files {
            let bf = &book.files[bf_idx];
            let ir = lower::lower_file(&book, &bf.parsed, fun_base);
            fun_base += ir.funs.len() as u32;
            let fi = ir_files.len();
            ir_files.push(ir);
            let end_def = if bf_idx + 1 < book.files.len() {
                book.files[bf_idx + 1].book_start
            } else {
                book.defs.len() as u32
            };
            for bid in bf.book_start..end_def {
                book_map.push((bid, fi, book.defs[bid as usize].fun_idx as usize));
            }
        }
        let arm_unit =
            emit_aarch64::compile_aarch64(&ir_files, &book_map).expect("aarch64 >1.2MiB");
        let x86_unit =
            emit_x86_64::compile_x86_64(&ir_files, &book_map).expect("x86_64 >1.2MiB");
        assert!(
            arm_unit.bytes.len() > 1_258_291,
            "expected > 1.2 MiB of aarch64 code, got {} bytes",
            arm_unit.bytes.len()
        );
        assert!(
            x86_unit.bytes.len() > 1_258_291,
            "expected > 1.2 MiB of x86_64 code, got {} bytes",
            x86_unit.bytes.len()
        );
    }

    // Compile executable native JIT bundle and execute BOTH Ok and OutOfWork (>1.2 MiB jump to oow_label!)
    let jit = CompiledJit::compile(&book, Some(&body), &reached_files)
        .expect("CompiledJit >1.2MiB");
    assert!(jit.code_bytes > 1_258_291);
    let entry = jit.body_entry_offset(0).unwrap();

    let mut heap_oow = Heap::with_run_capacity(4096, 65_536);
    let v_oow = jit.run(entry, 7, &mut heap_oow, 50, 50);
    assert_eq!(
        v_oow,
        Verdict::OutOfWork,
        "distant >1.2 MiB Pay must jump to oow_label cleanly"
    );

    let mut heap_j = Heap::with_run_capacity(4096, 65_536);
    let mut heap_i = Heap::with_run_capacity(4096, 65_536);
    let vj = jit.run(entry, 7, &mut heap_j, 5_000_000, 5_000_000);
    let vi = eval_function(
        &book,
        Some(&body),
        None,
        Some(0),
        Some(7),
        &mut heap_i,
        5_000_000,
        5_000_000,
    );
    assert_eq!(vi, vj);
    assert!(matches!(vj, Verdict::Ok { .. }));
}

#[test]
fn type_one_coinductive_equirecursive_bisimulation_kindliad_vs_kindelia_c() {
    let mut book_k = Book::new();
    let mut book_c = Book::with_spec_mode(SpecMode::KindeliaC);

    // File 0: `@0` is recursive `List = μL. ⊤ | U64 & L;`
    // File 1: `@1` is 1-step `Stream1 = μY. U64 | Y;`, `@2` is 2-unrolled `Stream2 = μX. U64 | (U64 | X);`,
    //         and `@3` is mismatched `BadStream = μZ. U64 | (⊤ | Z);`
    let file0 = "List = μL. ⊤ | U64 & L;";
    let file1 = "\
        Stream1 = μY. U64 | Y;\n\
        Stream2 = μX. U64 | (U64 | X);\n\
        BadStream = μZ. U64 | (⊤ | Z);\n";
    assert_eq!(book_load(&mut book_k, file0).unwrap(), 1);
    assert_eq!(book_load(&mut book_k, file1).unwrap(), 3);
    assert_eq!(book_load(&mut book_c, file0).unwrap(), 1);
    assert_eq!(book_load(&mut book_c, file1).unwrap(), 3);

    let list_ty_k = book_k.defs[0].alias_type;
    let stream1_k = book_k.defs[1].alias_type;
    let stream2_k = book_k.defs[2].alias_type;
    let bad_stream_k = book_k.defs[3].alias_type;

    let list_ty_c = book_c.defs[0].alias_type;
    let stream1_c = book_c.defs[1].alias_type;
    let stream2_c = book_c.defs[2].alias_type;

    // Body file defining `MuList = μX. @0;`, `UnrolledList = ⊤ | (U64 & @0);`,
    // `BodyStream1 = μV. U64 | V;`, and `BodyStream2 = μW. U64 | (U64 | W);`
    let body_src = "\
        id_ml : (μX. @0) → (μX. @0) = λx. x;\n\
        id_ul : (⊤ | (U64 & @0)) → (⊤ | (U64 & @0)) = λx. x;\n\
        id_s1 : (μV. U64 | V) → (μV. U64 | V) = λx. x;\n\
        id_s2 : (μW. U64 | (U64 | W)) → (μW. U64 | (U64 | W)) = λx. x;\n";
    let body_k = body_load(&mut book_k, body_src).unwrap();
    let body_c = body_load(&mut book_c, body_src).unwrap();

    let mu_list_k = body_k.funs[0].arg_type;
    let unrolled_list_k = body_k.funs[1].arg_type;
    let body_stream1_k = body_k.funs[2].arg_type;
    let body_stream2_k = body_k.funs[3].arg_type;

    let mu_list_c = body_c.funs[0].arg_type;
    let unrolled_list_c = body_c.funs[1].arg_type;
    let body_stream1_c = body_c.funs[2].arg_type;
    let body_stream2_c = body_c.funs[3].arg_type;

    let f1_k = &book_k.files[1];
    let f1_scope_k = Some((f1_k.types_start, f1_k.types_end));
    let f1_c = &book_c.files[1];
    let f1_scope_c = Some((f1_c.types_start, f1_c.types_end));

    // 1. Cross-file imported `@List`: `μX. @0` unrolls directly to `@0` (`ca == cb`), whereas
    //    cross-file structural expansion `⊤ | (U64 & @0)` MUST remain distinct from nominal `@0` (`P0-3`)!
    assert!(book_k.type_one(mu_list_k, list_ty_k, &body_k.body_types));
    assert!(!book_k.type_one(unrolled_list_k, list_ty_k, &body_k.body_types));
    assert!(!book_c.type_one(mu_list_c, list_ty_c, &body_c.body_types));
    assert!(!book_c.type_one(unrolled_list_c, list_ty_c, &body_c.body_types));

    // 2. Intra-file 2-unrolled equirecursive structural equality (`μX. U64 | (U64 | X)` vs `μY. U64 | Y`),
    //    paired with strict cross-file `@N` nominality between `body` and `file1` (`P0-3`):
    assert!(
        book_k.type_one_in_scope(stream2_k, stream1_k, &[], f1_scope_k, false),
        "SpecMode::Kindliad must unify same-file 2-unrolled μX. U64 | (U64 | X) with μY. U64 | Y"
    );
    assert!(
        book_k.type_one(body_stream2_k, body_stream1_k, &body_k.body_types),
        "SpecMode::Kindliad must unify same-body 2-unrolled stream with 1-step stream"
    );
    assert!(
        !book_k.type_one(body_stream2_k, stream1_k, &body_k.body_types),
        "SpecMode::Kindliad must keep cross-file Book @N compound types nominal"
    );
    assert!(
        !book_c.type_one_in_scope(stream2_c, stream1_c, &[], f1_scope_c, false),
        "SpecMode::KindeliaC must preserve nominal inequality on distinct μ nodes"
    );
    assert!(!book_c.type_one(body_stream2_c, body_stream1_c, &body_c.body_types));

    // 3. Soundness negative checks: structurally distinct cycles and invalid/open Nil IDs MUST reject!
    assert!(!book_k.type_one_in_scope(bad_stream_k, stream1_k, &[], f1_scope_k, false));
    assert!(!book_k.type_one_in_scope(bad_stream_k, stream2_k, &[], f1_scope_k, false));
    assert!(!book_k.type_one(0, 999_999, &[]));
    assert!(book_k.type_one(0, 0, &[]));
}

#[test]
fn d6_semantic_value_provenance_kindliad_vs_kindelia_c() {
    // 1. Same-file vs `@N` Book call parity in `SpecMode::Kindliad` (`DIVERGENCE.md` D6):
    //    Calling local `g((x, 5))` MUST materialize the pair cell (`cells_born == 1`) and
    //    charge identical work to calling `@0((x, 5))` across files, whereas `SpecMode::KindeliaC`
    //    passes `(x, 5)` unborn (`cells_born == 0`) on same-file calls.
    let book_fn_src = "g_book : U64 & U64 → U64 = λ! λa. λb. [a + b];\n";
    let call_parity_src = "\
        g : U64 & U64 → U64 = λ! λa. λb. [a + b];\n\
        f_local : U64 → U64 = λx. g((x, 5));\n\
        f_book  : U64 → U64 = λx. @0((x, 5));\n";

    let mut book_k = Book::with_spec_mode(SpecMode::Kindliad);
    assert_eq!(book_load(&mut book_k, book_fn_src).unwrap(), 1);
    let body_k = body_load(&mut book_k, call_parity_src).unwrap();
    let jit_k = CompiledJit::compile(&book_k, Some(&body_k), &[0]).unwrap();

    let mut hi_loc_k = Heap::with_run_capacity(4096, 16384);
    let mut hj_loc_k = Heap::with_run_capacity(4096, 16384);
    let mut hi_bk_k = Heap::with_run_capacity(4096, 16384);
    let mut hj_bk_k = Heap::with_run_capacity(4096, 16384);

    let vi_loc_k = eval_function(&book_k, Some(&body_k), None, Some(1), Some(37), &mut hi_loc_k, 1000, 1000);
    let vj_loc_k = jit_k.run(jit_k.body_entry_offset(1).unwrap(), 37, &mut hj_loc_k, 1000, 1000);
    let vi_bk_k = eval_function(&book_k, Some(&body_k), None, Some(2), Some(37), &mut hi_bk_k, 1000, 1000);
    let vj_bk_k = jit_k.run(jit_k.body_entry_offset(2).unwrap(), 37, &mut hj_bk_k, 1000, 1000);

    assert_eq!(vi_loc_k, vj_loc_k);
    assert_eq!(vi_bk_k, vj_bk_k);
    assert_eq!(
        vi_loc_k, vi_bk_k,
        "SpecMode::Kindliad must give identical fuel_left for local g((x, 5)) vs @0((x, 5))"
    );
    assert!(matches!(vj_loc_k, Verdict::Ok { value: 42, .. }));
    assert_eq!(hi_loc_k.run_born, 1);
    assert_eq!(hj_loc_k.run_born, 1);
    assert_eq!(hi_bk_k.run_born, 1);
    assert_eq!(hj_bk_k.run_born, 1);

    // Contrast with SpecMode::KindeliaC: local `g((x, 5))` has `run_born == 0`!
    let mut book_c = Book::with_spec_mode(SpecMode::KindeliaC);
    assert_eq!(book_load(&mut book_c, book_fn_src).unwrap(), 1);
    let body_c = body_load(&mut book_c, call_parity_src).unwrap();
    let jit_c = CompiledJit::compile(&book_c, Some(&body_c), &[0]).unwrap();
    let mut hi_loc_c = Heap::with_run_capacity(4096, 16384);
    let mut hj_loc_c = Heap::with_run_capacity(4096, 16384);
    let vi_loc_c = eval_function(&book_c, Some(&body_c), None, Some(1), Some(37), &mut hi_loc_c, 1000, 1000);
    let vj_loc_c = jit_c.run(jit_c.body_entry_offset(1).unwrap(), 37, &mut hj_loc_c, 1000, 1000);
    assert_eq!(vi_loc_c, vj_loc_c);
    assert_eq!(hi_loc_c.run_born, 0);
    assert_eq!(hj_loc_c.run_born, 0);

    // 2. Branch-local `λ!` lazy cell read on a kept pair (`128` work) vs erased branch (`0` kept work):
    let lazy_src = "\
        f : (⊤ | ⊤) & (U64 & U64) → U64 = λ! λ{\n\
          -: λ-u. λ-p. 7;\n\
          +: λ-u. λ! λa. λb. [a + b];\n\
        };\n";
    let mut lazy_book_k = Book::with_spec_mode(SpecMode::Kindliad);
    let lazy_body_k = body_load(&mut lazy_book_k, lazy_src).unwrap();
    let lazy_jit_k = CompiledJit::compile(&lazy_book_k, Some(&lazy_body_k), &[]).unwrap();
    let (arm_b, x86_b) = jit::compile_both_arches_for_test(&lazy_book_k, &lazy_body_k);
    assert!(!arm_b.is_empty() && !x86_b.is_empty());

    let make_outer_with_kept_pair = |side: Val| -> (Heap, Val) {
        let mut h = Heap::with_run_capacity(4096, 16384);
        let idx = h.kept.len() as u64;
        h.kept.push([10, 20]);
        h.kept_refs.push((1u32 << 31) | 1);
        h.kept_size.push(1);
        let kept_p = runtime::encode_kept_cell(idx);
        let outer = h.val_pair(side, kept_p);
        (h, outer)
    };

    // In SpecMode::Kindliad, `-:` erases `p` without executing `λ!` -> 0 kept-read work (only 5 step work)!
    let (mut hi_neg_k, arg_i_neg_k) = make_outer_with_kept_pair(2);
    let (mut hj_neg_k, arg_j_neg_k) = make_outer_with_kept_pair(2);
    let vi_neg_k = eval_function(&lazy_book_k, Some(&lazy_body_k), None, Some(0), Some(arg_i_neg_k), &mut hi_neg_k, 1000, 1000);
    let vj_neg_k = lazy_jit_k.run(lazy_jit_k.body_entry_offset(0).unwrap(), arg_j_neg_k, &mut hj_neg_k, 1000, 1000);
    assert_eq!(vi_neg_k, vj_neg_k);
    assert_eq!(
        vj_neg_k,
        Verdict::Ok {
            value: 7,
            fuel_left: 995,
            cold_left: 1000,
        }
    );

    // In SpecMode::Kindliad, `+:` executes `λ!` on `p` -> charges 128 kept-read work + 7 step work = 135!
    let (mut hi_pos_k, arg_i_pos_k) = make_outer_with_kept_pair(3);
    let (mut hj_pos_k, arg_j_pos_k) = make_outer_with_kept_pair(3);
    let vi_pos_k = eval_function(&lazy_book_k, Some(&lazy_body_k), None, Some(0), Some(arg_i_pos_k), &mut hi_pos_k, 1000, 1000);
    let vj_pos_k = lazy_jit_k.run(lazy_jit_k.body_entry_offset(0).unwrap(), arg_j_pos_k, &mut hj_pos_k, 1000, 1000);
    assert_eq!(vi_pos_k, vj_pos_k);
    assert_eq!(
        vj_pos_k,
        Verdict::Ok {
            value: 30,
            fuel_left: 865,
            cold_left: 1000,
        }
    );

    // Contrast with SpecMode::KindeliaC: `head_walk` eagerly opens `kept_pair(10, 20)` at entry even on `-:`!
    let mut lazy_book_c = Book::with_spec_mode(SpecMode::KindeliaC);
    let lazy_body_c = body_load(&mut lazy_book_c, lazy_src).unwrap();
    let lazy_jit_c = CompiledJit::compile(&lazy_book_c, Some(&lazy_body_c), &[]).unwrap();
    let (mut hi_neg_c, arg_i_neg_c) = make_outer_with_kept_pair(2);
    let (mut hj_neg_c, arg_j_neg_c) = make_outer_with_kept_pair(2);
    let vi_neg_c = eval_function(&lazy_book_c, Some(&lazy_body_c), None, Some(0), Some(arg_i_neg_c), &mut hi_neg_c, 1000, 1000);
    let vj_neg_c = lazy_jit_c.run(lazy_jit_c.body_entry_offset(0).unwrap(), arg_j_neg_c, &mut hj_neg_c, 1000, 1000);
    assert_eq!(vi_neg_c, vj_neg_c);
    assert_eq!(
        vj_neg_c,
        Verdict::Ok {
            value: 7,
            fuel_left: 867, // 1000 - 128 (eager kept read!) - 5 = 867
            cold_left: 1000,
        }
    );

    // 3. Sign-wrapped pair `-(10, 20)` matched directly by `λ{ -: λ! λa. λb. [a + b]; +: λ-x. 0 }` in SpecMode::Kindliad:
    let sign_pair_src = "\
        match_sp : ((U64 & U64) | ⊤) → U64 = λ{\n\
          -: λ! λa. λb. [a + b];\n\
          +: λ-x. 0;\n\
        };\n\
        main : U64 → U64 = λx. match_sp(-(x, 20));\n";
    let (vi_sp, vj_sp) = run_both(sign_pair_src, 10, 1000);
    assert_eq!(vi_sp, vj_sp);
    assert_eq!(
        vj_sp,
        Verdict::Ok {
            value: 30,
            fuel_left: 991, // 4 in main (tail call) + 5 in match_sp = 9 work
            cold_left: 1000,
        }
    );

    // Also test >20 signs (`21` signs -> heap box cell!) over a pair in SpecMode::Kindliad:
    let mut ty21 = String::from("(U64 & U64)");
    let mut pat21 = String::from("λ! λa. λb. [a + b]");
    let mut inj21 = String::from("(x, 20)");
    for _ in 0..21 {
        ty21 = format!("({ty21} | ⊤)");
        pat21 = format!("λ{{ -: {pat21}; +: λ-z. 0; }}");
        inj21 = format!("-{inj21}");
    }
    let deep_sp_src = format!(
        "match21 : {ty21} → U64 = {pat21};\nmain : U64 → U64 = λx. match21({inj21});\n"
    );
    let (vi_d21, vj_d21) = run_both(&deep_sp_src, 10, 1000);
    assert_eq!(vi_d21, vj_d21);
    assert!(matches!(vj_d21, Verdict::Ok { value: 30, .. }));
}

#[test]
fn incremental_jit_indirect_book_dispatch_no_arm_and_invalid_entry() {
    let mut book = Book::new();
    // File 0 (@0): tail-recursive helper + base op
    assert_eq!(
        book_load(&mut book, "add10 : U64 → U64 = λx. [x + 10];\n").unwrap(),
        1
    );
    // File 1 (@1): calls @0 non-tail AND tail-calls local helper
    assert_eq!(
        book_load(
            &mut book,
            "mul2 : U64 → U64 = λx. [x * 2];\n\
             step1 : U64 → U64 = λx. mul2(@0(x));\n"
        )
        .unwrap(),
        2
    );
    // File 2 (@3): tail-calls @2 (`step1`) and also has a partial-match function (@4)
    assert_eq!(
        book_load(
            &mut book,
            "chain_tail : U64 → U64 = λx. @2([x + 3]);\n\
             partial_in_file2 : (⊤ | ⊤) → U64 = λ{ +: λ$ 99; };\n"
        )
        .unwrap(),
        2
    );

    let body_src = "\
        call_chain : U64 → U64 = λ+x. [@3(x) + @0(x)];\n\
        trigger_no_arm : U64 → U64 = λx. @4([x == 12345]);\n";
    let body = body_load(&mut book, body_src).unwrap();

    let mut inc = IncrementalJit::new();
    inc.ensure_body_compiled(&book, &body).unwrap();
    assert_eq!(inc.body_compile_count, 1);

    // 1. Before reaching File 0..2, calling @3 via body must return Verdict::InvalidEntry cleanly!
    let mut heap = Heap::with_run_capacity(4096, 16384);
    assert_eq!(
        inc.run_body(0, 5, &mut heap, 10_000, 10_000),
        Verdict::InvalidEntry,
        "calling unreached @3 with empty dispatch slot must yield InvalidEntry"
    );

    // 2. Incrementally compile File 2 ONLY (leaving @0/@2 uncompiled) -> @3 jumps to @2 which is 0 -> InvalidEntry!
    inc.ensure_book_file_compiled(&book, 2).unwrap();
    assert_eq!(inc.book_file_compile_count, 1);
    assert_eq!(
        inc.run_body(0, 5, &mut heap, 10_000, 10_000),
        Verdict::InvalidEntry,
        "calling @3 whose transitive target @2 is uncompiled must yield InvalidEntry"
    );

    // 3. Compile File 0 and File 1 incrementally (each compiled at most once!)
    inc.ensure_book_file_compiled(&book, 0).unwrap();
    inc.ensure_book_file_compiled(&book, 1).unwrap();
    // Idempotent re-calls must NOT recompile!
    inc.ensure_body_compiled(&book, &body).unwrap();
    inc.ensure_book_file_compiled(&book, 0).unwrap();
    inc.ensure_book_file_compiled(&book, 1).unwrap();
    inc.ensure_book_file_compiled(&book, 2).unwrap();
    assert_eq!(inc.body_compile_count, 1);
    assert_eq!(inc.book_file_compile_count, 3);

    // 4. Execute `call_chain(5)` = ((5 + 3 + 10) * 2) + (5 + 10) = 36 + 15 = 51; verify exact parity!
    let mut heap_j = Heap::with_run_capacity(4096, 16384);
    let mut heap_i = Heap::with_run_capacity(4096, 16384);
    let vj = inc.run_body(0, 5, &mut heap_j, 10_000, 10_000);
    let vi = eval_function(&book, Some(&body), None, Some(0), Some(5), &mut heap_i, 10_000, 10_000);
    assert_eq!(vi, vj);
    assert!(matches!(vj, Verdict::Ok { value: 51, .. }));

    // Direct `run_book` on @3(5) = 36 also matches Interpreter!
    let vj_b = inc.run_book(3, 5, &mut heap_j, 10_000, 10_000);
    let vi_b = eval_function(&book, Some(&body), Some(3), None, Some(5), &mut heap_i, 10_000, 10_000);
    assert_eq!(vi_b, vj_b);
    assert!(matches!(vj_b, Verdict::Ok { value: 36, .. }));

    // 5. `NoArm` inside independently compiled File 2 must report exact `partial_in_file2` name!
    let vj_na = inc.run_body(1, 0, &mut heap_j, 10_000, 10_000);
    let vi_na = eval_function(&book, Some(&body), None, Some(1), Some(0), &mut heap_i, 10_000, 10_000);
    assert_eq!(vi_na, vj_na);
    assert_eq!(
        vj_na,
        Verdict::NoArm {
            fun_name: "partial_in_file2".to_string(),
            side: 0,
        }
    );
}

#[test]
fn d6_left_nested_pair_across_2p18_alloc_charges_cold_read() {
    // 1. Adversarial left-nested pair `((10, 20), burn(n, 0))` where `burn` allocates `> 2^18`
    //    real heap cells (`262_145 > WINDOW = 262_144`) AFTER `(10, 20)` is born at `cid = 0`!
    //    In `SpecMode::Kindliad`:
    //    - `f`'s left pair `(10, 20)` MUST NOT be unboxed (`nodes[left].marks |= 2`), so `(10, 20)`
    //      is materialized at `cid = 0` BEFORE `burn` runs.
    //    - Opening `(10, 20)` inside `f` sees `run_born - 0 >= 2^18` and incurs an exact `COLD_WORK`
    //      (`256`) cold read on BOTH Interpreter and CompiledJit!
    let real_burn_src = r#"
        f : (U64 & U64) & U64 → U64 = λ! λ! λa. λb. λc. [a + [b + c]];
        drop_pair : (U64 & U64) & U64 & U64 → U64 = λ! λ-p. λ! λi. λacc. burn(i, acc);
        burn_step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-i. λacc. acc;
            +: λ$ λ! λ+i. λacc. drop_pair((0, 0), ([i - 1], [acc + 1]));
        };
        burn : U64 & U64 → U64 = λ! λ+i. λacc. burn_step([0 < i], (i, acc));
        main : U64 → U64 = λn. f(((10, 20), burn(n, 0)));
    "#;
    let fuel: u64 = 20_000_000;
    let iters_real: u64 = 262_145;
    let mut book = Book::with_spec_mode(SpecMode::Kindliad);
    let body = body_load(&mut book, real_burn_src).unwrap();
    let last = body.last_fun.unwrap() as usize;
    let (arm_b, x86_b) = jit::compile_both_arches_for_test(&book, &body);
    assert!(!arm_b.is_empty() && !x86_b.is_empty());

    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let entry = jit.body_entry_offset(last).unwrap();

    let mut heap_i = Heap::new();
    let mut heap_j = Heap::new();
    let vi = eval_function(&book, Some(&body), None, Some(last), Some(iters_real), &mut heap_i, fuel, fuel);
    let vj = jit.run(entry, iters_real, &mut heap_j, fuel, fuel);
    assert_eq!(vi, vj);
    assert_eq!(heap_i.run_born, heap_j.run_born);
    assert!(heap_j.run_born > WINDOW);
    match vj {
        Verdict::Ok {
            value, cold_left, ..
        } => {
            assert_eq!(value, 30 + iters_real);
            assert_eq!(
                cold_left,
                fuel - COLD_WORK,
                "opening left-nested (10, 20) born at cid=0 after >2^18 sibling births must charge exact 256 cold read"
            );
        }
        other => panic!("expected Ok, got {other:?}"),
    }

    // 2. Purely virtual unboxed spine births (`IrOp::BumpCells` only, 0 physical heap stores inside
    //    `vburn`!) exceeding `WINDOW = 2^18` (`90_000 * 3 = 270_000 > 262_144`) MUST ALSO age
    //    `(10, 20)` at `cid = 0` past `WINDOW` and charge an exact `256` cold read!
    let virtual_burn_src = r#"
        f : (U64 & U64) & U64 → U64 = λ! λ! λa. λb. λc. [a + [b + c]];
        vburn_step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-i. λacc. acc;
            +: λ$ λ! λ+i. λacc. vburn([i - 1], [acc + 1]);
        };
        vburn : U64 & U64 → U64 = λ! λ+i. λacc. vburn_step([0 < i], (i, acc));
        main : U64 → U64 = λn. f(((10, 20), vburn(n, 0)));
    "#;
    let iters_virt: u64 = 90_000; // 3 * 90_000 + 3 = 270_003 virtual births > 262_144!
    let body_v = body_load(&mut book, virtual_burn_src).unwrap();
    let last_v = body_v.last_fun.unwrap() as usize;
    let jit_v = CompiledJit::compile(&book, Some(&body_v), &[]).unwrap();
    let entry_v = jit_v.body_entry_offset(last_v).unwrap();

    let mut heap_vi = Heap::new();
    let mut heap_vj = Heap::new();
    let vvi = eval_function(&book, Some(&body_v), None, Some(last_v), Some(iters_virt), &mut heap_vi, fuel, fuel);
    let vvj = jit_v.run(entry_v, iters_virt, &mut heap_vj, fuel, fuel);
    assert_eq!(vvi, vvj);
    // 1 (`(10, 20)`) + (3 * 90_000 + 3) (`vburn`) + 1 (outer `f(...)` pair) = 270_005 births
    assert_eq!(heap_vi.run_born, 3 * iters_virt + 5);
    assert_eq!(heap_vj.run_born, 3 * iters_virt + 5);
    match vvj {
        Verdict::Ok {
            value, cold_left, ..
        } => {
            assert_eq!(value, 30 + iters_virt);
            assert_eq!(
                cold_left,
                fuel - COLD_WORK,
                "virtual BumpCells births must advance BP so cid=0 ages past 2^18 and charges 256 cold read"
            );
        }
        other => panic!("expected Ok, got {other:?}"),
    }

    // 3. Guard against reordering `Get` on `left` vs `right` at boxed entry (`NoArm` after `left` `Get`
    //    must NOT eagerly read a kept `right` pair!)
    let left_get_no_arm_src = r#"
        g : ((⊤ | ⊤) & U64) & (U64 & U64) → U64 =
            λ! λ! λ{ +: λ$ λx. λ! λa. λb. [x + [a + b]]; };
    "#;
    let body_lg = body_load(&mut book, left_get_no_arm_src).unwrap();
    assert_eq!(
        body_lg.funs[0].shape.pair_count(),
        1,
        "Get on non-spine left must prevent unboxing right pair across boxed_entry"
    );
    let jit_lg = CompiledJit::compile(&book, Some(&body_lg), &[]).unwrap();
    let make_lg_arg = || {
        let mut h = Heap::with_run_capacity(4096, 16384);
        let idx = h.kept.len() as u64;
        h.kept.push([100, 200]);
        h.kept_refs.push((1u32 << 31) | 1);
        h.kept_size.push(1);
        let kept_r = runtime::encode_kept_cell(idx);
        let left_p = h.val_pair(2, 7); // `-$` (missing `-:` arm!)
        let outer = h.val_pair(left_p, kept_r);
        (h, outer)
    };
    // With fuel = 10 (< 128 kept read!), `g` must hit `NoArm` (NOT `OutOfWork` from eagerly reading `kept_r`!)
    let (mut hi_lg, arg_i_lg) = make_lg_arg();
    let (mut hj_lg, arg_j_lg) = make_lg_arg();
    let vi_lg = eval_function(&book, Some(&body_lg), None, Some(0), Some(arg_i_lg), &mut hi_lg, 10, 10);
    let vj_lg = jit_lg.run(jit_lg.body_entry_offset(0).unwrap(), arg_j_lg, &mut hj_lg, 10, 10);
    assert_eq!(vi_lg, vj_lg);
    assert_eq!(
        vj_lg,
        Verdict::NoArm {
            fun_name: "g".to_string(),
            side: 0,
        }
    );
}

#[test]
fn fused_tail_dispatcher_exact_boundary_fuel_no_arm_kept_and_cold() {
    // 1. Exact boundary fuel `0..=45` on `go(0, 42)`, `go(1, 0)`, and `go(2, 5)` in BOTH modes!
    let loop_src = r#"
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-n. λacc. acc;
            +: λ$ λ! λ+n. λacc. go([n - 1], [acc + n]);
        };
        go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));
    "#;
    for mode in [SpecMode::Kindliad, SpecMode::KindeliaC] {
        let mut book = Book::with_spec_mode(mode);
        let body = body_load(&mut book, loop_src).unwrap();
        let ir = lower::lower_file(&book, &body, 0);
        // Verify `go` fused `step` with `CmpBranchIR`!
        assert!(
            ir.funs[1]
                .ops
                .iter()
                .any(|op| matches!(op, lower::IrOp::CmpBranchIR { op: Op::Lth, imm: 0, .. })),
            "expected CmpBranchIR(0 < n) in fused `go`"
        );
        let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
        let go_off = jit.body_entry_offset(1).unwrap();

        for &(n, acc) in &[(0u64, 42u64), (1, 0), (2, 5)] {
            for fuel in 0..=45u64 {
                let mut hi = Heap::with_run_capacity(4096, 16384);
                let mut hj = Heap::with_run_capacity(4096, 16384);
                let pi = hi.val_pair(n, acc);
                let pj = hj.val_pair(n, acc);
                let vi = eval_function(&book, Some(&body), None, Some(1), Some(pi), &mut hi, fuel, fuel);
                let vj = jit.run(go_off, pj, &mut hj, fuel, fuel);
                assert_eq!(
                    vi, vj,
                    "mode={mode:?} go({n}, {acc}) fuel={fuel}: interp={vi:?} vs jit={vj:?}"
                );
                if matches!(vj, Verdict::Ok { .. }) {
                    assert_eq!(
                        hi.run_born, hj.run_born,
                        "mode={mode:?} go({n}, {acc}) fuel={fuel}: run_born mismatch"
                    );
                }
            }
        }
    }

    // 2. Mutual tail-dispatcher where one arm hits `NoArm` (`step_partial` missing `-:` arm):
    let partial_disp_src = r#"
        step_partial : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            +: λ$ λ! λ+n. λacc. go_partial([n - 1], [acc + n]);
        };
        go_partial : U64 & U64 → U64 = λ! λ+n. λacc. step_partial([0 < n], (n, acc));
    "#;
    for mode in [SpecMode::Kindliad, SpecMode::KindeliaC] {
        let mut book = Book::with_spec_mode(mode);
        let body = body_load(&mut book, partial_disp_src).unwrap();
        let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
        let go_off = jit.body_entry_offset(1).unwrap();
        for &(n, acc) in &[(0u64, 7u64), (1, 10)] {
            for fuel in 0..=35u64 {
                let mut hi = Heap::with_run_capacity(4096, 16384);
                let mut hj = Heap::with_run_capacity(4096, 16384);
                let pi = hi.val_pair(n, acc);
                let pj = hj.val_pair(n, acc);
                let vi = eval_function(&book, Some(&body), None, Some(1), Some(pi), &mut hi, fuel, fuel);
                let vj = jit.run(go_off, pj, &mut hj, fuel, fuel);
                assert_eq!(
                    vi, vj,
                    "partial dispatcher mode={mode:?} n={n} fuel={fuel}: interp={vi:?} vs jit={vj:?}"
                );
            }
        }
    }

    // 3. Mutual tail-dispatcher where `-:` arm opens a KEPT cell (`128` work) or AGED COLD cell (`256` cold work):
    let kept_disp_src = r#"
        step_kept : (⊤ | ⊤) & U64 & (U64 & U64) → U64 = λ! λ{
            -: λ$ λ! λ-n. λ! λa. λb. [a + b];
            +: λ$ λ! λ+n. λkp. go_kept([n - 1], kp);
        };
        go_kept : U64 & (U64 & U64) → U64 = λ! λ+n. λkp. step_kept([0 < n], (n, kp));
    "#;
    {
        let mut book = Book::with_spec_mode(SpecMode::Kindliad);
        let body = body_load(&mut book, kept_disp_src).unwrap();
        let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
        let go_off = jit.body_entry_offset(1).unwrap();

        let make_kept_arg = |n: u64| {
            let mut h = Heap::with_run_capacity(4096, 16384);
            let idx = h.kept.len() as u64;
            h.kept.push([300, 400]);
            h.kept_refs.push((1u32 << 31) | 1);
            h.kept_size.push(1);
            let kp = runtime::encode_kept_cell(idx);
            let arg = h.val_pair(n, kp);
            (h, arg)
        };
        for fuel in [0u64, 7, 8, 9, 10, 135, 136, 140, 142, 143, 144, 160, 161, 162, 165] {
            for n in [0u64, 1] {
                let (mut hi, ai) = make_kept_arg(n);
                let (mut hj, aj) = make_kept_arg(n);
                let vi = eval_function(&book, Some(&body), None, Some(1), Some(ai), &mut hi, fuel, fuel);
                let vj = jit.run(go_off, aj, &mut hj, fuel, fuel);
                assert_eq!(vi, vj, "kept dispatcher n={n} fuel={fuel}");
                if matches!(vj, Verdict::Ok { .. }) {
                    assert_eq!(hi.run_born, hj.run_born);
                }
            }
        }

        // Exact cold-boundary test where `go_kept(0, old_pair)`'s virtual `BumpCells(2)` itself pushes
        // `run_born - 0` from `WINDOW - 1` (`262,143`, hot!) to `WINDOW + 1` (`262,145`, cold -> charges 256!):
        let make_boundary_cold_arg = || {
            let mut h = Heap::new();
            let old_pair = h.val_pair(111, 222); // born at cid = 0 (`run_born = 1`)
            let outer = h.val_pair(0, old_pair); // born at cid = 1 (`run_born = 2`)
            h.run_born = WINDOW - 1; // 262,143 (< WINDOW! `BumpCells(2)` makes it 262,145 >= WINDOW!)
            (h, outer)
        };
        for cold_budget in [200u64, 255, 256, 500] {
            let (mut hi, ai) = make_boundary_cold_arg();
            let (mut hj, aj) = make_boundary_cold_arg();
            let vi = eval_function(&book, Some(&body), None, Some(1), Some(ai), &mut hi, 1000, cold_budget);
            let vj = jit.run(go_off, aj, &mut hj, 1000, cold_budget);
            assert_eq!(vi, vj, "cold-boundary dispatcher cold_budget={cold_budget}");
            if cold_budget >= COLD_WORK {
                assert_eq!(
                    vj,
                    Verdict::Ok {
                        value: 333,
                        fuel_left: 983,
                        cold_left: cold_budget - COLD_WORK,
                    }
                );
                assert_eq!(hi.run_born, hj.run_born);
            } else {
                assert_eq!(vj, Verdict::OutOfWork);
            }
        }
    }

    // 4. Non-tail single-expression helpers (`add2`, `swap`, `sqr`) inside loops and tuples:
    let helper_src = r#"
        add2 : U64 & U64 → U64 = λ! λa. λb. [a + b];
        sqr  : U64 → U64 = λ+x. [x * x];
        swap : U64 & U64 → U64 & U64 = λ! λa. λb. (b, a);
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{
            -: λ$ λ! λ-n. λacc. acc;
            +: λ$ λ! λ+n. λacc. go([n - 1], add2(acc, sqr(n)));
        };
        go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));
        main : U64 → (U64 & U64) & U64 = λ+n. (swap(10, 20), go(n, 0));
    "#;
    for mode in [SpecMode::Kindliad, SpecMode::KindeliaC] {
        let mut book = Book::with_spec_mode(mode);
        let body = body_load(&mut book, helper_src).unwrap();
        let last = body.last_fun.unwrap() as usize;
        let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
        let entry = jit.body_entry_offset(last).unwrap();
        for fuel in (0..=90u64).chain([500u64]) {
            let mut hi = Heap::with_run_capacity(4096, 16384);
            let mut hj = Heap::with_run_capacity(4096, 16384);
            let vi = eval_function(&book, Some(&body), None, Some(last), Some(3), &mut hi, fuel, fuel);
            let vj = jit.run(entry, 3, &mut hj, fuel, fuel);
            match (&vi, &vj) {
                (
                    Verdict::Ok {
                        value: oi,
                        fuel_left: fli,
                        cold_left: cli,
                    },
                    Verdict::Ok {
                        value: oj,
                        fuel_left: flj,
                        cold_left: clj,
                    },
                ) => {
                    assert_eq!(fli, flj, "mode={mode:?} fuel={fuel} fuel_left");
                    assert_eq!(cli, clj, "mode={mode:?} fuel={fuel} cold_left");
                    assert_eq!(hi.run_born, hj.run_born, "mode={mode:?} fuel={fuel} run_born");
                    let (sw_i, sum_i) = hi.val_open(*oi);
                    let (sw_j, sum_j) = hj.val_open(*oj);
                    assert_eq!((hi.val_open(sw_i), sum_i), ((20, 10), 14));
                    assert_eq!((hj.val_open(sw_j), sum_j), ((20, 10), 14));
                }
                _ => assert_eq!(vi, vj, "mode={mode:?} fuel={fuel}"),
            }
        }
    }
}

#[test]
fn cmp_branch_all_forms_and_u64_boundaries() {
    // Exercise CmpBranchRR, CmpBranchRI, CmpBranchIR across Op::Eql & Op::Lth, BOTH fallthrough
    // polarities (`pos` has call vs `neg` has call), and extreme 64-bit boundary constants.
    let cmp_src = r#"
        id_u : U64 → U64 = λx. x;
        // Fallthrough `+:` (`branch_on_true = false` -> jumps to `-:` when false)
        br_pos : (⊤ | ⊤) → U64 = λ{ -: λ$ 100; +: λ$ id_u(200); };
        // Fallthrough `-:` (`branch_on_true = true` -> jumps to `+:` when true)
        br_neg : (⊤ | ⊤) → U64 = λ{ -: λ$ id_u(100); +: λ$ 200; };

        rr_eql_p : U64 & U64 → U64 = λ! λa. λb. br_pos([a == b]);
        rr_eql_n : U64 & U64 → U64 = λ! λa. λb. br_neg([a == b]);
        rr_lth_p : U64 & U64 → U64 = λ! λa. λb. br_pos([a < b]);
        rr_lth_n : U64 & U64 → U64 = λ! λa. λb. br_neg([a < b]);

        ri_eql_0_p   : U64 → U64 = λa. br_pos([a == 0]);
        ri_eql_0_n   : U64 → U64 = λa. br_neg([a == 0]);
        ri_lth_0_p   : U64 → U64 = λa. br_pos([a < 0]);
        ri_lth_0_n   : U64 → U64 = λa. br_neg([a < 0]);
        ri_lth_42_p  : U64 → U64 = λa. br_pos([a < 42]);
        ri_lth_2g_p  : U64 → U64 = λa. br_pos([a < 0x80000000]);
        ri_eql_max_p : U64 → U64 = λa. br_pos([a == 0xffffffffffffffff]);
        ri_lth_max_p : U64 → U64 = λa. br_pos([a < 0xffffffffffffffff]);

        ir_eql_0_p   : U64 → U64 = λb. br_pos([0 == b]);
        ir_lth_0_p   : U64 → U64 = λb. br_pos([0 < b]);
        ir_lth_0_n   : U64 → U64 = λb. br_neg([0 < b]);
        ir_lth_42_p  : U64 → U64 = λb. br_pos([42 < b]);
        ir_lth_2g_p  : U64 → U64 = λb. br_pos([0x80000000 < b]);
        ir_eql_max_p : U64 → U64 = λb. br_pos([0xffffffffffffffff == b]);
        ir_lth_max_p : U64 → U64 = λb. br_pos([0xffffffffffffffff < b]);
    "#;
    let mut book = Book::new();
    let body = body_load(&mut book, cmp_src).unwrap();
    let ir = lower::lower_file(&book, &body, 0);
    assert!(ir.funs.iter().any(|f| f.ops.iter().any(|o| matches!(o, lower::IrOp::CmpBranchRR { .. }))));
    assert!(ir.funs.iter().any(|f| f.ops.iter().any(|o| matches!(o, lower::IrOp::CmpBranchRI { .. }))));
    assert!(ir.funs.iter().any(|f| f.ops.iter().any(|o| matches!(o, lower::IrOp::CmpBranchIR { .. }))));

    let (arm_b, x86_b) = jit::compile_both_arches_for_test(&book, &body);
    assert!(!arm_b.is_empty() && !x86_b.is_empty());
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();

    let vals: &[u64] = &[
        0,
        1,
        41,
        42,
        43,
        4095,
        4096,
        0x7FFF_FFFF,
        0x8000_0000,
        0x8000_0001,
        0xFFFF_FFFF_8000_0000,
        u64::MAX - 1,
        u64::MAX,
    ];

    // RR functions are indices 3..=6
    for f_idx in 3..=6usize {
        let off = jit.body_entry_offset(f_idx).unwrap();
        for &a in vals {
            for &b in vals {
                let mut hi = Heap::with_run_capacity(4096, 16384);
                let mut hj = Heap::with_run_capacity(4096, 16384);
                let pi = hi.val_pair(a, b);
                let pj = hj.val_pair(a, b);
                let vi = eval_function(&book, Some(&body), None, Some(f_idx), Some(pi), &mut hi, 1000, 1000);
                let vj = jit.run(off, pj, &mut hj, 1000, 1000);
                assert_eq!(vi, vj, "RR fn={} a={a:#x} b={b:#x}", body.funs[f_idx].name);
            }
        }
    }

    // RI & IR 1-arg functions are indices 7..body.funs.len()
    for f_idx in 7..body.funs.len() {
        let off = jit.body_entry_offset(f_idx).unwrap();
        for &x in vals {
            let mut hi = Heap::with_run_capacity(4096, 16384);
            let mut hj = Heap::with_run_capacity(4096, 16384);
            let vi = eval_function(&book, Some(&body), None, Some(f_idx), Some(x), &mut hi, 1000, 1000);
            let vj = jit.run(off, x, &mut hj, 1000, 1000);
            assert_eq!(vi, vj, "RI/IR fn={} x={x:#x}", body.funs[f_idx].name);
        }
    }
}

#[test]
fn frontend_and_incremental_jit_linear_scaling_and_small_stack_safety() {
    // 1. Hopcroft–Karp `Book::type_one` on coprime μ-cycles (P = 1999, Q = 1997 -> P*Q ≈ 4,000,000
    //    pairs under naive HashSet, vs ~4,000 union-find steps in < 50ms!):
    {
        let mut book = Book::new();
        let build_cycle = |var: &str, period: usize| -> String {
            let mut s = format!("μ{var}. ");
            for _ in 0..period {
                s.push_str("U64 & ");
            }
            s.push_str(var);
            s
        };
        let src = format!(
            "C1 = {};\nC2 = {};\nBad = {} & ⊤;\n",
            build_cycle("X", 1999),
            build_cycle("Y", 1997),
            build_cycle("Z", 500)
        );
        assert!(src.len() < FILE_MOST);
        let t0 = Instant::now();
        assert_eq!(book_load(&mut book, &src).unwrap(), 3);
        let c1 = book.defs[0].alias_type;
        let c2 = book.defs[1].alias_type;
        let bad = book.defs[2].alias_type;
        let f0_scope = Some((book.files[0].types_start, book.files[0].types_end));
        assert!(book.type_one_in_scope(c1, c2, &[], f0_scope, false));
        assert!(!book.type_one_in_scope(c1, bad, &[], f0_scope, false));
        let dt = t0.elapsed();
        assert!(
            dt.as_millis() < 250,
            "expected O(P+Q) type_one + book_load < 250ms, took {dt:?}"
        );
    }

    // 2. Small 256 KiB host thread stack safety on deep `+` Inj chains, nested tuples, and
    //    branchy `λ-` + `λ{}` functions (`O(N)` `touched_vars` + zero host recursion):
    let handle = std::thread::Builder::new()
        .name("tiny-stack-parser-checker".to_string())
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut book = Book::new();
            // 10,000-deep `+` sign chain over `-$` on `S = μX. ⊤ | X`
            let mut deep_signs = String::from("S = μX. ⊤ | X;\nf : U64 → S = λ-x. ");
            for _ in 0..10_000 {
                deep_signs.push('+');
            }
            deep_signs.push_str("-$;\n");
            let loaded = body_load(&mut book, &deep_signs).expect("10k Inj chain on 256KiB stack");
            assert_eq!(loaded.funs.len(), 1);

            // Branchy function with 400 `λ-` binders + 300 `Mat` leaves (`O(V + L)` check!)
            let mut branchy_ty = String::from("(⊤ | ⊤)");
            let mut branchy_tree = String::new();
            for i in 0..400 {
                branchy_ty = format!("U64 & {branchy_ty}");
                branchy_tree.push_str(&format!("λ! λ-v{i}. "));
            }
            let mut chain_ty = String::from("U64");
            let mut chain_tree = String::from("λx. x");
            for _ in 0..250 {
                chain_ty = format!("⊤ | ({chain_ty})");
                chain_tree = format!("λ{{ -: λ$ 0; +: {chain_tree}; }}");
            }
            // Replace innermost `(⊤ | ⊤)` with `chain_ty`
            let full_src = format!(
                "TChain = {chain_ty};\nf : {} → U64 = {branchy_tree}{chain_tree};\n",
                branchy_ty.replace("(⊤ | ⊤)", "TChain")
            );
            assert!(full_src.len() < FILE_MOST);
            let loaded_b = body_load(&mut book, &full_src).expect("branchy function on 256KiB stack");
            assert_eq!(loaded_b.funs.len(), 1);
        })
        .unwrap();
    handle.join().expect("256KiB worker thread must not overflow stack");

    // 3. `IncrementalJit::reset_for_next_tx` & `truncate_to_book_mark` cross-Tx lifecycle:
    {
        let mut book = Book::new();
        assert_eq!(
            book_load(&mut book, "inc10 : U64 → U64 = λx. [x + 10];\n").unwrap(),
            1
        );
        let mark1 = book.mark();

        let mut inc = IncrementalJit::new();
        // Tx 1: pure body (0 Book calls) -> must NOT allocate `book_dispatch`!
        let body1 = body_load(&mut book, "b1 : (⊤ | ⊤) → U64 = λ{ +: λ$ 7; };\n").unwrap();
        inc.ensure_body_compiled(&book, &body1).unwrap();
        let mut heap = Heap::with_run_capacity(4096, 16384);
        assert_eq!(
            inc.run_body(0, 2, &mut heap, 1000, 1000),
            Verdict::NoArm {
                fun_name: "b1".to_string(),
                side: 0,
            }
        );

        // Reset for Tx 2 (reusing body code buffer) and compile Book file 0 + provisional Book file 1!
        inc.reset_for_next_tx();
        assert_eq!(
            book_load(&mut book, "mul3 : U64 → U64 = λx. [x * 3];\n").unwrap(),
            1
        );
        inc.ensure_book_file_compiled(&book, 0).unwrap();
        inc.ensure_book_file_compiled(&book, 1).unwrap();
        let body2 = body_load(&mut book, "b2 : U64 → U64 = λx. @1(@0(x));\n").unwrap();
        inc.ensure_body_compiled(&book, &body2).unwrap();
        assert_eq!(
            inc.run_body(0, 4, &mut heap, 1000, 1000),
            Verdict::Ok {
                value: 42,
                fuel_left: 992,
                cold_left: 1000,
            }
        );

        // Roll back provisional Book file 1 (`@1`) and reset for Tx 3:
        book.undo(mark1);
        inc.truncate_to_book_mark(mark1);
        inc.reset_for_next_tx();

        // `@0` remains cached and executable without recompiling File 0; `@1` is now InvalidEntry!
        assert_eq!(inc.book_file_compile_count, 2);
        assert_eq!(inc.run_book(1, 4, &mut heap, 1000, 1000), Verdict::InvalidEntry);
        let body3 = body_load(&mut book, "b3 : U64 → U64 = λx. @0([x + 1]);\n").unwrap();
        inc.ensure_body_compiled(&book, &body3).unwrap();
        assert_eq!(
            inc.run_body(0, 31, &mut heap, 1000, 1000),
            Verdict::Ok {
                value: 42,
                fuel_left: 994,
                cold_left: 1000,
            }
        );
    }
}

#[test]
fn aarch64_mat_branch_relaxation_over_32kib_with_12_live_slots() {
    // 1. End-to-end NanoBend repro (Opus P0-1): a function with `Mat` (`λ{ -: ...; +: ... }`)
    //    and >= 12 live `U64` register slots whose first (`-:`) arm makes 220 (and 300) non-tail
    //    `@0(...)` calls (> 32 KiB of emitted AArch64 code between `MatBranch` and `else_label`).
    let mut book = Book::new();
    assert_eq!(
        book_load(&mut book, "inc1 : U64 → U64 = λx. [x + 1];\n").unwrap(),
        1
    );

    let build_fn = |name: &str, num_calls: usize| -> String {
        let mut ty = String::new();
        let mut pat = String::new();
        for i in 0..12 {
            ty.push_str("U64 & ");
            pat.push_str(&format!("λ! λv{i}. "));
        }
        ty.push_str("(⊤ | ⊤)");

        let mut call_chain = String::from("v0");
        for _ in 0..num_calls {
            call_chain = format!("@0({call_chain})");
        }
        let mut neg_sum = String::from("v11");
        for i in (1..11).rev() {
            neg_sum = format!("[v{i} + {neg_sum}]");
        }
        neg_sum = format!("[{call_chain} + {neg_sum}]");

        let mut pos_sum = String::from("v11");
        for i in (0..11).rev() {
            pos_sum = format!("[v{i} + {pos_sum}]");
        }

        format!(
            "{name} : {ty} → U64 = {pat}λ{{ -: λ$ {neg_sum}; +: λ$ {pos_sum}; }};\n"
        )
    };

    let body_src = format!("{}{}", build_fn("f220", 220), build_fn("f300", 300));
    assert!(body_src.len() < FILE_MOST);
    let body = body_load(&mut book, &body_src).expect("body_load 220/300 non-tail calls");

    let (arm_bytes, x86_bytes) = jit::compile_both_arches_for_test(&book, &body);
    assert!(
        arm_bytes.len() > 65_536,
        "expected > 64 KiB of combined aarch64 code across f220 + f300 (> 32 KiB per arm), got {}B",
        arm_bytes.len()
    );
    assert!(!x86_bytes.is_empty());

    // Also verify `f300` alone exceeds 32 KiB (TBZ ±32 KiB limit) in aarch64 machine code!
    {
        let body_300 = body_load(&mut book, &build_fn("only300", 300)).unwrap();
        let (arm_300, x86_300) = jit::compile_both_arches_for_test(&book, &body_300);
        assert!(
            arm_300.len() > 32_768 + 1024,
            "expected > 32 KiB in single function only300 on aarch64, got {}B",
            arm_300.len()
        );
        assert!(!x86_300.is_empty());
    }

    let jit = CompiledJit::compile(&book, Some(&body), &[0]).expect("CompiledJit compile");
    let mut inc = IncrementalJit::new();
    inc.ensure_body_compiled(&book, &body).unwrap();
    inc.ensure_book_file_compiled(&book, 0).unwrap();

    let build_arg = |h: &mut Heap, side: Val| -> Val {
        // Right-nested tuple `(v0, (v1, ... (v11, side)))` with `v_i = i + 1` (sum = 78)
        let mut cur = side;
        for i in (0..12u64).rev() {
            cur = h.val_pair(i + 1, cur);
        }
        cur
    };

    for (fun_idx, num_calls) in [(0usize, 220u64), (1usize, 300u64)] {
        for (side_val, expected) in [(2u64, 78 + num_calls), (3u64, 78)] {
            let mut hi = Heap::with_run_capacity(16_384, 32_768);
            let mut hj = Heap::with_run_capacity(16_384, 32_768);
            let mut hinc = Heap::with_run_capacity(16_384, 32_768);
            let ai = build_arg(&mut hi, side_val);
            let aj = build_arg(&mut hj, side_val);
            let ainc = build_arg(&mut hinc, side_val);

            let vi = eval_function(
                &book,
                Some(&body),
                None,
                Some(fun_idx),
                Some(ai),
                &mut hi,
                100_000,
                100_000,
            );
            let vj = jit.run(
                jit.body_entry_offset(fun_idx).unwrap(),
                aj,
                &mut hj,
                100_000,
                100_000,
            );
            let vinc = inc.run_body(fun_idx, ainc, &mut hinc, 100_000, 100_000);
            assert_eq!(vi, vj, "fun_idx={fun_idx} side={side_val}");
            assert_eq!(vi, vinc, "inc fun_idx={fun_idx} side={side_val}");
            match vj {
                Verdict::Ok { value, .. } => assert_eq!(value, expected),
                other => panic!("expected Ok({expected}), got {other:?}"),
            }
        }
    }

    // 2. Direct `IrFile` test with `fun.ops.len() <= 400` AND > 32 KiB between `MatBranch` and
    //    `else_label` so pass 1 (`short_tbz = true`) genuinely overflows 14-bit TBZ, rewinds
    //    `buf` + `call_patches`, and succeeds cleanly on pass 2 (`short_tbz = false`).
    {
        let helper = lower::IrFun {
            name: "helper0".to_string(),
            fun_id: 0,
            is_const: false,
            shape_pairs: 0,
            unboxed_op_idx: 0,
            max_slot: 2,
            max_unpaid_cells: 0,
            ops: vec![lower::IrOp::RetOne {
                row_word: 1,
                work: 1,
            }],
        };
        let mut ops = Vec::with_capacity(270);
        // Pre-Mat local call to verify `call_patches` inside rewound function stay exact
        ops.push(lower::IrOp::Call {
            target: lower::IrTarget::Local {
                fun_idx: 0,
                unboxed: false,
            },
            up: 13,
            arity: 1,
            ret_slot: 14,
        });
        ops.push(lower::IrOp::MatBranch {
            slot: 1,
            branch_on_side: 1,
            else_label: 0,
        });
        for _ in 0..260 {
            ops.push(lower::IrOp::Call {
                target: lower::IrTarget::Book(0),
                up: 25,
                arity: 12,
                ret_slot: 26,
            });
        }
        ops.push(lower::IrOp::RetOne {
            row_word: 2,
            work: 1,
        });
        ops.push(lower::IrOp::Label(0));
        ops.push(lower::IrOp::Call {
            target: lower::IrTarget::Local {
                fun_idx: 0,
                unboxed: false,
            },
            up: 13,
            arity: 1,
            ret_slot: 14,
        });
        ops.push(lower::IrOp::RetOne {
            row_word: 3,
            work: 1,
        });
        assert!(
            ops.len() <= 400,
            "IR op count ({}) must be <= 400 to trigger short_tbz pass-1 overflow",
            ops.len()
        );
        let ir_file = lower::IrFile {
            funs: vec![
                helper,
                lower::IrFun {
                    name: "relax_target".to_string(),
                    fun_id: 1,
                    is_const: false,
                    shape_pairs: 0,
                    unboxed_op_idx: 0,
                    max_slot: 40,
                    max_unpaid_cells: 0,
                    ops,
                },
            ],
        };
        let arm_unit = emit_aarch64::compile_aarch64(std::slice::from_ref(&ir_file), &[])
            .expect("compile_aarch64 must relax <=400-op >32KiB MatBranch on pass 2");
        assert!(arm_unit.bytes.len() > 32_768);
        let helper_off = arm_unit.file_entries[0][0].0;
        let relax_off = arm_unit.file_entries[0][1].0;
        // Verify every `BL` instruction inside `relax_target` resolves directly to `helper_off`!
        let mut bl_count = 0usize;
        let mut pos = relax_off;
        while pos + 4 <= arm_unit.bytes.len() {
            let w = u32::from_le_bytes(arm_unit.bytes[pos..pos + 4].try_into().unwrap());
            if (w >> 26) == 0b100101 {
                let imm26 = ((w & 0x03FF_FFFF) as i32) << 6 >> 6;
                let target = (pos as isize + (imm26 as isize) * 4) as usize;
                assert_eq!(target, helper_off, "corrupt BL target after relaxation rewind");
                bl_count += 1;
            }
            pos += 4;
        }
        assert_eq!(bl_count, 2, "expected exact 2 local BL sites in relax_target");
    }
}

#[test]
fn incremental_jit_history_independent_flow_limit_and_per_unit_fun_names() {
    // 1. Opus P0-2: compiling a huge-frame `BookFile` (`max_slot >= 6000 > 4096`) into
    //    `IncrementalJit` MUST NOT alter `flow_limit` or change the `Ok` vs `OutOfStack` verdict
    //    of an unrelated function!
    let mut book = Book::new();
    let mut huge_expr = String::from("x");
    for _ in 0..5_500 {
        huge_expr = format!("[[x+1]+{huge_expr}]");
    }
    let huge_src = format!("huge : U64 → U64 = λ+x. {huge_expr};\n");
    assert!(huge_src.len() < FILE_MOST);
    assert_eq!(book_load(&mut book, &huge_src).unwrap(), 1);
    let huge_ir = lower::lower_file(&book, &book.files[0].parsed, 0);
    assert!(
        huge_ir.funs[0].max_slot >= 5_500,
        "expected huge BookFile max_slot >= 5500, got {}",
        huge_ir.funs[0].max_slot
    );

    let rec_body_src = r#"
        step : (⊤ | ⊤) & U64 → U64 = λ! λ{
            -: λ$ λ-n. 0;
            +: λ$ λn. [1 + rec([n - 1])];
        };
        rec : U64 → U64 = λ+n. step([0 < n], n);
    "#;
    let body = body_load(&mut book, rec_body_src).unwrap();
    let last = body.last_fun.unwrap() as usize;

    let mut fresh_jit = IncrementalJit::new();
    fresh_jit.ensure_body_compiled(&book, &body).unwrap();

    let mut warmed_jit = IncrementalJit::new();
    warmed_jit.ensure_book_file_compiled(&book, 0).unwrap();
    warmed_jit.ensure_body_compiled(&book, &body).unwrap();

    // Verify default Heap reports exact consensus `FLOW_LIMIT_WORDS` (`1 << 30`).
    let default_heap = Heap::new();
    assert_eq!(default_heap.flow_limit_words(), Some(FLOW_LIMIT_WORDS));
    assert_eq!(default_heap.run_cap_cells, DEFAULT_RUN_CELLS);
    drop(default_heap);

    // On a 16,384-word test flow stack (`flow_limit_words == 12_288`), depth 3,800 uses
    // `3,800 * 3 = 11,400` words: with the old history-dependent `reserve >= 5,520` (`limit <= 10,864`),
    // `warmed_jit` failed with `OutOfStack` while `fresh_jit` succeeded! Now BOTH must match!
    for depth in [3_800u64, 4_200u64] {
        let mut h_fresh = Heap::with_run_capacity(131_072, 16_384);
        let mut h_warm = Heap::with_run_capacity(131_072, 16_384);
        let v_fresh = fresh_jit.run_body(last, depth, &mut h_fresh, 1_000_000, 1_000_000);
        let v_warm = warmed_jit.run_body(last, depth, &mut h_warm, 1_000_000, 1_000_000);
        assert_eq!(
            v_fresh, v_warm,
            "fresh vs huge-frame-warmed IncrementalJit diverged at depth={depth}"
        );
        if depth == 3_800 {
            assert!(matches!(v_fresh, Verdict::Ok { value: 3_800, .. }));
        } else {
            assert_eq!(v_fresh, Verdict::OutOfStack);
        }
    }

    // 2. Opus P1-5: compiling `File 1` BEFORE `File 0` and then rolling back `File 1` (removing
    //    from the front/middle of `book_units` while `File 0` survives at the back) must drop
    //    `File 1`'s function names immediately and keep `File 0`'s `NoArm` name exact!
    let mut book2 = Book::new();
    assert_eq!(
        book_load(&mut book2, "f0_partial : (⊤ | ⊤) → U64 = λ{ +: λ$ 11; };\n").unwrap(),
        1
    );
    let mark0 = book2.mark();
    assert_eq!(
        book_load(
            &mut book2,
            "stale_a : U64 → U64 = λx. x;\n\
             stale_b : U64 → U64 = λx. [x + 1];\n\
             stale_c : (⊤ | ⊤) → U64 = λ{ +: λ$ 22; };\n"
        )
        .unwrap(),
        3
    );

    let mut inc2 = IncrementalJit::new();
    // Compile File 1 FIRST, then File 0 SECOND!
    inc2.ensure_book_file_compiled(&book2, 1).unwrap();
    inc2.ensure_book_file_compiled(&book2, 0).unwrap();
    assert_eq!(inc2.cached_book_fun_name_count(), 4);

    // Roll back File 1 (middle removal: File 0 survives!)
    book2.undo(mark0);
    inc2.truncate_to_book_mark(mark0);
    assert_eq!(
        inc2.cached_book_fun_name_count(),
        1,
        "middle-unit rollback must drop stale function names immediately"
    );

    let mut h2 = Heap::with_run_capacity(4096, 16_384);
    assert_eq!(
        inc2.run_book(0, 2, &mut h2, 1000, 1000),
        Verdict::NoArm {
            fun_name: "f0_partial".to_string(),
            side: 0,
        }
    );
}

#[test]
fn interpreter_and_jit_deep_non_tail_recursion_above_2p20() {
    // Opus P0-3: `Eval.lean` bounds `peakStack <= spent + 1` with no `2^20` cap.
    // Non-tail `f(n) = [1 + f([n - 1])]` at `n = (1 << 20) + 5 = 1_048_581` (`> 2^20`) with
    // `fuel = 1 << 24` must succeed identically in BOTH `Interpreter` and `CompiledJit`!
    let deep_src = r#"
        step : (⊤ | ⊤) & U64 → U64 = λ! λ{
            -: λ$ λ-n. 0;
            +: λ$ λn. [1 + f([n - 1])];
        };
        f : U64 → U64 = λ+n. step([0 < n], n);
    "#;
    let mut book = Book::new();
    let body = body_load(&mut book, deep_src).unwrap();
    let last = body.last_fun.unwrap() as usize;
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let entry = jit.body_entry_offset(last).unwrap();

    let n: u64 = (1 << 20) + 5;
    let fuel: u64 = 1 << 24;

    let mut hi = Heap::new();
    let mut hj = Heap::new();
    let vi = eval_function(&book, Some(&body), None, Some(last), Some(n), &mut hi, fuel, fuel);
    let vj = jit.run(entry, n, &mut hj, fuel, fuel);
    assert_eq!(vi, vj, "Interpreter vs CompiledJit mismatch at n = 2^20 + 5");
    assert_eq!(hi.run_born, hj.run_born);
    match vj {
        Verdict::Ok { value, .. } => assert_eq!(value, n),
        other => panic!("expected Ok({n}), got {other:?}"),
    }

    // Also verify early `OutOfWork` return after pushing > 2^20 active `Frame`s drops `call_stack`
    // iteratively on the heap without overflowing the host thread stack!
    let exact_used = match vj {
        Verdict::Ok { fuel_left, .. } => fuel - fuel_left,
        _ => unreachable!(),
    };
    let short_fuel: u64 = exact_used - 1; // pushes all 1,048,582 frames before exhausting fuel!
    let mut hi_oow = Heap::new();
    let mut hj_oow = Heap::new();
    let vi_oow = eval_function(
        &book,
        Some(&body),
        None,
        Some(last),
        Some(n),
        &mut hi_oow,
        short_fuel,
        short_fuel,
    );
    let vj_oow = jit.run(entry, n, &mut hj_oow, short_fuel, short_fuel);
    assert_eq!(vi_oow, Verdict::OutOfWork);
    assert_eq!(vj_oow, Verdict::OutOfWork);
}

#[test]
fn kindliad_post_order_work_timing_seen_first_var_any_and_multiline_tup_line() {
    // 1. Exact post-subexpression work timing (`f1..f5`) and `VarMark::Any` (`λ+x.`) `seen_first`
    //    charging under `SpecMode::Kindliad` (`neon_eye_lean_stack` P0-5):
    //    - `fail : (⊤ | ⊤) → U64 = λ{ -: λ$ 0; };` called with `+$` (`1` = right arm) fails with
    //      `NoArm` after paying:
    //        call(1) + mat(1) = 2 work inside `fail`.
    //    - `f1(t) = -(fail(t))` (`Inj`): outer `-` sign (+1) MUST NOT be pre-charged before `fail(t)`!
    //    - `f2(t) = (fail(t), 0)` (`Tup`): neither `0` (+1) nor `,` (+1) may be pre-charged before `fail(t)`!
    //    - `f3(t) = [fail(t) + 1]` (`Opr` left fail): neither `1` (+1) nor `+` (+1) may be pre-charged!
    //    - `f4(t) = [1 + fail(t)]` (`Opr` right fail): literal `1` (+1) IS evaluated left-to-right
    //      before `fail(t)`, whereas `+` (+1) is NOT pre-charged!
    //    - `f5(t) = λ+x. (fail(t), x)` (used on `x` after `fail(t)`): 1st syntactic use of `λ+x.`
    //      charges `0` dup work; 2nd syntactic use charges `+1`!
    //    - `f6(x) = [x + [x + 1]]` (`λ+x.` nested inside right operand of `Opr`): outer left `x`
    //      MUST NOT have its slot clobbered in place by inner `[x + 1]`!
    let src = "\
        fail : (⊤ | ⊤) → U64 = λ{ -: λ$ 0; };\n\
        f1 : (⊤ | ⊤) → (U64 | ⊤) = λt. -(fail(t));\n\
        f2 : (⊤ | ⊤) → (U64 & U64) = λt. (fail(t), 0);\n\
        f3 : (⊤ | ⊤) → U64 = λt. [fail(t) + 1];\n\
        f4 : (⊤ | ⊤) → U64 = λt. [1 + fail(t)];\n\
        f5 : U64 & (⊤ | ⊤) → (U64 & U64) = λ! λ+x. λt. ([x + fail(t)], x);\n\
        f6 : U64 → U64 = λ+x. [x + [x + 1]];\n";

    let mut book = Book::with_spec_mode(SpecMode::Kindliad);
    assert_eq!(book_load(&mut book, src).unwrap(), 7);
    let jit = CompiledJit::compile(&book, None, &[0]).unwrap();
    let mut inc = IncrementalJit::new();
    inc.ensure_book_file_compiled(&book, 0).unwrap();

    // Also verify both `arm64` and `x86_64` emitters compile cleanly!
    let body_copy = body_load(&mut book, src).unwrap();
    let (arm_code, x86_code) = jit::compile_both_arches_for_test(&book, &body_copy);
    assert!(!arm_code.is_empty() && !x86_code.is_empty());

    // `+$` in `(⊤ | ⊤)` is inline tag `0b11 = 3` (bit 0 = 1 right arm, bit 1 = 1 sentinel).
    let plus_one: Val = 3;

    // Expected exact work burned BEFORE `NoArm` in `SpecMode::Kindliad`:
    // - Calling top-level Book `f_i` from host: `eval_function` / `jit.run` enters `f_i` directly:
    //   - `f1(+$)`: `λt` (1) + `Cal fail` (1) + `fail λ{` (1) = 3 work! (NOT 4!)
    //   - `f2(+$)`: `λt` (1) + `Cal fail` (1) + `fail λ{` (1) = 3 work! (NOT 4 or 5!)
    //   - `f3(+$)`: `λt` (1) + `Cal fail` (1) + `fail λ{` (1) = 3 work! (NOT 5!)
    //   - `f4(+$)`: `λt` (1) + `1` (1) + `Cal fail` (1) + `fail λ{` (1) = 4 work! (1 paid, `+` NOT paid!)
    let expected_burned = [(1u32, 3u64), (2, 3), (3, 3), (4, 4)];
    for (def_id, want_work) in expected_burned {
        // Test exact cutoff: at `fuel = want_work`, `NoArm` is reached! At `fuel = want_work - 1`, `OutOfWork`!
        let off = jit.book_entry_offset(def_id).unwrap();
        let mut hi = Heap::new();
        let mut hj = Heap::new();
        let mut hinc = Heap::new();
        let vi = eval_function(&book, None, Some(def_id), None, Some(plus_one), &mut hi, want_work, want_work);
        let vj = jit.run(off, plus_one, &mut hj, want_work, want_work);
        let vinc = inc.run_book(def_id, plus_one, &mut hinc, want_work, want_work);
        assert_eq!(
            vi,
            Verdict::NoArm {
                fun_name: "fail".to_string(),
                side: 1,
            },
            "def {def_id} Interpreter at exact fuel={want_work}"
        );
        assert_eq!(vj, vi, "def {def_id} CompiledJit vs Interpreter at fuel={want_work}");
        assert_eq!(vinc, vi, "def {def_id} IncrementalJit vs Interpreter at fuel={want_work}");

        let short = want_work - 1;
        let vi_s = eval_function(&book, None, Some(def_id), None, Some(plus_one), &mut hi, short, short);
        let vj_s = jit.run(off, plus_one, &mut hj, short, short);
        let vinc_s = inc.run_book(def_id, plus_one, &mut hinc, short, short);
        assert_eq!(vi_s, Verdict::OutOfWork, "def {def_id} must hit OutOfWork at {short}");
        assert_eq!(vj_s, Verdict::OutOfWork);
        assert_eq!(vinc_s, Verdict::OutOfWork);
    }

    // Check `f5((10, +$))`: 1st syntactic read of `λ+x.` inside `[x + fail(t)]` charges `0` dup work
    // (`!seen_first`), whereas the 2nd use `, x` has not run yet!
    // Work before `NoArm`: `λ!` (1) + `λ+x`(1) + `λt`(1) + `x` (0!) + `Cal fail`(1) + `fail λ{`(1) = 5!
    {
        let mut hi = Heap::new();
        let p_i = hi.alloc_run_pair(10, plus_one);
        let mut hj = Heap::new();
        let p_j = hj.alloc_run_pair(10, plus_one);
        let want_f5 = 5u64;
        let off5 = jit.book_entry_offset(5).unwrap();
        let vi5 = eval_function(&book, None, Some(5), None, Some(p_i), &mut hi, want_f5, want_f5);
        let vj5 = jit.run(off5, p_j, &mut hj, want_f5, want_f5);
        assert_eq!(
            vi5,
            Verdict::NoArm {
                fun_name: "fail".to_string(),
                side: 1,
            }
        );
        assert_eq!(vj5, vi5);
        let p_i2 = hi.alloc_run_pair(10, plus_one);
        let p_j2 = hj.alloc_run_pair(10, plus_one);
        assert_eq!(
            eval_function(&book, None, Some(5), None, Some(p_i2), &mut hi, want_f5 - 1, want_f5 - 1),
            Verdict::OutOfWork
        );
        assert_eq!(
            jit.run(off5, p_j2, &mut hj, want_f5 - 1, want_f5 - 1),
            Verdict::OutOfWork
        );
    }

    // Check `f6(40) = [40 + [40 + 1]] == 81` (slot preservation when `a = Var` and `b` consumes last use of `x`!):
    {
        let off6 = jit.book_entry_offset(6).unwrap();
        let mut hi = Heap::new();
        let mut hj = Heap::new();
        let vi6 = eval_function(&book, None, Some(6), None, Some(40), &mut hi, 100, 100);
        let vj6 = jit.run(off6, 40, &mut hj, 100, 100);
        assert_eq!(vi6, vj6);
        assert_eq!(
            vj6,
            Verdict::Ok {
                value: 81,
                fuel_left: 95,
                cold_left: 100,
            }
        );
    }

    // 2. P2-5: Multiline `TupOpen` diagnostic line number must point to the offending element's line (line 3), not `(` (line 1)!
    let bad_multiline = "bad : U64 & U64 = (\n\n  $,\n  0\n);\n";
    let mut b_err = Book::new();
    let err_msg = body_load(&mut b_err, bad_multiline).unwrap_err();
    assert!(
        err_msg.contains("line 3"),
        "multiline tuple element error should report line 3, got: {err_msg}"
    );
}
