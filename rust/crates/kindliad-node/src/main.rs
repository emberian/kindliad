//! `kindliad` CLI binary: fast SIMD SHA3/WOTS + 1-pass Native JIT + wire-compatible Kindelia node.

use std::env;
use std::fs;
use std::net::SocketAddr;
use std::path::PathBuf;
use std::process;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use kindliad_jit::{body_load, book_load_bytes, Book, CompiledJit, Heap, Verdict};
use kindliad_node::{
    vm_init, BlockStore, Chain, ExecBackend, NodeEndpoint, DEFAULT_RPC_PORT, DEFAULT_UDP_PORT,
};
use kindliad_sha3::{
    diff_at, grind_tx_salt, hex_encode, mine_pow, mine_pow_parallel, sha3_256, sign_key, sign_make,
    sign_open, SpecMode,
};

fn parse_spec_mode(s: &str) -> Option<SpecMode> {
    match s {
        "kindliad" => Some(SpecMode::Kindliad),
        "kindelia-c" | "kindeliac" | "c" => Some(SpecMode::KindeliaC),
        "rollup" => Some(SpecMode::Rollup),
        _ => None,
    }
}

fn usage() {
    eprintln!(
        "kindliad — SIMD SHA3 + 1-pass Native JIT Kindelia node\n\
         \n\
         Commands:\n\
         \x20 kindliad check <file.nb> [--mode kindliad|rollup|kindelia-c]\n\
         \x20                             Typecheck & linearity-check a NanoBend file against Genesis Book\n\
         \x20 kindliad key <seed>         Derive WOTS public address from a seed string\n\
         \x20 kindliad bench              Run single-core SIMD SHA3/WOTS/PoW + 1-pass JIT 2^28 benchmark\n\
         \x20 kindliad node [options]     Run UDP P2P (:42000) + HTTP RPC (:8420) consensus node\n\
         \x20   --dir <path>              Data directory for blocks.log (default: ./kindliad-data)\n\
         \x20   --udp <ip:port>           UDP P2P bind address (default: 0.0.0.0:42000)\n\
         \x20   --rpc <ip:port>           HTTP RPC bind address (default: 127.0.0.1:8420)\n\
         \x20   --start <unix_secs>       Genesis start timestamp (default: 1700000000)\n\
         \x20   --level <u32>             Initial ASERT difficulty level (default: 21)\n\
         \x20   --mode <spec_mode>        Consensus mode: kindliad | rollup | kindelia-c (default: kindliad)\n"
    );
}

fn cmd_check(args: &[String]) -> i32 {
    let Some(path) = args.first() else {
        usage();
        return 1;
    };
    let mut mode = SpecMode::Kindliad;
    let mut i = 1usize;
    while i < args.len() {
        if args[i] == "--mode" {
            let Some(val) = args.get(i + 1) else {
                usage();
                return 1;
            };
            let Some(parsed) = parse_spec_mode(val) else {
                eprintln!("kindliad: unknown --mode '{val}' (expected: kindliad, rollup, kindelia-c)");
                return 1;
            };
            mode = parsed;
            i += 2;
        } else {
            usage();
            return 1;
        }
    }
    let bytes = match fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("kindliad: cannot read {path}: {e}");
            return 1;
        }
    };
    let mut book = Book::with_spec_mode(mode);
    let _vt = vm_init(&mut book);
    let mark = book.mark();
    match book_load_bytes(&mut book, &bytes) {
        Ok(added) => {
            let trunc_len = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
            let numbers = (trunc_len as u64).div_ceil(8);
            let cells = book.defn_cells(numbers, mark);
            println!("ok: {added} entries from @{}, {cells} cells", mark.defs);
            for i in mark.defs..book.defs.len() as u32 {
                println!("  @{i} {}", book.defs[i as usize].name);
            }
            0
        }
        Err(why) => {
            eprintln!("refused: {why}");
            1
        }
    }
}

fn cmd_bench() -> i32 {
    let secret = sha3_256(b"kindliad-cli-bench-secret");
    let prefix = [0x33u8; 104];
    let suffix = [0x44u8; 166];
    let (_salt, digest) = grind_tx_salt(&prefix, &suffix, 0);
    let sig = sign_make(secret, digest);
    let pk = sign_key(secret);
    assert_eq!(sign_open(&sig, digest), pk);

    let t0 = Instant::now();
    for i in 0..100u32 {
        let mut s = secret;
        s[0] ^= i as u8;
        std::hint::black_box(sign_key(s));
    }
    let key_us = t0.elapsed().as_secs_f64() * 1e6 / 100.0;

    let t1 = Instant::now();
    for _ in 0..200u32 {
        std::hint::black_box(sign_open(&sig, digest));
    }
    let open_us = t1.elapsed().as_secs_f64() * 1e6 / 200.0;

    let core = sha3_256(b"kindliad-cli-pow-core");
    let hard = diff_at(1_700_000_000, 60, 0, 1_700_000_000);
    let iters = 1_000_000u64;
    let t2 = Instant::now();
    let _ = mine_pow(core, hard, 0, iters);
    let mh_s = (iters as f64) / t2.elapsed().as_secs_f64() / 1e6;

    let par_iters = 4_000_000u64;
    let t2p = Instant::now();
    let _ = mine_pow_parallel(core, hard, 0, par_iters, 0);
    let par_mh_s = (par_iters as f64) / t2p.elapsed().as_secs_f64() / 1e6;

    // 2^28-work JIT loop
    let src = "\
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{\n\
          -: λ$ λ! λ-n. λacc. acc;\n\
          +: λ$ λ! λ+n. λacc. go([n - 1], [acc + n]);\n\
        };\n\
        go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));\n\
        main : U64 → U64 = λn. go(n, 0);\n";
    let mut book = Book::new();
    let body = body_load(&mut book, src).unwrap();
    let last = body.last_fun.unwrap() as usize;
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let entry = jit.body_entry_offset(last).unwrap();
    let mut heap = Heap::new();
    let work_lim: u64 = 1 << 28;
    let t3 = Instant::now();
    let v = jit.run(entry, 14_000_000, &mut heap, work_lim, work_lim);
    let jit_s = t3.elapsed().as_secs_f64();
    let Verdict::Ok { fuel_left, .. } = v else {
        eprintln!("JIT benchmark failed: {v:?}");
        return 1;
    };
    let work_done = work_lim - fuel_left;
    let _ = ExecBackend::Jit;

    println!("sign_key  : {key_us:.1} us");
    println!("sign_open : {open_us:.1} us");
    println!("mine_pow  : {mh_s:.2} MH/s (1-core) | {par_mh_s:.2} MH/s (all-core)");
    println!(
        "jit 2^28  : {jit_s:.4} s ({work_done} work, {:.2} Gwork/s, {} bytes code)",
        (work_done as f64) / jit_s / 1e9,
        jit.code_bytes
    );
    0
}

fn cmd_node(args: &[String]) -> i32 {
    let mut data_dir = PathBuf::from("./kindliad-data");
    let mut udp_addr: SocketAddr = format!("0.0.0.0:{DEFAULT_UDP_PORT}").parse().unwrap();
    let mut rpc_addr: SocketAddr = format!("127.0.0.1:{DEFAULT_RPC_PORT}").parse().unwrap();
    let mut start: u64 = 1_700_000_000;
    let mut level: u32 = 21;
    let mut spec_mode = SpecMode::Kindliad;

    let mut i = 0usize;
    while i < args.len() {
        let Some(val) = args.get(i + 1) else {
            usage();
            return 1;
        };
        match args[i].as_str() {
            "--dir" => data_dir = PathBuf::from(val),
            "--udp" => match val.parse() {
                Ok(a) => udp_addr = a,
                Err(e) => {
                    eprintln!("kindliad: bad --udp address {val}: {e}");
                    return 1;
                }
            },
            "--rpc" => match val.parse() {
                Ok(a) => rpc_addr = a,
                Err(e) => {
                    eprintln!("kindliad: bad --rpc address {val}: {e}");
                    return 1;
                }
            },
            "--start" => match val.parse() {
                Ok(v) => start = v,
                Err(e) => {
                    eprintln!("kindliad: bad --start {val}: {e}");
                    return 1;
                }
            },
            "--level" => match val.parse() {
                Ok(v) => level = v,
                Err(e) => {
                    eprintln!("kindliad: bad --level {val}: {e}");
                    return 1;
                }
            },
            "--mode" => match parse_spec_mode(val) {
                Some(m) => spec_mode = m,
                None => {
                    eprintln!("kindliad: unknown --mode '{val}' (expected: kindliad, rollup, kindelia-c)");
                    return 1;
                }
            },
            _ => {
                usage();
                return 1;
            }
        }
        i += 2;
    }

    if let Err(e) = fs::create_dir_all(&data_dir) {
        eprintln!("kindliad: cannot create {}: {e}", data_dir.display());
        return 1;
    }
    let mut chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, spec_mode);
    let store_path = data_dir.join("blocks.log");
    let (mut store, verified, truncated) = match BlockStore::open_and_verify(&store_path, &mut chain)
    {
        Ok(res) => res,
        Err(e) => {
            eprintln!("kindliad: block store verification failed: {e}");
            return 1;
        }
    };
    let secret = match kindliad_node::os_random_hash() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("kindliad: failed to read OS CSPRNG for cookie secret: {e}");
            return 1;
        }
    };
    let mut endpoint = match NodeEndpoint::bind(udp_addr, rpc_addr, secret) {
        Ok(ep) => ep,
        Err(e) => {
            eprintln!("kindliad: bind failed ({udp_addr} / {rpc_addr}): {e}");
            return 1;
        }
    };
    let bound_udp = endpoint.udp_local_addr().unwrap_or(udp_addr);
    let bound_rpc = endpoint.rpc_local_addr().unwrap_or(rpc_addr);
    eprintln!(
        "kindliad node listening: mode={spec_mode:?} udp={bound_udp} rpc=http://{bound_rpc} height={} verified={verified} truncated={truncated}B",
        chain.height()
    );

    let mut last_decay = Instant::now();
    loop {
        let now = Instant::now();
        endpoint.peers.maybe_rotate_cookie_secret(now);
        if now.saturating_duration_since(last_decay) >= Duration::from_secs(10) {
            endpoint.peers.decay_all();
            last_decay = now;
        }
        let unix_secs = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(start);
        let mut progressed = false;
        // Cap per-pass UDP drain so `now` clock refills and HTTP RPC never starve under UDP load.
        for _ in 0..64 {
            match endpoint.poll_udp_once(&mut chain, Some(&mut store), now, unix_secs) {
                Ok(true) => progressed = true,
                Ok(false) => break,
                Err(e) => {
                    eprintln!("kindliad: fatal I/O error in P2P / BlockStore loop: {e}");
                    return 1;
                }
            }
        }
        for _ in 0..16 {
            match endpoint.poll_rpc_once(&chain) {
                Ok(true) => progressed = true,
                Ok(false) => break,
                Err(e) => {
                    eprintln!("kindliad: HTTP RPC accept error: {e}");
                    break;
                }
            }
        }
        if !progressed {
            thread::sleep(Duration::from_millis(5));
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let code = match args.get(1).map(String::as_str) {
        Some("check") if args.len() >= 3 => cmd_check(&args[2..]),
        Some("key") if args.len() == 3 => {
            let secret = sha3_256(args[2].as_bytes());
            let pk = sign_key(secret);
            println!("{}", hex_encode(&pk));
            0
        }
        Some("bench") => cmd_bench(),
        Some("node") => cmd_node(&args[2..]),
        _ => {
            usage();
            1
        }
    };
    process::exit(code);
}
