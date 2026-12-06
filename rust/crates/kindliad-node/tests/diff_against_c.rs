//! Live byte-for-byte differential verification and head-to-head wall-clock benchmark
//! comparing `kindliad` (SIMD SHA3 + 1-pass Native JIT + Rust consensus ledger) against
//! Kindelia's C reference client compiled with `clang -O2`.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use kindliad_jit::{body_load, Book, CompiledJit, Heap, Verdict};
use kindliad_node::{
    block_reward, encode_defn_data_expr, format_hash_tuple, mine_block, single_action_body,
    AddResult, Chain, Entry, ExecBackend, SpecMode, Tx, TX_BYTES,
};
use kindliad_sha3::{
    diff_at_with_mode, diff_meets, diff_work, grind_tx_salt, hash_with, hex_decode, hex_encode,
    mine_pow, mine_pow_parallel, sha3_256, sign_key, sign_make, sign_open, Hash,
};

struct TempFiles(Vec<PathBuf>);
impl Drop for TempFiles {
    fn drop(&mut self) {
        for p in &self.0 {
            let _ = fs::remove_file(p);
            let _ = fs::remove_dir_all(p);
        }
    }
}

fn locate_kindelia_c_dir() -> Option<PathBuf> {
    if let Ok(p) = env::var("KINDELIA_C_DIR") {
        let pb = PathBuf::from(p);
        if pb.join("hash.c").is_file() {
            return Some(pb);
        }
    }
    let sibling = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../kindelia/clang");
    if sibling.join("hash.c").is_file() {
        return Some(sibling.canonicalize().unwrap_or(sibling));
    }
    None
}

const C_ORACLE_SOURCE: &str = r#"
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#include "nanobend.c"
#include "bytes.c"
#include "hash.c"
#include "sign.c"
#include "vm.c"
#include "state.c"
#include "tx.c"
#include "exec.c"
#include "block.c"

static double now_sec(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void print_hex(const u8* data, u64 size) {
  for (u64 i = 0; i < size; i++) {
    printf("%02x", data[i]);
  }
}

static u8* parse_hex_alloc(const char* s, u64* out_len) {
  u64 n = strlen(s);
  if (n % 2 != 0) die("odd hex");
  *out_len = n / 2;
  u8* buf = malloc(*out_len + 1);
  if (!hex_read(s, buf, *out_len)) die("bad hex");
  return buf;
}

static void cmd_crypto(void) {
  // 1. SHA3-256 vectors: "", "abc", 135, 136, 137, 200, 500 bytes
  const char* s1 = "";
  const char* s2 = "abc";
  printf("SHA3_EMPTY %s\n", hash_text(hash_of((const u8*)s1, 0)));
  printf("SHA3_ABC %s\n", hash_text(hash_of((const u8*)s2, 3)));
  u32 lens[5] = {135, 136, 137, 200, 500};
  for (u32 k = 0; k < 5; k++) {
    u8 buf[500];
    for (u32 i = 0; i < lens[k]; i++) buf[i] = (u8)((i * 37 + k * 13) & 0xff);
    printf("SHA3_%u %s\n", lens[k], hash_text(hash_of(buf, lens[k])));
  }

  // 2. hash_with
  Hash sec = hash_of((const u8*)"oracle-secret-0", 15);
  Hash hw  = hash_with(sec, 0x0123456789abcdefULL);
  printf("HASH_WITH %s\n", hash_text(hw));

  // 3. WOTS sign_key, sign_make, sign_open
  Hash pk = sign_key(sec);
  printf("SIGN_KEY %s\n", hash_text(pk));

  // Find a 4080-sum digest starting from sec
  u64 salt = 0;
  Hash dig = hash_with(sec, salt);
  while (hash_sum(dig) != SIGN_SUM) {
    salt++;
    dig = hash_with(sec, salt);
  }
  Sign sig = sign_make(sec, dig);
  Hash opened = sign_open(&sig, dig);
  printf("WOTS_SALT %llu\n", (unsigned long long)salt);
  printf("WOTS_DIGEST %s\n", hash_text(dig));
  printf("WOTS_SIG ");
  print_hex(sig.byte, 1024);
  printf("\n");
  printf("WOTS_OPEN %s\n", hash_text(opened));

  // 4. ASERT diff_at, diff_work, diff_meets, block_reward
  START = 1700000000ULL;
  LEVEL = 21;
  u64 test_h[6] = {0, 1, 1024, 2048, 500, 100000};
  u64 test_t[6] = {1700000000ULL, 1700000000ULL, 1700000500ULL, 1700004096ULL, 1700002500ULL, 1700099000ULL};
  for (u32 i = 0; i < 6; i++) {
    Diff d = diff_at(test_h[i], test_t[i]);
    u128 w = diff_work(d);
    Hash h = hash_with(sec, i);
    u32 m = diff_meets(d, h);
    printf("DIFF_%u %llu %lld %llu %llu %u\n",
           i, (unsigned long long)d.mant, (long long)d.expo,
           (unsigned long long)(w >> 64), (unsigned long long)w, m);
  }
  u64 eras[7] = {0, 1, (1ULL << 26), (2ULL << 26), (10ULL << 26), (24ULL << 26), (64ULL << 26)};
  for (u32 i = 0; i < 7; i++) {
    printf("REWARD_%u %llu\n", i, (unsigned long long)block_reward(eras[i]));
  }
}

static void cmd_replay(int argc, char** argv) {
  START = strtoull(argv[2], NULL, 10);
  LEVEL = (u32)strtoull(argv[3], NULL, 10);
  Hash alice, bob, cont;
  if (!hash_read(argv[4], &alice) || !hash_read(argv[5], &bob) || !hash_read(argv[6], &cont)) {
    die("bad addr args");
  }

  vm_init();
  Val root = map_none();
  u64 parent_time = START;

  for (int bi = 7; bi < argc; bi++) {
    u64 height = (u64)(bi - 7);
    u64 blen = 0;
    u8* raw = parse_hex_alloc(argv[bi], &blen);
    Block b = {0};
    if (!block_read(raw, blen, &b)) die("block_read failed at %llu", (unsigned long long)height);
    u8 head[HEAD_BYTES];
    block_head(raw, blen, head);
    Hash hh = head_hash(head);
    Diff d = diff_at(height, parent_time);
    if (b.time < parent_time || !diff_meets(d, hh)) {
      die("head invalid at %llu", (unsigned long long)height);
    }
    printf("BLK %llu HEAD ", (unsigned long long)height);
    print_hex(head, HEAD_BYTES);
    printf(" HASH %s\n", hash_text(hh));

    u64 total_fees = 0;
    for (u64 ti = 0; ti < b.count; ti++) {
      Tx* tx = &b.txns[ti];
      Hash dig = tx_digest(tx);
      Hash kept = tx_key(tx);
      char why[160] = {0};
      u32 ok = tx_apply(&root, tx, kept, height, why);
      printf("TX %llu %llu VALID %u DIGEST %s HASH %s FUEL %llu WHY [%s]\n",
             (unsigned long long)height, (unsigned long long)ti, ok,
             hash_text(dig), hash_text(tx->hash), (unsigned long long)FUEL, why);
      if (!ok) die("tx_apply invalid");
      total_fees += tx->fees;
    }

    Entry mine = state_get(root, b.mine);
    if (mine.kind == NONE) {
      mine = (Entry){USER, b.mine, 0, 0, 0};
    }
    mine.coin += block_reward(height) + total_fees;
    Val next = root;
    state_put(&next, b.mine, mine);
    val_keep(&next, TYPE_MAP);
    val_lose(root);
    root = next;
    parent_time = b.time;
    block_free(&b);
    free(raw);
  }

  printf("STATE_CELLS %llu\n", (unsigned long long)val_size(root));
  Entry ea = state_get(root, alice);
  Entry eb = state_get(root, bob);
  Entry ec = state_get(root, cont);
  printf("ALICE kind=%u coin=%llu key=%s\n", ea.kind, (unsigned long long)ea.coin, hash_text(ea.key));
  printf("BOB kind=%u coin=%llu key=%s\n", eb.kind, (unsigned long long)eb.coin, hash_text(eb.key));
  char stat_txt[4096] = "";
  if (ec.kind == CONT) {
    val_text(ec.stat, type_stat(ec.main), stat_txt, sizeof stat_txt);
  }
  printf("CONT kind=%u coin=%llu main=%llu stat=%s\n",
         ec.kind, (unsigned long long)ec.coin, (unsigned long long)ec.main, stat_txt);
}

static void cmd_bench(void) {
  Hash sec = hash_of((const u8*)"bench-secret-key", 16);
  u64 salt = 0;
  Hash dig = hash_with(sec, salt);
  while (hash_sum(dig) != SIGN_SUM) {
    salt++;
    dig = hash_with(sec, salt);
  }
  Sign sig = sign_make(sec, dig);
  Hash pk = sign_key(sec);
  if (!hash_same(sign_open(&sig, dig), pk)) die("wots self-check failed");

  volatile u8 sink = 0;

  // 1. sign_key (30 iters)
  double t0 = now_sec();
  for (u32 i = 0; i < 30; i++) {
    Hash s = sec;
    s.byte[0] ^= (u8)i;
    sink ^= sign_key(s).byte[0];
  }
  double key_us = (now_sec() - t0) * 1e6 / 30.0;

  // 2. sign_open (60 iters)
  double t1 = now_sec();
  for (u32 i = 0; i < 60; i++) {
    sink ^= sign_open(&sig, dig).byte[0];
  }
  double open_us = (now_sec() - t1) * 1e6 / 60.0;

  // 3. PoW scan (400,000 nonces)
  Hash core = hash_of((const u8*)"bench-pow-core", 14);
  START = 1700000000ULL;
  LEVEL = 60;
  Diff hard = diff_at(0, START);
  u64 pow_iters = 400000ULL;
  double t2 = now_sec();
  for (u64 n = 0; n < pow_iters; n++) {
    Hash h = core_hash(core, n);
    if (diff_meets(hard, h)) sink ^= 1;
  }
  double pow_sec = now_sec() - t2;
  double mh_s = (double)pow_iters / pow_sec / 1e6;

  // 4. NanoBend 2^28 work loop
  vm_init();
  const char* loop_src =
    "step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{\n"
    "  -: λ$ λ! λ-n. λacc. acc;\n"
    "  +: λ$ λ! λ+n. λacc. go([n - 1], [acc + n]);\n"
    "};\n"
    "go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));\n"
    "main : U64 → U64 = λn. go(n, 0);\n";
  u8* entry = NULL;
  Def last = {0};
  FUEL = LEFT = BLOCK_WORK;
  if (!body_load(loop_src, &entry, &last)) die("body_load: %s", WHY);
  Val out = 0;
  double t3 = now_sec();
  if (!fun_call(entry, 14000000ULL, &out)) die("fun_call: %s", WHY);
  double jit_sec = now_sec() - t3;
  u64 work_done = BLOCK_WORK - FUEL;

  printf("BENCH_C key_us=%.2f open_us=%.2f pow_mhs=%.3f jit_sec=%.5f jit_work=%llu jit_out=%llu sink=%u\n",
         key_us, open_us, mh_s, jit_sec, (unsigned long long)work_done, (unsigned long long)out, (unsigned)sink);
}

int main(int argc, char** argv) {
  if (argc < 2) die("missing subcommand");
  if (!strcmp(argv[1], "crypto")) {
    cmd_crypto();
  } else if (!strcmp(argv[1], "replay")) {
    cmd_replay(argc, argv);
  } else if (!strcmp(argv[1], "bench")) {
    cmd_bench();
  } else {
    die("unknown subcommand");
  }
  return 0;
}
"#;

fn compile_c_oracle(c_dir: &Path) -> (PathBuf, TempFiles) {
    let pid = std::process::id();
    let dir = env::temp_dir().join(format!("kindliad-c-oracle-{pid}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create C oracle temp dir");
    let guard = TempFiles(vec![dir.clone()]);
    let src_path = dir.join("oracle.c");
    let bin_path = dir.join("oracle");
    fs::write(&src_path, C_ORACLE_SOURCE).expect("write C oracle source");

    let out = Command::new("clang")
        .arg("-O2")
        .arg(format!("-I{}", c_dir.display()))
        .arg("-o")
        .arg(&bin_path)
        .arg(&src_path)
        .output()
        .expect("invoke clang");
    assert!(
        out.status.success(),
        "clang failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (bin_path, guard)
}

fn wallet_secret(seed: &[u8], start: u64, level: u32, n: u64) -> Hash {
    let w = sha3_256(seed);
    let mut buf = [0u8; 56];
    buf[0..32].copy_from_slice(&w);
    buf[32..40].copy_from_slice(&start.to_le_bytes());
    buf[40..48].copy_from_slice(&(level as u64).to_le_bytes());
    buf[48..56].copy_from_slice(&n.to_le_bytes());
    sha3_256(&buf)
}

#[test]
fn diff_and_bench_against_kindelia_c() {
    let Some(c_dir) = locate_kindelia_c_dir() else {
        eprintln!("Skipping C differential test: Kindelia clang/ sources not found (set KINDELIA_C_DIR)");
        return;
    };
    let (oracle_bin, _cleanup) = compile_c_oracle(&c_dir);

    // =========================================================================
    // PART 1: Crypto, WOTS, ASERT Diff, and Block Reward byte-for-byte parity
    // =========================================================================
    let out1 = Command::new(&oracle_bin)
        .arg("crypto")
        .output()
        .expect("run oracle crypto");
    assert!(
        out1.status.success(),
        "oracle crypto failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let txt1 = String::from_utf8(out1.stdout).unwrap();
    let lines1: Vec<&str> = txt1.lines().collect();

    assert_eq!(lines1[0], format!("SHA3_EMPTY {}", hex_encode(&sha3_256(b""))));
    assert_eq!(lines1[1], format!("SHA3_ABC {}", hex_encode(&sha3_256(b"abc"))));
    let lens = [135usize, 136, 137, 200, 500];
    for (k, &len) in lens.iter().enumerate() {
        let buf: Vec<u8> = (0..len).map(|i| ((i * 37 + k * 13) & 0xff) as u8).collect();
        assert_eq!(
            lines1[2 + k],
            format!("SHA3_{len} {}", hex_encode(&sha3_256(&buf)))
        );
    }

    let sec = sha3_256(b"oracle-secret-0");
    assert_eq!(
        lines1[7],
        format!("HASH_WITH {}", hex_encode(&hash_with(sec, 0x0123_4567_89ab_cdef)))
    );
    let pk = sign_key(sec);
    assert_eq!(lines1[8], format!("SIGN_KEY {}", hex_encode(&pk)));

    // Verify exact salt, digest, ALL 1,024 signature bytes, and sign_open!
    let (salt, dig) = grind_tx_salt(&sec, &[], 0);
    let sig = sign_make(sec, dig);
    let opened = sign_open(&sig, dig);
    assert_eq!(lines1[9], format!("WOTS_SALT {salt}"));
    assert_eq!(lines1[10], format!("WOTS_DIGEST {}", hex_encode(&dig)));
    assert_eq!(lines1[11], format!("WOTS_SIG {}", hex_encode(&sig)));
    assert_eq!(lines1[12], format!("WOTS_OPEN {}", hex_encode(&opened)));
    assert_eq!(opened, pk);

    let test_h = [0u64, 1, 1024, 2048, 500, 100_000];
    let test_t = [
        1_700_000_000u64,
        1_700_000_000,
        1_700_000_500,
        1_700_004_096,
        1_700_002_500,
        1_700_099_000,
    ];
    for i in 0..6 {
        let d = diff_at_with_mode(1_700_000_000, 21, test_h[i], test_t[i], SpecMode::KindeliaC);
        let w = diff_work(d);
        let h = hash_with(sec, i as u64);
        let m = u32::from(diff_meets(d, h));
        assert_eq!(
            lines1[13 + i],
            format!(
                "DIFF_{i} {} {} {} {} {m}",
                d.mant,
                d.expo,
                (w >> 64) as u64,
                w as u64
            )
        );
    }
    let eras = [
        0u64,
        1,
        1u64 << 26,
        2u64 << 26,
        10u64 << 26,
        24u64 << 26,
        64u64 << 26,
    ];
    for (i, &h) in eras.iter().enumerate() {
        assert_eq!(lines1[19 + i], format!("REWARD_{i} {}", block_reward(h)));
    }

    // =========================================================================
    // PART 2: Full End-to-End Blockchain Replay Parity (Genesis + Defn + Inst + Send + Failed-Body)
    // =========================================================================
    let start = 1_700_000_000u64;
    let level = 8u32;
    let s0 = wallet_secret(b"diff-alice", start, level, 0);
    let s1 = wallet_secret(b"diff-alice", start, level, 1);
    let s2 = wallet_secret(b"diff-alice", start, level, 2);
    let s3 = wallet_secret(b"diff-alice", start, level, 3);
    let s4 = wallet_secret(b"diff-alice", start, level, 4);
    let alice = sign_key(s0);
    let bob = sign_key(wallet_secret(b"diff-bob", start, level, 0));
    let contract_addr = hash_with(alice, 7);

    let counter_src = "\
        init : @1 → U64 = λ-x. 0;\n\
        main : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
          λ! λ+st. λ! λ-from. λ! λ-coin. λ! λ-h. λ{\n\
            -: λ$ -([st + 1], -$);\n\
            +: λ! λdx. λ-rest. -([st + dx], +(st, -$));\n\
          };\n";

    let mut chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::KindeliaC);
    let mut chain_kindliad = Chain::new(start, level, ExecBackend::Jit);
    assert_eq!(chain_kindliad.spec_mode, SpecMode::Kindliad);

    // Block 0: Genesis block mined by Alice
    let (prev, _, _, diff) = chain.next_diff();
    let (b0, h0, hash0) = mine_block(prev, start, alice, vec![], diff, 0, 1_000_000).unwrap();
    let b0_raw = b0.encode();
    assert_eq!(chain.add_block(&b0_raw, None), AddResult::Took);
    assert_eq!(chain_kindliad.add_block(&b0_raw, None), AddResult::Took);

    // Block 1: Defn counter + Inst counter
    let deploy_body = single_action_body(&encode_defn_data_expr(counter_src));
    let mut tx0 = Tx {
        from: alice,
        next: sign_key(s1),
        fees: 1000,
        work: 2_000_000,
        size: TX_BYTES + deploy_body.len() as u64 + 16 * 128,
        salt: 0,
        body: deploy_body.into_bytes(),
        sign: [0u8; 1024],
    };
    let d0 = tx0.sign_with(start, level, s0);

    let inst_body = single_action_body("+-(4, 3, 7, -$)");
    let mut tx1 = Tx {
        from: alice,
        next: sign_key(s2),
        fees: 1000,
        work: 2_000_000,
        size: TX_BYTES + inst_body.len() as u64 + 16 * 64,
        salt: 0,
        body: inst_body.into_bytes(),
        sign: [0u8; 1024],
    };
    let d1 = tx1.sign_with(start, level, s1);

    let (prev, _, _, diff) = chain.next_diff();
    let (b1, h1, hash1) =
        mine_block(prev, start + 1, bob, vec![tx0.clone(), tx1.clone()], diff, 0, 1_000_000)
            .unwrap();
    let b1_raw = b1.encode();
    assert_eq!(chain.add_block(&b1_raw, None), AddResult::Took);
    assert_eq!(chain_kindliad.add_block(&b1_raw, None), AddResult::Took);
    let rec1 = chain.last_receipts.clone();

    // Block 2: Send 500 + [42] to contract + Failed-body Tx (invalid syntax -> fee paid, key rotates to s4!)
    let call_body = single_action_body(&format!(
        "++-({}, 500, +(42, -$))",
        format_hash_tuple(contract_addr)
    ));
    let mut tx2 = Tx {
        from: alice,
        next: sign_key(s3),
        fees: 1500,
        work: 2_000_000,
        size: TX_BYTES + call_body.len() as u64 + 16 * 64,
        salt: 0,
        body: call_body.into_bytes(),
        sign: [0u8; 1024],
    };
    let d2 = tx2.sign_with(start, level, s2);

    let bad_body = "broken syntax body!!!".to_string();
    let mut tx3 = Tx {
        from: alice,
        next: sign_key(s4),
        fees: 2500,
        work: 100_000,
        size: TX_BYTES + bad_body.len() as u64,
        salt: 0,
        body: bad_body.into_bytes(),
        sign: [0u8; 1024],
    };
    let d3 = tx3.sign_with(start, level, s3);

    let (prev, _, _, diff) = chain.next_diff();
    let (b2, h2, hash2) =
        mine_block(prev, start + 2, bob, vec![tx2.clone(), tx3.clone()], diff, 0, 1_000_000)
            .unwrap();
    let b2_raw = b2.encode();
    assert_eq!(chain.add_block(&b2_raw, None), AddResult::Took);
    assert_eq!(chain_kindliad.add_block(&b2_raw, None), AddResult::Took);
    assert_eq!(chain.canonical_state_root(), chain_kindliad.canonical_state_root());
    let rec2 = chain.last_receipts.clone();

    // Replay the EXACT same wire blocks through Kindelia C!
    let out2 = Command::new(&oracle_bin)
        .arg("replay")
        .arg(start.to_string())
        .arg(level.to_string())
        .arg(hex_encode(&alice))
        .arg(hex_encode(&bob))
        .arg(hex_encode(&contract_addr))
        .arg(hex_encode(&b0_raw))
        .arg(hex_encode(&b1_raw))
        .arg(hex_encode(&b2_raw))
        .output()
        .expect("run oracle replay");
    assert!(
        out2.status.success(),
        "oracle replay failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out2.stdout),
        String::from_utf8_lossy(&out2.stderr)
    );
    let txt2 = String::from_utf8(out2.stdout).unwrap();
    let lines2: Vec<&str> = txt2.lines().collect();

    // Verify block headers and hashes byte-for-byte
    assert_eq!(
        lines2[0],
        format!("BLK 0 HEAD {} HASH {}", hex_encode(&h0.encode()), hex_encode(&hash0))
    );
    assert_eq!(
        lines2[1],
        format!("BLK 1 HEAD {} HASH {}", hex_encode(&h1.encode()), hex_encode(&hash1))
    );
    // Verify Tx 0 and Tx 1: EXACT digest, hash, validity, and EXACT remaining FUEL!
    assert_eq!(
        lines2[2],
        format!(
            "TX 1 0 VALID 1 DIGEST {} HASH {} FUEL {} WHY []",
            hex_encode(&d0),
            hex_encode(&tx0.hash()),
            rec1[0].work_left
        )
    );
    assert_eq!(
        lines2[3],
        format!(
            "TX 1 1 VALID 1 DIGEST {} HASH {} FUEL {} WHY []",
            hex_encode(&d1),
            hex_encode(&tx1.hash()),
            rec1[1].work_left
        )
    );
    assert_eq!(
        lines2[4],
        format!("BLK 2 HEAD {} HASH {}", hex_encode(&h2.encode()), hex_encode(&hash2))
    );
    assert_eq!(
        lines2[5],
        format!(
            "TX 2 0 VALID 1 DIGEST {} HASH {} FUEL {} WHY []",
            hex_encode(&d2),
            hex_encode(&tx2.hash()),
            rec2[0].work_left
        )
    );
    // Tx 3 had a syntax-error body: valid=1, FUEL=0, non-empty WHY
    let tx3_prefix = format!(
        "TX 2 1 VALID 1 DIGEST {} HASH {} FUEL 0 WHY [",
        hex_encode(&d3),
        hex_encode(&tx3.hash())
    );
    assert!(
        lines2[6].starts_with(&tx3_prefix),
        "Tx3 mismatch:\n got: {}\n exp prefix: {tx3_prefix}",
        lines2[6]
    );
    assert_eq!(rec2[1].work_left, 0);
    assert!(!rec2[1].body_ok);

    // Verify exact tree cell count of final state map, and exact entries for Alice, Bob, Contract!
    let rust_cells = chain.heap.val_size(chain.root);
    assert_eq!(lines2[7], format!("STATE_CELLS {rust_cells}"));

    let Entry::User { key: ak, coin: ac } = chain.entry(alice) else {
        panic!("alice not user");
    };
    let Entry::User { key: bk, coin: bc } = chain.entry(bob) else {
        panic!("bob not user");
    };
    let Entry::Cont {
        coin: cc,
        main: cm,
        stat: cs,
    } = chain.entry(contract_addr)
    else {
        panic!("contract not cont");
    };
    let stat_txt = chain
        .heap
        .val_show(cs, chain.book.type_stat(cm), &chain.book, &[], 4096);
    assert_eq!(lines2[8], format!("ALICE kind=1 coin={ac} key={}", hex_encode(&ak)));
    assert_eq!(lines2[9], format!("BOB kind=1 coin={bc} key={}", hex_encode(&bk)));
    assert_eq!(lines2[10], format!("CONT kind=2 coin={cc} main={cm} stat={stat_txt}"));

    // Sanity check hex_decode roundtrip
    assert_eq!(hex_decode(&hex_encode(&hash2)).unwrap(), hash2);

    // =========================================================================
    // PART 2B: Live C-Oracle Verification of D3 (`μX. @0`) & Post-NUL `0xFF 0xFE`
    // =========================================================================
    let s5 = wallet_secret(b"diff-alice", start, level, 5);
    let d3_body_prefix = "\
        S = ⊤ | ⊤;\n\
        unfold_hash : (μX. @0) → @0 = λx. x;\n\
        drop_hash : @0 → ⊤ = λ-h. $;\n\
        use_from : @0 → ⊤ = λh. drop_hash(unfold_hash(h));\n\
        eat_top : ⊤ & S & @1 → (S & @1) | (@2 & S) = λ! λ$ λ! λs. λd. -(s, d);\n\
        main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) =\n\
          λ! λs. λ! λfrom. λ! λ-coin. λ! λ-h. λ-arg. eat_top(use_from(from), (s, -$));\n";
    let mut d3_raw_body = d3_body_prefix.as_bytes().to_vec();
    d3_raw_body.extend_from_slice(&[0x00, 0xFF, 0xFE]);

    let mut tx_d3 = Tx {
        from: alice,
        next: sign_key(s5),
        fees: 1000,
        work: 500_000,
        size: TX_BYTES + d3_raw_body.len() as u64 + 16 * 32,
        salt: 0,
        body: d3_raw_body,
        sign: [0u8; 1024],
    };
    let d4 = tx_d3.sign_with(start, level, s4);
    let (prev3, _, _, diff3) = chain.next_diff();
    let (b3, _, _) =
        mine_block(prev3, start + 3, bob, vec![tx_d3.clone()], diff3, 0, 1_000_000).unwrap();
    let b3_raw = b3.encode();

    assert_eq!(chain.add_block(&b3_raw, None), AddResult::Took);
    assert_eq!(chain_kindliad.add_block(&b3_raw, None), AddResult::Took);
    // SpecMode::Kindliad unfolds μX. @0 -> @0 and succeeds; SpecMode::KindeliaC rejects just like clang/nanobend.c!
    assert!(chain_kindliad.last_receipts[0].body_ok);
    assert!(!chain.last_receipts[0].body_ok);
    assert_eq!(chain.last_receipts[0].work_left, 0);

    let out_d3 = Command::new(&oracle_bin)
        .arg("replay")
        .arg(start.to_string())
        .arg(level.to_string())
        .arg(hex_encode(&alice))
        .arg(hex_encode(&bob))
        .arg(hex_encode(&contract_addr))
        .arg(hex_encode(&b0_raw))
        .arg(hex_encode(&b1_raw))
        .arg(hex_encode(&b2_raw))
        .arg(hex_encode(&b3_raw))
        .output()
        .expect("run oracle replay with D3 block");
    assert!(out_d3.status.success());
    let txt_d3 = String::from_utf8(out_d3.stdout).unwrap();
    let lines_d3: Vec<&str> = txt_d3.lines().collect();
    assert_eq!(
        lines_d3[8],
        format!(
            "TX 3 0 VALID 1 DIGEST {} HASH {} FUEL 0 WHY [{}]",
            hex_encode(&d4),
            hex_encode(&tx_d3.hash()),
            chain.last_receipts[0].why
        ),
        "SpecMode::KindeliaC must match clang/nanobend.c D3 rejection message character-for-character"
    );

    // =========================================================================
    // PART 3: Head-to-Head Wall-Clock Benchmark (`kindliad` vs `clang -O2` Kindelia C)
    // =========================================================================
    let out3 = Command::new(&oracle_bin)
        .arg("bench")
        .output()
        .expect("run oracle bench");
    assert!(
        out3.status.success(),
        "oracle bench failed: {}",
        String::from_utf8_lossy(&out3.stderr)
    );
    let c_bench_line = String::from_utf8(out3.stdout).unwrap();
    let c_bench_line = c_bench_line.trim();

    // Parse C bench numbers
    let parse_f = |k: &str| -> f64 {
        let tok = c_bench_line
            .split_whitespace()
            .find(|t| t.starts_with(k))
            .unwrap();
        tok[k.len()..].parse::<f64>().unwrap()
    };
    let c_key_us = parse_f("key_us=");
    let c_open_us = parse_f("open_us=");
    let c_pow_mhs = parse_f("pow_mhs=");
    let c_jit_sec = parse_f("jit_sec=");
    let c_jit_work = parse_f("jit_work=") as u64;
    let c_jit_out = parse_f("jit_out=") as u64;

    // Run identical benchmarks in Rust (`kindliad-sha3` + `kindliad-jit`)
    let bsec = sha3_256(b"bench-secret-key");
    let (_bsalt, bdig) = grind_tx_salt(&bsec, &[], 0);
    let bsig = sign_make(bsec, bdig);
    let bpk = sign_key(bsec);
    assert_eq!(sign_open(&bsig, bdig), bpk);

    let t0 = Instant::now();
    let mut rsink = 0u8;
    for i in 0..100u32 {
        let mut s = bsec;
        s[0] ^= i as u8;
        rsink ^= sign_key(s)[0];
    }
    let r_key_us = t0.elapsed().as_secs_f64() * 1e6 / 100.0;

    let t1 = Instant::now();
    for _ in 0..200u32 {
        rsink ^= sign_open(&bsig, bdig)[0];
    }
    let r_open_us = t1.elapsed().as_secs_f64() * 1e6 / 200.0;

    let bcore = sha3_256(b"bench-pow-core");
    let hard = diff_at_with_mode(1_700_000_000, 60, 0, 1_700_000_000, SpecMode::KindeliaC);
    let pow_iters = 400_000u64;
    let t2 = Instant::now();
    assert!(mine_pow(bcore, hard, 0, pow_iters).is_none());
    let r_pow_mhs = (pow_iters as f64) / t2.elapsed().as_secs_f64() / 1e6;

    let par_pow_iters = 2_000_000u64;
    let t2p = Instant::now();
    assert!(mine_pow_parallel(bcore, hard, 0, par_pow_iters, 0).is_none());
    let r_par_pow_mhs = (par_pow_iters as f64) / t2p.elapsed().as_secs_f64() / 1e6;

    let loop_src = "\
        step : (⊤ | ⊤) & U64 & U64 → U64 = λ! λ{\n\
          -: λ$ λ! λ-n. λacc. acc;\n\
          +: λ$ λ! λ+n. λacc. go([n - 1], [acc + n]);\n\
        };\n\
        go : U64 & U64 → U64 = λ! λ+n. λacc. step([0 < n], (n, acc));\n\
        main : U64 → U64 = λn. go(n, 0);\n";
    let bw = 1u64 << 28;
    let mut heap = Heap::new();

    // 1. SpecMode::Kindliad (default: sound rightmost-spine D6 unboxing + 42M virtual cell births)
    let mut book_k = Book::new();
    assert_eq!(book_k.spec_mode, SpecMode::Kindliad);
    let body_k = body_load(&mut book_k, loop_src).unwrap();
    let last_k = body_k.last_fun.unwrap() as usize;
    let jit_k = CompiledJit::compile(&book_k, Some(&body_k), &[]).unwrap();
    let entry_k = jit_k.body_entry_offset(last_k).unwrap();
    // Pre-warm single stack page once so timing matches C's static BSS arena
    let _ = jit_k.run(entry_k, 1, &mut heap, bw, bw);
    heap.heap_back();

    let t3_k = Instant::now();
    let vk = jit_k.run(entry_k, 14_000_000, &mut heap, bw, bw);
    let r_jit_k_sec = t3_k.elapsed().as_secs_f64();
    let Verdict::Ok {
        value: r_jit_k_out,
        fuel_left: fuel_left_k,
        cold_left: cold_left_k,
    } = vk
    else {
        panic!("Kindliad JIT bench failed: {vk:?}");
    };
    let r_jit_k_work = bw - fuel_left_k;
    let r_jit_k_born = heap.run_born;
    assert_eq!(r_jit_k_out, c_jit_out, "Kindliad 2^28 loop output mismatch with C");
    assert_eq!(r_jit_k_work, c_jit_work, "Kindliad 2^28 loop exact work mismatch with C");
    assert_eq!(cold_left_k, bw);
    assert_eq!(r_jit_k_born, 42_000_003, "Kindliad D6 exact virtual cell births mismatch");
    heap.heap_back();

    // 2. SpecMode::KindeliaC (full C head_walk parity, 0 births)
    let mut book = Book::with_spec_mode(SpecMode::KindeliaC);
    let body = body_load(&mut book, loop_src).unwrap();
    let last = body.last_fun.unwrap() as usize;
    let jit = CompiledJit::compile(&book, Some(&body), &[]).unwrap();
    let entry = jit.body_entry_offset(last).unwrap();
    let t3 = Instant::now();
    let v = jit.run(entry, 14_000_000, &mut heap, bw, bw);
    let r_jit_sec = t3.elapsed().as_secs_f64();
    let Verdict::Ok {
        value: r_jit_out,
        fuel_left,
        ..
    } = v
    else {
        panic!("JIT bench failed: {v:?}");
    };
    let r_jit_work = bw - fuel_left;
    assert_eq!(heap.run_born, 0);
    std::hint::black_box(rsink);

    // Exact work & output parity on the 2^28 benchmark itself!
    assert_eq!(r_jit_out, c_jit_out, "2^28 loop output mismatch with C");
    assert_eq!(r_jit_work, c_jit_work, "2^28 loop exact work mismatch with C");

    eprintln!("\n=== LIVE HEAD-TO-HEAD BENCHMARK: kindliad (Rust SIMD+JIT) vs Kindelia C (clang -O2) ===");
    eprintln!(
        "  sign_key  : Rust {:6.1} us  vs  C {:6.1} us  ({:.2}x speedup)",
        r_key_us,
        c_key_us,
        c_key_us / r_key_us
    );
    eprintln!(
        "  sign_open : Rust {:6.1} us  vs  C {:6.1} us  ({:.2}x speedup)",
        r_open_us,
        c_open_us,
        c_open_us / r_open_us
    );
    eprintln!(
        "  mine_pow  : Rust {:6.2} MH/s vs  C {:6.2} MH/s ({:.2}x speedup, 1-core) | {:6.2} MH/s ({:.1}x, all-core)",
        r_pow_mhs,
        c_pow_mhs,
        r_pow_mhs / c_pow_mhs,
        r_par_pow_mhs,
        r_par_pow_mhs / c_pow_mhs
    );
    eprintln!(
        "  JIT 2^28  : SpecMode::Kindliad (D6, 42M virtual births): {:.4} s ({:.2}x vs C {:.4} s, work={})",
        r_jit_k_sec,
        c_jit_sec / r_jit_k_sec,
        c_jit_sec,
        r_jit_k_work
    );
    eprintln!(
        "  JIT 2^28  : SpecMode::KindeliaC                        : {:.4} s ({:.2}x vs C {:.4} s, work={})",
        r_jit_sec,
        c_jit_sec / r_jit_sec,
        c_jit_sec,
        r_jit_work
    );
    eprintln!("========================================================================================\n");
}
