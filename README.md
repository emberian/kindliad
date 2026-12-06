# kindliad

A formally verified, high-performance steelman of [Kindelia](https://github.com/kindelia/kindelia):
a minimal post-quantum decentralized computer built on SHA3-256, constant-sum-4,080 Winternitz
one-time signatures, first-order linear `NanoBend` programs, and 1-second ASERT Proof-of-Work
blocks.

`kindliad` pairs a **Lean 4.36 mechanization** (`0 sorry`, `0 axiom`, `0 native_decide`,
`0 bv_decide`, and `0 Classical.choice` across all `Type`-valued cryptographic extractors) with a
**zero-external-crate Rust node, SIMD SHA3/WOTS engine, and 1-pass `arm64`/`x86-64` native JIT**
differentially tested against both `clang -O2` Kindelia C (`diff_against_c`) and the compiled Lean
evaluator (`lake exe kindliad-eval` / `diff_against_lean`).

Where Kindelia's `SPEC.md` states a sound consensus rule—wire formats, per-step `NanoBend` work
charges, constant-sum-4,080 signatures, nonce-free key rotation, 112-byte PoW headers, ASERT
difficulty, and the 51-year halving curve—`kindliad` preserves it verbatim. Where mechanizing the
protocol exposed consensus-splitting ambiguities, compiler-representation leaks, OTS/trie griefing
hazards, or stale circa-2021 scaling assumptions, `kindliad` documents and resolves them under
explicit `SpecMode::{Kindliad, KindeliaC}`:
- **[`PAIN.md`](PAIN.md)** dissects what is architecturally wrongheaded in Kindelia-as-received
  (*"ZKP can't fit in `< 10k` LOC"*, *"no Merkle trees—just trust an RPC like MetaMask"*, *"breaking
  Kindelia = P=NP"*, text-only `5.91 KiB`/block calldata, no `clmul`) against the actual **late-2026
  state of knowledge** in post-quantum IOPs (`WHIR`, `leanVM`, `Magnetar`, `panzk` SIMD `WRegion`),
  WOTS security, and machine-checked verification.
- **[`CONFUSIONS.md`](CONFUSIONS.md)** is an educational computer-science & cryptography companion
  walking through ten public misconceptions in Kindelia's rationale (Impagliazzo's Five Worlds &
  Simon's `CRHF` separation, `EUF-1-CMA` vs. `EUF-CMA` light wallets, `UDR`/`JohnsonLinear` IOPs,
  `GGM` vs. sponges vs. lattices, $\Sigma^P_2$ superoptimization, `OTP` vs. public verification,
  stateful cost monads vs. Church–Rosser, `Type : Type` & Gödel's Second Incompleteness Theorem, and
  triangular narrowing vs. Lévy sharing).
- **[`CONCERNS.md`](CONCERNS.md)** catalogs the concrete protocol flaws, `nanobend.c` metering leaks,
  `LEAD` clock-skew amplification, WOTS 2-signature RBF collapse, Gap-21 crit-bit depth griefing,
  and raw-C crash cliffs uncovered during verification, with standalone reproducers.
- **[`DIVERGENCE.md`](DIVERGENCE.md)** documents every consensus divergence (`D1`–`D7`), node/wallet
  hardening (`H1`–`H5`), and scope boundary side-by-side against `SPEC.md` and `clang/`.

---

## Key Findings & Engineering Highlights

1. **In a Metered VM, Invisible Compiler Optimizations Become Consensus Rules (`D1` & `D6`):**
   - **Evaluation-order split (`D1`):** `SPEC.md` §6 leaves subterm evaluation order unspecified
     while pricing heap reads via a `2^18`-birth `Far` window (`256` cold work). `Kindliad.NanoBend.birthOrder_refutes_orderIndependence`
     constructs a closed well-typed program where left-to-right vs. right-to-left evaluation shifts
     birth indices across `2^18` and flips `ok` vs. `"out of work"`. `kindliad` freezes left-to-right
     evaluation.
   - **Zero-leak `D6` unboxing + paid-reach inlining (`49.7 Gwork/s`):** `clang/nanobend.c`'s
     `head_new` eagerly unpacks kept pairs on `λ-` erasing branches (`+128`/`+256` work) and skips
     birthing shape pairs on same-file calls (`Gap 23`), while banning all inlining after an
     unbudgeted 226-file expansion blew out its `2^31 - 2^27` code buffer (`Gap 26`). `kindliad`
     unboxes strictly along a function's rightmost `λ!` spine with a 1-instruction `BP += 2*k`
     birth-pointer bump (`0` RAM writes, bit-exact `Far` parity) and meters an explicit linear
     inlining budget (`512 + 4 * bytes` IR ops, funded by `4096 + 64 * bytes` reach work)—running
     the `2^28` block-work loop in **`5.3 ms` (`SpecMode::Kindliad`) / `4.4 ms` (`SpecMode::KindeliaC`)**
     on Apple M2 Max (`2.4×`–`2.9×` faster than `clang -O2` Kindelia C's `12.7 ms`).
2. **Constructive Cryptographic & Protocol Reductions (`[propext, Quot.sound]` only):**
   - **Constant-sum-4,080 WOTS & OTS RBF dilemma:** Choice-free single-signature and two-signature
     hash-break extractors (`extractBreak`, `extractBreakTwoSigs`), constructive forward forgery
     from any two distinct digests (`twoSig_always_expands_forgeable_set` opening $\ge 15$ new
     forgeable digests; ~$2^{-43}$ random-pair forgery), `naiveRbf_dilemma`, and a verified 64-byte
     detached `FeeBump` sponsor envelope (`neverStranded_under_congestion`).
   - **Gap-21 zero-coin prefix griefing & hashed-key crit-bit trie:** Mechanizes exact `+229,376`
     per-Tx work amplification from 256 zero-coin neighbor sends (`gap21_exact_229376_griefing` +
     OTS front-run stranding) and proves a 34-byte domain-separated `slotKey` requires a
     $(D-1)$-bit SHA3-256 prefix preimage (`hashedTrie_depth_extracts_prefix_preimage`).
   - **Hardware-to-consensus coupling:** Connects `38 * 2^28` cold I-cache cycles (`3.40 s` at
     3 GHz, `coldCache_refutes_naive_unit_step_bound`) directly to breaking the 1-second PoW honest
     majority threshold (`gap23_stall_breaks_46_threshold`), whereas `< 150 ms` block verification
     preserves the 46% adversarial bound (`kindelia_1s_threshold_holds`).
3. **Zero-Crate High-Throughput Node (`rust/`):**
   - Hardware SIMD SHA3-256 (`ARMv8.2 FEAT_SHA3`, `AVX2`, full-width 512-bit `AVX-512`
     `vpternlogq`/`vprolq`) + multi-core `std::thread::scope` block signature verification.
   - Persistent copy-on-write `MerkleArena` (`O(log N)` dirty-path `state_root` in `3.37 µs` at
     10,000 accounts; `O(1)` `GET /head` in `0.55 ns`), rollback-safe cross-block `IncrementalJit`,
     15-octave `2^j` snapshot thinning, `O(1)` WAL `WalletLatch` with inode anti-clone seal, and
     handshake-gated `/16`-subnet-bucketed UDP P2P.

---

## Architecture & Repository Layout

```text
Kindliad.lean                  Root umbrella module importing the entire Lean 4.36 development
PAIN.md                        Architectural critique vs. late-2026 PQ ZK, OTS & FV state of knowledge
CONFUSIONS.md                  Educational CS/cryptography guide through 10 public Kindelia misconceptions
CONCERNS.md                    Protocol, metering, OTS, consensus & C-client vulnerability analysis
DIVERGENCE.md                  Normative comparison table (D1-D7 divergences, H1-H5 hardenings)
Kindliad/
  Bytes.lean                   Little-endian UInt64 codecs, 32-byte Hash, LSB bit order & roundtrips
  Crypto/
    Sha3.lean                  Unboxed 25-lane Keccak-f[1600], FIPS-202 SHA3-256, kernel-checked KATs
    Winternitz.lean            Constant-sum-4080 WOTS, choice-free HashBreak extractors, 2-sig forward
                               forgery, 16B single-block tweak, crash-durable wallet & restore dilemma
  State/
    Value.lean                 Kept/fresh cell provenance (PVal), 20/40 sign-cell rules, wire codecs
    Trie.lean                  Canonical LSB crit-bit Merkle map (u16 splitBit) & collision extractor
    HashedTrie.lean            Gap-21 229,376-work prefix griefing & 34B hashed-key prefix extractor
    Book.lean                  Append-only Book (@0 Hash, @1 Data, @2 Actn), defnCells & reach pricing
  NanoBend/
    Syntax.lean                Types, linearity uses, total 64-bit ops, Fn/Exp/Def AST & values
    Parse.lean                 Total UTF-8 NanoBend lexer/parser, Book/Tx loader & WellFormedFrontend
    TypeEq.lean                Coinductive finite-bisimulation mu-type equality & cross-file @N nominality
    Check.lean                 Bidirectional checker, acyclic constants & path-linearity law
    Eval.lean                  Metered 4-way evaluator (per-Tx FarState, peakStack, cellsBorn) + @[csimp] VM
    Proofs.lean                Type safety, exact oneCost, unconditional stack/cell bounds from work,
                               linear conservation & birth-order evaluation-order sensitivity
  Ledger/
    Action.lean                Protocol constants, halving issuance (< 2^64), Actn/IoActn & Tx/Block wire
    Apply.lean                 VmRuntime, Step-1 fee/key rotation, Step-2 BUSY loop & atomic rollback
    Proofs.lean                Account (coin + key) & contract custody, WOTS/Inst collision extractor,
                               fee conservation, exact issuance, nonce-free replay freedom & neverStranded
    Sponsor.lean               Choice-free naiveRbf_dilemma & verified 64B detached FeeBump sponsor
  Chain/
    Difficulty.lean            112B header / 104B core / 40B PoW hash, exact integer ASERT, LEAD
                               discount bounds, one-block recovery & length-fork-choice refutation
    ForkChoice.lean            Unbounded-Nat cumulative work, canonical total order & IIA stability
    Backbone.lean              1s Delta-synchronous PoW Backbone & JIT-latency-to-consensus coupling
    VarDiffBackbone.lean       LEAD clock-skew quarantine amplification, header ancestry collision
                               extractor & GKL variable-difficulty cumWork Backbone
  Extensions/
    Receipt.lean               Off-wire 169B WitnessedReceipt chain, collision extractor & Keccak SyncProof
    CoIntent.lean              Caller-authenticated 4-face Receipt -| Intent co-intents & N-party ring swaps
  Machine/
    CostedIsa.lean             W^X page table, explicit I-cache coherence, cache latency & MicroISA bridge
    JitSpec.lean               Fixed-ABI TargetMachine, spent-work JIT/SHA3 bounds & cold I-cache floor
  Spec/
    Top.lean                   Vertical stack composition over real UTF-8 mkTransferSource & floors
  Cli.lean                     Differential TSV vector oracle (`lake exe kindliad-eval`)

rust/                          Zero-external-crate Rust implementation (SpecMode::{Kindliad, KindeliaC})
  crates/
    kindliad-sha3/             SIMD Keccak-f[1600] (ARMv8.2 FEAT_SHA3, AVX2, AVX-512), WOTS & PoW miner
    kindliad-jit/              O(N) iterative parser/checker/bisimulation, interpreter & 1-pass arm64/x86-64
                               JIT (paid-reach inliner, CmpBranch fusion, D6 spine BP bump)
    kindliad-node/             Wire codecs, COW MerkleArena, persistent IncrementalJit, 2^j snapshot
                               thinning, WAL WalletLatch, BlockStore, /16 UDP/HTTP & Lean/C diff suites
```

---

## Proved, Tested, and Trusted (Assurance Matrix)

Every Lean 4.36 module builds with **`0 sorry`, `0 axiom`, `0 native_decide`, and `0 bv_decide`**
(enforced in CI), and every `Type`-valued cryptographic extractor compiles with `#print axioms`
restricted strictly to **`[propext, Quot.sound]`** (`0 Classical.choice`).

| Subsystem | Machine-Checked in Lean 4.36 (`Kindliad/`) | Differentially & Empirically Tested (`rust/`) | Trusted Computing Base (TCB) & Scope Boundaries |
|---|---|---|---|
| **SHA3-256 & Codecs** | Unrolled 24-round `keccakF1600`, `sha3_256`, `hashWith`, FIPS-202 KATs (`decide +kernel`), LE `UInt64`/`Hash`/`Signature`/`BlockHead`/`Tx`/`WitnessedReceipt` roundtrips & injectivity. | `FEAT_SHA3` NEON, `AVX2`, and 512-bit `AVX-512` kernels verified across all byte lengths against scalar FIPS-202 and `clang -O2` Kindelia C. | Rust `rustc` / inline assembly lowering; `JitEngine.Claim.sha3CodeCorrect` specifies the machine-code target over `CostedIsa`. |
| **Winternitz OTS, Wallet & Sponsor** | 256-bit pigeonhole floor (`collision_is_free`), `verifies_sign`, `constantSum_incomparable`, choice-free `extractBreak` & `extractBreakTwoSigs`, `twoSig_forward_forge_valid` & `twoSig_always_expands_forgeable_set`, 16B single-block tweak, crash-durable `durableWallet_never_double_signs`, `restore_dilemma`, choice-free `naiveRbf_dilemma` & 64B `FeeBump` `neverStranded_under_congestion`. | Parallel 32-chain `sign_key`/`sign_make`/`sign_open`, multi-core block verification, and 8-way `grind_tx_salt` verified byte-for-byte on all 1,024 signature bytes against Kindelia C; `KNDWWAL1` WAL `WalletLatch` (`O_NOFOLLOW`, `flock`, `st_dev\|\|st_ino` anti-clone seal). | SHA3-256 preimage/collision resistance; OS `flock`/`F_FULLFSYNC`; VM snapshot or backup rollback requires an external hardware/chain counter (`restore_dilemma`). |
| **State & Merkle Trie** | Exact `20`/`40` sign-cell & `Origin.kept` rules, `@[csimp] injHasCell_eq_injHasCellFast` (`O(sign-depth)`), `get_insert`, `nodes_eq_entries_sub_one`, `sumBy_insert`, choice-free `root_collision_extractor`, `gap21_exact_229376_griefing`, and choice-free `hashedTrie_depth_extracts_prefix_preimage`. | Persistent COW `MerkleArena` (`3.37 µs` incremental update vs `6,880 µs` full walk at 10k accounts) verified bit-for-bit against full `Trie.rootHash` across multi-Tx rollbacks, failed Step-2 fee persistence, and 325-block `2^j`-thinned deep reorgs. | Lean 4.36 kernel; off-wire state/receipt roots keep the 112-byte PoW header unchanged on-wire (authenticated by replay). |
| **NanoBend Frontend & Semantics** | Total UTF-8 `Parse.nanoBendFrontend` (`WellFormedFrontend`), finite-bisimulation `tyEq` & `@N` nominality, path linearity, 4-way progress (`typed_never_typeErr`) & preservation, exact `oneCost`, **unconditional stack & cell bounds from work** (`always_stack_and_cells_bounded_by_work`), linear handle conservation, `@[csimp] evalDefFromFar_eq_evalDefFromFarFast`, and `birthOrder_refutes_orderIndependence`. | Iterative zero-host-recursion `parser.rs`/`check.rs` (tested on a 256 KiB stack), Hopcroft–Karp sparse union-find `Book::type_one`, `D3`/`D6` regression suites, and 49 `EVAL` + 8 signed `TX` vectors cross-checked bit-for-bit between `lake exe kindliad-eval`, Rust `Interpreter`, and native `Jit`. | Byte-for-byte grammar equivalence between `Parse.lean` and Rust `parser.rs` outside the differential suite (Lean `nanoBendFrontend` itself is machine-checked end-to-end). |
| **Native 1-Pass JIT** | `CostedIsa` W^X & I-cache theorems (`not_write_and_exec`, `mprotect_rwx_rejected`, `writeThenExecWithoutFlush_traps`, `after_preserves_dirty`), `TargetMachine.WellFormed.nonRwPages_immutable`, `emptyCode_fails_refines`, and `coldCache_refutes_naive_unit_step_bound` (`3.40 s` cold I-cache floor); formal `JitEngine.Claim.*` specs. | Paid-reach inliner (`512 + 4 * bytes` IR ops), `CmpBranch` fusion (`cbz`/`cbnz`, `test+jcc`), hot `+:` fallthrough, `D6` spine `BP += 2*k` bump, `±128 MiB` multi-file `aarch64` & `x86_64` emitters, `18M > 2^24` live cells, and rollback-safe `Chain.jit_cache`. | Concrete machine-code refinement of `emit_{aarch64,x86_64}.rs` against an upstream ISA decoder (L3 `arm8`/`x64`) is specified in `JitSpec.lean` and guarded empirically by `diff_against_lean` + `diff_against_c`. |
| **Ledger & Extensions** | `valid_iff_applyTx_isSome`, `failedBodyAtomicity`, `accountCustody` + choice-free `inst_account_takeover_collision`, `contractCustody` + `.busy` non-reentrancy, per-Tx `FarState`, `txFeeConservation`, `blockExactIssuance`, `chainIssuanceBound < 2^64`, `nonceFree_replayFreedom`, **end-to-end `neverStranded` proved over 195 real UTF-8 NanoBend source bytes (`mkTransferSource`)**, caller-authenticated `CoIntent` + Shapley–Scarf ring swaps, and genesis-bound `headerCheckpointSync_sound`. | Genesis + `Defn` + `Inst` + `Send` + `Hash` + `.busy` reentrancy + OOM/coin rollback differential suites against both Kindelia C and `kindliad-eval`, plus `BlockStore::open_and_verify` startup replay. | SHA3-256 random-oracle heuristic for constant-sum-4,080 salt grinding (`hsalt`). |
| **Chain & Consensus** | `asert_pos`, `asert_sibling_eq`, `asert_doubles`, `asert_mono_x`, `asert_lead_discount_tight`, `asert_one_block_recovery`, `asert_timestampJump_refutes_lengthForkChoice`, `totalIssued_lt_two_pow_53`, `ForkChoice` strict total order + IIA (`ValidBlockChain` in `Spec.Top`), `lead_quarantine_indep_and_breaks_dembo`, choice-free `headerChain_ancestry_or_collision`, and conditional `TypicalExecution` + GKL variable-difficulty `VarDiffDeltaTreeExec` (`varDiff_typical_implies_{workChainGrowth,workChainQuality,commonPrefix}`, `honestAsertLineExec_36Byear_typical`). | `SpecMode::Kindliad` 256-bit `U256` work & lowest-hash tie-break vs `SpecMode::KindeliaC` `u128` clamp & first-seen; pre-PoW `Head::from_raw_block`, `O(|tips|)` `active_tips`, handshake-gated UDP (`0` tokens drained under 5,000 spoofed packets), and `/16`-subnet LRU `PeerManager`. | $\Delta$-synchronous network delay bound $\Delta_{\text{net}}$ and multi-epoch PoW concentration hypothesis. |

---

## Measured Performance (`rust/` `--release` vs `clang -O2` Kindelia C)

Measured head-to-head on **Apple M2 Max** (`aarch64`, `FEAT_SHA3` + `arm64` JIT) and **AMD Ryzen AI
9 HX PRO 370** (`x86_64` Zen 5, full-width 512-bit `AVX-512` `vpternlogq`/`vprolq` + `x86-64` JIT)
with zero external crates via `cargo test --release -p kindliad-node --test diff_against_c -- --nocapture`:

| Workload | `kindliad` (M2 Max `aarch64`) | Kindelia C (M2 Max) | M2 Speedup | `kindliad` (Zen 5 `x86_64` `AVX-512`) | Kindelia C (Zen 5 `clang 21`) | Zen 5 Speedup |
|---|---:|---:|---:|---:|---:|---:|
| **NanoBend `2^28` JIT (`SpecMode::Kindliad`, `D6`)** | **5.4 ms** (`49.3 Gwork/s`) | 12.8 ms | **2.35×** | **4.4 ms** (`60.5 Gwork/s`) | 25.8 ms | **5.80×** |
| **NanoBend `2^28` JIT (`SpecMode::KindeliaC`)** | **4.2 ms** (`63.3 Gwork/s`) | 12.8 ms | **3.02×** | **4.3 ms** (`61.9 Gwork/s`) | 25.8 ms | **5.99×** |
| **Winternitz `sign_open` (1-core verify)** | **274.7 µs** (`~3,640 tx/s`) | 2,331.9 µs | **8.49×** | **279.2 µs** (`~3,581 tx/s`) | 3,087.3 µs | **11.06×** |
| **Winternitz `sign_key` (1-core keygen)** | **556.7 µs** | 4,561.3 µs | **8.19×** | **542.4 µs** | 5,971.5 µs | **11.01×** |
| **PoW `mine_pow` (1-core)** | **15.14 MH/s** | 1.76 MH/s | **8.62×** | **15.55 MH/s** | 1.37 MH/s | **11.38×** |
| **PoW `mine_pow_parallel` (all-core)** | **123.66 MH/s** (12c) | 1.76 MH/s | **70.4×** | **177.76 MH/s** (24t) | 1.37 MH/s | **130.0×** |
| **Incremental `state_root` (10k accounts)** | **3.37 µs** (`GET /head`: `0.55 ns`) | N/A | **`2,040×`** vs full walk | — | N/A | — |

---

## Building & Verifying

### Lean 4.36 Proofs & Differential Oracle (`0` external dependencies)
```bash
lake build
lake build kindliad-eval
```

### Rust Node, SIMD Kernels, 1-Pass JIT & Live Lean/C Differential Suites (`0` external crates)
```bash
cargo test --release --manifest-path rust/Cargo.toml -p kindliad-sha3
cargo test --release --manifest-path rust/Cargo.toml -p kindliad-jit
cargo test --release --manifest-path rust/Cargo.toml -p kindliad-node
```

`SpecMode::Kindliad` is the default across all crates (`Book::new()`, `Chain::new()`, `diff_at()`).
Pass `SpecMode::KindeliaC` (`Book::with_spec_mode`, `Chain::with_spec_mode`, `diff_at_with_mode`)
when testing exact C-implementation quirk compatibility.

---

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT License](LICENSE-MIT) at your option (`MIT OR Apache-2.0`).
