# kindliad

A formally verified, high-performance steelman of [Kindelia](https://github.com/kindelia/kindelia):
a minimal post-quantum decentralized computer built on SHA3-256, constant-sum-4,080 Winternitz
one-time signatures, first-order linear `NanoBend` programs, and 1-second ASERT Proof-of-Work
blocks.

`kindliad` pairs a **Lean 4.36 specification and proof suite** with a **standalone Rust node, SIMD
SHA3/WOTS engine, and 1-pass `arm64`/`x86-64` native JIT** differentially tested against both
`clang -O2` Kindelia C (`diff_against_c`) and the compiled Lean evaluator (`lake exe kindliad-eval` /
`diff_against_lean`).

Where Kindelia's `SPEC.md` states a sound consensus rule—wire formats, per-step `NanoBend` work
charges, constant-sum-4,080 signatures, nonce-free key rotation, 112-byte PoW headers, ASERT
difficulty, and the 51-year halving curve—`kindliad` preserves it verbatim. Where mechanizing the
protocol exposed consensus-splitting ambiguities, compiler-representation leaks, OTS/trie griefing
hazards, or stale circa-2021 scaling assumptions, `kindliad` documents and resolves them under
explicit `SpecMode::{Kindliad, KindeliaC, Rollup}`:
- **[`SELF_DEFEATING.md`](SELF_DEFEATING.md)** analyzes how Kindelia's thirteen stated principles
  (`SPEC.md` §1) form destructive feedback loops—*"no Merkle trees"* forcing stateful-OTS wallets
  onto trusted RPCs, CPFP (`next`) deadlocking max-balance transfers and `> 15,256 B` deploys,
  *"V1 for ever"* freezing 2026 CPU cache-miss tables that still take `2.59 s` on Ryzen, immortal
  zero-rent state enabling Gap-21 griefing, and token-count caps deleting specs and crashing nodes.
- **[`PAIN.md`](PAIN.md)** dissects what is architecturally wrongheaded in Kindelia-as-received
  (*"ZKP can't fit in `< 10k` LOC"*, *"no Merkle trees—just trust an RPC like MetaMask"*, *"breaking
  Kindelia = P=NP"*, text-only `~6.0 KiB`/block calldata, no `clmul`) against the actual **late-2026
  state of knowledge** in post-quantum IOPs (`WHIR`, `leanVM`, `Magnetar`, [`panzk`](https://github.com/emberian/panzk) SIMD `WRegion`),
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
- **[`SUCCINCT.md`](SUCCINCT.md)** specifies **Succinct Kindlia**: a zero-replay post-quantum L1
  combining flat block-wide Spine IVC concurrent with PoW mining (deliberately dropping Mina's
  Scan-State queue and snarketplace), off-chain proof-carrying contract transitions (*zkApps*),
  150-byte Tensor `ZODA` state-diff availability, leaf-counted stateless hibernation, and single-field
  `dsig-spine` self-recursion (`(GF(2^64) ⊂ GF(2^320), TurboShake12)` + `BinExtMulCo`).

---

## Key Findings & Engineering Highlights

1. **In a Metered VM, Invisible Compiler Optimizations Become Consensus Rules (`D1` & `D6`):**
   - **Evaluation-order split (`D1`):** `SPEC.md` §6 leaves subterm evaluation order unspecified
     while pricing heap reads via a `2^18`-birth `Far` window (`256` cold work). `Kindliad.NanoBend.birthOrder_refutes_orderIndependence`
     constructs a closed well-typed program where left-to-right vs. right-to-left evaluation shifts
     birth indices across `2^18` and flips `ok` vs. `"out of work"`. `kindliad` freezes left-to-right
     evaluation.
   - **Zero-leak `D6` unboxing + paid-reach inlining (`49.3 Gwork/s`):** `clang/nanobend.c`'s
     `head_new` eagerly unpacks kept pairs on `λ-` erasing branches (`+128`/`+256` work) and skips
     birthing shape pairs on same-file calls (`Gap 23`), while banning all inlining after an
     unbudgeted 226-file expansion blew out its `2^31 - 2^27` code buffer (`Gap 26`). `kindliad`
     unboxes strictly along a function's rightmost `λ!` spine with a 1-instruction `BP += 2*k`
     birth-pointer bump (`0` RAM writes, bit-exact `Far` parity) and meters an explicit linear
     inlining budget (`512 + 4 * bytes` IR ops, funded by `4096 + 64 * bytes` reach work)—running
     the `2^28` block-work loop in **`5.4 ms` (`SpecMode::Kindliad`) / `4.2 ms` (`SpecMode::KindeliaC`)**
     on Apple M2 Max (`2.35×`–`3.02×` faster than `clang -O2` Kindelia C's `12.8 ms`).
2. **Constructive Cryptographic & Protocol Reductions:**
   - **Constant-sum-4,080 WOTS & OTS RBF dilemma:** Explicit single-signature and two-signature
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
3. **Rust Node & Execution Engine (`rust/`):**
   - Hardware SIMD SHA3-256 (`ARMv8.2 FEAT_SHA3`, `AVX2`, full-width 512-bit `AVX-512`
     `vpternlogq`/`vprolq`) + multi-core `std::thread::scope` block signature verification.
   - Persistent copy-on-write `MerkleArena` (`O(log N)` dirty-path `state_root` in `3.37 µs` at
     10,000 accounts; `O(1)` `GET /head` in `0.55 ns`), rollback-safe cross-block `IncrementalJit`,
     15-octave `2^j` snapshot thinning, `O(1)` WAL `WalletLatch` with inode anti-clone seal, and
     handshake-gated `/16`-subnet-bucketed UDP P2P.
4. **Rollup-Native Settlement Variant (`SpecMode::Rollup`, `--mode rollup`):**
   - Resolves Kindelia V1's `5.91 KiB`/block ASCII-calldata ceiling, missing carryless multiply,
     and impure `Actn.Hash` continuation bounce: segregated binary `calldata` (`≤ 16 KiB` permanent)
     + prunable `witness` (`≤ 512 KiB` ephemeral, checkpoint-prunable via `prune_witnesses_before`),
     `DirectCall(@N)` without re-shipping source text, 1-work `*~`/`*^~` (`PMULL` / `PCLMULQDQ`),
     zero-copy `[buf ~@ idx]` witness word reads, pure RFC 9861 12-round SIMD `TurboSHAKE256` +
     50-byte Steiner/Octopus Merkle verification (`@3..@7`), `HashedTrie`, 8-leaf `XMSS-micro`
     account roots + detached `FeeBump`, and 208-byte headers (`parent_state_root | effects_root | witness_root`).
   - Verifies a 16-round `BinExt` ($\mathbb{F}_{2^{320}}$) + 40-path 50B Steiner/Octopus Binary-Spine
     opening in **`24.7 µs` on Zen 5 `AVX-512` (`31.9 µs` on M2 Max, `75,489` work)**, and executes a
     full `64 KiB` [`dsig-spine`](https://github.com/emberian/dsig-v2) `SPO1` settlement block in
     **`782.7 µs` on Zen 5 (`845.6 µs` on M2 Max)**.

---

## Architecture & Repository Layout

```text
Kindliad.lean                  Root umbrella module importing the entire Lean 4.36 development
SELF_DEFEATING.md              How Kindelia's 13 principles (`SPEC.md` §1) defeat each other
SUCCINCT.md                    Mina-style zero-replay PQ L1 design (`(GF(2^320), TurboShake12)` IVC)
PAIN.md                        Architectural critique vs. late-2026 PQ ZK, OTS & FV state of knowledge
CONFUSIONS.md                  Educational CS/cryptography guide through 10 public Kindelia misconceptions
CONCERNS.md                    Protocol, metering, OTS, consensus & C-client vulnerability analysis
DIVERGENCE.md                  Normative comparison table (D1-D7 divergences, H1-H5 hardenings)
Kindliad/
  Tactics.lean                 Proof-engineering macros (`unpack_fn`, `bv_bit_ext`, `step_parser`)
  Bytes.lean                   Little-endian UInt64 codecs, 32-byte Hash, LSB bit order & roundtrips
  Crypto/
    Sha3.lean                  Unboxed 25-lane Keccak-f[1600], FIPS-202 SHA3-256, kernel-checked KATs
    Winternitz.lean            Constant-sum-4080 WOTS, HashBreak extractors, 2-sig forward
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
    Sponsor.lean               naiveRbf_dilemma & 64B detached FeeBump sponsor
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
    Ir.lean                    1-pass register IR (`IrOp`, `stepIr`, `evalIr`) & frame cost model
    ParallelMoves.lean         Cycle-breaking parallel-move resolver (`resolveMoves`, `execMoves_spec`)
    SpineUnbox.lean            Rightmost `λ!` spine unboxing (`unboxedCall_bumpCells_sound`)
    Peephole.lean              Comparison-branch fusion (`fuseCmpBranchFile_refines`)
    Lower.lean                 Full NanoBend → IR simulation (`evalIr_lowerFile_eq_evalDefFromFar`)
    CostedIsa.lean             W^X page table, explicit I-cache coherence, cache latency & MicroISA bridge
    JitSpec.lean               Fixed-ABI TargetMachine, spent-work JIT/SHA3 bounds & cold I-cache floor
  Rollup/
    Carryless.lean             `clmul128` laws, `GF(2^64)` (`X^64+X^4+X^3+X+1`) reduction & ring laws
    Protocol.lean              8-leaf `XMSS-micro` retry security, `RollupEnvelope` & witness pruning
  Spec/
    Top.lean                   Vertical stack composition over real UTF-8 mkTransferSource & floors
  Cli.lean                     Differential TSV vector oracle (`lake exe kindliad-eval`)

rust/                          Rust implementation (SpecMode::{Kindliad, KindeliaC, Rollup})
  crates/
    kindliad-sha3/             SIMD Keccak-f[1600] & RFC 9861 12-round TurboSHAKE256 (`FEAT_SHA3`, AVX2,
                               AVX-512), WOTS, 50B Steiner/Octopus Merkle & PoW miner
    kindliad-jit/              O(N) iterative parser/checker/bisimulation, interpreter & 1-pass arm64/x86-64
                               JIT (paid-reach inliner, CmpBranch fusion, D6 spine BP bump)
    kindliad-node/             Wire codecs, COW MerkleArena, persistent IncrementalJit, 2^j snapshot
                               thinning, WAL WalletLatch, BlockStore, /16 UDP/HTTP & Lean/C diff suites
```

---

## Scope & Assurance Boundaries

| Subsystem | Mechanized in Lean 4.36 (`Kindliad/`) | Differentially & Empirically Tested (`rust/`) | Trusted Computing Base (TCB) & Scope Boundaries |
|---|---|---|---|
| **SHA3-256 & Codecs** | Unrolled 24-round `keccakF1600`, `sha3_256`, `hashWith`, FIPS-202 KATs, LE `UInt64`/`Hash`/`Signature`/`BlockHead`/`Tx`/`WitnessedReceipt` roundtrips & injectivity. | `FEAT_SHA3` NEON, `AVX2`, and 512-bit `AVX-512` kernels verified across all byte lengths against scalar FIPS-202 and `clang -O2` Kindelia C. | Rust `rustc` / inline assembly lowering; `JitEngine.Claim.sha3CodeCorrect` specifies the machine-code target over `CostedIsa`. |
| **Winternitz OTS, Wallet & Sponsor** | 256-bit pigeonhole floor (`collision_is_free`), `verifies_sign`, `constantSum_incomparable`, explicit `extractBreak` & `extractBreakTwoSigs`, `twoSig_forward_forge_valid` & `twoSig_always_expands_forgeable_set`, 16B single-block tweak, crash-durable `durableWallet_never_double_signs`, `restore_dilemma`, `naiveRbf_dilemma` & 64B `FeeBump` `neverStranded_under_congestion`. | Parallel 32-chain `sign_key`/`sign_make`/`sign_open`, multi-core block verification, and 8-way `grind_tx_salt` verified byte-for-byte on all 1,024 signature bytes against Kindelia C; `KNDWLCK2`/`KNDWWAL1` WAL `WalletLatch` (`O_NOFOLLOW`, `flock`, `nlink == 1`, dual `(lock_inode, state_inode)` + monotonic `reserved_next_index` seal). | SHA3-256 preimage/collision resistance; OS `flock`/`F_FULLFSYNC`; full disk-image / VM snapshot rollback requires an external hardware/chain counter (`restore_dilemma`). |
| **State & Merkle Trie** | Exact `20`/`40` sign-cell & `Origin.kept` rules, `@[csimp] injHasCell_eq_injHasCellFast` (`O(sign-depth)`), `get_insert`, `nodes_eq_entries_sub_one`, `sumBy_insert`, `root_collision_extractor`, `gap21_exact_229376_griefing`, and `hashedTrie_depth_extracts_prefix_preimage`. | Persistent COW `MerkleArena` (`3.37 µs` incremental update vs `6,880 µs` full walk at 10k accounts) verified bit-for-bit against full `Trie.rootHash` across multi-Tx rollbacks, failed Step-2 fee persistence, and 325-block `2^j`-thinned deep reorgs. | Lean 4.36 kernel; off-wire state/receipt roots keep the 112-byte PoW header unchanged on-wire (authenticated by replay). |
| **NanoBend Frontend & Semantics** | Total UTF-8 `Parse.nanoBendFrontend` (`WellFormedFrontend`), finite-bisimulation `tyEq` & `@N` nominality, path linearity, 4-way progress (`typed_never_typeErr`) & preservation, exact `oneCost`, stack & cell bounds from work (`always_stack_and_cells_bounded_by_work`), linear handle conservation, `@[csimp] evalDefFromFar_eq_evalDefFromFarFast`, and `birthOrder_refutes_orderIndependence`. | Iterative `parser.rs`/`check.rs` (tested on a 256 KiB stack), Hopcroft–Karp sparse union-find `Book::type_one`, `D3`/`D6` regression suites, and 55 `EVAL` + 10 signed `TX` vectors cross-checked bit-for-bit between `lake exe kindliad-eval`, Rust `Interpreter`, and native `Jit`. | Byte-for-byte grammar equivalence between `Parse.lean` and Rust `parser.rs` outside the differential suite. |
| **Native 1-Pass JIT** | Full NanoBend → register-IR compiler verification (`evalIr_lowerFile_eq_evalDefFromFar`, `unboxedCall_bumpCells_sound`, `fuseCmpBranchFile_refines`, `execMoves_spec`, `lowerFile_ops_linear` in `Machine/{Ir,ParallelMoves,SpineUnbox,Peephole,Lower}.lean`); `CostedIsa` W^X & I-cache theorems (`not_write_and_exec`, `mprotect_rwx_rejected`, `writeThenExecWithoutFlush_traps`, `after_preserves_dirty`), `TargetMachine.WellFormed.nonRwPages_immutable`, `emptyCode_fails_refines`, and `coldCache_refutes_naive_unit_step_bound` (`3.40 s` cold I-cache floor). | Paid-reach inliner (`512 + 4 * bytes` IR ops), `CmpBranch` fusion (`cbz`/`cbnz`, `test+jcc`), hot `+:` fallthrough, `D6` spine `BP += 2*k` bump, 2-pass intra-function branch relaxation + `±128 MiB` multi-file `aarch64` & `x86_64` emitters, `18M > 2^24` live cells, and rollback-safe `Chain.jit_cache`. | Concrete machine-code emission (`emit_{aarch64,x86_64}.rs`) from verified `Ir.lean` to hardware bytes is specified in `JitSpec.lean` and guarded empirically by `diff_against_lean` + `diff_against_c`. |
| **Rollup Mode (`SpecMode::Rollup`)** | `clmul128` bilinearity/associativity, Euclidean uniqueness `polyMod64_unique`, 2-`clmul` `gf2_64_mul` ring laws (`Carryless.lean`); 8-leaf `XMSS-micro` retry extractor (`xmssMicro8_retry_security`), `RollupEnvelope` wire sizing, `witnessCommitment_binding`, and `pruneWitness_preserves_headerChain_and_permanentBytes` (`≤ 517 GB/yr` archival bound, `Protocol.lean`). | `PMULL`/`PCLMULQDQ` `*~`/`*^~` (with scalar fallback), `[buf ~@ idx]`, 4×/8× SIMD RFC 9861 `TurboSHAKE256` + 50B Steiner/Octopus `@7`, `HashedTrie`, `KNDWWAL2`/`KNDWLCK3` `WalletLatch` epoch/leaf persistence, checkpointed `prune_witnesses_before`, Rollup P2P/HTTP `/tx`, and end-to-end `64 KiB` `SPO1` block execution. | RFC 9861 12-round `Keccak-p[1600, 12]` collision/preimage resistance (`TurboSHAKE256` `50 B` digests). |
| **Ledger & Extensions** | `valid_iff_applyTx_isSome`, `failedBodyAtomicity`, `accountCustody` + `inst_account_takeover_collision`, `contractCustody` + `.busy` non-reentrancy, per-Tx `FarState`, `txFeeConservation`, `blockExactIssuance`, `chainIssuanceBound < 2^64`, `nonceFree_replayFreedom`, `neverStranded` over 195 UTF-8 NanoBend source bytes (`mkTransferSource`), caller-authenticated `CoIntent` + Shapley–Scarf ring swaps, and `headerCheckpointSync_sound`. | Genesis + `Defn` + `Inst` + `Send` + `Hash` + `.busy` reentrancy + OOM/coin rollback differential suites against both Kindelia C and `kindliad-eval`, plus `BlockStore::open_and_verify` startup replay. | SHA3-256 random-oracle heuristic for constant-sum-4,080 salt grinding (`hsalt`). |
| **Chain & Consensus** | `asert_pos`, `asert_sibling_eq`, `asert_doubles`, `asert_mono_x`, `asert_lead_discount_tight`, `asert_one_block_recovery`, `asert_timestampJump_refutes_lengthForkChoice`, `totalIssued_lt_two_pow_53`, `ForkChoice` strict total order + IIA (`ValidBlockChain` in `Spec.Top`), `lead_quarantine_indep_and_breaks_dembo`, `headerChain_ancestry_or_collision`, and conditional `TypicalExecution` + GKL variable-difficulty `VarDiffDeltaTreeExec` (`varDiff_typical_implies_{workChainGrowth,workChainQuality,commonPrefix}`, `honestAsertLineExec_36Byear_typical`). | `SpecMode::Kindliad` 256-bit `U256` work & lowest-hash tie-break vs `SpecMode::KindeliaC` `u128` clamp & first-seen; pre-PoW `Head::from_raw_block`, `O(|tips|)` `active_tips`, OS-random rotating-cookie UDP (`0` global PoW/Tx tokens drained under 5,000 spoofed packets), and `/16`-subnet LRU `PeerManager`. | $\Delta$-synchronous network delay bound $\Delta_{\text{net}}$ and multi-epoch PoW concentration hypothesis. |

---

## Measured Performance (`rust/` `--release` vs `clang -O2` Kindelia C)

Measured head-to-head on **Apple M2 Max** (`aarch64`, `FEAT_SHA3` + `arm64` JIT) and **AMD Ryzen AI
9 HX PRO 370** (`x86_64` Zen 5, 512-bit `AVX-512` `vpternlogq`/`vprolq` + `x86-64` JIT) via
`cargo test --release -p kindliad-node --test diff_against_c -- --nocapture`:

| Workload | `kindliad` (M2 Max `aarch64`) | Kindelia C (M2 Max) | M2 Speedup | `kindliad` (Zen 5 `x86_64` `AVX-512`) | Kindelia C (Zen 5 `clang 21`) | Zen 5 Speedup |
|---|---:|---:|---:|---:|---:|---:|
| **NanoBend `2^28` JIT (`SpecMode::Kindliad`, `D6`)** | **5.4 ms** (`49.3 Gwork/s`) | 12.8 ms | **2.35×** | **4.4 ms** (`60.5 Gwork/s`) | 25.8 ms | **5.80×** |
| **NanoBend `2^28` JIT (`SpecMode::KindeliaC`)** | **4.2 ms** (`63.3 Gwork/s`) | 12.8 ms | **3.02×** | **4.3 ms** (`61.9 Gwork/s`) | 25.8 ms | **5.99×** |
| **Winternitz `sign_open` (1-core verify)** | **274.7 µs** (`~3,640 tx/s`) | 2,331.9 µs | **8.49×** | **279.2 µs** (`~3,581 tx/s`) | 3,087.3 µs | **11.06×** |
| **Winternitz `sign_key` (1-core keygen)** | **556.7 µs** | 4,561.3 µs | **8.19×** | **542.4 µs** | 5,971.5 µs | **11.01×** |
| **PoW `mine_pow` (1-core)** | **15.14 MH/s** | 1.76 MH/s | **8.62×** | **15.55 MH/s** | 1.37 MH/s | **11.38×** |
| **PoW `mine_pow_parallel` (all-core)** | **123.66 MH/s** (12c) | 1.76 MH/s | **70.4×** | **177.76 MH/s** (24t) | 1.37 MH/s | **130.0×** |
| **Incremental `state_root` (10k accounts)** | **3.37 µs** (`GET /head`: `0.55 ns`) | N/A | **`2,040×`** vs full walk | — | N/A | — |
| **`GF(2^128)` × 2,000 muls (`SpecMode::Rollup` `clmul`)** | **33.2 µs** (`252,020` work) | 7,031.3 µs (no `clmul`) | **211.9×** (`145.9×` work) | **82.3 µs** (`252,020` work) | 5,903.2 µs (no `clmul`) | **71.7×** (`145.9×` work) |
| **Binary-Spine `SPO1` Verify (`24.8 KiB`, 40 paths)** | **31.9 µs** (`75,489` work) | N/A (`> 6.0 KiB` cap) | — | **24.7 µs** (`75,489` work) | N/A (`> 6.0 KiB` cap) | — |
| **Full `64 KiB` `SPO1` Rollup Block (`DirectCall` + `FeeBump`)** | **845.6 µs** (`280,577` work) | N/A | — | **782.7 µs** (`280,577` work) | N/A | — |

---

## Building & Verifying

### Lean 4.36 Proofs & Differential Oracle
```bash
lake build
lake build kindliad-eval
```

### Rust Node, SIMD Kernels, 1-Pass JIT & Differential Suites
```bash
cargo test --release --manifest-path rust/Cargo.toml -p kindliad-sha3
cargo test --release --manifest-path rust/Cargo.toml -p kindliad-jit
cargo test --release --manifest-path rust/Cargo.toml -p kindliad-node
```

`SpecMode::Kindliad` is the default across all crates (`Book::new()`, `Chain::new()`, `diff_at()`).
Pass `SpecMode::KindeliaC` (`Book::with_spec_mode`, `Chain::with_spec_mode`, `diff_at_with_mode`)
when testing exact C-implementation quirk compatibility, or `--mode rollup` (`SpecMode::Rollup`)
for segregated binary calldata/witnesses, `clmul`, 12-round `TurboSHAKE256` intrinsics, `HashedTrie`,
8-leaf `XMSS-micro`, and `FeeBump`.

---

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT License](LICENSE-MIT) at your option (`MIT OR Apache-2.0`).
