# kindliad

A formally verified, high-performance steelman of [Kindelia](https://github.com/kindelia/kindelia):
a compact post-quantum decentralized computer built around SHA3-256, constant-sum Winternitz
one-time signatures, first-order linear `NanoBend` programs, and 1-second ASERT Proof-of-Work blocks.

`kindliad` keeps Kindelia's protocol wherever the specification states a sound consensus rule—wire
layouts, per-step `NanoBend` work prices, constant-sum-4,080 signatures, nonce-free key rotation,
112-byte PoW headers, ASERT difficulty, and the 51-year halving schedule—and tightens only the
points where `SPEC.md` or `clang/` leaves an implementation-dependent split or DoS surface. Every
comparison (both where `kindliad` hews to `SPEC.md` and where it diverges under `D1`–`D7` and
`H1`–`H5`) is documented in [`DIVERGENCE.md`](DIVERGENCE.md).

---

## Architecture & Repository Layout

```text
Kindliad.lean                  Root umbrella module importing the entire Lean 4.36 development
Kindliad/
  Bytes.lean                   Little-endian UInt64 codecs, 32-byte Hash, LSB bit order & roundtrips
  Crypto/
    Sha3.lean                  Unboxed 25-lane Keccak-f[1600], FIPS-202 SHA3-256, kernel-checked KATs
    Winternitz.lean            Constant-sum-4080 WOTS, choice-free HashBreak extractors, 16B tweak,
                               two-phase crash-durable wallet latch & seed-only restore dilemma
  State/
    Value.lean                 Kept/fresh cell provenance (PVal), 20/40 sign-cell rules, wire codecs
    Trie.lean                  Canonical LSB crit-bit Merkle map (u16 splitBit) & collision extractor
    Book.lean                  Append-only Book (@0 Hash, @1 Data, @2 Actn), defnCells & reach pricing
  NanoBend/
    Syntax.lean                Types, linearity uses, total 64-bit ops, Fn/Exp/Def AST & values
    TypeEq.lean                Coinductive finite-bisimulation mu-type equality & cross-file @N nominality
    Check.lean                 Bidirectional checker, acyclic constants & path-linearity law
    Eval.lean                  Metered 4-way evaluator (Far cache, peakStack, cellsBorn) + @[csimp] fast VM
    Proofs.lean                Type safety, exact oneCost, unconditional stack/cell bounds from work,
                               linear conservation & birth-order evaluation-order sensitivity
  Ledger/
    Action.lean                Protocol constants, halving issuance (< 2^64), Actn/IoActn & Tx/Block wire
    Apply.lean                 VmRuntime, Step-1 fee/key rotation, Step-2 BUSY loop & atomic rollback
    Proofs.lean                Account (coin + key) & contract custody, WOTS/Inst collision extractor,
                               fee conservation, exact issuance, nonce-free replay freedom & neverStranded
  Chain/
    Difficulty.lean            112B header / 104B core / 40B PoW hash, exact integer ASERT & supply cap
    ForkChoice.lean            Unbounded-Nat cumulative work, canonical total order & IIA stability
    Backbone.lean              1s Delta-synchronous PoW Backbone & JIT-latency-to-consensus coupling
  Extensions/
    Receipt.lean               Off-wire 169B WitnessedReceipt chain, collision extractor & Keccak SyncProof
    CoIntent.lean              4-face Receipt -| Intent co-intents, FIND/VERIFY split & N-party ring swaps
  Machine/
    CostedIsa.lean             W^X page table, explicit I-cache coherence, cache latency & MicroISA bridge
    JitSpec.lean               Fixed-ABI TargetMachine, spent-work JIT/SHA3 bounds & cold I-cache floor
  Spec/
    Top.lean                   Top-level vertical claim interfaces, concrete instantiations & floors
  Cli.lean                     NanoBend UTF-8 parser & TSV vector oracle (`lake exe kindliad-eval`)

rust/                          Zero-external-crate Rust implementation (SpecMode::{Kindliad, KindeliaC})
  crates/
    kindliad-sha3/             4x/8x SIMD Keccak-f[1600] (ARMv8.4 FEAT_SHA3, AVX2, AVX-512), WOTS & miner
    kindliad-jit/              NanoBend parser/checker, flat-arena interpreter & 1-pass arm64/x86-64 JIT
    kindliad-node/             Wire codecs, canonical state trie, ledger, crash-safe store, UDP/HTTP & C diff
```

---

## Proved, Tested, and Trusted (Assurance Matrix)

Every Lean 4.36 module compiles with **`0 sorry`, `0 axiom`, `0 native_decide`, and `0 bv_decide`**
(zero `Lean.trustCompiler` / `Lean.ofReduceBool`), and every `Type`-valued cryptographic extractor
(`Winternitz.extractBreak`, `Trie.root_collision_extractor`, `Ledger.inst_account_takeover_collision`,
`Receipt.receiptChain_collision_extractor`) compiles without `Classical.choice` (`#print axioms`
depends strictly on `[propext, Quot.sound]`).

| Subsystem | Machine-Checked in Lean 4.36 (`Kindliad/`) | Differentially & Empirically Tested (`rust/`) | Trusted Computing Base (TCB) & Stage-1 Bridge |
|---|---|---|---|
| **SHA3-256 & Bytes** | Unrolled 24-round `keccakF1600`, `sha3_256`, `hashWith`, FIPS-202 KATs (`decide +kernel`), LE `UInt64`/`Hash`/`Signature`/`BlockHead`/`Tx`/`WitnessedReceipt` codec roundtrips & injectivity. | 4-way/8-way SIMD (`FEAT_SHA3` NEON, AVX2, AVX-512) & 3-way hybrid `global_asm!` checked across all lengths against scalar FIPS-202 and `clang -O2` Kindelia C. | Rust `rustc`/`core::arch` SIMD lowering; `JitEngine.Claim.sha3CodeCorrect` specifies the Stage-1 machine-code obligation over `CostedIsa`. |
| **Winternitz OTS & Wallet** | Full 256-bit pigeonhole floor (`collision_is_free`), `verifies_sign`, `constantSum_incomparable`, choice-free `extractBreak` & `extractBreakTwoSigs`, 16B single-block tweak (`48 < 136` bytes), two-phase crash-durable `durableWallet_never_double_signs`, `restore_dilemma`. | 32-chain parallel `sign_key`/`sign_make`/`sign_open` and 8-way `grind_tx_salt` verified byte-for-byte on all 1,024 signature bytes against Kindelia C; `WalletLatch` (`O_NOFOLLOW`, `flock`, `st_dev\|\|st_ino` cross-inode seal, `fsync`ed `(idx, tx_bytes)` rebroadcast log). | Random-oracle / preimage & collision resistance of SHA3-256; OS `flock`/`F_FULLFSYNC`; in-place disk rollback or VM snapshot restore requires a hardware/chain counter (`restore_dilemma`). |
| **State & Merkle Trie** | Exact `20`/`40` sign-cell & `Origin.kept` provenance rules; unconditional `get_insert`, `nodes_eq_entries_sub_one`, `sumBy_insert`, and choice-free `root_collision_extractor` committing `u16 splitBit`. | Crit-bit state map `MET` walk counters, cell counts, and matching `[0]`/`[1]`/`[2]\|\|u16_be` off-wire `state_root` & 169-byte `WitnessedReceipt` tested across multi-contract execution traces against Kindelia C. | Lean 4.36 kernel; off-wire state/receipt roots keep the 112-byte on-wire PoW header unchanged (state roots are authenticated by replay). |
| **NanoBend Language** | Finite-bisimulation `tyEq` equivalence & nominal `@N` separation; path linearity; 4-way `StepOutcome` progress (`typed_never_typeErr`) & preservation; exact `oneCost`; **unconditional stack-frame & cell bounds from work** (`peakStack <= spent + 1`, `cellsBorn <= spent`, and `always_stack_and_cells_bounded_by_work` across all outcomes); linear mass conservation; `@[csimp]` `eval_eq_evalFast` & `evalDefFromFar_eq_evalDefFromFarFast`; `birthOrder_refutes_orderIndependence`. | `SpecMode::Kindliad` vs `SpecMode::KindeliaC` regression tests on `D3` (coinductive equirecursive bisimulation across `@N` and `mu` cycles) & `D6` (local-vs-`@N` call provenance and lazy branch-local `λ!` reads), plus live `lake exe kindliad-eval` (`diff_against_lean`) checking 49 `EVAL` + 8 `TX` vectors (including `2^18` `Far` boundary & `257`-page FIFO ring thrashing) bit-for-bit against both Rust `Interpreter` and native `Jit`. | Concrete UTF-8 NanoBend byte-to-AST parser correspondence (`Cli.cliSourceFrontend` vs `parser.rs`, exercised end-to-end across all 49 `EVAL` + 8 `TX` vectors in `diff_against_lean`). |
| **Native 1-Pass JIT** | **Proved theorems:** `CostedIsa` W^X & I-cache safety (`not_write_and_exec`, `mprotect_rwx_rejected`, `dirtyIcache_traps`, `writeThenExecWithoutFlush_traps`, `after_preserves_dirty`), `BridgeSound.lift_list`, `TargetMachine.WellFormed.nonRwPages_immutable`, `emptyCode_fails_refines`, and `coldCache_refutes_naive_unit_step_bound` (`3.40 s` cold I-cache floor). **Formal specs:** `JitEngine.Claim.{refines,linearCompileOnMachine,sha3CodeCorrect,fitsInBlockBudget}`. | 1-pass `aarch64` (`±128 MiB` long-branch >1.2 MiB multi-file test) & `x86_64` emitters (`MAP_JIT`/`mprotect` W^X + `sys_icache_invalidate`/`CTR_EL0`, checked arena/frame capacities, `18M > 2^24` live cell test, `266,000,017 == C` exact work on `2^28` benchmark). | Stage-1 concrete instantiation of `JitEngine` + `BridgeSound` against OpenTheory L3 `arm8`/`x64` (35 `arm64` + 34 `x86-64` instruction forms) is specified in `Kindliad/Machine/` and not yet proved of the Rust emitter bytes. |
| **Ledger & Extensions** | `LedgerInv`, `valid_iff_applyTx_isSome`, `failedBodyAtomicity`, `accountCustody` (coin + key) + `inst_account_takeover_collision`, `contractCustody` + `busy` non-reentrancy, per-Tx `FarState` threading, `txFeeConservation`, `blockExactIssuance`, `chainIssuanceBound < 2^64`, `nonceFree_replayFreedom`, `neverStranded` (universal `kindliadLedger_*` safety for every `fe : SourceFrontend`, plus concrete `checkDef = true` NanoBend AST `transferMainDef` machine-checked through `evalPValFromFar` and `applyTxDetailed` via single-program witness `transferFrontend` in `Spec.Top`); caller-authenticated `CoIntent` (`coIntent_thirdParty_custody`, `no_double_fulfill`, `solver_untrusted_soundness`, `settleRing_atomic_and_conserves`); genesis-bound `headerCheckpointSync_sound`. | End-to-end Genesis + `Defn` + `Inst` + `Send` + `Hash` + overflow-checked coin credit + `.busy` non-reentrancy + failed-body rollback differential tests matching **both** Kindelia C (`diff_against_c`) and compiled Lean `applyTxDetailed` (`diff_against_lean`: 8 signed wire `TX` vectors covering `Defn`/`Inst`, multi-call `> 2^18`-cell `Far` cold state reads, mid-Tx `Defn` OOM rollback, `Hash` 4-limb digest verification, `+10`-cell new-account `Send`, prefunded `Inst` coin inheritance, `.busy` self-reentrancy rejection, insufficient-coin rollback, and 32-byte `Trie.rootHash` parity); `BlockStore::open_and_verify` full startup replay. | Concrete UTF-8 NanoBend byte parsing (`Cli.cliSourceFrontend` vs `parser.rs`, `checkTxBodyMainSig` & `loadDefnFile`) is in the unverified TCB and exercised end-to-end across `diff_against_lean`; Rust `tx_apply` additionally enforces per-Tx `tx.work <= BLOCK_WORK`, `tx.size <= BLOCK_SIZE`, and `tx.body.len() < FILE_MOST` at single-Tx mempool/RPC entry (`exec.rs`), matching `BlockBudgetsOk` (`Apply.lean`) on every block; salt existence (`hsalt` constant-sum-4080 witness) under SHA3-256 random-oracle heuristic. |
| **Chain & Consensus** | `asert_pos`, `asert_sibling_eq`, `asert_doubles`, `asert_mono_x`, `asert_chain_work_lower_bound`, `totalIssued_lt_two_pow_53`; `ForkChoice` (`best_mostWork`, `best_agree`, `best_stable`, `extension_strictly_heavier` + full-block `ValidBlockChain` in `Spec.Top` + 4 negative floors); conditional `TypicalExecution -> CommonPrefix / ChainGrowth / ChainQuality` + `lotteryFailureBound`, `kindelia_1s_threshold_holds`, and `gap23_stall_breaks_46_threshold`. | `SpecMode::Kindliad` 256-bit `U256` cumulative work & canonical `head_hash` tie-break vs `SpecMode::KindeliaC` `u128` clamp & first-seen tests; loopback UDP (`:42000`) / HTTP (`:8420`) transport, handshake-gated lazy `Reassembler`, and `/16`-subnet LRU `PeerManager`. | $\Delta$-synchronous network delay bound $\Delta_{\text{net}}$ (`Delta_eff = Delta_net + T_verify <= 150 ms`) and Bernoulli PoW typicality concentration over multi-epoch windows. |

---

## Measured Performance (`rust/` `--release` vs `clang -O2` Kindelia C)

Measured head-to-head on Apple Silicon (M2 Max, single-core and all-core `--release`, zero external
crates) via `cargo test --release -p kindliad-node --test diff_against_c -- --nocapture`:

| Workload | `kindliad` (Rust SIMD + 1-Pass JIT) | Kindelia C (`clang -O2`) | Speedup / Notes |
|---|---:|---:|---|
| **Winternitz `sign_open` (verify)** | **274.9 µs** (~3,637 tx/s/core) | 2,230.2 µs (~448 tx/s/core) | **8.11× faster** (closes Gap 19 500 tx/s verification bottleneck on 1 core) |
| **Winternitz `sign_key` (keygen)** | **557.1 µs** | 4,489.5 µs | **8.06× faster** (`FEAT_SHA3` parallel 32-chain hashing) |
| **PoW `mine_pow` (single-core)** | **15.23 MH/s** | 1.81 MH/s | **8.41× faster** (40-byte single-block SIMD + trimmed Round 23) |
| **PoW `mine_pow_parallel` (all-core)** | **126.99 MH/s** | 1.81 MH/s | **70.1× faster** |
| **NanoBend `2^28` Block-Work JIT** | **12.2 ms** (21.45 Gwork/s, 632B code) | 12.7 ms | **1.04× faster**, **exact `work = 266,000,017 == C`**, bounded arena stack, zero C callbacks |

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
