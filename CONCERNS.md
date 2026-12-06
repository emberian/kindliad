# Engineering & Protocol Security Concerns in Kindelia (`SPEC.md` & `clang/`)

While mechanizing Kindelia's protocol in Lean 4.36 and building [`kindliad`](README.md) against
Kindelia's reference specification (`SPEC.md`) and C client (`clang/` at `f05b125`), formal proof
obligations and differential testing exposed a wide range of **consensus-splitting ambiguities,
compiler-representation leaks, clock-skew & fork-choice attacks, one-time-signature economic traps,
unpaid validation-time DoS vectors, and C memory/process-crash hazards**.

Where [`DIVERGENCE.md`](DIVERGENCE.md) summarizes the exact rule deltas (`D1`–`D7`, `H1`–`H5`)
adopted by `kindliad`, this document catalogs the underlying protocol and implementation concerns in
detail, with concrete standalone reproducers and corresponding Lean 4 counterexample or security
theorems.

---

## 1. Consensus Splits & Compiler-Representation Leaks (`SPEC.md` vs. `clang/nanobend.c`)

### 1.1 False Evaluation-Order Independence Under `Far` Birth-Order Pricing (`SPEC.md` §6 L285)
`SPEC.md` §6 (`L285`) explicitly leaves subexpression evaluation order unspecified:
> *"The order in which a term's parts run is not stated. A run can only give a value or fail, so
> that order never changes whether it fails."*

That claim became **false** the moment `SPEC.md` §6 introduced birth-order `Far` memory pricing
(`WINDOW = 2^18`, `CELL_PAGE = 2^10`, `COLD_WORK = 256`). Because a cell's age is measured by how
many cells were born *after* it, evaluating `(e1, e2)` left-to-right vs. right-to-left assigns
different birth indices whenever one subterm allocates $\ge 2^{18}$ cells, changing `LEFT` by `256`
and flipping `"out of work"` on succeeding runs:

```text
box   : U64 & U64 → U64 & U64 = λx. x;
add2  : U64 & U64 → U64 = λ! λa. λb. [a + b];
step  : (⊤ | ⊤) & U64 → U64 = λ! λ{
  -: λ$ λ-n. 0;
  +: λ$ λn. add2(box(churn([n - 1]), 0));
};
churn : U64 → U64 = λ+n. step([0 < n], n);
eat   : (U64 & U64) & U64 → U64 = λ! λp. λc. [add2(p) + c];
main  : ⊤ → U64 = λ$ eat(box(10, 20), churn(262144));
```

- **Left-to-right** (`box(10, 20)` born before `churn(262144)`): `cold_spent = 256` → **fails `"out of work"`** at `LEFT = 200`.
- **Right-to-left** (`churn(262144)` born before `box(10, 20)`): `cold_spent = 0` → **succeeds with `30`** at `LEFT = 200`.
- **Lean refutation:** `Kindliad.NanoBend.birthOrder_refutes_orderIndependence`. Two independent clients conforming to `SPEC.md` §6 split consensus unless left-to-right order is normative (`D1`).

### 1.2 Dead-Arm Inlining Leaks `+128` Kept / `+256` Cold Reads on Erasing `λ-` Arms (`nanobend.c:3415`)
In `clang/nanobend.c` (`head_new`, `L3415–3434`), `(LISTS[x].item & 3) == 1` treats an erasing
binder `λ-p` (`item |= 4`) as compatible with eager pair unboxing `λ!` (`item |= 1`). Consequently,
calling `f` with an old (`kept`) state pair `p`:

```text
// Version A: + arm calls add2(p) -> head_new leaves p boxed -> work = 8 (0 kept reads)
add2   : U64 & U64 → U64 = λ! λa. λb. [a + b];
f      : (⊤ | ⊤) & (U64 & U64) → U64 = λ! λ{ -: λ$ λ-p. 42; +: λ$ λp. add2(p); };
call_f : (U64 & U64) → U64 = λp. f(-$, p);

// Version B: inline add2 into the UNTAKEN + arm -> head_new unboxes p -> work = 136 (+128 KEEP_WORK!)
f      : (⊤ | ⊤) & (U64 & U64) → U64 = λ! λ{ -: λ$ λ-p. 42; +: λ$ λ! λa. λb. [a + b]; };
call_f : (U64 & U64) → U64 = λp. f(-$, p);
```

Both versions execute `-: λ$ λ-p. 42` and erase `p` without reading it, yet **Version B** charges
`+128` work (`KEEP_WORK`), directly violating `SPEC.md` §6 (`L305–306`: *"a copy or an erasure of an
old value reads nothing, and pays nothing"*).

### 1.3 Calling-Convention Leak Between Same-File Calls and `@N` Book Calls (`SPEC.md` Gap 23)
`nanobend.c:184` states *"A pair, a box or a number under a sign takes the next fresh cell, always…
however the code was made"*, yet `head_walk` skips birthing unboxed shape pairs on same-file calls
while `@N` Book calls materialize and birth them (`SPEC.md` §13 Gap 23, `L976`). Thus moving an
identical helper function into a prior Book file changes cell birth numbers and `Far` cold-page
evictions. Restricting shape unboxing to a function's **rightmost pair spine** and emitting a
1-instruction `BP += 2 * k` bump (`D6`) eliminates the discrepancy with zero memory traffic.

### 1.4 Non-Transitive Equi-Recursive Type Equality on `μX. @N` (`nanobend.c:1122, 1349`)
In `type_parse_atom` (`nanobend.c:1122–1133`), parsing `μX. @0` allocates a file-local type slot `t`
(`type_own(t) == 1`) and shallow-copies `TYPES[@0]` into `TYPES[t]`. In `type_equal`:
- `id_ab : (μX. @0) → (μY. @0) = λh. h;` **succeeds (`ok = 1`)** (both roots satisfy `type_own`, and their shared `@0` children short-circuit at `a == b`),
- `id_00 : @0 → @0 = λh. h;` **succeeds (`ok = 1`)**,
- `id_a0 : (μX. @0) → @0 = λh. h;` **fails (`"line 1: h has another type"`)** because `L1357` rejects `!(type_own(a) && type_own(b))` on `@0 < L.types_from`.

This breaks transitivity of `type_equal` and contradicts `SPEC.md` §6 (`L235`: *"a `μ` equals its
unrolling"*). Nearby at `nanobend.c:1339`, `u32* same = &SAME[t - L.types_from];` also forms an
unsigned-underflow out-of-bounds pointer whenever `t < L.types_from` before `type_own(t)` short-circuits.

### 1.5 Host-Compiler & Native-Stack Consensus Dependence (`SPEC.md` Gaps 2 & 4)
- **Gap 2 (`"out of stack"`, OPEN):** Making `"out of stack"` at `2^33` native stack bytes a consensus verdict couples consensus validity to host frame layouts unless stack depth is strictly dominated by `work`. (`kindliad` proves `peakStack ≤ spent + 1` unconditionally in `Kindliad.NanoBend.Proofs` and executes frames in a flat demand-paged arena.)
- **Gap 4 (Mid-run C helper calls, STANDING):** Generated JIT code in `nanobend.c` calls C helpers mid-run and relies on `sigsetjmp`/`siglongjmp` across JIT frames (`nanobend.c:4280`), making consensus depend on Apple/Linux `clang` calling conventions and register allocation (`D7`).

---

## 2. Consensus, Clock-Skew & Fork-Choice Vulnerabilities

### 2.1 `LEAD = 8s` + Monotone Timestamp Quarantine Amplification (`chain.c:408`, `node.c:294`)
Kindelia enforces two timestamp rules simultaneously:
1. Consensus monotonicity (`SPEC.md` §9 Rule 2): `child.time >= parent.time`.
2. Arrival gate (`chain.c:408`): `time > time_now() + LEAD` (`LEAD = 8`) is quarantined (`SOON`), while honest miners stamp `time = max(time_now(), best->time)` (`node.c:294`).

If two honest miner groups have wall-clock skew $\Delta_{\text{clock}} = t_{\text{fast}} - t_{\text{slow}} \ge 1\text{ s}$
(and `SPEC.md` §13 Gap 7 explicitly notes measured testnet Mac clocks drifting by **`2.1 s`**!), an
adversary who mines a single block stamped at $t_{\text{fast}} + \text{LEAD}$ causes that block **and
every honest descendant mined on top of it by the fast-clock partition** (forced by `max(clock, best->time)` to inherit `time >= t_fast + LEAD`) to be rejected as `SOON` by the slow-clock partition for the full $\Delta_{\text{clock}}$ duration—**completely independent of `LEAD`**! At `1 s` block time, even a `1 s` quarantine delay violates the 46% Dembo Nakamoto threshold (`lead_quarantine_indep_and_breaks_dembo`), and `2.1 s` skew breaks security below a 39% adversary.

### 2.2 First-Seen Fork-Choice Tie-Breaking at 1-Second Block Times (`SPEC.md` §9 L568)
Because ASERT difficulty is a function of `parent` (`asert_sibling_eq`), simultaneous sibling blocks
always tie in cumulative work (`3.9%` off-best block rate already measured on Kindelia's 64-Mac
testnet in commit `6c09f34`). Breaking ties by *"the first a node saw"* violates quiescent agreement
(`Kindliad.Chain.firstSeen_refutes_agree`), splitting honest hashpower 50/50 until the next block (`D4`).

### 2.3 `u128` Cumulative Work Overflow & `int64_t` Drift (`clang/block.c`, `SPEC.md` Gap 15)
Clamping per-block difficulty at `2^127` inside an unsigned `u128` work accumulator (`block.c`)
means two clamped blocks overflow `2^127 + 2^127 ≡ 0 (mod 2^128)`, inverting fork choice, while
`int64_t x = (int64_t)height - ((int64_t)time - (int64_t)START)` wraps on unchecked timestamps (`D5`).

---

## 3. Cryptographic & State-Economics Traps

### 3.1 The Nonce-Free WOTS Mempool / RBF Dilemma (`ff64423` + `SIGN_SUM = 4080`)
Commit `ff64423` removes consensus replay checks (*"no replay is the wallet's duty"*), pairing one-time
key rotation (`key := next`) with constant-sum-4,080 Winternitz signatures. This creates a sharp
operational trap whenever network fees spike or a transaction stalls:
- If an honest user (or naive wallet) signs a replacement fee-bump (`RBF`) or cancellation transaction `tx2 ≠ tx1` under the same current key `pk`, releasing both `(d1, sig1)` and `(d2, sig2)` exposes the coordinatewise minimum chain envelope $m_i = \min(d^{(1)}_i, d^{(2)}_i)$ with mean slack $\Delta = 4080 - \sum m_i \approx 1{,}353$ steps.
- Any third message whose digest $d^{(3)}$ sums to `4080` and satisfies $d^{(3)} \ge m$ can then be **forged purely by forward hashing with zero hash collisions or preimages** (`twoSig_forward_forge_valid`).
- Across random constant-sum digest pairs, the per-salt existential forgery probability is **$2^{-43.16}$ mean ($2^{-42.19}$ at the 90th percentile—under 1 hour on a single GPU to drain the account!)**, and *every* distinct pair `d1 ≠ d2` constructively opens at least 15 new forgeable digests (`twoSig_always_expands_forgeable_set`).
- Safe fee-bumping in an OTS ledger **requires** protocol support for a **detached fee-sponsor envelope** (`FeeBump`, where a separate account pays `extraFee` over `txHash(tx)` without `tx.from` ever signing twice).
- Likewise, Kindelia's plain append-only wallet file (`SPEC.md` §10 L725) has no inode/flock anti-clone seal: copying a wallet file to a second laptop or restoring a backup immediately triggers 2-signature key compromise (`H3`).

### 3.2 Zero-Coin Crit-Bit Prefix-Deepening Griefing (`SPEC.md` Gap 21 + OTS Front-Running)
Because `Send(addr, 0, -$)` inserts any raw 32-byte `addr` into the global crit-bit trie for `0`
coins (`SPEC.md` §8 L466), an attacker can send `0` coin to the 256 bit-flipped neighbors
`{flipBit(victim, k) | k ∈ 0..255}` of any target account or contract `victim` across 3 blocks:
- Permanently forces `victim`'s trie depth to the 256-level maximum, taxing **every future transaction by `victim`** by **+229,376 work** (`98,304` `MET` walk + `131,072` `keep` work; **+294,912 work** per contract call).
- **OTS Front-Run Burn:** Front-running a pending WOTS transaction (`tx.work = 50,000`) with `griefTrie` causes Step-2 to fail with `"out of work"`, **burning `victim`'s fee and consuming `victim`'s one-time key** without executing the transfer!
- **Fix:** Keying the crit-bit trie by a 34-byte domain-separated hash `slotKey = SHA3_256(0x4B54 || addr)` (`< 136 B` = 1 Keccak permutation) preserves 100% of `Trie` invariants while requiring a $(D-1)$-bit SHA3-256 second preimage to force depth $D$ (`hashedTrie_depth_extracts_prefix_preimage`).

### 3.3 Unverified Disk Key Cache (`SPEC.md` §10 L678)
`clang/chain.c` (`L474`) appends recovered 32-byte WOTS public keys after each block in `DIR/blocks`,
and on restart *"those keys are believed"* (`SPEC.md` §10 L678) without re-running `sign_open`. Any
local process or disk corruption modifying those 32-byte trailers bypasses signature verification
entirely (`H2`).

---

## 4. Unpaid Validation-Time DoS, P2P Eclipse & Raw-C Fragility (`clang/`)

1. **Unpriced Cross-Page Code Thrashing (`SPEC.md` Gap 23 rows 4–5, OPEN):**
   `Far` prices heap data cells, leaving cross-page I-cache/ITLB code jumps unpriced (`1.9 s` on M4,
   `3.4 s` on Ryzen 9 7900X for a single `2^28`-work Tx). A `3.4 s` validation stall collapses the
   1-second PoW honest majority threshold (`Kindliad.Chain.gap23_stall_breaks_46_threshold`).
2. **Blunt Total Ban on Inlining (`SPEC.md` Gap 26, OPEN):**
   After a 226-file unbudgeted inlining bomb overflowed the `2^31 - 2^27` code buffer on `x86-64`,
   `nanobend.c` banned all inlining—leaving **2.4×–2.9×** loop execution speed on the table. Because
   each reached file *already* pays `4096 + 64 * bytes` work ($\le 4\text{ MiB}$ total paid source
   per `2^28` block $\implies 480$ code bytes available per paid source byte!), metering an explicit
   per-file linear inlining budget (`512 + 4 * bytes` IR ops) closes Gap 26 with mathematical
   certainty while keeping full multi-site helper & tail-dispatcher fusion.
3. **Scalar Single-Core WOTS Bottleneck (`SPEC.md` Gap 19):**
   Sequential scalar C SHA3-256 takes `~2.3 ms` per `sign_open` (`~430 tx/s`), allowing ~500 signed
   Txs/s to saturate the single-threaded node loop (`H1`: 4-way/8-way `FEAT_SHA3` / `AVX-512` cuts
   this by **8×–20×**).
4. **Subnet Sybil Eclipse & Static Cookie Secret (`clang/net.c`, `0c00c77`):**
   Commit `0c00c77` evicts duplicate ports on a single `/32` IP, explicitly leaving **64 distinct
   IPs in a single `/24` or `/16` cloud subnet** able to hold 100% of peer slots (`H4`), and uses a
   never-rotating secret for address tokens.
5. **Monolithic Unverified C Attack Surface (`die()` Crashes & Global Mutable Tables):**
   Parsing untrusted P2P frames, equi-recursive union-find tables (`SAME`, `TYPES`), W^X JIT buffers,
   and `mmap` stores in ~9,300 lines of global-state C means any bounds slip or resource exhaustion
   calls `die()` / `SIGSEGV`—halting validator processes outright instead of returning deterministic
   consensus verdicts (as reflected in the dozens of open C buffer/journal/state bug reports on
   upstream `kindelia/kindelia`).
6. **Header-Minimal Light-Client Blindness (`SPEC.md` §1 Principle 7 & §9):**
   Omitting all state and receipt commitments from the 112-byte header forces every light client,
   wallet, and bridge to replay every block from genesis to authenticate a balance—even though
   committing **parent block `h - 1`'s** `post_state_root` would add **zero** Merkle latency to
   block `h`'s mining critical path!
