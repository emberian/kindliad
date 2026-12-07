# Succinct Kindlia: A Mina-Style Zero-Replay Post-Quantum L1

[`SpecMode::Rollup`](DIVERGENCE.md#4-opt-in-rollup-settlement-profile-specmoderollup---mode-rollup) fixes Kindelia's immediate L2 verification bottlenecks (binary calldata, prunable witnesses, `PMULL`/`PCLMULQDQ` carryless multiply, pure 12-round `TurboSHAKE256`, `HashedTrie`, and 8-leaf `XMSS-micro`), letting an L1 block verify a post-quantum Binary-Spine batch proof in `24.7 µs`.

Yet an L1 that merely *hosts* rollups still leaves the base layer itself replay-validated: newly joining validators must download and re-execute historical L1 blocks (`O(chain age)`), light wallets still rely on replay or checkpoints, and consensus still has to meter untrusted on-chain execution.

This document specifies the next architectural step: **turning the L1 itself into a Mina-style succinct, zero-replay post-quantum blockchain**—powered by flat block-wide single-field self-recursion (`(GF(2^64) ⊂ GF(2^320), TurboShake12)`) on [`dsig-spine`](https://github.com/emberian/dsig-v2) and region-level off-chain execution on [`panzk`](https://github.com/emberian/panzk), deliberately **dropping Mina's Scan-State binary queue and snarketplace**—so **no client ever replays historical blocks**, and every microarchitectural metering wart in [`SELF_DEFEATING.md`](SELF_DEFEATING.md) disappears from consensus at the root.

---

## 1. Core Architectural Shift: Replay-Validated L1 vs. Succinct Recursive L1

| Property | Kindelia V1 (`SPEC.md`) | `kindliad` `SpecMode::Rollup` | **Succinct L1 (Zero-Replay PQ Design)** |
|---|---|---|---|
| **Wallet / browser sync** | Impossible trustlessly (`0` Merkle roots; `29+ core-days/yr`) | Header PoW chain + checkpoint / replay | **`O(1)` (`1` recursive proof `π_h` + `O(log N)` Merkle path, `< 10 ms`, `0` RPC trust)** |
| **New full-node bootstrap** | Replay every block from block 0 (`517 GB/yr`) | Replay from persisted checkpoint | **`O(|live State_h|)` (`(H_h, π_h)` + live state tree; `0` historical blocks replayed)** |
| **Who runs contract code?** | Every validator re-runs UTF-8 `NanoBend` on-chain (`2^28` work) | Every validator re-runs L1 contracts (`DirectCall`) | **Off-chain prover (*zkApps*-style); validators check uniform proofs + Merkle updates** |
| **CPU cache / `Far` rules in consensus?** | Frozen forever (`2^18` window, `2^8` pages, `Gap 22/23`) | Inherited on L1 contracts | **Eliminated completely** (validators never run unbounded user loops) |
| **1-second PoW critical path** | `0 ms` root cost, up to `2.59 s` block execution stall | `0 ms` lagged `parent_state_root`, `< 1 ms` `SPO1` verify | **Concurrent PoW + flat block-wide Spine IVC (or 1-block parent proof `π_{h-1}`, `0` Scan State)** |
| **Cryptographic assumptions** | `SHA3-256` | `SHA3-256` + 12-round `TurboSHAKE256` | **Pure `Keccak` (`SHA3-256` / `TurboSHAKE256`), optional outer `Ring71` lattice wrap (`~6.5 KiB`)** |

---

## 2. Inductive Chain State & Zero-Replay Sync (One Ledger, Zero Staged/Snarked Split)

### 2.1 Header & Succinct Chain Proof `(H_h, π_h)`

Each block header $H_h$ is a fixed-size binary structure committing directly to the live state root—with **no separate `staged_ledger` vs. `snarked_ledger` split**:

```text
SuccinctHead = (
  height       : U64,
  prev_hash    : Hash,     // H(H_{h-1})
  time         : U64,
  nonc         : U64,
  mine         : Hash,
  cum_work     : U256,     // exact cumulative ASERT difficulty from genesis
  genesis_hash : Hash,     // immutable chain anchor H_0
  state_root   : Digest50, // HashedTrie root after block h's transitions
  book_root    : Digest50, // append-only verification-key Book root
  hib_mmr_root : Digest50, // leaf-counted Epoch Hibernation MMR root (strict RAM cap, 0% confiscation)
  zoda_da_com  : [Digest50; 3] // 150B Tensor ZODA (rt_X, rt_Y, rt_Z) over ephemeral state diffs
)
```

A succinct chain tip `(H_h, π_h)` is valid iff `π_h` verifies against the **single fixed chain verification key** `vk_chain` for statement `(genesis_hash, H_h)` establishing the inductive relation $\mathcal{R}_{\text{chain}}$:
1. **Base case ($h = 0$):** `H_0 == genesis_hash`, `state_root == EMPTY_ROOT`, `book_root == GENESIS_BOOK_ROOT`, and `cum_work == diff_0`.
2. **Inductive step ($h > 0$):** There exist `(H_{h-1}, π_{h-1}, B_h)` such that:
   * `Verify(vk_chain, (genesis_hash, H_{h-1}), π_{h-1}) = 1` (using the identical `vk_chain`);
   * `prev_hash == H(H_{h-1})`, `time >= H_{h-1}.time`, exact integer ASERT `hash(H_h) * diff(H_{h-1}) < 2^256`, and `cum_work == H_{h-1}.cum_work + diff(H_{h-1})`;
   * Block $B_h$'s batch of authenticated transitions maps `(H_{h-1}.state_root, H_{h-1}.book_root) -> (H_h.state_root, H_h.book_root)` inside **one flat block-wide `dsig-spine` proof** (no binary merge tree!).

### 2.2 What Clients Actually Download

* **Light wallet (CLI, browser, mobile):**
  1. Fetches `(H_h, π_h)` (`~6.5 KiB` with `SpineAkita` outer compression, or `~55 KiB` pure-Keccak `Classical128` `BinPcs`) plus the last $k$ PoW headers, and runs **anonymous Data Availability Sampling (DAS)** against `zoda_da_com` (§3.4) over those $k$ unpruned blocks so a temporary-hashpower attacker cannot mine valid proofs to a withheld secret post-state.
  2. Verifies `π_h` in `< 1–10 ms` and queries any untrusted RPC for its account's `O(log N)` `HashedTrie` Merkle path against `H_h.state_root`.
  3. **Zero historical blocks replayed; zero trust in the RPC.** An equivocating RPC cannot spoof `key`, `coin`, or pending state without breaking `TurboSHAKE256` or forging `π_h`.
* **Newly joining full validator / miner:**
  1. Verifies `(H_h, π_h)` (`O(1)`), downloads the current live `(State_h, Book_h)` snapshot (`O(|live state|)`), checks its Merkle root against `H_h.state_root`, and immediately begins mining block $h + 1$.
  2. Even 50 years into mainnet, **zero historical blocks ever need to be replayed**.

---

## 3. Why We Drop Mina's Scan State & Snarketplace for Flat PoW-Parallel IVC

### 3.1 Retrospective: Why Scan State & the Snarketplace Were Painful—and Wrong for PQ IOPs
Mina invented the **Scan State** (`parallel_scan` queue of binary merge trees) and an open **Snarketplace** in 2018–2020 because a single curve-based merge or base SNARK took `2–10 seconds` on CPU (`< 0.5 tx/s`). In practice, and especially under modern post-quantum IOPs, that design fails on **both mechanism design and algebra**:

1. **Functional Queue Abstraction vs. Market Clearing:**
   * **Head-of-line tree blocking:** Because `parallel_scan` coupled new leaf insertion (`push`) to supplying completed merge bundles from the *oldest* incomplete layer in strict traversal order, a single unproved or awkward bundle froze transaction admission for the entire chain.
   * **Inter-temporal fee externality:** Users paid transaction fees to block $t$'s producer (who pocketed them immediately), leaving *future* block producers at $t + \Delta$ to buy the resulting snark work out of *their* fees—so whenever traffic went quiet after a burst, snark work failed to clear or forced zero-margin self-proving.
   * **Uncoordinated race waste:** Rational snark workers piled onto the same highest-margin job bundle (`50×` duplicated proving work) while ignoring tail bundles, and every node/wallet had to track two diverging ledgers (`staged_ledger` vs. `snarked_ledger` lagging dozens of blocks behind).
2. **The `~100×` Post-Quantum IOP Binary-Tree Penalty:**
   * In 2018 Groth16, a 2-to-1 merge verified 6 pairings, so binary-tree merging was cheap.
   * In a hash-based Merkle IOP (`BinPcs` / `WHIR`), **each opening checks ~`3,000–4,000` Merkle hashes**. Folding 64 transactions through a 63-node Scan-State binary merge tree commits **63 separate Reed–Solomon Merkle trees** and verifies **126 inner `BinPcs` openings (`~500,000` `TurboShake12` permutations!)**.
   * By contrast, **folding 1 parent chain proof `π_{h-1}` + all 64 transitions together in ONE flat block-wide `dsig-spine` table** commits **1** Merkle tree and verifies **1** inner `BinPcs` opening (`~4,000` permutations—**`> 100×` less recursion work!**) while SIMD-vectorizing across all 64 transitions simultaneously!

### 3.2 Flat Block-Wide Spine IVC Concurrent With PoW Mining (`0` Market, `1` Ledger)

Proof-of-Work has a decisive latency advantage over Proof-of-Stake slot leaders here:
1. **`H_h` does NOT depend on `π_h`:** At $t = 0$ when block $h - 1$ arrives, the miner checks its candidate transactions' standalone proofs (`~25 µs` each in `kindliad-jit`) and updates `MerkleArena` (`3.4 µs` per account) to obtain `H_h.state_root` in **`< 1 ms`**.
2. **PoW mining and block proving run in parallel:** At $t = 1\text{ ms}$, all PoW cores/ASICs start hashing the 40-byte header $H_h$ at 100% hashpower while the miner's own CPU/GPU proves the single flat block step `(π_{h-1}, B_h) -> π_h` (`~40–120 ms` via `BinExtMulCo` + `SimdWordAndCo` + `TurboShake12` GKR) paid directly by block $h$'s fees!
   * *(Optional solo-CPU variant: **"Prove Your Parent"**—block $h$ carries `(H_h, B_h, π_{h-1})`, giving the miner a full deterministic 1-second inter-block window to prove block $h - 1$ with `0.0 ms` hold time even on a lucky `5 ms` nonce hit, still with zero binary merge tree and zero snarketplace!)*

```text
  t = 0 ms        t = 1 ms                                    nonce hit (~1000 ms)
  |---------------|---------------------------------------------------|
   apply B_h diffs  PoW cores: hash 40B H_h at 100% rate -----------> broadcast (H_h, pi_h)!
   (< 1 ms!)        Prover:    flat Spine IVC (pi_{h-1} + B_h -> pi_h)
                    |------------------- ~60-120 ms ------------------|
```

### 3.3 Proof-Carrying Contract Transitions (*zkApps* — Deleting `FarState` From Consensus)
* Instead of shipping UTF-8 `NanoBend` loops for every validator to compile and run up to `2^28` work, a contract entry in `Book` is simply a **pinned verification key / `.wprog` region commitment `vk_contract : Digest50`** alongside typed state root `stat_root : Digest50`.
* A transaction calling a contract executes `main(pre_stat, caller, coin, height, argm) = Done(post_stat, actions)` **off-chain** inside [`panzk`](https://github.com/emberian/panzk) (Semantic zkVM v2) and submits:
  * `(pre_stat_root → post_stat_root, actions_list, ephemeral_state_diff, π_tx)`.
* **What evaporates from L1 consensus overnight:**
  * No `Far` `2^18` birth-order cache simulation, no `2^8`-page FIFO hot rings, no `D1` evaluation-order splits, no `D2` `2^33` native stack caps, no `Gap 22/23` `2.59 s` Ryzen stalls, and no `Gap 25/26` `2 GiB` JIT code-buffer attacks: **validators never execute untrusted user loops at all.** Proving a heavy computation costs *only* the sender who proves it off-chain; on-chain verification cost is constant.
  * **Subcall fault isolation (`BUSY` griefing cured):** Multi-contract flows compose via explicit action/intent preconditions (`Receipt ⊣ Intent`, `Kindliad/Extensions/CoIntent.lean`) or bounded sub-proofs rather than one monolithic all-or-nothing interpreter loop.

### 3.4 Solving Shared-State Data Availability & Light-Client Withholding via Tensor `ZODA`
A classic pitfall of off-chain state-hash contracts—and of succinct PoW headers in general—is **verifiable-but-unavailable state withholding**:
* If Alice updates a shared contract to `post_stat_root = H(S')` and withholds `S'`, nobody else can compute the next transition.
* Even subtler: if validators reject blocks missing `ephemeral_state_diff` while light wallets check *only* `(H_h, π_h)` + PoW `cum_work`, an attacker with a temporary PoW burst can prove a valid transition to a **private** `secret_post_root`, mine $k$ valid PoW headers on top, and withhold `ephemeral_state_diff`—tricking light wallets into accepting a chain that honest miners can never extend!

Succinct Kindlia closes both attacks by committing `ephemeral_state_diff` via **Tensor / Field-Extension `ZODA` (*Zero-Overhead Data Availability* & *The Accidental Computer*, Evans–Mohnblatt–Angeris `ePrint 2025/034` & `2025/918`)** over the **exact same $\mathbb{F}_{2^{16}} \subset \mathbb{F}_{2^{64}} \subset \mathbb{F}_{2^{320}}$ Lin–Chung–Han additive Reed–Solomon engine as `BinPcs`**:
1. Block $h$'s `ephemeral_state_diff` matrix $\tilde{X}$ is additive-NTT encoded into `zoda_da_com = (rt_X, rt_Y, rt_Z)` (`150 B` total = three `Digest50` roots, `0` pairings, `0` FRI commitment bloat).
2. Light wallets anonymously sample random rows/columns of `zoda_da_com` across the $k$-block confirmation window (`~240–457 KiB` per `1 MiB` diff at $2^{-40}..2^{-80}$ soundness), accepting a tip only after sampling passes.
3. **Zero-Overhead GKR Fusion (*The Accidental Computer*):** Drawing ZODA's tensor vectors as multilinear tensors $\bar{g}_r = \bigotimes (1 + r_u, r_u) \in \mathbb{F}_{2^{320}}^{2^{k'}}$ means the ZODA consistency check $\bar{g}'^\top_{r'} y_r = w^\top_{r'} \bar{g}_r$ **directly supplies the exact multilinear evaluation $\widetilde{X}(r', r)$ consumed by `dsig-spine`'s in-circuit `HashedTrie` diff check**—zero duplicate `BinPcs` commitment over `ephemeral_state_diff`!
4. Once confirmation finality passes on block $h$, **both `π_tx` witnesses and old `ZODA` diff shards are pruned permanently** (`0` eternal archival tax), because live nodes already hold `State_h` and new nodes sync `State_h` directly against `H_h.state_root`.

### 3.5 Fixing State Bloat (Dynamic Leasing + Stateless Hibernation), WOTS Stranding, & Fee Sniping
1. **Dynamic Utilization-Targeted Leases + Zero-Confiscation Hibernation (Replacing Static Deposits):**
   * A fixed refundable `StateBond` alone cannot enforce a hard physical validator RAM bound $R_{\max}$: a $50\times$ token rally prices out new accounts, a $95\%$ crash cheapens RAM DoS, deflationary appreciation makes real holding cost negative (turning validator RAM into a free piggybank), and cells whose deposit falls below deletion gas become uncollectible zombie dust.
   * Instead, each live `HashedTrie` entry carries an optional refundable `lease_escrow` paying a dynamic `fake_exponential` lease rate $r_e$ targeting $0.5 R_{\max}$ (`R_live <= R_max` strictly). When a dormant entry's escrow drains to `0`, it is **never confiscated**: it sweeps deterministically into epoch $e$'s frozen **leaf-counted `50 B` `TurboSHAKE256` Hibernation Tree** (`hib_mmr_root`) tracked by a **1-bit-per-leaf resurrection bitmap** (`125 MiB` per billion hibernated cells!). Epoch-scoped contract IDs `(e_birth, slotKey)` + out-of-order additive `coin` resurrection avoid the historical *Non-Existence Paradox* (`0` $O(\text{chain age})$ non-existence proofs on new writes; `O(log N_e)` resurrection at any future epoch).
2. **Domain-Separated `HashedTrie` (`slotKey = TurboSHAKE256(0x4B, addr)`):** Uniform `O(log N)` path depth; kills `Gap 21` zero-coin prefix deepening.
3. **1-Time Rotating `FORS-128` / `XMSS-micro` + Detached `FeeBump`:** Replaces 4,080-step untweaked WOTS with tweaked 8-leaf `XMSS-micro` (for standalone L1 signatures, supporting 0-leak RBF retries *and* third-party `FeeBump` sponsorship even on max-balance sweeps!) or 160-permutation rotating `FORS-128` inside recursive `TurboShake12` batch proofs (`51×` fewer permutations per signature).
4. **Tail-Emission Floor + Fee Smoothing:** Replaces era-24's hard `0` subsidy cliff with a small perpetual tail emission + exponentially smoothed block fee reservoir (Mina/Monero style), removing the incentive to fork/undercut high-fee PoW blocks, paired with canonical lowest-hash tie-breaking (`D4`).

---

## 4. Single-Field Post-Quantum Self-Recursion on `dsig-spine` (No 2-Cycle!)

### 4.1 Why `(GF(2^64) ⊂ GF(2^320), TurboShake12)` Needs No Curve Cycle

* Elliptic-curve Mina (*Pickles* / *Kimchi*) required a 2-cycle of curves (`Pallas` / `Vesta`) because verifying a commitment over $\mathbb{F}_p$ performs group arithmetic over the base field $\mathbb{F}_q \neq \mathbb{F}_p$.
* Hash-based prime-field STARK recursion avoids curves, yet hits an acute **algebraic mismatch**: verifying Merkle paths in `SHA3`/`Keccak` inside a prime field costs ~`38,400` constraints per permutation, forcing provers either onto algebraic sponges (`Poseidon2`, abandoning pure-Keccak assumptions) or slow bit-decomposition bridges.

On [`dsig-spine`](https://github.com/emberian/dsig-v2) over **`(GF2_64, BinExt = GF(2^320), TurboShake12)`**, **the prover field and the verifier operations live in the exact same characteristic-2 algebra**:

1. **What the inner `SpineVerifier` (`BinPcs` + coprocessors) actually computes:**
   * **Sponge & 50B Merkle openings:** ~`2,500–4,500` single-block 12-round `Keccak-p[1600, 12]` permutations (`hash_node(L_50B, R_50B)` = `100 B < 136 B` rate = **1 permutation/node**, plus `136 B` `BinTranscript` duplex squeezes).
   * **$\mathbb{F}_{2^{320}}$ algebra:** ~`600–1,200` `BinExt` multiplications and `GF(2)` XOR additions (Horner claim batching, sumcheck round evaluations $p(0) + r(p(0) + p(1)) + r^2 c_2$, `[DP24]` Ring-Switching tensor $\phi_\alpha$, and `[ZCF23]` BaseFold butterfly checks).
   * **Index & integer checks:** Octopus heap-index shifts/comparisons and `256`-bit ASERT PoW target multiplication (`hash * diff < 2^256`).

2. **How the outer `SpineProver` proves that exact verifier in ~15–25 ms on CPU:**
   * **Every `TurboShake12` call → `KeccakSponge1BlockCo(Variant::TurboShake12)`:** Zero-extra-column binary GKR (`~1.5M perms/s` on 12-core CPU, `>15M/s` on GPU), so `4,096` verifier permutations take **`~3–8 ms`** and commit only input/output bits (`2^23` bits = `1 MB` witness table).
   * **Every $\mathbb{F}_{2^{320}}$ addition → pure `GF(2)` linear wiring (`0` committed bits, `0` gates!).**
   * **Every $\mathbb{F}_{2^{320}}$ multiplication → `BinExtMulCo` (`0` bit-blasting, `320` committed bits/mul — §4.2 below!).**
   * **Octopus index routing & `256`-bit ASERT PoW check → `WordAndCo` + `IntMulCo`** (`< 1,000` 64-bit word rows).

### 4.2 `BinExtMulCo`: Native Zero-Bit-Blast $\mathbb{F}_{2^{320}}$ Multiplication on `dsig-spine`

Because `BinPcs` packs every 64 table bits into one `GF2_64` codeword symbol via the vector-space isomorphism $(\mathbb{F}_2)^{64} \cong \mathbb{F}_2[X]/(X^{64} + X^4 + X^3 + X + 1)$, **every committed table bit is unconditionally in $\mathbb{F}_2 = \{0, 1\}$ with zero booleanity gates**.

To prove $M = 2^m$ multiplications $A_i \cdot B_i = C_i$ in $\mathbb{F}_{2^{320}} = \mathbb{F}_{2^{64}}[Y]/(Y^5 + Y^2 + 1)$ (where $A_i, B_i, C_i$ are `GF(2)`-linear combinations of 320-bit witness slots, absorbing all sumcheck XORs, constants, and Frobenius squarings for free!):

1. **Canonical Basis Packing:** Let $\beta_{64 k + j} := \mathbf{1}_{k < 5} \cdot Y^k X^j \in \mathbb{F}_{2^{320}}$ for $k \in \{0,\dots,7\}, j \in \{0,\dots,63\}$ (`b = 64k + j ∈ {0,1}^9`). For any boolean witness assignment, $A(i) := \sum_{b=0}^{511} a_{i,b} \beta_b$ is the **exact** $\mathbb{F}_{2^{320}}$ element encoded by bits $0..319$, and because $\{\beta_0,\dots,\beta_{319}\}$ is an $\mathbb{F}_2$-basis of $\mathbb{F}_{2^{320}}$, $A(i) \cdot B(i) + C(i) = 0$ holds iff bits $0..319$ of $C_i$ equal the unique product $A_i \cdot B_i$!
2. **$m$-Round Outer Degree-3 Zero-Check:** Since $\widetilde{A}(\rho) = \sum_{b=0}^{511} \beta_b \widetilde{a}(\rho, b)$ has degree 1 in $\rho \in (\mathbb{F}_{2^{320}})^m$, one $m$-round degree-3 sumcheck reduces
   $$\sum_{i \in \{0,1\}^m} \widetilde{\mathrm{eq}}(\tau, i)\,\big(\widetilde{A}(i)\widetilde{B}(i) + \widetilde{C}(i)\big) = 0$$
   to evaluations $(v_A, v_B, v_C) = (\widetilde{A}(\rho), \widetilde{B}(\rho), \widetilde{C}(\rho))$ at a single point $\rho$.
3. **9-Round Inner Transpose Sumcheck with Rank-1 Factored Basis ($O(1)$ Verifier!):** Batching $v_A + \gamma v_B + \gamma^2 v_C$ over bit index $b = (k_{0..2}, j_{0..5}) \in \{0,1\}^9$ uses the public basis polynomial $\widetilde{\beta}(\rho_{\text{bit}})$, which **factors as a rank-1 tensor product**:
   $$\widetilde{\beta}(\rho_{6..8}, \rho_{0..5}) = \left(\sum_{k=0}^{4} \widetilde{\mathrm{eq}}_3(\rho_{6..8}, k)\, Y^k\right) \cdot \prod_{u=0}^{5} \Big((1 + \rho_u) + \rho_u X^{2^u}\Big)$$
   The verifier evaluates $\widetilde{\beta}(\rho_{\text{bit}})$ in **11 `BinExt` operations (`< 200 ns`)**, checking `1,024` full 320-bit extension-field multiplications with **zero Karatsuba bit-matrices, `< 1.5 KiB` of sumcheck transcript, and `< 0.2 ms` of prover time**!

### 4.3 Unbounded-Depth IVC Knowledge Soundness (Why Straightline IOP Extraction Matters)

A foundational subtlety in unbounded-depth IVC ($\pi_0 \to \pi_1 \to \dots \to \pi_T$, Valiant TCC 2008) is **extractor blowup**: any argument whose knowledge extractor *rewinds* the prover $k \ge 2$ times incurs $O(k^T)$ extraction time at depth $T$, limiting recursion to $O(1)$ depth.

Merkle-committed IOPs compiled via Fiat–Shamir (`[BCS16]` / `[CMS19]` / `[CDHZ25]` in `BinPcs`) avoid rewinding completely:
* **In the ROM (`BinTarget::Classical128`) and QROM (`BinTarget::Qrom128`):** The online straightline extractor observes the adversary's sponge queries (`TurboSHAKE256` with `400`-bit 1-permutation internal digests), reconstructs the Merkle-committed codewords in one forward pass **without rewinding**, and extracts the inner witness $(H_{h-1}, \pi_{h-1})$ with additive per-step error $\epsilon_{\text{step}} \le 2^{-128}$.
* Across $T = 2^{30}$ blocks (~34 years of 1-second blocks), total accumulated knowledge error scales **linearly** as $T \cdot \epsilon_{\text{step}} \le 2^{-98}$ (or $\le 2^{-128}$ at slightly wider `Classical160`/`Qrom160` query counts), with polynomial straightline extraction time!
* **Optional Tip Compression (`SpineAkita`):** Internal block-to-block IVC steps stay 100% pure-Keccak (`BinPcs`, maximizing `TurboShake12` recursion speed), while a serving node can optionally wrap the *final* tip table opening in `dsig-compress` (`Ring71` + `LaBRADOR` `AkitaProof`) to shrink the wallet download from `~55 KiB` to **`~6.5 KiB`** without putting lattice arithmetic inside the recursive loop!

---

## 5. End-to-End Developer & User Experience on Succinct Kindlia

1. **Authoring Contracts:** Write contracts in typed Pancake / CakeML / surface Bend (with arbitrary recursion, algebraic datatypes `μX. A | B`, loops with Merkle/hash calls, and explicit fuel bounds), compiled by `WordCompile.lean` to compact binary `.wprog` regions (`SimdWordAndCo` + `ChannelCo` + `SelfShoutCo`).
2. **Transacting:** Wallet fetches `(H_tip, π_tip)` (`~6.5 KiB` compressed) + its `HashedTrie` witness from *any* untrusted peer/RPC, runs & proves the user's transition locally in milliseconds on `panzk` (1-pass SIMD witness JIT), signs with tweaked `XMSS-micro` / passkey, and broadcasts `(diff, π_tx)`.
3. **Settling & Syncing:** Miners apply the `< 1 ms` state diffs, mine 40-byte PoW headers concurrently with proving the flat block-wide IVC step `(π_{h-1}, B_h) -> π_h` (paid directly out of block $h$'s fees, zero Scan State or snarketplace), and broadcast `(H_h, π_h)`; every light device and every new validator verifies the entire chain's history from genesis in a single proof check—**zero replay, zero trusted RPCs, zero frozen cache heuristics**.
