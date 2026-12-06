# `CONFUSIONS.md` — Ten Technical Misconceptions in Kindelia's Public Rationale (An Educational Guide)

While [`CONCERNS.md`](CONCERNS.md) documents concrete bugs and [`PAIN.md`](PAIN.md) critiques
Kindelia's high-level design tradeoffs, this file serves as a **self-contained computer-science and
cryptography study guide**.

Between September and December 2026, Victor Taelin (`@VictorTaelin`) articulated the reasoning
behind Kindelia, NanoBend, Bend, and HVM across public X/Twitter threads. Several of those posts
state intuitions that *sound* plausible at first glance—and that many engineers casually repeat—yet
rest on well-studied mathematical fallacies across complexity theory, cryptography, zero-knowledge
proofs, distributed consensus, and programming-language theory.

Each entry below quotes the exact public claim, explains **why the intuition is tempting**, and
walks through **the actual theorem, separation, or counterexample**.

---

## 1. *"Breaking a Hash-Only Blockchain Is Equivalent to Solving $P = NP$"*

> *"A segurança pós IA é garantida porque a única presunção criptográfica é a existência de funções
> hash... Quebrar o Kindelia é basicamente encontrar uma solução analítica pra P=NP."*
> (*"Post-AI security is guaranteed because the sole cryptographic assumption is the existence of
> hash functions... Breaking Kindelia is basically finding an analytic solution to P=NP."*)
> — [`@VictorTaelin`, Dec 5, 2026 (`2129068272007954664`)](https://x.com/VictorTaelin/status/2129068272007954664)

### Why It Sounds Tempting
Preimage search on an $n$-bit boolean circuit can be encoded as `3-SAT`, which is `NP`-complete. If
$P = NP$, every efficiently computable hash function can be inverted in polynomial time. It is easy
to accidentally flip that implication ($P = NP \implies \text{no OWF}$) into its converse
($\text{no OWF} \implies P = NP$, i.e., $P \neq NP \implies \text{hashes are secure}$).

### The Actual Mathematics: Impagliazzo's Five Worlds & Simon's Theorem
The converse is **false** at three stacked levels:

1. **Worst-case hardness ($P \neq NP$) does not imply One-Way Functions (`OWF`):**
   In Russell Impagliazzo's classic *Five Worlds* (1995):
   - **Algorithmica ($P = NP$):** `NP` search is easy; no cryptography exists.
   - **Heuristica:** `NP` is hard in the worst case ($P \neq NP$), yet easy *on average* over every
     samplable distribution—still **zero cryptography**.
   - **Pessiland:** Average-case hard problems exist, **yet one-way functions still do not exist**
     (we can generate hard puzzles *without* knowing their solutions, whereas a one-way function
     requires sampling solved pairs $(x, f(x))$ easily!).
   - **Minicrypt:** One-way functions exist (yielding PRGs, PRFs, symmetric encryption, and
     one-time/stateful hash-based signatures).
   - **Cryptomania:** Trapdoor / public-key key agreement exists (black-box separated from
     *Minicrypt* by Impagliazzo–Rudich, 1989).
2. **One-Way Functions do not imply Collision-Resistant Hash Functions (`CRHF`):**
   Kindelia requires **collision resistance** (not just one-wayness!) to chain blocks
   (`headerChain_ancestry_or_collision`), bind state roots, and prevent contract takeover (`Inst`).
   By **Simon's theorem (1998)**, there exists an oracle relative to which one-way permutations
   exist (`Minicrypt` holds) **yet every efficiently computable shrinking hash function has
   polynomial-time collisions**!
3. **Asymptotic existence vs. one concrete unkeyed sponge (`SHA3-256`):**
   Even if `CRHF` families exist asymptotically, `SHA3-256` is a single fixed 24-round permutation
   (`Keccak-f[1600]`). Furthermore, *using* a secure hash inside an untweaked multi-user protocol
   can still lose concrete security: Kindelia's untweaked Winternitz chains lose $\log_2(Q \cdot 8160)$
   bits across $Q$ accounts to multi-target preimage search unless each hash call incorporates a
   domain-separating `(pub_seed, chain_idx, step)` tweak (`Kindliad.Crypto.tweaked_query_hits_at_most_one`).

---

## 2. *"Connecting to an Untrusted RPC Provider (Like MetaMask) Can Never Steal Your Coins"*

> *"you don't need to run a full node, just connect to a provider you trust. that's already how
> metamask works. the worst thing it could do is lie to you about balances, or not send
> transactions. but they can never steal your coins or sign for you."*
> — [`@VictorTaelin`, Dec 5, 2026 (`2129233191840186432`)](https://x.com/VictorTaelin/status/2129233191840186432)

### Why It Sounds Tempting
Under standard public-key signature schemes (`ECDSA`, `Ed25519`, `BLS`), the scheme satisfies
**`EUF-CMA` (Existential Unforgeability under Adaptive Chosen-Message Attack)**: an adversary (or
malicious RPC) can trick your wallet into signing $Q = 10^6$ different messages under the same
public key `pk`, and still cannot forge a signature on any new message $m^*$.

### The Actual Cryptography: `EUF-1-CMA` Collapse Under Two Signatures
Kindelia replaces `EUF-CMA` signatures with **bare constant-sum-4,080 Winternitz One-Time Signatures
(`EUF-1-CMA`)**, while also deleting Merkle state/inclusion proofs (`SPEC.md` Principle 7). That
combination **inverts the RPC threat model**:

1. Suppose Alice signs `tx1` (`fees = 10`, rotating `pk_0 → pk_1`). A malicious RPC withholds `tx1`
   (or lies *"network fees jumped to `50` and `tx1` was dropped; your on-chain key is still `pk_0`"*).
   Without Merkle state proofs, Alice's light wallet cannot verify what is on-chain.
2. If Alice signs any replacement fee-bump or cancellation `tx2 ≠ tx1` against `pk_0`, she releases
   a second chain vector $\sigma^{(2)}_i = H^{255 - d^{(2)}_i}(sk_i)$ alongside
   $\sigma^{(1)}_i = H^{255 - d^{(1)}_i}(sk_i)$, where $\sum_{i=0}^{31} d^{(1)}_i = \sum_{i=0}^{31} d^{(2)}_i = 4{,}080$.
3. Because two distinct vectors with the same sum cannot satisfy $d^{(1)} = d^{(2)}$, **every**
   distinct pair satisfies the exact $\ell_1$ slack identity (`Winternitz.two_mul_slack_eq_l1ByteDist`):
   $$2 \cdot \Big(4{,}080 - \sum_{i=0}^{31} \min\!\big(d^{(1)}_i, d^{(2)}_i\big)\Big) \;=\; \sum_{i=0}^{31} \big|d^{(1)}_i - d^{(2)}_i\big| \;>\; 0.$$
   For every coordinate $i$, the attacker picks whichever signature revealed the **earlier** chain
   element, obtaining $H^{255 - \max(d^{(1)}_i, d^{(2)}_i)}(sk_i)$ and forging **any** third transaction
   $d^{(3)} \ge \min(d^{(1)}, d^{(2)})$ purely by forward hashing (`twoSig_forward_forge_valid`,
   `twoSig_always_expands_forgeable_set`; mean work $\approx 2^{43.16}$ hashes = **minutes on one GPU**)!
4. **Why an internal nonce (`salt`) doesn't save bare WOTS:** Unlike Schnorr/ECDSA ($g^{x+k} = g^x g^k$),
   `pk_0` has no group homomorphism—randomizing `tx2` just produces another random digest $d^{(2)}$
   that still exposes ~16 deeper preimages on the same 32 chains. Safe OTS light-wallet design
   requires **Merkle state proofs** + a **persist-before-release rebroadcast latch (`WalletLatch`)**
   + **detached `FeeBump` sponsorship (`Sponsor.lean`)** or **$2^k$-leaf mini-XMSS account roots**.

---

## 3. *"STARKs Have 5,083 Unproven Assumptions and Can't Fit in `< 10k` LOC With Only Hashes"*

> *"last time I checked starks had 5083 unproven assumptions, there's no way any of that will be
> AI-proof?"* — [`@VictorTaelin`, Dec 3, 2026 (`2128388988683850097`)](https://x.com/VictorTaelin/status/2128388988683850097)
>
> *"the tech isn't there to fit zkp in a < 10k loc quantum proof client"* ... *"with only hash
> assumption?"* — [`@VictorTaelin`, Dec 5, 2026 (`2129075036275487030`)](https://x.com/VictorTaelin/status/2129075036275487030), [`(`2129200418618232930`)`](https://x.com/VictorTaelin/status/2129200418618232930)

### Why It Sounds Tempting
Circa 2021–2023 production STARK deployments often configured FRI query counts using a *conjectured*
proximity gap up to list-decoding capacity $1 - \rho$ (the Toy Problem / Conjecture 8.4 in ethSTARK)
and shipped inside sprawling 100k+ LOC codebases.

### The Actual Coding & IOP Theory (2024–2026)
1. **Unconditional coding bounds (`0` unproven conjectures):**
   A Reed–Solomon code of rate $\rho = k/n$ over field $\mathbb{F}$ has minimum relative distance
   $1 - \rho$. Two regimes require **zero** conjectures:
   - **Unique Decoding Radius (`UDR`, $\delta < (1 - \rho)/2$):** At most *one* codeword lies within
     distance $\delta$—elementary algebra (`Ligerito` `2025/1187`, `BinarySpartan` `2026/1656`,
     `Magnetar` `2026/2423`).
   - **Johnson Bound ($\delta < 1 - \sqrt{\rho}$):** Correlated agreement is **unconditionally proved**
     (`BCIKS20`, tightened to linear $n$ in `[DKT26]` `ePrint 2026/2056` and **machine-checked in
     Lean 4 `ArkLib`**; paired with `[CWYZ26]` affine combiners for binary additive RS codes).
2. **Pure hash assumption via BCS (`BCS16`):**
   An Interactive Oracle Proof (`IOP`) is purely information-theoretic against oracle tables.
   Compiling those oracle tables with **Merkle trees** + **Fiat–Shamir** (Ben-Sasson, Chiesa, Spooner
   2016) yields a post-quantum non-interactive proof resting **solely** on the hash function in the
   Random Oracle / Quantum Random Oracle Model (`ROM`/`QROM`)—zero curves, zero pairings, zero
   lattices, zero trusted setup.
3. **Why the verifier is tiny (`< 4,000` LOC):**
   All heavy FFT/sumcheck work lives on the untrusted prover. The verifier only hashes Fiat–Shamir
   transcripts, checks a few dozen `SHA3-256` Merkle branches, and evaluates low-degree sumcheck
   identities—which is why `leanEthereum/leanVM`'s complete zero-dependency, `#![forbid(unsafe_code)]`
   verifier is **`3,695` lines of Rust** (with `0 sorry` Lean 4 RPM proofs), and a `WHIR` verifier
   in `NanoBend` is **`~400` lines**.

---

## 4. *"Elliptic Curves Have ZERO Security Proof (Fairy Tales), Unlike Hashes"*

> *"there is NO proof of the security of elliptic curves, it has always been fairly tales, crypto by
> obfuscation and hope"* — [`@VictorTaelin`, Dec 3, 2026 (`2128466735237898382`)](https://x.com/VictorTaelin/status/2128466735237898382)

### Why It Sounds Tempting
Elliptic-curve equations ($y^2 = x^3 + ax + b \bmod p$) look algebraically structured and fragile
compared to the "chaotic mixing" of a sponge permutation, and Shor's quantum algorithm breaks
abelian hidden-subgroup problems in $O(\log^3 p)$ quantum gates.

### The Actual Landscape of Cryptographic Reductions
No unconditional classical super-polynomial lower bound is proved for **either** `secp256k1` DLP
**or** `SHA3-256` preimage resistance (either one would immediately prove $P \neq NP$!). Comparing
the three main families rigorously shows each has distinct formal strengths and blind spots:

| Family | Quantum Status | Idealized Lower Bound | Worst-Case $\to$ Average-Case Reduction? |
|---|---|---|---|
| **Prime-Order Elliptic Curves (`ECDSA`/`Schnorr`)** | **Broken** by Shor's algorithm | **Proved** $\Omega(\sqrt{p})$ in Shoup's Generic Group Model (`GGM`, 1997) | **Random self-reducible** *within* the group ($g^x \mapsto g^{x+r}$ reduces worst-case $x$ to random $x$!) |
| **Unkeyed Hash Sponges (`SHA3-256`)** | **Resists Shor**; Grover gives $O(2^{n/2})$ preimage | **Proved** in Ideal Permutation / Sponge Indifferentiability (`BDPV08`) | **None:** `Keccak-f[1600]` is a fixed circuit with no algebraic random self-reducibility |
| **Module Lattices (`ML-DSA`, `ML-KEM`, `Akita`)** | **Resists known quantum algorithms** | Concrete Core-SVP / QROM reductions | **Yes (Ajtai 1996, Regev 2005, Langlois–Stehlé 2015):** average-case security reduces from **worst-case** `GapSVP`/`SIVP` on all module lattices! |

Calling elliptic curves *"obfuscation with no proofs"* while treating `Keccak-f[1600]` as quasi-`NP`
confuses **idealized-model bounds** (which *both* have: `GGM` vs. Sponge Indifferentiability) with
**quantum resistance** (where hashes & lattices win) and **worst-to-average-case reductions** (which
lattices have and unkeyed sponges lack).

---

## 5. *"Practical $P = NP$ Would Optimize Codebases & AI Training `1,000,000×` From Observations"*

> *"the LLM is polynomial. the \*LLM optimizer\* (a process that makes the LLM itself faster) is
> NP-Hard. ex: if P=NP, a loop could improve Anthropic's pre-training codebase to its physical
> limits... finding the best model consistent with a set observations would become easy, meaning
> the GPT architecture is completely replaced by the magical P=NP one, and we get 1000000x faster
> and cheaper AI"*
> — [`@VictorTaelin`, Dec 3, 2026 (`2128537109669843377`)](https://x.com/VictorTaelin/status/2128537109669843377), [`(`2128525020901019768`)`](https://x.com/VictorTaelin/status/2128525020901019768)

### Why It Sounds Tempting
Minimum Circuit Size (`MCSP`), bounded proof search in Lean/ZFC ("is there a proof of $T$ of length
$\le N$?"), and exact empirical weight fitting on a fixed small neural net *are* in `NP`—so fast
`SAT` would genuinely revolutionize formal mathematics and cryptanalysis (Aaronson, *P $\stackrel{?}{=}$ NP*, 2016; Gödel's 1956 letter to von Neumann).

### Three Mathematical Boundaries That $P = NP$ Does *Not* Dissolve
1. **Program equivalence / superoptimization is $\Pi^0_2$ / $\Sigma^P_2$, not `NP`:**
   Asking *"does there exist a faster circuit/program $C'$ of size $\le s$ such that **for all**
   inputs $x$, $C'(x) = C(x)$?"* has quantifier prefix $\exists C' \, \forall x$—which sits in
   $\Sigma^P_2$ on bounded inputs (solvable in `P` if $P = NP$ collapses the Polynomial Hierarchy
   `PH = P`!), and is **undecidable (Rice's theorem)** for unbounded loops/programs. Worse,
   **Shannon's counting bound (1949)** is information-theoretic, not algorithmic: most functions and
   high-entropy world-knowledge tables still require exponentially/irreducibly many parameters
   regardless of whether $P = NP$, and DRAM/HBM data movement ($p\text{J/bit}$) is bounded by Maxwell's
   equations, not `NP` search.
2. **Computational vs. statistical sample complexity (Occam / No-Free-Lunch / Bayes risk):**
   Finding the smallest circuit $C$ consistent with $m$ noisy observations in polynomial time does
   not circumvent **information-theoretic sample complexity**: if nature has unobserved latent
   variables or aleatoric noise, a tiny circuit fitting a finite dataset perfectly can still fail
   out-of-distribution without physical experiments.

---

## 6. *"A One-Time-Pad Blockchain Would Be Really Cool Actually"*

> *"@diagonalized_ an one time pad blockchain would be really cool actually"*
> — [`@VictorTaelin`, Nov 25, 2026 (`2125614198893748267`)](https://x.com/VictorTaelin/status/2125614198893748267)

### Why Public Verifiability Forbids Information-Theoretic Security
A One-Time Pad (`OTP`, $c = m \oplus k$) achieves Shannon perfect secrecy using a private key $k$
**at least as long as the message** shared in advance between **one specific sender and one specific
receiver**. On a public permissionless blockchain, every validator must execute a deterministic
predicate $\text{Verify}(pk, m, \sigma) = 1$ using **only public data `pk`**.

An computationally unbounded adversary (against whom information-theoretic schemes must remain
secure!) can simply enumerate all candidate strings $\sigma'$ and run the public `Verify(pk, m*, σ')`
algorithm itself until one returns `1`. Therefore, **unconditionally unforgeable publicly verifiable
digital signatures are mathematically impossible**: *every* public blockchain signature scheme must
rely on computational hardness ($P \neq NP$ is a *necessary*—though, per §1, not *sufficient*—condition
for public-key authentication!). *(Information-theoretic Wegman–Carter MACs and Chaum–van Antwerpen
undeniable/fail-stop signatures require private per-verifier secrets or interactive disavowal.)*

---

## 7. *"The Worst Outcome of a 51% PoW Attack Is a 100% Reorg—The Chain Still Exists"*

> *"@killerstorm wait, destroyed? in what sense? I might ask my agent to check out later but the
> worst that could happen is a 100% reorg. the chain would still exist"*
> — [`@VictorTaelin`, Dec 5, 2026 (`2129227837878231059`)](https://x.com/VictorTaelin/status/2129227837878231059)

### What a Majority Hashrate Attacker Actually Controls
Under heaviest-chain Nakamoto PoW (`ForkChoice.lean`, `VarDiffBackbone.lean`), a persistent $>50\%$
adversary (e.g., rented GPU/CPU capacity against a small chain) does **not** merely rewrite history
once and leave:
1. **Permanent `0`-throughput censorship ("Goldfinger / Spawn-Camp" attack):** By mining exclusively
   **empty blocks** on its own heaviest tip and orphaning every honest block containing transactions,
   the attacker reduces `ChainQuality` and live transaction throughput to **`0` forever**—the data
   structure "exists," while the computer is completely bricked.
2. **WOTS-specific deep-reorg hazard:** On an `ECDSA` chain, reorged transactions simply re-execute
   from the mempool. On a **stateful one-time-key (`key := next`) chain**, a deep reorg rolls every
   account's on-chain key back to `pk_0` *after* `tx_0, tx_1, ..., tx_k` and their signatures have
   all been revealed publicly—allowing the reorging miner to selectively truncate prefix chains,
   front-run contract state (`Gap 21` work exhaustion!), or strand dependent downstream transactions.

---

## 8. *"Charging Cache Misses Inside `mat-ctr` Needs No Memory Model, and Order Never Changes Failure"*

> *"since there's no MREAD operation in our VM, there was no place for Fable to 'charge for a cache
> miss'... in NanoBend, the only way for a bit to be observed is for it to land at the head position
> of a λ-match. so, the discounted price for a read simply lives in the cost of the mat-ctr
> interaction. if it is in an address marked as hot, it gets the discout. otherwise, not."*
> — [`@VictorTaelin`, Dec 4, 2026 (`2128841332487512381`)](https://x.com/VictorTaelin/status/2128841332487512381)

### Why Stateful Resource Metering Destroys Reduction Confluence
In pure $\lambda$-calculus or Lafont interaction combinators, **Church–Rosser confluence** guarantees
that evaluating `(e1, e2)` left-to-right or right-to-left reaches the exact same normal form.
`SPEC.md` §6 (`L285`) carried that pure intuition over verbatim: *"The order in which a term's parts
run is not stated... that order never changes whether it fails."*

The moment a `mat-ctr` reduction checks whether a cell's **birth index** lies within the most recent
`2^18` births (`Far`), evaluation ceases to be pure: **every allocation mutates a global monotonic
counter `cellsBorn`**, and every pattern match reads `cellsBorn - birth_idx`!
- Formally, the semantics moved from a pure partial function $\llbracket e \rrbracket : V_\bot$ to a
  **non-commutative state monad** `FarState → (Outcome × FarState)` (`Eval.lean`).
- Allocating $2^{18}$ cells in `e2` evicts `e1`'s cell if `e1` ran first (`+256` cold work $\implies$
  `outOfWork`), whereas running `e2` first keeps `e1`'s cell hot (`0` cold work $\implies$ `ok`,
  `Kindliad.NanoBend.birthOrder_refutes_orderIndependence`).
- Likewise, unboxing `(a, b)` at a call site (`head_new`) skips incrementing `cellsBorn` unless the
  compiler explicitly restores `BP += 2*k` along the rightmost spine (`Kindliad/Machine/Lower.lean`).

---

## 9. *"`Type : Type` Terminates in Affine $\lambda$-Calculus; 3 Laws Cover Nearly Everything"*

> *"a smart fellow from /r/haskell confidently claimed Type : Type leads to non-termination. I want
> to be clear here: it does not. and the reason it does not is trivial. an affine λ-calculus has no
> means to duplicate data. thus, the size always shrinks"* — [`@VictorTaelin`, Sep 20, 2026 (`2101716995204854117`)](https://x.com/VictorTaelin/status/2101716995204854117)
>
> *"1. Termination: Bend evaluation always halts / 2. Consistency: Bend's checker never validates a
> false theorem / 3. Correctness: Bend's compiler and interpreter always agree. These 3 tiny laws,
> once proven, cover nearly everything"* — [`@VictorTaelin`, Dec 5, 2026 (`2129245617096380814`)](https://x.com/VictorTaelin/status/2129245617096380814)

### Separating Three Distinct Concepts in Type Theory & Verification
1. **Termination vs. Logical Consistency under `Type : Type`:**
   - **What is true:** In *pure* affine $\lambda$-calculus with **zero duplication/contraction**,
     every $\beta$-step strictly shrinks graph size, so *untyped* terms normalize in linear steps
     regardless of type annotations (Girard's Light Linear Logic; Terui).
   - **What breaks when you build a real proof language:**
     1. **Termination $\neq$ Consistency:** Even a 0-step terminating language is **logically
        inconsistent** (`⊢ Empty`) if unguarded recursive types (`μX. X`), unrestricted fixpoints,
        or impredicative `Type : Type` encodings with **duplication (`λ+` / `&n`)** inhabit `Empty`!
        The moment you add controlled duplication (which Bend *must* have to express arithmetic and
        data structures!), Girard's / Hurkens' paradox (`Type : Type ⊢ ⊥`) immediately revives
        unless universes are stratified or duplication modalities (`!`) are stratified by level.
2. **Fuel-Bounded Checkers & Gödel's Second Incompleteness Theorem (`2104273587058389099`):**
   - Taelin noted (`2104273587058389099`) that proving `check fuel p = .yes Empty → False` in Lean
     uses a `fuel` parameter and wrote *"for all practical purposes, we could have proven Bend's
     consistency in itself."*
   - **Careful:** By Gödel's Second Incompleteness Theorem, **no consistent recursively axiomatizable
     theory $T \supseteq \text{PA}$ can prove `∀ fuel p, check_T fuel p ≠ .yes Empty` inside $T$
     itself**—because `"there exists no proof-check transcript of finite length `fuel` deriving `⊥`"`
     **is** the exact $\Pi^0_1$ sentence $\text{Con}(T)$! Lean can prove `Con(BendTT)` *only* because
     Lean's metatheory (`CIC` with infinitely many cumulative universes) has strictly higher
     proof-theoretic strength than `BendTT` (just as `ZFC` proves `Con(PA)`).
3. **Why *"3 Tiny Laws"* Don't Cover Adversarial Protocols:**
   *Termination + Logical Consistency + Compiler == Interpreter* are **closed-world PL metatheorems**.
   They are 100% compatible with a ledger that leaks WOTS keys on fee bumps, lets callers drain
   third-party contract escrows, stalls for `3.4 s` on cold CPU instruction caches, or splits on
   `1 s` block ties—which require **adversarial safety/liveness theorems and negative refutation
   floors** (`Kindliad/Spec/Top.lean`).

---

## 10. *"HVM5 Inverted Addition, Multiplication, and MurmurHash For Free via Superposition Collapse!"*

> *"one of my Fable agents poked me... 'HVM5 is able to invert a class of functions automatically by
> just implementing the original function!' ... addition/subtraction, multiplication/division,
> murmurhash finalizer and its inverse... I said 'wait, the hell? so we can invert hash functions?'
> ... Fable said: when [a superposition] with label L collapses to an erasure in one of its sides,
> this choice becomes a fact"*
> — [`@VictorTaelin`, Dec 3, 2026 (`2128574500518150385`)](https://x.com/VictorTaelin/status/2128574500518150385)

### Triangular Narrowing vs. Cryptographic Diffusion & Lévy Sharing Soundness
*(Credit where due: in that same thread, Taelin cross-checked with Gemini Neon and correctly spotted
both why MurmurHash inverted and why the global label optimization was unsound!)* Both lessons are
worth stating cleanly:

1. **Why `fmix64` (MurmurHash3's finalizer) inverts easily while `SHA3-256` does not:**
   MurmurHash3's `fmix64` is a composition of five **explicit bijections** on `U64`:
   - `x ^= x >> k` is **upper-triangular** over $\mathbb{F}_2^{64}$ (the top $k$ bits of output equal
     the top $k$ bits of input, which immediately determine the next $k$ bits in $\lceil 64/k \rceil$
     XOR shifts!), and
   - `x *= C` for odd `C` is **lower-triangular** (`lsb`-first: bit $i$ of $C \cdot x \bmod 2^{64}$
     depends *only* on input bits $0 \dots i$, and has closed-form inverse $C^{-1} \bmod 2^{64}$!).
   Functional-logic **narrowing** (Antoy–Hanus; Curry) or bit-level unit propagation solves a single
   triangular pass in $O(64)$ steps because bit $0$ (or bit $63$) immediately prunes the wrong
   branch before bit $1$ splits. By contrast, `Keccak-f[1600]` mixes every bit across columns ($\theta$),
   lanes ($\rho, \pi$), and nonlinear $\chi$ rows simultaneously—creating bidirectional dependency
   cycles where neither `lsb` nor `msb` prunes anything, forcing $\Omega(2^{n})$ branching
   (or Grover's $\Omega(2^{n/2})$ quantum amplitude amplification).
2. **Why collapsing a superposition label $L$ globally upon local erasure is unsound:**
   In Lafont / Lamping / Asperti–Guerrini interaction-net sharing (`DUP`/`SUP` with label $L$), two
   occurrences of label $L$ inside *duplicated* subgraphs represent **independent instances** of a
   polymorphic or shared choice unless scoped by explicit Lévy context brackets (croissants/brackets).
   Treating a dead/erased branch at *one* site as a global assignment to $L$ conflates distinct call
   instances—the classic **oracle/bracket-free sharing bug** in optimal $\lambda$-reduction
   (Asperti & Guerrini, *The Optimal Implementation of Functional Programming Languages*, 1998).
