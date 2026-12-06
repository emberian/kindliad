import Kindliad.Bytes
import Kindliad.Chain.Difficulty
import Kindliad.Chain.ForkChoice

/-!
# 1-Second $\Delta$-Synchronous PoW Backbone & Latency-Security Coupling

Formalization of the bounded-delay ($\Delta$-synchronous) Nakamoto / Bitcoin Backbone protocol
instantiated at Kindelia's 1-second block target (`SPEC.md` §2, §9, §11, and §13 Gap 23):

1. **Deterministic Block-Tree Combinatorics (`DeltaTreeExec` & `TypicalExecution`)**:
   Separates deterministic tree-growth / pairing combinatorics from the Bernoulli PoW lottery,
   proving from concrete round-by-round block-tree causality and $\Delta$-delivery alone:
   - `typical_implies_chainGrowth`: honest chains advance by at least the window's $\Delta$-isolated
     convergence budget
   - `typical_implies_chainQuality`: every sufficiently long chain slice contains the guaranteed
     quota of honest blocks
   - `typical_implies_commonPrefix`: pruning the trailing `k` blocks stabilizes a common prefix across
     all honest parties and all future rounds
   - `honestLineExec_typical`: explicit non-vacuous execution inhabiting `DeltaTreeExec` + `TypicalExecution`
2. **Rational Lottery Bound (`LotteryExperiment`)**:
   Exact integer/rational Bernoulli probability bound separating the finite random-oracle / PoW
   mining lottery from deterministic tree combinatorics.
3. **Latency-Security Coupling Theorem (`effectiveDelayMs`, `demboNakamotoHolds`)**:
   Models effective propagation + verification delay $\Delta_{\text{eff}} = \Delta_{\text{net}} + T_{\text{verify}}$
   under the tight Dembo et al. (CCS 2020) inequality $\beta (1 + \alpha \lambda \Delta_{\text{eff}}) < \alpha$:
   - `kindelia_1s_threshold_holds`: at $\alpha = 54\%$, $\beta = 46\%$, $\Delta_{\text{eff}} \le 150\text{ ms}$
     (1-pass native JIT), the Nakamoto security inequality holds for all $\Delta_{\text{net}} + T_{\text{verify}} \le 150\text{ ms}$;
   - `gap23_stall_breaks_46_threshold`: when $T_{\text{verify}} \ge 3400\text{ ms}$ (Kindelia `SPEC.md`
     Gap 23 unpriced I-cache block!), even a $25\%$ adversary ($\beta = 25\%, \alpha = 75\%$) — and a
     fortiori $46\%$ — violates $\beta (1 + \alpha \lambda \Delta_{\text{eff}}) < \alpha$ even at $\Delta_{\text{net}} = 0$!
4. **Negative Floors**: `emptyExec_fails_growth` and `adversarialExec_fails_quality`.

**Model Scope.** `DeltaTreeExec` (`§2–§7`) proves deterministic $\Delta$-synchronous Nakamoto
Backbone combinatorics (`TypicalExecution → ChainGrowth / ChainQuality / CommonPrefix`) in the
standard constant-difficulty height-chain model (`c.length`). Variable-difficulty ASERT cumulative-work
(`cumWork`) fork-choice properties (`mostWork`, `agree`, `monotone`, `stable`) are proved separately
in `Kindliad.Chain.ForkChoice` and lifted to full-block chains in `Kindliad.Spec.Top`.
-/

namespace Kindliad.Chain

/-! ## §1. Finite List & Prefix Combinatorics Helpers -/

private theorem length_le_of_inj_mem {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} {f : α → β}
    (hnd : xs.Nodup)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2)
    (hmem : ∀ x ∈ xs, f x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hfx : f x ∈ ys := hmem x List.mem_cons_self
    have hsub : xs.length ≤ (ys.erase (f x)).length := by
      apply ih hnd_xs
      · intro a ha b hb hab
        exact hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab
      · intro a ha
        have hne : f a ≠ f x := fun heq =>
          hx_not (hinj a (List.mem_cons_of_mem x ha) x List.mem_cons_self heq ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr (hmem a (List.mem_cons_of_mem x ha))
    have herase := List.length_erase_of_mem hfx
    have hpos : 1 ≤ ys.length := List.length_pos_of_mem hfx
    simp only [List.length_cons]
    omega

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rw [List.filter_cons]
    cases p x
    · exact ih hxs
    · simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hx (List.mem_filter.mp hm).1, ih hxs⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx (hinj y x hfy ▸ hy)

private theorem nodup_flatMap_disj {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x y, x ≠ y → ∀ b, b ∈ f x → b ∈ f y → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self, ih hxs (fun y hy => hf y (List.mem_cons_of_mem x hy)), ?_⟩
    intro b hb1 b' hb2 hbb
    subst hbb
    rcases List.mem_flatMap.mp hb2 with ⟨y, hy, hby⟩
    exact hdisj x y (fun heq => hx (heq ▸ hy)) b hb1 hby

/-- Longest common prefix length of two lists. -/
def lcpLen {α : Type} [DecidableEq α] : List α → List α → Nat
  | a :: as, b :: bs => if a = b then 1 + lcpLen as bs else 0
  | _, _ => 0

private theorem take_prefix_iff_le_lcpLen {α : Type} [DecidableEq α] :
    ∀ (c1 c2 : List α) (m : Nat), m ≤ c1.length → (c1.take m <+: c2 ↔ m ≤ lcpLen c1 c2)
  | _, _, 0, _ => by simp
  | [], _, m + 1, hm => by simp at hm
  | a :: as, [], m + 1, _ => by simp [lcpLen]
  | a :: as, b :: bs, m + 1, hm => by
    simp only [List.length_cons] at hm
    simp only [List.take_succ_cons, lcpLen, List.cons_prefix_cons]
    if hab : a = b then
      subst hab
      simp only [↓reduceIte, true_and]
      rw [take_prefix_iff_le_lcpLen as bs m (by omega)]
      omega
    else
      simp only [hab, ↓reduceIte, false_and]
      exact ⟨fun h => False.elim h, fun h => by omega⟩

/-- Prune the last `k` blocks of a chain (`c.take (c.length - k)`). -/
def pruneLast {α : Type} (k : Nat) (c : List α) : List α :=
  c.take (c.length - k)

/-! ## §2. Concrete $\Delta$-Synchronous Block-Tree Executions (`DeltaTreeExec`) -/

/-- A mined block node in the PoW block tree: carries its unique lottery ticket id, the round
`≥ 1` in which it was mined, its 1-based height (`genesis = 0`), whether an honest party mined it,
and its concrete 112-byte `BlockHead`. -/
structure TreeBlock where
  blockId    : Nat
  minedRound : Nat
  height     : Nat
  honest     : Bool
  header     : BlockHead
  deriving DecidableEq, Repr, Inhabited

/-- A valid chain path from genesis `[]`, ordered oldest-first (`c[i].height = i + 1`). -/
abbrev TreeChain := List TreeBlock

/-- Operational $\Delta$-synchronous PoW block-tree execution:
at the start of each round `r`, each honest party `p` adopts a longest valid chain known to it,
and during round `r ≥ 1` miners produce `minedAt r` (honest miners extending their adopted round-`r`
chain), with all round-`t` chains/blocks arriving at all honest parties by round `t + delta`. -/
structure DeltaTreeExec where
  Party : Type
  [inhabitedParty : Inhabited Party]
  /-- Network + verification delay bound in rounds (`1 ≤ delta`). -/
  delta : Nat
  delta_pos : 1 ≤ delta
  /-- Chain held by honest party `p` at the start of round `r`. -/
  chain : Nat → Party → TreeChain
  /-- Complete duplicate-free list of blocks mined in round `t` (`minedAt 0 = []`). -/
  minedAt : Nat → List TreeBlock
  minedAt_zero : minedAt 0 = []
  minedAt_nodup : ∀ t, (minedAt t).Nodup
  minedAt_round : ∀ t b, b ∈ minedAt t → b.minedRound = t
  chain_heights : ∀ r p (i : Nat) (hi : i < (chain r p).length), (chain r p)[i].height = i + 1
  chain_origin : ∀ r p b, b ∈ chain r p → 1 ≤ b.minedRound ∧ b.minedRound < r ∧ b ∈ minedAt b.minedRound
  chain_strict_rounds : ∀ r p (i : Nat) (hi : i + 1 < (chain r p).length),
    (chain r p)[i].minedRound < (chain r p)[i + 1].minedRound
  /-- Parent-pointer binding in the block tree: shared block at index `i` implies shared prefix! -/
  tree_ancestry : ∀ r1 p1 r2 p2 (i : Nat) (h1 : i < (chain r1 p1).length) (h2 : i < (chain r2 p2).length),
    (chain r1 p1)[i] = (chain r2 p2)[i] → (chain r1 p1).take (i + 1) = (chain r2 p2).take (i + 1)
  /-- Honest mining rule: an honest block mined in round `t ≥ 1` extends `chain t miner` for some
  honest `miner`, inheriting height `|chain t miner| + 1` and parent prefix `chain t miner`. -/
  honest_parent : ∀ t b, b ∈ minedAt t → b.honest = true →
    1 ≤ t ∧ ∃ miner : Party,
      b.height = (chain t miner).length + 1 ∧
      ∀ r' p', b ∈ chain r' p' → chain t miner <+: chain r' p'
  /-- $\Delta$-synchronous delivery: every honest block mined at `t` and every honest chain held
  at `r` reaches all honest parties within `delta` rounds. -/
  honest_block_delivery : ∀ t b, b ∈ minedAt t → b.honest = true →
    ∀ r' p', t + delta ≤ r' → b.height ≤ (chain r' p').length
  chain_delivery : ∀ r r' p p', r + delta ≤ r' → (chain r p).length ≤ (chain r' p').length

attribute [instance] DeltaTreeExec.inhabitedParty

namespace DeltaTreeExec

/-- Honest blocks mined in round `t`. -/
def honestMinedAt (E : DeltaTreeExec) (t : Nat) : List TreeBlock :=
  (E.minedAt t).filter (·.honest)

/-- Adversarial blocks mined in round `t`. -/
def advMinedAt (E : DeltaTreeExec) (t : Nat) : List TreeBlock :=
  (E.minedAt t).filter (!·.honest)

/-- Round `r` is a **$\Delta$-isolated honest convergence opportunity** (`PSS'17` / `GKL'15`):
exactly one honest block is mined in round `r`, and zero honest blocks are mined within `< delta`
rounds before or after `r`. -/
def isConvRound (E : DeltaTreeExec) (r : Nat) : Bool :=
  decide (1 ≤ r) &&
  ((E.honestMinedAt r).length == 1) &&
  (List.range E.delta).all fun d =>
    (d == 0) ||
    (((E.honestMinedAt (r + d)).isEmpty) &&
     (decide (r ≤ d) || (E.honestMinedAt (r - d)).isEmpty))

/-- Rounds in `[a, a + len)`. -/
def windowRounds (a len : Nat) : List Nat :=
  (List.range len).map (· + a)

/-- $\Delta$-isolated honest convergence rounds in `[a, a + len)`. -/
def convRoundsIn (E : DeltaTreeExec) (a len : Nat) : List Nat :=
  (windowRounds a len).filter E.isConvRound

/-- All adversarial blocks mined during `[a, a + len)`. -/
def advBlocksIn (E : DeltaTreeExec) (a len : Nat) : List TreeBlock :=
  (windowRounds a len).flatMap E.advMinedAt

def convCount (E : DeltaTreeExec) (a len : Nat) : Nat :=
  (E.convRoundsIn a len).length

def advCount (E : DeltaTreeExec) (a len : Nat) : Nat :=
  (E.advBlocksIn a len).length

/-! ### Target Backbone Properties (`CommonPrefix`, `ChainGrowth`, `ChainQuality`) -/

def CommonPrefix (E : DeltaTreeExec) (k : Nat) : Prop :=
  ∀ r1 r2 p1 p2, r1 ≤ r2 → pruneLast k (E.chain r1 p1) <+: E.chain r2 p2

def ChainGrowth (E : DeltaTreeExec) (window minBlocks : Nat) : Prop :=
  0 < minBlocks ∧
  ∀ r s p q, window ≤ s → (E.chain r p).length + minBlocks ≤ (E.chain (r + s) q).length

def ChainQuality (E : DeltaTreeExec) (sliceLen minHonest : Nat) : Prop :=
  0 < minHonest ∧
  ∀ r p i, i + sliceLen ≤ (E.chain r p).length →
    minHonest ≤ (((E.chain r p).drop i).take sliceLen).countP (·.honest)

/-- **Deterministic Typical Execution (`TypicalExecution E minWindow minConv margin`)**:
Pure lottery-outcome condition on `[a, a + len)` (`1 ≤ a`, `minWindow ≤ len`):
1. at least `minConv > 0` $\Delta$-isolated honest convergence opportunities occur;
2. convergence opportunities exceed adversarial blocks mined in the same window by `margin`. -/
structure TypicalExecution (E : DeltaTreeExec) (minWindow minConv margin : Nat) : Prop where
  minConv_pos : 0 < minConv
  conv_lower  : ∀ a len, 1 ≤ a → minWindow ≤ len → minConv ≤ E.convCount a len
  conv_dom    : ∀ a len, 1 ≤ a → minWindow ≤ len → E.advCount a len + margin ≤ E.convCount a len

/-! ## §3. Core Structural Lemmas: Convergence Uniqueness & Window Counting -/

def convBlock (E : DeltaTreeExec) (r : Nat) : TreeBlock :=
  (E.honestMinedAt r).headD default

private theorem windowRounds_nodup (a len : Nat) : (windowRounds a len).Nodup :=
  nodup_map_inj (fun _ _ h => by omega) List.nodup_range

private theorem mem_windowRounds {a len r : Nat} :
    r ∈ windowRounds a len ↔ a ≤ r ∧ r < a + len := by
  unfold windowRounds
  rw [List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have := List.mem_range.mp hd
    omega
  · intro ⟨h1, h2⟩
    exact ⟨r - a, List.mem_range.mpr (by omega), by omega⟩

private theorem convRoundsIn_nodup (E : DeltaTreeExec) (a len : Nat) :
    (E.convRoundsIn a len).Nodup :=
  nodup_filter _ (windowRounds_nodup a len)

private theorem advBlocksIn_nodup (E : DeltaTreeExec) (a len : Nat) :
    (E.advBlocksIn a len).Nodup := by
  unfold advBlocksIn
  apply nodup_flatMap_disj (windowRounds_nodup a len)
  · intro t _
    exact nodup_filter _ (E.minedAt_nodup t)
  · intro t1 t2 hne b hb1 hb2
    have hr1 := E.minedAt_round t1 b (List.mem_filter.mp hb1).1
    have hr2 := E.minedAt_round t2 b (List.mem_filter.mp hb2).1
    exact hne (hr1.symm.trans hr2)

private theorem isConvRound_unpack {E : DeltaTreeExec} {r : Nat} (hc : E.isConvRound r = true) :
    1 ≤ r ∧
    (E.honestMinedAt r).length = 1 ∧
    ∀ d, 1 ≤ d → d < E.delta →
      E.honestMinedAt (r + d) = [] ∧ (d < r → E.honestMinedAt (r - d) = []) := by
  unfold isConvRound at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨hr, hlen⟩, hall⟩ := hc
  refine ⟨hr, hlen, fun d hd1 hdd => ?_⟩
  have hd_spec := hall d (List.mem_range.mpr hdd)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hd_spec
  rcases hd_spec with hd0 | ⟨hplus, hminus⟩
  · omega
  · refine ⟨hplus, fun hlt => ?_⟩
    rcases hminus with hle | hm
    · omega
    · exact hm

private theorem convBlock_mem {E : DeltaTreeExec} {r : Nat} (hc : E.isConvRound r = true) :
    E.convBlock r ∈ E.honestMinedAt r := by
  obtain ⟨_, hlen, _⟩ := isConvRound_unpack hc
  unfold convBlock
  cases hl : E.honestMinedAt r with
  | nil => rw [hl] at hlen; cases hlen
  | cons b bs => simp [List.headD]

private theorem honestMinedAt_unique_of_conv {E : DeltaTreeExec} {r : Nat} {b : TreeBlock}
    (hc : E.isConvRound r = true) (hb : b ∈ E.honestMinedAt r) :
    b = E.convBlock r := by
  obtain ⟨_, hlen, _⟩ := isConvRound_unpack hc
  unfold convBlock
  cases hl : E.honestMinedAt r with
  | nil => rw [hl] at hb; cases hb
  | cons x xs =>
    rw [hl] at hlen hb
    have hxs : xs = [] := by
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hxs
    simp only [List.mem_singleton] at hb
    simp [hb, List.headD]

/-- Any two distinct convergence rounds are separated by at least `E.delta` rounds! -/
theorem convRounds_separated {E : DeltaTreeExec} {r1 r2 : Nat}
    (hc1 : E.isConvRound r1 = true) (hc2 : E.isConvRound r2 = true) (hlt : r1 < r2) :
    r1 + E.delta ≤ r2 := by
  obtain ⟨_, _, hall1⟩ := isConvRound_unpack hc1
  obtain ⟨_, hlen2, _⟩ := isConvRound_unpack hc2
  if hsep : r1 + E.delta ≤ r2 then
    exact hsep
  else
    have hd1 : 1 ≤ r2 - r1 := by omega
    have hdd : r2 - r1 < E.delta := by omega
    have hemp := (hall1 (r2 - r1) hd1 hdd).1
    have heq : r1 + (r2 - r1) = r2 := by omega
    rw [heq] at hemp
    rw [hemp] at hlen2
    cases hlen2

/-- Strict height monotonicity across convergence opportunities (`r1 < r2 → h(b1) < h(b2)`). -/
theorem convBlock_height_strict_mono {E : DeltaTreeExec} {r1 r2 : Nat}
    (hc1 : E.isConvRound r1 = true) (hc2 : E.isConvRound r2 = true) (hlt : r1 < r2) :
    (E.convBlock r1).height < (E.convBlock r2).height := by
  have hsep := convRounds_separated hc1 hc2 hlt
  have hb1 := List.mem_filter.mp (convBlock_mem hc1)
  have hb2 := List.mem_filter.mp (convBlock_mem hc2)
  obtain ⟨_, miner2, hh2, _⟩ := E.honest_parent r2 (E.convBlock r2) hb2.1 (by simpa using hb2.2)
  have hdel := E.honest_block_delivery r1 (E.convBlock r1) hb1.1 (by simpa using hb1.2) r2 miner2 hsep
  omega

/-- **PSS'17 Pairing Keystone (`convBlock_unique_honest_height`)**:
No honest block anywhere in the entire execution (other than `E.convBlock r` itself) can ever
occupy height `(E.convBlock r).height`! -/
theorem convBlock_unique_honest_height {E : DeltaTreeExec} {r t : Nat} {b : TreeBlock}
    (hc : E.isConvRound r = true)
    (hb_mined : b ∈ E.minedAt t) (hb_hon : b.honest = true)
    (hh : b.height = (E.convBlock r).height) :
    b = E.convBlock r := by
  have hbm : b ∈ E.honestMinedAt t := List.mem_filter.mpr ⟨hb_mined, hb_hon⟩
  obtain ⟨hr1, _, hall⟩ := isConvRound_unpack hc
  obtain ⟨ht1, miner_b, hbh, _⟩ := E.honest_parent t b hb_mined hb_hon
  have hcb_f := List.mem_filter.mp (convBlock_mem hc)
  obtain ⟨_, miner_r, hrh, _⟩ := E.honest_parent r (E.convBlock r) hcb_f.1 (by simpa using hcb_f.2)
  if htr : t = r then
    subst htr
    exact honestMinedAt_unique_of_conv hc hbm
  else if hlt : t < r then
    if hgap : r - t < E.delta then
      have hemp := (hall (r - t) (by omega) hgap).2 (by omega)
      have hsub : r - (r - t) = t := by omega
      rw [hsub] at hemp
      rw [hemp] at hbm; cases hbm
    else
      have hdel := E.honest_block_delivery t b hb_mined hb_hon r miner_r (by omega)
      omega
  else
    if hgap : t - r < E.delta then
      have hemp := (hall (t - r) (by omega) hgap).1
      have hadd : r + (t - r) = t := by omega
      rw [hadd] at hemp
      rw [hemp] at hbm; cases hbm
    else
      have hdel := E.honest_block_delivery r (E.convBlock r) hcb_f.1 (by simpa using hcb_f.2)
        t miner_b (by omega)
      omega

/-- Any interval of length `≤ E.delta` contains **at most `1`** convergence opportunity! -/
private theorem convRounds_short_le_one (E : DeltaTreeExec) (a len : Nat) (hlen : len ≤ E.delta) :
    (E.convRoundsIn a len).length ≤ 1 := by
  cases hl : E.convRoundsIn a len with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      exfalso
      have hnd : (x :: y :: ys).Nodup := hl ▸ convRoundsIn_nodup E a len
      have hxy : x ≠ y := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
      have hx_in : x ∈ E.convRoundsIn a len := hl ▸ List.mem_cons_self
      have hy_in : y ∈ E.convRoundsIn a len := hl ▸ List.mem_cons_of_mem x List.mem_cons_self
      obtain ⟨hx_w, hxc⟩ := List.mem_filter.mp hx_in
      obtain ⟨hy_w, hyc⟩ := List.mem_filter.mp hy_in
      have ⟨hx1, hx2⟩ := mem_windowRounds.mp hx_w
      have ⟨hy1, hy2⟩ := mem_windowRounds.mp hy_w
      if hlt : x < y then
        have := convRounds_separated hxc hyc hlt; omega
      else
        have := convRounds_separated hyc hxc (by omega); omega

private theorem filter_split_count {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (!p ·)).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.filter_cons]
    cases p x <;> simp [ih] <;> omega

/-! ## §4. Theorem 1: `typical_implies_chainGrowth` -/

theorem typical_implies_chainGrowth (E : DeltaTreeExec) (minWindow minConv margin : Nat)
    (htyp : E.TypicalExecution minWindow minConv margin) :
    E.ChainGrowth (minWindow + 2 * E.delta) minConv := by
  refine ⟨htyp.minConv_pos, fun r s p q hs => ?_⟩
  have ha1 : 1 ≤ r + E.delta := by have := E.delta_pos; omega
  have hlen : minWindow ≤ s - 2 * E.delta := by omega
  have hconv_lb := htyp.conv_lower (r + E.delta) (s - 2 * E.delta) ha1 hlen
  have hle_lh : (E.chain r p).length ≤ (E.chain (r + s) q).length :=
    E.chain_delivery r (r + s) p q (by have := E.delta_pos; omega)
  have hfit :
      (E.convRoundsIn (r + E.delta) (s - 2 * E.delta)).length ≤
      (windowRounds (E.chain r p).length ((E.chain (r + s) q).length - (E.chain r p).length)).length := by
    apply length_le_of_inj_mem (convRoundsIn_nodup E (r + E.delta) (s - 2 * E.delta))
      (f := fun rStar => (E.convBlock rStar).height - 1)
    · intro r1 hr1 r2 hr2 hfeq
      have hc1 := (List.mem_filter.mp hr1).2
      have hc2 := (List.mem_filter.mp hr2).2
      have hb1 := List.mem_filter.mp (convBlock_mem hc1)
      have hb2 := List.mem_filter.mp (convBlock_mem hc2)
      obtain ⟨_, _, hh1, _⟩ := E.honest_parent r1 (E.convBlock r1) hb1.1 (by simpa using hb1.2)
      obtain ⟨_, _, hh2, _⟩ := E.honest_parent r2 (E.convBlock r2) hb2.1 (by simpa using hb2.2)
      if hlt : r1 < r2 then
        have := convBlock_height_strict_mono hc1 hc2 hlt; omega
      else if hgt : r2 < r1 then
        have := convBlock_height_strict_mono hc2 hc1 hgt; omega
      else omega
    · intro rStar hrStar
      obtain ⟨hr_win, hrc⟩ := List.mem_filter.mp hrStar
      have ⟨hr_lo, hr_hi⟩ := mem_windowRounds.mp hr_win
      have hb := List.mem_filter.mp (convBlock_mem hrc)
      obtain ⟨_, miner, hh, _⟩ := E.honest_parent rStar (E.convBlock rStar) hb.1 (by simpa using hb.2)
      have h1 : (E.chain r p).length ≤ (E.chain rStar miner).length :=
        E.chain_delivery r rStar p miner hr_lo
      have h2 : (E.convBlock rStar).height ≤ (E.chain (r + s) q).length :=
        E.honest_block_delivery rStar (E.convBlock rStar) hb.1 (by simpa using hb.2)
          (r + s) q (by omega)
      exact mem_windowRounds.mpr ⟨by omega, by omega⟩
  simp only [windowRounds, List.length_map, List.length_range] at hfit
  unfold convCount at hconv_lb
  omega

/-! ## §5. Chain Chronology Helpers for `ChainQuality` and `CommonPrefix` -/

private theorem chain_round_mono (E : DeltaTreeExec) (r : Nat) (p : E.Party) :
    ∀ {i j : Nat} (hi : i < j) (hj : j < (E.chain r p).length),
      (E.chain r p)[i].minedRound + (j - i) ≤ (E.chain r p)[j].minedRound := by
  intro i j hi hj
  have hd : ∃ d : Nat, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  rcases hd with ⟨d, rfl⟩
  induction d with
  | zero =>
    have hstep := E.chain_strict_rounds r p i hj
    have h0 : i + 0 + 1 = i + 1 := by omega
    simp only [h0] at hj ⊢
    omega
  | succ d ih =>
    have hj_prev : i + d + 1 < (E.chain r p).length := by omega
    have hprev := ih (by omega) hj_prev
    have hidx : i + (d + 1) + 1 = (i + d + 1) + 1 := by omega
    have hj_step : (i + d + 1) + 1 < (E.chain r p).length := by omega
    have hstep := E.chain_strict_rounds r p (i + d + 1) hj_step
    simp only [hidx]
    omega

private def lastHonestBefore (c : TreeChain) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if hk : k < c.length then
      if c[k].honest then k + 1 else lastHonestBefore c k
    else
      lastHonestBefore c k

private theorem lastHonestBefore_le (c : TreeChain) : ∀ m, lastHonestBefore c m ≤ m
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [lastHonestBefore]
    have ih := lastHonestBefore_le c k
    split
    · split <;> omega
    · omega

private theorem lastHonestBefore_honest (c : TreeChain) :
    ∀ (m : Nat) (hm : m ≤ c.length) (hpos : 0 < lastHonestBefore c m),
      (c[lastHonestBefore c m - 1]'(by have := lastHonestBefore_le c m; omega)).honest = true
  | 0, _, hpos => nomatch hpos
  | k + 1, hm, hpos => by
    have hk : k < c.length := by omega
    simp only [lastHonestBefore, hk, ↓reduceDIte] at hpos ⊢
    if hhon : c[k].honest = true then
      simp only [hhon, ↓reduceIte]
      exact hhon
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      exact lastHonestBefore_honest c k (by omega) hpos

private theorem lastHonestBefore_adv (c : TreeChain) :
    ∀ (m : Nat) (hm : m ≤ c.length) (j : Nat),
      lastHonestBefore c m ≤ j → (hj : j < m) → (c[j]'(by omega)).honest = false
  | 0, _, _, _, hj => nomatch hj
  | k + 1, hm, j, hge, hj => by
    have hk : k < c.length := by omega
    simp only [lastHonestBefore, hk, ↓reduceDIte] at hge
    if hhon : c[k].honest = true then
      simp only [hhon, ↓reduceIte] at hge
      omega
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hge
      if hjk : j < k then
        exact lastHonestBefore_adv c k (by omega) j hge hjk
      else
        have hjeq : j = k := by omega
        subst hjeq
        exact Bool.eq_false_iff.mpr hhon

private def firstHonestGo (c : TreeChain) : Nat → Nat → Nat
  | 0, _ => c.length
  | f + 1, idx =>
    if h : idx < c.length then
      if c[idx].honest then idx else firstHonestGo c f (idx + 1)
    else
      c.length

private def firstHonestFrom (c : TreeChain) (start : Nat) : Nat :=
  firstHonestGo c (c.length - start) start

private theorem firstHonestGo_bounds (c : TreeChain) :
    ∀ (fuel idx : Nat), idx + fuel = c.length →
      idx ≤ firstHonestGo c fuel idx ∧ firstHonestGo c fuel idx ≤ c.length
  | 0, idx, hsum => by simp [firstHonestGo]; omega
  | f + 1, idx, hsum => by
    have hlt : idx < c.length := by omega
    simp only [firstHonestGo, hlt, ↓reduceDIte]
    cases c[idx].honest
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2⟩ := firstHonestGo_bounds c f (idx + 1) (by omega)
      exact ⟨by omega, h2⟩
    · simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, Nat.le_of_lt hlt⟩

private theorem firstHonestGo_adv (c : TreeChain) :
    ∀ (fuel idx : Nat) (hsum : idx + fuel = c.length) (j : Nat),
      idx ≤ j → (hlt : j < firstHonestGo c fuel idx) →
      (c[j]'(by have := (firstHonestGo_bounds c fuel idx hsum).2; omega)).honest = false
  | 0, idx, hsum, j, hge, hlt => by simp [firstHonestGo] at hlt; omega
  | f + 1, idx, hsum, j, hge, hlt => by
    have hi : idx < c.length := by omega
    simp only [firstHonestGo, hi, ↓reduceDIte] at hlt
    if hhon : c[idx].honest = true then
      simp only [hhon, ↓reduceIte] at hlt; omega
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hlt
      if hji : j = idx then
        subst hji; exact Bool.eq_false_iff.mpr hhon
      else
        exact firstHonestGo_adv c f (idx + 1) (by omega) j (by omega) hlt

private theorem firstHonestGo_honest (c : TreeChain) :
    ∀ (fuel idx : Nat) (_hsum : idx + fuel = c.length)
      (hres : firstHonestGo c fuel idx < c.length),
      (c[firstHonestGo c fuel idx]'hres).honest = true
  | 0, idx, _, hres => by simp [firstHonestGo] at hres
  | f + 1, idx, hsum, hres => by
    have hi : idx < c.length := by have := hsum; omega
    simp only [firstHonestGo, hi, ↓reduceDIte] at hres ⊢
    if hhon : c[idx].honest = true then
      simp [hhon]
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      exact firstHonestGo_honest c f (idx + 1) (by omega) hres

/-! ## §6. Theorem 2: `typical_implies_chainQuality` -/

theorem typical_implies_chainQuality (E : DeltaTreeExec) (minWindow minConv minHonest : Nat)
    (hpos : 0 < minHonest)
    (htyp : E.TypicalExecution minWindow minConv (minHonest + 2))
    {sliceLen : Nat} (hslice : minWindow ≤ sliceLen) :
    E.ChainQuality sliceLen minHonest := by
  refine ⟨hpos, fun r p i hi => ?_⟩
  obtain ⟨lh, hlh_eq⟩ : ∃ lh, lh = lastHonestBefore (E.chain r p) i := ⟨_, rfl⟩
  have hlh_le : lh ≤ i := hlh_eq ▸ lastHonestBefore_le (E.chain r p) i
  have hlh_hon : ∀ (h0 : 0 < lh), ((E.chain r p)[lh - 1]'(by omega)).honest = true := by
    intro h0; subst hlh_eq; exact lastHonestBefore_honest (E.chain r p) i (by omega) h0
  have hlh_adv : ∀ j, lh ≤ j → (hj : j < i) → ((E.chain r p)[j]'(by omega)).honest = false := by
    intro j hj1 hj2; subst hlh_eq; exact lastHonestBefore_adv (E.chain r p) i (by omega) j hj1 hj2
  obtain ⟨rh, hrh_eq⟩ : ∃ rh, rh = firstHonestFrom (E.chain r p) (i + sliceLen) := ⟨_, rfl⟩
  have hrh_bds := firstHonestGo_bounds (E.chain r p) ((E.chain r p).length - (i + sliceLen)) (i + sliceLen) (by omega)
  have hrh_ge : i + sliceLen ≤ rh := by rw [hrh_eq, firstHonestFrom]; exact hrh_bds.1
  have hrh_le : rh ≤ (E.chain r p).length := by rw [hrh_eq, firstHonestFrom]; exact hrh_bds.2
  have hrh_adv : ∀ j, i + sliceLen ≤ j → (hj : j < rh) → ((E.chain r p)[j]'(by omega)).honest = false := by
    intro j hj1 hj2; rw [hrh_eq, firstHonestFrom] at hj2
    exact firstHonestGo_adv (E.chain r p) _ _ (by omega) j hj1 hj2
  have hrh_hon : ∀ (hr : rh < (E.chain r p).length), ((E.chain r p)[rh]'hr).honest = true := by
    intro hr; subst hrh_eq; exact firstHonestGo_honest (E.chain r p) _ _ (by omega) hr
  obtain ⟨th, hth_eq⟩ : ∃ th, th = (if h0 : 0 < lh then ((E.chain r p)[lh - 1]'(by omega)).minedRound else 0) :=
    ⟨_, rfl⟩
  obtain ⟨tend, htend_eq⟩ : ∃ tend, tend = (if hr : rh < (E.chain r p).length then ((E.chain r p)[rh]'hr).minedRound else r) :=
    ⟨_, rfl⟩
  if hL0 : rh - lh = 0 then
    have hzero : E.convCount 1 0 = 0 := rfl
    have hdom0 := htyp.conv_dom 1 0 (Nat.le_refl 1) (by omega)
    omega
  else
    have hlh_lt_rh : lh < rh := by omega
    have hround_lo : ∀ j, lh ≤ j → (hj : j < rh) → th + 1 ≤ ((E.chain r p)[j]'(by omega)).minedRound := by
      intro j hj1 hj2
      if h0 : 0 < lh then
        have hmono := chain_round_mono E r p (i := lh - 1) (j := j) (by omega) (by omega)
        rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
      else
        have hb := E.chain_origin r p ((E.chain r p)[j]'(by omega)) (List.getElem_mem _)
        rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
    have hround_hi : ∀ j, lh ≤ j → (hj : j < rh) → ((E.chain r p)[j]'(by omega)).minedRound < tend := by
      intro j hj1 hj2
      if hr : rh < (E.chain r p).length then
        have hmono := chain_round_mono E r p (i := j) (j := rh) hj2 hr
        rw [htend_eq]; simp only [hr, ↓reduceDIte]; omega
      else
        have hb := E.chain_origin r p ((E.chain r p)[j]'(by omega)) (List.getElem_mem _)
        rw [htend_eq]; simp only [hr, ↓reduceDIte]; exact hb.2.1
    have hwlen_ge_L : rh - lh ≤ (tend - 1) - th := by
      have hfirst := hround_lo lh (Nat.le_refl lh) hlh_lt_rh
      have hfirst_hi := hround_hi lh (Nat.le_refl lh) hlh_lt_rh
      if h1 : rh - lh = 1 then
        omega
      else
        have hlast_hi := hround_hi (rh - 1) (by omega) (by omega)
        have hspan := chain_round_mono E r p (i := lh) (j := rh - 1) (by omega) (by omega)
        omega
    have hwlen_min : minWindow ≤ (tend - 1) - th := by omega
    -- Partition `windowRounds lh (rh - lh)` into honest vs adversarial indices:
    let honPred (j : Nat) : Bool := if hj : j < (E.chain r p).length then (E.chain r p)[j].honest else false
    have hsp_idx := filter_split_count (windowRounds lh (rh - lh)) honPred
    have hw_len : (windowRounds lh (rh - lh)).length = rh - lh := by simp [windowRounds]
    -- Step A: Honest indices in `[lh, rh)` inject into `(((E.chain r p).drop i).take sliceLen).filter (·.honest)`:
    have hhon_le_slice :
        ((windowRounds lh (rh - lh)).filter honPred).length ≤
          (((E.chain r p).drop i).take sliceLen).countP (·.honest) := by
      rw [List.countP_eq_length_filter]
      apply length_le_of_inj_mem (nodup_filter honPred (windowRounds_nodup lh (rh - lh)))
        (f := fun j => if hj : j < (E.chain r p).length then (E.chain r p)[j] else default)
      · intro j1 hj1 j2 hj2 hfeq
        have ⟨_, h1b⟩ := mem_windowRounds.mp (List.mem_filter.mp hj1).1
        have ⟨_, h2b⟩ := mem_windowRounds.mp (List.mem_filter.mp hj2).1
        have hj1_lt : j1 < (E.chain r p).length := by omega
        have hj2_lt : j2 < (E.chain r p).length := by omega
        simp only [hj1_lt, hj2_lt, ↓reduceDIte] at hfeq
        have hh1 := E.chain_heights r p j1 hj1_lt
        have hh2 := E.chain_heights r p j2 hj2_lt
        rw [hfeq] at hh1; omega
      · intro j hj
        obtain ⟨hw, hh⟩ := List.mem_filter.mp hj
        have ⟨hj_lo, hj_hi⟩ := mem_windowRounds.mp hw
        have hj_lt : j < (E.chain r p).length := by omega
        simp only [honPred, hj_lt, ↓reduceDIte] at hh ⊢
        have hge : i ≤ j := by
          if hlt : j < i then
            have := hlh_adv j hj_lo hlt; rw [this] at hh; cases hh
          else omega
        have hlt_end : j < i + sliceLen := by
          if hge' : i + sliceLen ≤ j then
            have := hrh_adv j hge' (by omega); rw [this] at hh; cases hh
          else omega
        refine List.mem_filter.mpr ⟨?_, hh⟩
        have hslice_eq :
            (((E.chain r p).drop i).take sliceLen)[j - i]'(by
              simp [List.length_take, List.length_drop]; omega) =
            (E.chain r p)[j] := by
          have hij : i + (j - i) = j := by omega
          simp [hij]
        rw [← hslice_eq]
        exact List.getElem_mem _
    -- Step B: Adversarial indices in `[lh, rh)` inject into `E.advBlocksIn (th + 1) ((tend - 1) - th)`:
    have hadv_le :
        ((windowRounds lh (rh - lh)).filter (!honPred ·)).length ≤
          E.advCount (th + 1) ((tend - 1) - th) := by
      unfold advCount
      apply length_le_of_inj_mem (nodup_filter (!honPred ·) (windowRounds_nodup lh (rh - lh)))
        (f := fun j => if hj : j < (E.chain r p).length then (E.chain r p)[j] else default)
      · intro j1 hj1 j2 hj2 hfeq
        have ⟨_, h1b⟩ := mem_windowRounds.mp (List.mem_filter.mp hj1).1
        have ⟨_, h2b⟩ := mem_windowRounds.mp (List.mem_filter.mp hj2).1
        have hj1_lt : j1 < (E.chain r p).length := by omega
        have hj2_lt : j2 < (E.chain r p).length := by omega
        simp only [hj1_lt, hj2_lt, ↓reduceDIte] at hfeq
        have hh1 := E.chain_heights r p j1 hj1_lt
        have hh2 := E.chain_heights r p j2 hj2_lt
        rw [hfeq] at hh1; omega
      · intro j hj
        obtain ⟨hw, hadv⟩ := List.mem_filter.mp hj
        have ⟨hj_lo, hj_hi⟩ := mem_windowRounds.mp hw
        have hj_lt : j < (E.chain r p).length := by omega
        simp only [honPred, hj_lt, ↓reduceDIte] at hadv ⊢
        have hlo := hround_lo j hj_lo (by omega)
        have hhi := hround_hi j hj_lo (by omega)
        have horig := E.chain_origin r p (E.chain r p)[j] (List.getElem_mem _)
        exact List.mem_flatMap.mpr ⟨(E.chain r p)[j].minedRound,
          mem_windowRounds.mpr ⟨hlo, by omega⟩, List.mem_filter.mpr ⟨horig.2.2, hadv⟩⟩
    -- Step C: `E.convCount (th + 1) ((tend - 1) - th) ≤ (rh - lh) + 2`:
    have hconv_ub : E.convCount (th + 1) ((tend - 1) - th) ≤ (rh - lh) + 2 := by
      let pLeft (t : Nat) : Bool := decide (t < th + E.delta)
      let pRight (t : Nat) : Bool := decide (tend - E.delta < t)
      have hsp1 := filter_split_count (E.convRoundsIn (th + 1) ((tend - 1) - th)) pLeft
      have hsp2 := filter_split_count
        ((E.convRoundsIn (th + 1) ((tend - 1) - th)).filter (!pLeft ·)) pRight
      have hleft_le : ((E.convRoundsIn (th + 1) ((tend - 1) - th)).filter pLeft).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E (th + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem (nodup_filter _ (convRoundsIn_nodup E _ _)) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨ht_all, ht_lt⟩ := List.mem_filter.mp ht
          obtain ⟨ht_w, htc⟩ := List.mem_filter.mp ht_all
          have ⟨ht1, _⟩ := mem_windowRounds.mp ht_w
          have hlt' : t < th + E.delta := of_decide_eq_true ht_lt
          exact List.mem_filter.mpr ⟨mem_windowRounds.mpr ⟨ht1, by have := E.delta_pos; omega⟩, htc⟩
      have hright_le :
          (((E.convRoundsIn (th + 1) ((tend - 1) - th)).filter (!pLeft ·)).filter pRight).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E (tend - E.delta + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem
          (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _))) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨ht_rem, ht_gt⟩ := List.mem_filter.mp ht
          obtain ⟨ht_all, _⟩ := List.mem_filter.mp ht_rem
          obtain ⟨ht_w, htc⟩ := List.mem_filter.mp ht_all
          have ⟨ht1, ht2⟩ := mem_windowRounds.mp ht_w
          have hgt' : tend - E.delta < t := of_decide_eq_true ht_gt
          have hdel_pos := E.delta_pos
          exact List.mem_filter.mpr ⟨mem_windowRounds.mpr ⟨by omega, by omega⟩, htc⟩
      have hmid_le :
          (((E.convRoundsIn (th + 1) ((tend - 1) - th)).filter (!pLeft ·)).filter (!pRight ·)).length ≤
            (windowRounds lh (rh - lh)).length := by
        apply length_le_of_inj_mem
          (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _)))
          (f := fun rStar => (E.convBlock rStar).height - 1)
        · intro r1 hr1 r2 hr2 hfeq
          have hc1 := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr1).1).1).2
          have hc2 := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr2).1).1).2
          have hb1 := List.mem_filter.mp (convBlock_mem hc1)
          have hb2 := List.mem_filter.mp (convBlock_mem hc2)
          obtain ⟨_, _, hh1, _⟩ := E.honest_parent r1 _ hb1.1 (by simpa using hb1.2)
          obtain ⟨_, _, hh2, _⟩ := E.honest_parent r2 _ hb2.1 (by simpa using hb2.2)
          if hlt : r1 < r2 then
            have := convBlock_height_strict_mono hc1 hc2 hlt; omega
          else if hgt : r2 < r1 then
            have := convBlock_height_strict_mono hc2 hc1 hgt; omega
          else omega
        · intro rStar hrStar
          obtain ⟨hr_rem, hr_hi_b⟩ := List.mem_filter.mp hrStar
          obtain ⟨hr_all, hr_lo_b⟩ := List.mem_filter.mp hr_rem
          obtain ⟨hr_w, hrc⟩ := List.mem_filter.mp hr_all
          have ⟨_, ht_end⟩ := mem_windowRounds.mp hr_w
          have hr_ge : th + E.delta ≤ rStar := by
            dsimp only [pLeft] at hr_lo_b
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr_lo_b
            omega
          have hr_le : rStar + E.delta ≤ tend := by
            dsimp only [pRight] at hr_hi_b
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr_hi_b
            have ⟨ht1, _⟩ := mem_windowRounds.mp hr_w
            omega
          have hb := List.mem_filter.mp (convBlock_mem hrc)
          obtain ⟨_, miner, hh, _⟩ := E.honest_parent rStar _ hb.1 (by simpa using hb.2)
          have hlo_h : lh + 1 ≤ (E.convBlock rStar).height := by
            if h0 : 0 < lh then
              have hb_lh_orig := E.chain_origin r p ((E.chain r p)[lh - 1]'(by omega)) (List.getElem_mem _)
              have hb_lh_hon := hlh_hon h0
              have hb_lh_ht := E.chain_heights r p (lh - 1) (by omega)
              have hth_val : th = ((E.chain r p)[lh - 1]'(by omega)).minedRound := by
                rw [hth_eq]; simp [h0]
              have hmem_th : (E.chain r p)[lh - 1]'(by omega) ∈ E.minedAt th := by
                rw [hth_val]; exact hb_lh_orig.2.2
              have hdel := E.honest_block_delivery th ((E.chain r p)[lh - 1]'(by omega))
                hmem_th hb_lh_hon rStar miner hr_ge
              omega
            else omega
          have hhi_h : (E.convBlock rStar).height ≤ rh := by
            if hr : rh < (E.chain r p).length then
              have hb_rh_orig := E.chain_origin r p ((E.chain r p)[rh]'hr) (List.getElem_mem _)
              have hb_rh_hon := hrh_hon hr
              have hb_rh_ht := E.chain_heights r p rh hr
              obtain ⟨_, miner_end, hrh_m, _⟩ :=
                E.honest_parent ((E.chain r p)[rh]'hr).minedRound ((E.chain r p)[rh]'hr)
                  hb_rh_orig.2.2 hb_rh_hon
              have htend_val : tend = ((E.chain r p)[rh]'hr).minedRound := by
                rw [htend_eq]; simp [hr]
              have hdel := E.honest_block_delivery rStar (E.convBlock rStar) hb.1
                (by simpa using hb.2) tend miner_end hr_le
              rw [← htend_val] at hrh_m
              omega
            else
              have htend_val : tend = r := by rw [htend_eq]; simp [hr]
              have hdel := E.honest_block_delivery rStar (E.convBlock rStar) hb.1
                (by simpa using hb.2) r p (htend_val ▸ hr_le)
              omega
          exact mem_windowRounds.mpr ⟨by omega, by omega⟩
      unfold convCount
      omega
    have hdom := htyp.conv_dom (th + 1) ((tend - 1) - th) (by omega) hwlen_min
    omega

/-! ## §7. Theorem 3: `typical_implies_commonPrefix` -/

theorem typical_implies_commonPrefix (E : DeltaTreeExec) (minWindow minConv : Nat)
    (htyp : E.TypicalExecution minWindow minConv 4)
    {k : Nat} (hk : minWindow ≤ k) :
    E.CommonPrefix k := by
  intro r1 r2 p1 p2 hr12
  suffices hstrong : ∀ d : Nat, ∀ q : E.Party, pruneLast k (E.chain r1 p1) <+: E.chain (r1 + d) q by
    have hd : r2 = r1 + (r2 - r1) := by omega
    rw [hd]
    exact hstrong (r2 - r1) p2
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p2
    if hpfx : pruneLast k (E.chain r1 p1) <+: E.chain (r1 + d) p2 then
      exact hpfx
    else
      exfalso
      have hc1_gt_k : k < (E.chain r1 p1).length := by
        if hle : (E.chain r1 p1).length ≤ k then
          have hemp : pruneLast k (E.chain r1 p1) = [] := by simp [pruneLast]; omega
          exact absurd (hemp ▸ List.nil_prefix) hpfx
        else omega
      obtain ⟨l0, hl0_eq⟩ : ∃ l0, l0 = lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) := ⟨_, rfl⟩
      have hl0_lt : l0 < (E.chain r1 p1).length - k := by
        have hiff := take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2)
          ((E.chain r1 p1).length - k) (by omega)
        if hge : (E.chain r1 p1).length - k ≤ l0 then
          exact absurd (hiff.mpr (hl0_eq ▸ hge)) hpfx
        else omega
      have hdiverge : ∀ j, l0 ≤ j →
          (hj1 : j < (E.chain r1 p1).length) → (hj2 : j < (E.chain (r1 + d) p2).length) →
          (E.chain r1 p1)[j] ≠ (E.chain (r1 + d) p2)[j] := by
        intro j hjl hj1 hj2 heq
        have hanc := E.tree_ancestry r1 p1 (r1 + d) p2 j hj1 hj2 heq
        have hp_take : (E.chain r1 p1).take (j + 1) <+: E.chain (r1 + d) p2 := by
          rw [hanc]; exact List.take_prefix (j + 1) _
        have hle_l0 := (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2)
          (j + 1) (by omega)).mp hp_take
        rw [← hl0_eq] at hle_l0; omega
      obtain ⟨lh, hlh_eq⟩ : ∃ lh, lh = lastHonestBefore (E.chain r1 p1) l0 := ⟨_, rfl⟩
      have hlh_le : lh ≤ l0 := hlh_eq ▸ lastHonestBefore_le (E.chain r1 p1) l0
      have hlh_hon : ∀ (h0 : 0 < lh), ((E.chain r1 p1)[lh - 1]'(by omega)).honest = true := by
        intro h0; subst hlh_eq; exact lastHonestBefore_honest (E.chain r1 p1) l0 (by omega) h0
      have hlh_adv : ∀ j, lh ≤ j → (hj : j < l0) → ((E.chain r1 p1)[j]'(by omega)).honest = false := by
        intro j hj1 hj2; subst hlh_eq; exact lastHonestBefore_adv (E.chain r1 p1) l0 (by omega) j hj1 hj2
      have hidx_lh (h0 : 0 < lh) : lh - 1 < (E.chain r1 p1).length := by omega
      have hl0_le_c2 : l0 ≤ (E.chain (r1 + d) p2).length := by
        have hp_l0 : (E.chain r1 p1).take l0 <+: E.chain (r1 + d) p2 :=
          (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) l0 (by omega)).mpr
            (Nat.le_of_eq hl0_eq)
        have := List.IsPrefix.length_le hp_l0
        rw [List.length_take_of_le (by omega)] at this; exact this
      have hc1_eq_c2_lt_l0 : ∀ j, (hj : j < l0) →
          (E.chain r1 p1)[j]'(by omega) = (E.chain (r1 + d) p2)[j]'(by omega) := by
        intro j hj
        have hp_l0 : (E.chain r1 p1).take l0 <+: E.chain (r1 + d) p2 :=
          (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) l0 (by omega)).mpr
            (Nat.le_of_eq hl0_eq)
        rcases hp_l0 with ⟨suf, hsuf⟩
        have hlen_t : ((E.chain r1 p1).take l0).length = l0 := List.length_take_of_le (by omega)
        have hg1 : ((E.chain r1 p1).take l0)[j]'(by omega) = (E.chain r1 p1)[j]'(by omega) :=
          List.getElem_take
        have hg2 : ((E.chain r1 p1).take l0 ++ suf)[j]'(by rw [List.length_append, hlen_t]; omega) =
            ((E.chain r1 p1).take l0)[j]'(by omega) := List.getElem_append_left (by omega)
        simpa [hsuf, hg1] using hg2.symm
      obtain ⟨th, hth_eq⟩ : ∃ th, th = (if h0 : 0 < lh then ((E.chain r1 p1)[lh - 1]'(hidx_lh h0)).minedRound else 0) :=
        ⟨_, rfl⟩
      have hr1_span : k + 1 ≤ (r1 - 1) - th ∧ th + 1 < r1 := by
        have hfirst : th + 1 ≤ ((E.chain r1 p1)[lh]'(by omega)).minedRound := by
          if h0 : 0 < lh then
            have hm := chain_round_mono E r1 p1 (i := lh - 1) (j := lh) (by omega) (by omega)
            rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
          else
            have ho := E.chain_origin r1 p1 ((E.chain r1 p1)[lh]'(by omega)) (List.getElem_mem _)
            rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
        have hfirst_orig := E.chain_origin r1 p1 ((E.chain r1 p1)[lh]'(by omega)) (List.getElem_mem _)
        have hlast_orig := E.chain_origin r1 p1
          ((E.chain r1 p1)[(E.chain r1 p1).length - 1]'(by omega)) (List.getElem_mem _)
        if hk0 : lh = (E.chain r1 p1).length - 1 then
          omega
        else
          have hmono := chain_round_mono E r1 p1 (i := lh) (j := (E.chain r1 p1).length - 1)
            (by omega) (by omega)
          omega
      have hwlen_min : minWindow ≤ ((r1 + d) - 1) - th := by omega
      have hc1_rounds : ∀ j, lh ≤ j → (hj : j < (E.chain r1 p1).length) →
          th + 1 ≤ (E.chain r1 p1)[j].minedRound ∧ (E.chain r1 p1)[j].minedRound < r1 + d := by
        intro j _ hj
        have ho := E.chain_origin r1 p1 (E.chain r1 p1)[j] (List.getElem_mem _)
        refine ⟨?_, by omega⟩
        if h0 : 0 < lh then
          have hm := chain_round_mono E r1 p1 (i := lh - 1) (j := j) (by omega) hj
          rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
        else
          rw [hth_eq]; simp only [h0, ↓reduceDIte]; exact ho.1
      have hc2_rounds : ∀ j, lh ≤ j → (hj : j < (E.chain (r1 + d) p2).length) →
          th + 1 ≤ (E.chain (r1 + d) p2)[j].minedRound ∧ (E.chain (r1 + d) p2)[j].minedRound < r1 + d := by
        intro j _ hj
        have ho := E.chain_origin (r1 + d) p2 (E.chain (r1 + d) p2)[j] (List.getElem_mem _)
        refine ⟨?_, ho.2.1⟩
        if h0 : 0 < lh then
          have hlh_lt_l0 : lh - 1 < l0 := by omega
          have heq_lh := hc1_eq_c2_lt_l0 (lh - 1) hlh_lt_l0
          have hm := chain_round_mono E (r1 + d) p2 (i := lh - 1) (j := j) (by omega) hj
          rw [hth_eq]; simp only [h0, ↓reduceDIte, heq_lh]; omega
        else
          rw [hth_eq]; simp only [h0, ↓reduceDIte]; exact ho.1
      let cap1Pred (t : Nat) : Bool := decide (t < th + E.delta)
      let cap2Pred (t : Nat) : Bool := decide ((r1 + d) - E.delta < t)
      let cap3Pred (t : Nat) : Bool := decide (r1 - E.delta < t ∧ t < r1)
      let wlen := ((r1 + d) - 1) - th
      have hsp1 := filter_split_count (E.convRoundsIn (th + 1) wlen) cap1Pred
      have hsp2 := filter_split_count ((E.convRoundsIn (th + 1) wlen).filter (!cap1Pred ·)) cap2Pred
      have hsp3 := filter_split_count
        (((E.convRoundsIn (th + 1) wlen).filter (!cap1Pred ·)).filter (!cap2Pred ·)) cap3Pred
      have hcap1_le : ((E.convRoundsIn (th + 1) wlen).filter cap1Pred).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E (th + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem (nodup_filter _ (convRoundsIn_nodup E _ _)) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨hta, htp⟩ := List.mem_filter.mp ht
          obtain ⟨htw, htc⟩ := List.mem_filter.mp hta
          have ⟨ht1, _⟩ := mem_windowRounds.mp htw
          have hlt : t < th + E.delta := of_decide_eq_true htp
          exact List.mem_filter.mpr ⟨mem_windowRounds.mpr ⟨ht1, by have := E.delta_pos; omega⟩, htc⟩
      have hcap2_le :
          (((E.convRoundsIn (th + 1) wlen).filter (!cap1Pred ·)).filter cap2Pred).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E ((r1 + d) - E.delta + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem
          (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _))) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨htr1, htp⟩ := List.mem_filter.mp ht
          obtain ⟨hta, _⟩ := List.mem_filter.mp htr1
          obtain ⟨htw, htc⟩ := List.mem_filter.mp hta
          have ⟨ht1, ht2⟩ := mem_windowRounds.mp htw
          have hgt : (r1 + d) - E.delta < t := of_decide_eq_true htp
          have hdel_pos := E.delta_pos
          exact List.mem_filter.mpr ⟨mem_windowRounds.mpr ⟨by omega, by dsimp only [wlen] at ht2; omega⟩, htc⟩
      have hcap3_le :
          ((((E.convRoundsIn (th + 1) wlen).filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter cap3Pred).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E (r1 - E.delta + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem
          (nodup_filter _ (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _)))) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨htr2, htp⟩ := List.mem_filter.mp ht
          obtain ⟨htr1, _⟩ := List.mem_filter.mp htr2
          obtain ⟨hta, _⟩ := List.mem_filter.mp htr1
          obtain ⟨_, htc⟩ := List.mem_filter.mp hta
          have hbd : r1 - E.delta < t ∧ t < r1 := of_decide_eq_true htp
          have hdel_pos := E.delta_pos
          exact List.mem_filter.mpr ⟨mem_windowRounds.mpr ⟨by omega, by omega⟩, htc⟩
      let pickAdv (rStar : Nat) : TreeBlock :=
        if (E.convBlock rStar).height - 1 < l0 then
          if hj1 : (E.convBlock rStar).height - 1 < (E.chain r1 p1).length then
            (E.chain r1 p1)[(E.convBlock rStar).height - 1]
          else default
        else if rStar + E.delta ≤ r1 then
          if hj1 : (E.convBlock rStar).height - 1 < (E.chain r1 p1).length then
            if !((E.chain r1 p1)[(E.convBlock rStar).height - 1]).honest then
              (E.chain r1 p1)[(E.convBlock rStar).height - 1]
            else if hj2 : (E.convBlock rStar).height - 1 < (E.chain (r1 + d) p2).length then
              (E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]
            else default
          else default
        else
          if hj2 : (E.convBlock rStar).height - 1 < (E.chain (r1 + d) p2).length then
            (E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]
          else default
      have hcore_spec : ∀ rStar ∈
          ((((E.convRoundsIn (th + 1) wlen).filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter (!cap3Pred ·)),
          (pickAdv rStar).height = (E.convBlock rStar).height ∧
          pickAdv rStar ∈ E.advBlocksIn (th + 1) wlen := by
        intro rStar hrStar
        obtain ⟨hr2, hnc3⟩ := List.mem_filter.mp hrStar
        obtain ⟨hr1, hnc2⟩ := List.mem_filter.mp hr2
        obtain ⟨hra, hnc1⟩ := List.mem_filter.mp hr1
        obtain ⟨hrw, hrc⟩ := List.mem_filter.mp hra
        have ⟨hr_lo_w, hr_hi_w⟩ := mem_windowRounds.mp hrw
        dsimp only [wlen] at hr_hi_w
        have hr_ge : th + E.delta ≤ rStar := by
          dsimp only [cap1Pred] at hnc1
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnc1
          omega
        have hr_le : rStar + E.delta ≤ r1 + d := by
          dsimp only [cap2Pred] at hnc2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnc2
          omega
        have hr_seam : rStar + E.delta ≤ r1 ∨ r1 ≤ rStar := by
          dsimp only [cap3Pred] at hnc3
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnc3
          omega
        have hb := List.mem_filter.mp (convBlock_mem hrc)
        obtain ⟨_, miner, hh_m, hparent_pfx⟩ :=
          E.honest_parent rStar (E.convBlock rStar) hb.1 (by simpa using hb.2)
        have hj_ge_lh : lh ≤ (E.convBlock rStar).height - 1 := by
          if h0 : 0 < lh then
            let blkLh := (E.chain r1 p1)[lh - 1]'(hidx_lh h0)
            have hb_lh_orig := E.chain_origin r1 p1 blkLh (List.getElem_mem _)
            have hb_lh_hon : blkLh.honest = true := hlh_hon h0
            have hb_lh_ht : blkLh.height = (lh - 1) + 1 := E.chain_heights r1 p1 (lh - 1) (hidx_lh h0)
            have hth_val : th = blkLh.minedRound := by
              simp [hth_eq, h0, blkLh]
            have hmem_th : blkLh ∈ E.minedAt th :=
              Eq.mp (congrArg (fun m => blkLh ∈ E.minedAt m) hth_val.symm) hb_lh_orig.2.2
            have hdel := E.honest_block_delivery th blkLh hmem_th hb_lh_hon rStar miner hr_ge
            omega
          else omega
        have hj_lt_c2 : (E.convBlock rStar).height - 1 < (E.chain (r1 + d) p2).length := by
          have hdel := E.honest_block_delivery rStar (E.convBlock rStar) hb.1
            (by simpa using hb.2) (r1 + d) p2 hr_le
          omega
        have mk_adv_c1 (hj1 : (E.convBlock rStar).height - 1 < (E.chain r1 p1).length)
            (hadv : ((E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1).honest = false) :
            ((E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1).height = (E.convBlock rStar).height ∧
            (E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1 ∈ E.advBlocksIn (th + 1) wlen := by
          have hht := E.chain_heights r1 p1 ((E.convBlock rStar).height - 1) hj1
          have ho := E.chain_origin r1 p1 ((E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1) (List.getElem_mem _)
          have ⟨hlo_r, hhi_r⟩ := hc1_rounds ((E.convBlock rStar).height - 1) hj_ge_lh hj1
          refine ⟨by omega, List.mem_flatMap.mpr ⟨((E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1).minedRound, ?_, ?_⟩⟩
          · exact mem_windowRounds.mpr ⟨hlo_r, by dsimp only [wlen]; omega⟩
          · exact List.mem_filter.mpr ⟨ho.2.2, by simp [hadv]⟩
        have mk_adv_c2 (hadv : ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2).honest = false) :
            ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2).height = (E.convBlock rStar).height ∧
            (E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2 ∈ E.advBlocksIn (th + 1) wlen := by
          have hht := E.chain_heights (r1 + d) p2 ((E.convBlock rStar).height - 1) hj_lt_c2
          have ho := E.chain_origin (r1 + d) p2 ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2) (List.getElem_mem _)
          have ⟨hlo_r, hhi_r⟩ := hc2_rounds ((E.convBlock rStar).height - 1) hj_ge_lh hj_lt_c2
          refine ⟨by omega, List.mem_flatMap.mpr ⟨((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2).minedRound, ?_, ?_⟩⟩
          · exact mem_windowRounds.mpr ⟨hlo_r, by dsimp only [wlen]; omega⟩
          · exact List.mem_filter.mpr ⟨ho.2.2, by simp [hadv]⟩
        dsimp only [pickAdv]
        if hjl0 : (E.convBlock rStar).height - 1 < l0 then
          have hj1 : (E.convBlock rStar).height - 1 < (E.chain r1 p1).length := by omega
          simp only [hjl0, hj1, ↓reduceIte, ↓reduceDIte]
          exact mk_adv_c1 hj1 (hlh_adv _ hj_ge_lh hjl0)
        else
          simp only [hjl0, ↓reduceIte]
          if hr_le_r1 : rStar + E.delta ≤ r1 then
            have hj1 : (E.convBlock rStar).height - 1 < (E.chain r1 p1).length := by
              have hdel := E.honest_block_delivery rStar (E.convBlock rStar) hb.1
                (by simpa using hb.2) r1 p1 hr_le_r1
              omega
            simp only [hr_le_r1, hj1, ↓reduceIte, ↓reduceDIte]
            cases hc1h : ((E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1).honest
            · simp only [Bool.not_false, ↓reduceIte]
              exact mk_adv_c1 hj1 hc1h
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hj_lt_c2, ↓reduceDIte]
              have ho1 := E.chain_origin r1 p1 ((E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1) (List.getElem_mem _)
              have hht1 := E.chain_heights r1 p1 ((E.convBlock rStar).height - 1) hj1
              have hc1_eq_cb : (E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1 = E.convBlock rStar :=
                convBlock_unique_honest_height hrc ho1.2.2 hc1h (by omega)
              have hc2_ne_c1 : (E.chain r1 p1)[(E.convBlock rStar).height - 1]'hj1 ≠
                  (E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2 :=
                hdiverge ((E.convBlock rStar).height - 1) (by omega) hj1 hj_lt_c2
              cases hc2h : ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2).honest
              · exact mk_adv_c2 hc2h
              · have ho2 := E.chain_origin (r1 + d) p2 ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2) (List.getElem_mem _)
                have hht2 := E.chain_heights (r1 + d) p2 ((E.convBlock rStar).height - 1) hj_lt_c2
                have hc2_eq_cb : (E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2 = E.convBlock rStar :=
                  convBlock_unique_honest_height hrc ho2.2.2 hc2h (by omega)
                exact absurd (hc1_eq_cb.trans hc2_eq_cb.symm) hc2_ne_c1
          else
            simp only [hr_le_r1, ↓reduceIte, hj_lt_c2, ↓reduceDIte]
            have hr_ge_r1 : r1 ≤ rStar := by omega
            have hd' : rStar - r1 < d := by have := E.delta_pos; omega
            have hrStar_eq : rStar = r1 + (rStar - r1) := by omega
            have hpfx_miner : pruneLast k (E.chain r1 p1) <+: E.chain rStar miner := by
              rw [hrStar_eq]
              exact ih (rStar - r1) hd' miner
            cases hc2h : ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2).honest
            · exact mk_adv_c2 hc2h
            · exfalso
              have ho2 := E.chain_origin (r1 + d) p2 ((E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2) (List.getElem_mem _)
              have hht2 := E.chain_heights (r1 + d) p2 ((E.convBlock rStar).height - 1) hj_lt_c2
              have hc2_eq_cb : (E.chain (r1 + d) p2)[(E.convBlock rStar).height - 1]'hj_lt_c2 = E.convBlock rStar :=
                convBlock_unique_honest_height hrc ho2.2.2 hc2h (by omega)
              have hcb_mem_c2 : E.convBlock rStar ∈ E.chain (r1 + d) p2 :=
                hc2_eq_cb ▸ List.getElem_mem hj_lt_c2
              have hminer_pfx_c2 : E.chain rStar miner <+: E.chain (r1 + d) p2 :=
                hparent_pfx (r1 + d) p2 hcb_mem_c2
              exact hpfx (hpfx_miner.trans hminer_pfx_c2)
      have hcore_le :
          ((((E.convRoundsIn (th + 1) wlen).filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter (!cap3Pred ·)).length ≤
            E.advCount (th + 1) wlen := by
        unfold advCount
        apply length_le_of_inj_mem
          (nodup_filter _ (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _))))
          (f := pickAdv)
        · intro x1 hx1 x2 hx2 hfeq
          have ⟨hh1, _⟩ := hcore_spec x1 hx1
          have ⟨hh2, _⟩ := hcore_spec x2 hx2
          have hheq : (E.convBlock x1).height = (E.convBlock x2).height :=
            hh1.symm.trans ((congrArg TreeBlock.height hfeq).trans hh2)
          have hc1_x := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx1).1).1).1).2
          have hc2_x := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hx2).1).1).1).2
          if hlt : x1 < x2 then
            have := convBlock_height_strict_mono hc1_x hc2_x hlt; omega
          else if hgt : x2 < x1 then
            have := convBlock_height_strict_mono hc2_x hc1_x hgt; omega
          else omega
        · intro x hx
          exact (hcore_spec x hx).2
      have hdom := htyp.conv_dom (th + 1) wlen (by omega) hwlen_min
      unfold convCount at hdom
      omega

/-! ### Non-Vacuity Witness: Concrete Synchronous Execution Inhabiting `TypicalExecution` -/

private def honestBlockAt (t : Nat) : TreeBlock :=
  ⟨t, t, t, true, default⟩

def honestLineExec : DeltaTreeExec where
  Party := Unit
  delta := 1
  delta_pos := Nat.le_refl 1
  chain := fun r _ => (List.range (r - 1)).map (fun k => honestBlockAt (k + 1))
  minedAt := fun t => if t = 0 then [] else [honestBlockAt t]
  minedAt_zero := rfl
  minedAt_nodup := fun t => by split <;> simp
  minedAt_round := fun t b hb => by
    split at hb
    · cases hb
    · simp only [List.mem_singleton] at hb; subst hb; rfl
  chain_heights := fun r _ i hi => by simp [honestBlockAt]
  chain_origin := fun r _ b hb => by
    rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
    have hkr := List.mem_range.mp hk
    refine ⟨by dsimp [honestBlockAt]; omega, by dsimp [honestBlockAt]; omega, ?_⟩
    simp [honestBlockAt]
  chain_strict_rounds := fun r _ i hi => by simp [honestBlockAt]
  tree_ancestry := fun r1 _ r2 _ i h1 h2 _ => by
    simp only [List.length_map, List.length_range] at h1 h2
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro k hk1 hk2; simp [honestBlockAt]
  honest_parent := fun t b hb _ => by
    split at hb
    · cases hb
    · rename_i hne
      simp only [List.mem_singleton] at hb; subst hb
      refine ⟨by omega, (), ?_, fun r' _ hmem => ?_⟩
      · simp [honestBlockAt]; omega
      · rcases List.mem_map.mp hmem with ⟨k, hk, heq⟩
        have hkr := List.mem_range.mp hk
        have hkt : k + 1 = t := congrArg TreeBlock.minedRound heq
        refine ⟨((List.range (r' - 1)).drop (t - 1)).map (fun m => honestBlockAt (m + 1)), ?_⟩
        rw [← List.map_append]
        congr 1
        conv => rhs; rw [← List.take_append_drop (t - 1) (List.range (r' - 1))]
        congr 1
        apply List.ext_getElem (by simp; omega)
        intro m _ _; simp
  honest_block_delivery := fun t b hb _ r' _ hdel => by
    split at hb
    · cases hb
    · simp only [List.mem_singleton] at hb; subst hb
      simp [honestBlockAt]; omega
  chain_delivery := fun r r' _ _ hdel => by simp; omega

theorem honestLineExec_typical : honestLineExec.TypicalExecution 4 4 4 := by
  have hconv_every : ∀ t, 1 ≤ t → honestLineExec.isConvRound t = true := by
    intro t ht
    have hne : t ≠ 0 := by omega
    unfold isConvRound honestMinedAt
    simp [honestLineExec, ht, hne, honestBlockAt]
  have hconv_eq : ∀ a len, 1 ≤ a → honestLineExec.convCount a len = len := by
    intro a len ha
    unfold convCount convRoundsIn
    rw [List.filter_eq_self.mpr]
    · simp [windowRounds]
    · intro t ht
      have ⟨ht1, _⟩ := mem_windowRounds.mp ht
      exact hconv_every t (by omega)
  have hadv_zero : ∀ a len, honestLineExec.advCount a len = 0 := by
    intro a len
    unfold advCount advBlocksIn
    suffices h : (windowRounds a len).flatMap honestLineExec.advMinedAt = [] by simp [h]
    rw [List.flatMap_eq_nil_iff]
    intro t _
    unfold advMinedAt
    by_cases ht0 : t = 0 <;> simp [honestLineExec, ht0, honestBlockAt]
  exact {
    minConv_pos := by decide
    conv_lower := fun a len ha hlen => by rw [hconv_eq a len ha]; exact hlen
    conv_dom := fun a len ha hlen => by rw [hconv_eq a len ha, hadv_zero]; omega
  }

end DeltaTreeExec

export DeltaTreeExec (
  typical_implies_chainGrowth
  typical_implies_chainQuality
  typical_implies_commonPrefix
  honestLineExec
  honestLineExec_typical
)

/-! ## §8. Rational Bernoulli Lottery Bound (`LotteryExperiment`) -/

def bernoulliWeight (numP denP : Nat) : List Bool → Nat
  | [] => 1
  | true :: bs => numP * bernoulliWeight numP denP bs
  | false :: bs => (denP - numP) * bernoulliWeight numP denP bs

def allLotteryTapes : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allLotteryTapes n).flatMap fun bs => [true :: bs, false :: bs]

def lotteryFailureBound (numP denP n : Nat) (bad : List Bool → Bool) (errNum errDen : Nat) : Prop :=
  (((allLotteryTapes n).filter bad).map (bernoulliWeight numP denP)).sum * errDen ≤
    errNum * (denP ^ n)

private theorem flatMap_bernoulli_sum {numP denP : Nat} (hle : numP ≤ denP) :
    ∀ (l : List (List Bool)),
      ((l.flatMap fun bs => [true :: bs, false :: bs]).map (bernoulliWeight numP denP)).sum =
        denP * (l.map (bernoulliWeight numP denP)).sum
  | [] => by simp
  | t :: ts => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, bernoulliWeight, Nat.add_zero]
    rw [flatMap_bernoulli_sum hle ts]
    have hcomb : numP * bernoulliWeight numP denP t +
        (denP - numP) * bernoulliWeight numP denP t =
        denP * bernoulliWeight numP denP t := by
      rw [← Nat.add_mul]
      have : numP + (denP - numP) = denP := by omega
      rw [this]
    rw [hcomb, ← Nat.mul_add]

theorem bernoulliWeight_total {numP denP : Nat} (hle : numP ≤ denP) :
    ∀ n : Nat, ((allLotteryTapes n).map (bernoulliWeight numP denP)).sum = denP ^ n
  | 0 => by simp [allLotteryTapes, bernoulliWeight]
  | n + 1 => by
    simp only [allLotteryTapes]
    rw [flatMap_bernoulli_sum hle (allLotteryTapes n), bernoulliWeight_total hle n,
      Nat.pow_succ, Nat.mul_comm]

theorem lottery_four_consecutive_adv_bound :
    lotteryFailureBound 1 4 4 (fun ω => ω.all id) 1 256 := by
  unfold lotteryFailureBound
  decide +kernel

/-! ## §9. Latency-Security Coupling Theorem (`Δ_eff = Δ_net + T_verify`) -/

def effectiveDelayMs (deltaNetMs verifyMs : Nat) : Nat :=
  deltaNetMs + verifyMs

def demboNakamotoHolds (alphaPct betaPct blockIntervalMs deltaEffMs : Nat) : Prop :=
  betaPct * (100 * blockIntervalMs + alphaPct * deltaEffMs) < alphaPct * 100 * blockIntervalMs

abbrev kindeliaBlockIntervalMs : Nat := 1000

theorem kindelia_1s_threshold_holds (deltaNetMs verifyMs : Nat)
    (hbound : effectiveDelayMs deltaNetMs verifyMs ≤ 150) :
    demboNakamotoHolds 54 46 kindeliaBlockIntervalMs (effectiveDelayMs deltaNetMs verifyMs) := by
  unfold demboNakamotoHolds kindeliaBlockIntervalMs effectiveDelayMs at *
  omega

theorem gap23_stall_breaks_46_threshold (deltaNetMs verifyMs : Nat)
    (hstall : 3400 ≤ verifyMs) :
    ¬ demboNakamotoHolds 75 25 kindeliaBlockIntervalMs (effectiveDelayMs deltaNetMs verifyMs) ∧
    ¬ demboNakamotoHolds 54 46 kindeliaBlockIntervalMs (effectiveDelayMs deltaNetMs verifyMs) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    (unfold demboNakamotoHolds kindeliaBlockIntervalMs effectiveDelayMs at h; omega)

/-! ## §10. Negative Floors (`emptyExec_fails_growth`, `adversarialExec_fails_quality`) -/

def emptyExec : DeltaTreeExec where
  Party := Unit
  delta := 1
  delta_pos := Nat.le_refl 1
  chain := fun _ _ => []
  minedAt := fun _ => []
  minedAt_zero := rfl
  minedAt_nodup := fun _ => List.nodup_nil
  minedAt_round := fun _ _ h => nomatch h
  chain_heights := fun _ _ _ h => nomatch h
  chain_origin := fun _ _ _ h => nomatch h
  chain_strict_rounds := fun _ _ _ h => nomatch h
  tree_ancestry := fun _ _ _ _ _ h _ _ => nomatch h
  honest_parent := fun _ _ h _ => nomatch h
  honest_block_delivery := fun _ _ h _ => nomatch h
  chain_delivery := fun _ _ _ _ _ => Nat.le_refl 0

theorem emptyExec_fails_growth (k window minBlocks : Nat) (hpos : 0 < minBlocks) :
    emptyExec.CommonPrefix k ∧ ¬ emptyExec.ChainGrowth window minBlocks := by
  refine ⟨fun _ _ _ _ _ => by simp [emptyExec, pruneLast], ?_⟩
  intro hcg
  have h := hcg.2 0 window () () (Nat.le_refl window)
  simp [emptyExec] at h
  omega

private def advBlockAt (t : Nat) : TreeBlock :=
  ⟨t, t, t, false, default⟩

def adversarialExec : DeltaTreeExec where
  Party := Unit
  delta := 1
  delta_pos := Nat.le_refl 1
  chain := fun r _ => (List.range (r - 1)).map (fun k => advBlockAt (k + 1))
  minedAt := fun t => if t = 0 then [] else [advBlockAt t]
  minedAt_zero := rfl
  minedAt_nodup := fun t => by split <;> simp
  minedAt_round := fun t b hb => by
    split at hb
    · cases hb
    · simp only [List.mem_singleton] at hb; subst hb; rfl
  chain_heights := fun _ _ _ _ => by simp [advBlockAt]
  chain_origin := fun r _ b hb => by
    rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
    have := List.mem_range.mp hk
    refine ⟨by dsimp [advBlockAt]; omega, by dsimp [advBlockAt]; omega, ?_⟩
    simp [advBlockAt]
  chain_strict_rounds := fun _ _ _ _ => by simp [advBlockAt]
  tree_ancestry := fun r1 _ r2 _ i h1 h2 _ => by
    simp only [List.length_map, List.length_range] at h1 h2
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro k _ _; simp [advBlockAt]
  honest_parent := fun _ b hb hhon => by
    split at hb
    · cases hb
    · simp only [List.mem_singleton] at hb; subst hb; simp [advBlockAt] at hhon
  honest_block_delivery := fun _ b hb hhon => by
    split at hb
    · cases hb
    · simp only [List.mem_singleton] at hb; subst hb; simp [advBlockAt] at hhon
  chain_delivery := fun _ _ _ _ hdel => by simp; omega

theorem adversarialExec_fails_quality (sliceLen minHonest : Nat)
    (_hslice : 0 < sliceLen) (hhon : 0 < minHonest) :
    adversarialExec.CommonPrefix 0 ∧
    adversarialExec.ChainGrowth 2 1 ∧
    ¬ adversarialExec.ChainQuality sliceLen minHonest := by
  refine ⟨?_, ?_, ?_⟩
  · intro r1 r2 p1 p2 hr12
    cases p1; cases p2
    have hprune : pruneLast 0 (adversarialExec.chain r1 ()) = adversarialExec.chain r1 () := by
      simp [pruneLast]
    rw [hprune]
    simp only [adversarialExec]
    refine ⟨((List.range (r2 - 1)).drop (r1 - 1)).map (fun k => advBlockAt (k + 1)), ?_⟩
    rw [← List.map_append]
    congr 1
    conv => rhs; rw [← List.take_append_drop (r1 - 1) (List.range (r2 - 1))]
    congr 1
    apply List.ext_getElem (by simp; omega)
    intro m _ _; simp
  · refine ⟨by decide, fun r s _ _ hs => ?_⟩
    simp [adversarialExec]; omega
  · intro hcq
    have h := hcq.2 (sliceLen + 1) () 0 (by simp [adversarialExec])
    have hzero : (((adversarialExec.chain (sliceLen + 1) ()).drop 0).take sliceLen).countP
        (·.honest) = 0 := by
      rw [List.countP_eq_zero]
      intro b hb
      have hb_mem : b ∈ adversarialExec.chain (sliceLen + 1) () :=
        List.mem_of_mem_take (by simpa using hb)
      rcases List.mem_map.mp hb_mem with ⟨_, _, rfl⟩
      simp [advBlockAt]
    rw [hzero] at h
    omega

end Kindliad.Chain
