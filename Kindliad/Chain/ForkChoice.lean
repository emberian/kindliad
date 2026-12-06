import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.Chain.Difficulty

/-!
# Canonical Heaviest-Chain Fork Choice

Formal specification and metatheory of canonical fork choice over valid chains (`SPEC.md` §9 & §11):

1. **Unbounded `Nat` Cumulative Work (`cumWork`)**: sums exact ASERT `asertDiff` across a chain
   without `clang/block.c`'s `2^127` per-block clamp or `u128` modular wraparound (Gap 15).
2. **Deterministic Strict Total Order (`chainBetter`)**: compares chains first by strictly higher
   `cumWork`, breaking ties deterministically by lexicographic tip-to-genesis `headHash` (smaller
   PoW hash wins) and injective header fields — forming a strict total order on all `HeaderChain`s.
3. **Core Fork-Choice Metatheorems**:
   - `best_mem`: `bestChain` selects a valid member of the candidate set (and succeeds whenever at
     least one valid chain is present)
   - `best_mostWork`: the winner maximizes `cumWork` among all valid candidates
   - `best_agree`: arrival-order independence (any two permutations/presentations of the same valid
     chain set choose the exact same winner)
   - `best_stable`: Independence of Irrelevant Alternatives (`IIA` — learning a new chain `c` moves
     the node either to `c` or leaves it on the old winner `b`, refuting `flipBest`)
   - `extension_strictly_heavier`: appending any block strictly increases `cumWork` (via `1 ≤ asertDiff`)
4. **Negative Floors**:
   - `firstSeen_refutes_agree`: Kindelia's first-seen tie-break violates arrival-order agreement
   - `flipBest_refutes_stable`: order-independent `flipBest` violates `IIA` stability
   - `zeroWork_fails_extension_heavier` & `u128Wrap_fails_extension_heavier`
-/

namespace Kindliad.Chain

/-- Network identity parameters `(start, level)` (`SPEC.md` §2). -/
structure NetParams where
  start : UInt64
  level : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A chain of 112-byte block headers ordered oldest-first (`[b_0, b_1, ..., b_{n-1}]`). -/
abbrev HeaderChain := List BlockHead

/-! ## §1. Chain Validity, Unbounded `cumWork`, and `extension_strictly_heavier` -/

/-- Header-level validity of placing `b` at `height` with expected `prevHash` and `parentTime`
(`SPEC.md` §9 rules 1–3). -/
def validHeaderStep (net : NetParams) (height : Nat) (prevHash : Hash) (parentTime : Nat)
    (b : BlockHead) : Bool :=
  (b.prev == prevHash) &&
  decide (parentTime ≤ b.time.toNat) &&
  diffMeets (asertDiff net.start.toNat net.level.toNat height parentTime) (headHash b)

/-- Inductive header-chain validity walk from `(height, prevHash, parentTime)`. -/
def validChainFrom (net : NetParams) : Nat → Hash → Nat → HeaderChain → Bool
  | _, _, _, [] => true
  | h, prevH, prevT, b :: bs =>
    validHeaderStep net h prevH prevT b &&
    validChainFrom net (h + 1) (headHash b) b.time.toNat bs

/-- Full header-chain validity from genesis (`height = 0`, `prev = Hash.zero`, `parentTime = start`). -/
def validChain (net : NetParams) (c : HeaderChain) : Bool :=
  validChainFrom net 0 Hash.zero net.start.toNat c

/-- Cumulative ASERT work from `(height, parentTime)` in unbounded `Nat`. -/
def cumWorkFrom (net : NetParams) : Nat → Nat → HeaderChain → Nat
  | _, _, [] => 0
  | h, prevT, b :: bs =>
    asertDiff net.start.toNat net.level.toNat h prevT +
      cumWorkFrom net (h + 1) b.time.toNat bs

/-- Total cumulative PoW work of `c` in unbounded `Nat` (never wraps at `2^128` or clamps at `2^127`). -/
def cumWork (net : NetParams) (c : HeaderChain) : Nat :=
  cumWorkFrom net 0 net.start.toNat c

/-- Parent timestamp at the tip of `c` (`start` if `c` is empty). -/
def tipParentTimeFrom : Nat → HeaderChain → Nat
  | prevT, [] => prevT
  | _, b :: bs => tipParentTimeFrom b.time.toNat bs

theorem cumWorkFrom_append_singleton (net : NetParams) :
    ∀ (h prevT : Nat) (bs : HeaderChain) (b : BlockHead),
      cumWorkFrom net h prevT (bs ++ [b]) =
        cumWorkFrom net h prevT bs +
          asertDiff net.start.toNat net.level.toNat (h + bs.length) (tipParentTimeFrom prevT bs)
  | h, prevT, [], b => by
    simp [cumWorkFrom, tipParentTimeFrom]
  | h, prevT, x :: xs, b => by
    simp only [List.cons_append, cumWorkFrom, tipParentTimeFrom, List.length_cons]
    rw [cumWorkFrom_append_singleton net (h + 1) x.time.toNat xs b]
    have hidx : h + 1 + xs.length = h + (xs.length + 1) := by omega
    rw [hidx, Nat.add_assoc]

theorem cumWork_append_singleton (net : NetParams) (bs : HeaderChain) (b : BlockHead) :
    cumWork net (bs ++ [b]) =
      cumWork net bs +
        asertDiff net.start.toNat net.level.toNat bs.length (tipParentTimeFrom net.start.toNat bs) := by
  simpa [cumWork] using cumWorkFrom_append_singleton net 0 net.start.toNat bs b

/-- **Strict Extension Weight (`extension_strictly_heavier`)**:
Because `1 ≤ asertDiff` (`asert_pos`) and `cumWork` lives in unbounded `Nat`, extending *any* chain
`bs` with a child header `b` strictly increases cumulative work! -/
theorem extension_strictly_heavier (net : NetParams) (bs : HeaderChain) (b : BlockHead) :
    cumWork net bs < cumWork net (bs ++ [b]) := by
  rw [cumWork_append_singleton]
  have hpos := asert_pos net.start.toNat net.level.toNat bs.length
    (tipParentTimeFrom net.start.toNat bs)
  omega

/-! ## §2. Lexicographic Strict Total Order on `HeaderChain` -/

/-- Strict lexicographic `<` on `List Nat`. -/
def lexNatLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else lexNatLt as bs

private theorem lexNatLt_irrefl : ∀ xs : List Nat, lexNatLt xs xs = false
  | [] => rfl
  | x :: xs => by simp [lexNatLt, lexNatLt_irrefl xs]

private theorem lexNatLt_trans :
    ∀ {xs ys zs : List Nat}, lexNatLt xs ys = true → lexNatLt ys zs = true → lexNatLt xs zs = true
  | [], [], _, hxy, _ => nomatch hxy
  | [], _ :: _, [], _, hyz => nomatch hyz
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, hxy, _ => nomatch hxy
  | _ :: _, _ :: _, [], _, hyz => nomatch hyz
  | a :: as, b :: bs, c :: cs, hxy, hyz => by
    simp only [lexNatLt] at hxy hyz ⊢
    if hab : a < b then
      if hbc : b < c then
        have hac : a < c := Nat.lt_trans hab hbc
        simp [hac]
      else if hcb : c < b then
        simp [hbc, hcb] at hyz
      else
        have hbeq : b = c := by omega
        subst hbeq
        simp [hab]
    else if hba : b < a then
      simp [hab, hba] at hxy
    else
      have haeq : a = b := by omega
      subst haeq
      simp only [Nat.lt_irrefl, ↓reduceIte] at hxy
      if hac : a < c then
        simp [hac]
      else if hca : c < a then
        simp [hac, hca] at hyz
      else
        simp only [hac, hca, ↓reduceIte] at hyz ⊢
        exact lexNatLt_trans hxy hyz

private theorem lexNatLt_trichotomy :
    ∀ (xs ys : List Nat), lexNatLt xs ys = true ∨ xs = ys ∨ lexNatLt ys xs = true
  | [], [] => .inr (.inl rfl)
  | [], _ :: _ => .inl rfl
  | _ :: _, [] => .inr (.inr rfl)
  | a :: as, b :: bs => by
    simp only [lexNatLt]
    if hab : a < b then
      exact .inl (by simp [hab])
    else if hba : b < a then
      exact .inr (.inr (by simp [hba]))
    else
      have haeq : a = b := by omega
      subst haeq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rcases lexNatLt_trichotomy as bs with hlt | rfl | hgt
      · exact .inl hlt
      · exact .inr (.inl rfl)
      · exact .inr (.inr hgt)

/-- Tip-to-genesis PoW hash sequence (primary tie-breaker: smaller tip `headHash.toNatLE` wins). -/
def tipHashesCode (c : HeaderChain) : List Nat :=
  c.reverse.map fun b => (headHash b).toNatLE

/-- Injective 5-word header field encoding (fallback tie-breaker when tip-to-genesis hashes match). -/
def headFieldsCode (b : BlockHead) : List Nat :=
  [b.prev.toNatLE, b.time.toNat, b.nonc.toNat, b.mine.toNatLE, b.pack.toNatLE]

private theorem headFieldsCode_inj {a b : BlockHead} (h : headFieldsCode a = headFieldsCode b) :
    a = b := by
  simp only [headFieldsCode, List.cons.injEq, and_true] at h
  obtain ⟨hp, ht, hn, hm, hpk⟩ := h
  cases a; cases b
  congr 1
  · exact Crypto.toNatLE_injective hp
  · exact UInt64.toNat_inj.mp ht
  · exact UInt64.toNat_inj.mp hn
  · exact Crypto.toNatLE_injective hm
  · exact Crypto.toNatLE_injective hpk

def chainFieldsCode (c : HeaderChain) : List Nat :=
  c.reverse.flatMap headFieldsCode

private theorem flatMap_5_inj :
    ∀ {l1 l2 : HeaderChain},
      l1.flatMap headFieldsCode = l2.flatMap headFieldsCode → l1 = l2
  | [], [], _ => rfl
  | [], b :: _, h => by simp [headFieldsCode] at h
  | a :: _, [], h => by simp [headFieldsCode] at h
  | a :: as, b :: bs, h => by
    simp only [List.flatMap_cons, headFieldsCode, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, hrest⟩ := h
    have hab : a = b := headFieldsCode_inj (by simp [headFieldsCode, h1, h2, h3, h4, h5])
    rw [hab, flatMap_5_inj hrest]

private theorem chainFieldsCode_inj {c1 c2 : HeaderChain}
    (h : chainFieldsCode c1 = chainFieldsCode c2) : c1 = c2 := by
  have hrev : c1.reverse = c2.reverse := flatMap_5_inj h
  simpa using congrArg List.reverse hrev

/-- **Canonical Strict Chain Preference (`chainBetter net c1 c2`)**:
`c1` is strictly preferred over `c2` iff:
1. `cumWork net c2 < cumWork net c1` (strictly more cumulative ASERT work), OR
2. equal `cumWork` and `tipHashesCode c1` is lexicographically smaller than `tipHashesCode c2`
   (smaller PoW hash from tip back to genesis), OR
3. equal `cumWork` and `tipHashesCode`, and `chainFieldsCode c1` is lexicographically smaller
   than `chainFieldsCode c2`. -/
def chainBetter (net : NetParams) (c1 c2 : HeaderChain) : Bool :=
  let w1 := cumWork net c1
  let w2 := cumWork net c2
  if w2 < w1 then true
  else if w1 < w2 then false
  else
    let h1 := tipHashesCode c1
    let h2 := tipHashesCode c2
    if lexNatLt h1 h2 then true
    else if lexNatLt h2 h1 then false
    else lexNatLt (chainFieldsCode c1) (chainFieldsCode c2)

theorem chainBetter_irrefl (net : NetParams) (c : HeaderChain) :
    chainBetter net c c = false := by
  simp [chainBetter, lexNatLt_irrefl]

theorem chainBetter_work_ge (net : NetParams) {c1 c2 : HeaderChain}
    (h : chainBetter net c1 c2 = true) : cumWork net c2 ≤ cumWork net c1 := by
  unfold chainBetter at h
  dsimp only at h
  if hw1 : cumWork net c2 < cumWork net c1 then
    omega
  else if hw2 : cumWork net c1 < cumWork net c2 then
    simp [hw1, hw2] at h
  else
    omega

theorem chainBetter_trichotomy (net : NetParams) (c1 c2 : HeaderChain) :
    chainBetter net c1 c2 = true ∨ c1 = c2 ∨ chainBetter net c2 c1 = true := by
  unfold chainBetter
  dsimp only
  if hw1 : cumWork net c2 < cumWork net c1 then
    exact .inl (by simp [hw1])
  else if hw2 : cumWork net c1 < cumWork net c2 then
    exact .inr (.inr (by simp [hw2]))
  else
    have hweq : cumWork net c1 = cumWork net c2 := by omega
    simp only [hweq, Nat.lt_irrefl, ↓reduceIte]
    rcases lexNatLt_trichotomy (tipHashesCode c1) (tipHashesCode c2) with hh1 | hheq | hh2
    · exact .inl (by simp [hh1])
    · simp only [hheq, lexNatLt_irrefl, Bool.false_eq_true, ↓reduceIte]
      rcases lexNatLt_trichotomy (chainFieldsCode c1) (chainFieldsCode c2) with hf1 | hfeq | hf2
      · exact .inl hf1
      · exact .inr (.inl (chainFieldsCode_inj hfeq))
      · exact .inr (.inr hf2)
    · have hn1 : lexNatLt (tipHashesCode c1) (tipHashesCode c2) = false := by
        cases hx : lexNatLt (tipHashesCode c1) (tipHashesCode c2)
        · rfl
        · have := lexNatLt_trans hx hh2
          rw [lexNatLt_irrefl] at this; cases this
      rw [hn1]
      simp [hh2]

theorem chainBetter_trans (net : NetParams) {a b c : HeaderChain}
    (hab : chainBetter net a b = true) (hbc : chainBetter net b c = true) :
    chainBetter net a c = true := by
  have hwa := chainBetter_work_ge net hab
  have hwb := chainBetter_work_ge net hbc
  unfold chainBetter at hab hbc ⊢
  dsimp only at hab hbc ⊢
  if hwc : cumWork net c < cumWork net a then
    simp [hwc]
  else
    have hw_ab : cumWork net a = cumWork net b := by omega
    have hw_bc : cumWork net b = cumWork net c := by omega
    simp only [hw_ab, hw_bc, Nat.lt_irrefl, ↓reduceIte] at hab hbc ⊢
    cases h1 : lexNatLt (tipHashesCode a) (tipHashesCode b) <;>
    cases h2 : lexNatLt (tipHashesCode b) (tipHashesCode c)
    · rw [h1] at hab; rw [h2] at hbc
      cases h1' : lexNatLt (tipHashesCode b) (tipHashesCode a)
      · rw [h1'] at hab
        cases h2' : lexNatLt (tipHashesCode c) (tipHashesCode b)
        · rw [h2'] at hbc
          rcases lexNatLt_trichotomy (tipHashesCode a) (tipHashesCode b) with x | heq1 | y
          · rw [h1] at x; cases x
          · rcases lexNatLt_trichotomy (tipHashesCode b) (tipHashesCode c) with x | heq2 | y
            · rw [h2] at x; cases x
            · simp only [heq1, heq2, lexNatLt_irrefl, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
              exact lexNatLt_trans hab hbc
            · rw [h2'] at y; cases y
          · rw [h1'] at y; cases y
        · rw [h2'] at hbc; cases hbc
      · rw [h1'] at hab; cases hab
    · rw [h1] at hab
      cases h1' : lexNatLt (tipHashesCode b) (tipHashesCode a)
      · rw [h1'] at hab
        rcases lexNatLt_trichotomy (tipHashesCode a) (tipHashesCode b) with x | heq1 | y
        · rw [h1] at x; cases x
        · rw [heq1, h2]; rfl
        · rw [h1'] at y; cases y
      · rw [h1'] at hab; cases hab
    · rw [h2] at hbc
      cases h2' : lexNatLt (tipHashesCode c) (tipHashesCode b)
      · rw [h2'] at hbc
        rcases lexNatLt_trichotomy (tipHashesCode b) (tipHashesCode c) with x | heq2 | y
        · rw [h2] at x; cases x
        · rw [← heq2, h1]; rfl
        · rw [h2'] at y; cases y
      · rw [h2'] at hbc; cases hbc
    · rw [lexNatLt_trans h1 h2]; rfl

theorem chainBetter_asym (net : NetParams) {a b : HeaderChain}
    (hab : chainBetter net a b = true) : chainBetter net b a = false := by
  cases hba : chainBetter net b a
  · rfl
  · have := chainBetter_trans net hab hba
    rw [chainBetter_irrefl] at this
    cases this

/-! ## §3. Canonical `bestChain` Selector & Metatheorems -/

/-- Pick the unique maximum under `pref` over a non-empty list, or `none` on `[]`. -/
def pickBest {α : Type} (pref : α → α → Bool) : List α → Option α
  | [] => none
  | c :: cs =>
    match pickBest pref cs with
    | none => some c
    | some b => if pref c b then some c else some b

/-- Canonical valid-chain fork choice: filters to valid chains and selects the unique
`chainBetter` maximum (`none` iff no candidate chain is valid). -/
def bestChain (net : NetParams) (cs : List HeaderChain) : Option HeaderChain :=
  pickBest (chainBetter net) (cs.filter (validChain net))

private theorem pickBest_spec (net : NetParams) :
    ∀ (l : List HeaderChain),
      (l = [] → pickBest (chainBetter net) l = none) ∧
      (l ≠ [] → ∃ b, pickBest (chainBetter net) l = some b ∧
        b ∈ l ∧ ∀ x ∈ l, x = b ∨ chainBetter net b x = true)
  | [] => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | c :: cs => by
    refine ⟨(fun h => nomatch h), fun _ => ?_⟩
    cases cs with
    | nil =>
      refine ⟨c, by simp [pickBest], List.mem_cons_self, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      exact .inl hx
    | cons d ds =>
      obtain ⟨_, hne⟩ := pickBest_spec net (d :: ds)
      obtain ⟨b, hb_eq, hb_mem, hb_dom⟩ := hne (by simp)
      rw [pickBest.eq_2, hb_eq]
      dsimp only
      cases hcb : chainBetter net c b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨b, rfl, List.mem_cons_of_mem c hb_mem, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · rcases chainBetter_trichotomy net x b with hlt | rfl | hgt
          · rw [hcb] at hlt; cases hlt
          · exact .inl rfl
          · exact .inr hgt
        · exact hb_dom x htail
      · simp only [↓reduceIte]
        refine ⟨c, rfl, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · exact .inl rfl
        · rcases hb_dom x htail with rfl | hbx
          · exact .inr hcb
          · exact .inr (chainBetter_trans net hcb hbx)

private theorem bestChain_characterization (net : NetParams) {cs : List HeaderChain} {b : HeaderChain}
    (hb : bestChain net cs = some b) :
    b ∈ cs ∧ validChain net b = true ∧
      ∀ c ∈ cs, validChain net c = true → c = b ∨ chainBetter net b c = true := by
  unfold bestChain at hb
  cases hflt : cs.filter (validChain net) with
  | nil =>
    rw [hflt] at hb; cases hb
  | cons x xs =>
    obtain ⟨b', hb'_eq, hb'_mem, hb'_dom⟩ := (pickBest_spec net (x :: xs)).2 (by simp)
    rw [hflt, hb'_eq] at hb
    injection hb with hbeq
    subst hbeq
    have hb_in_flt : b' ∈ cs.filter (validChain net) := hflt ▸ hb'_mem
    obtain ⟨hb_cs, hb_val⟩ := List.mem_filter.mp hb_in_flt
    refine ⟨hb_cs, hb_val, fun c hc_cs hc_val => ?_⟩
    have hc_flt : c ∈ x :: xs := hflt ▸ List.mem_filter.mpr ⟨hc_cs, hc_val⟩
    exact hb'_dom c hc_flt

/-- **Membership & Validity (`best_mem`)**:
1. Whenever `cs` contains at least one valid chain, `bestChain net cs` returns `some b`;
2. Any returned `b` belongs to `cs` and satisfies `validChain net b = true`. -/
theorem best_mem (net : NetParams) (cs : List HeaderChain) :
    ((∃ c ∈ cs, validChain net c = true) → ∃ b, bestChain net cs = some b) ∧
    (∀ b, bestChain net cs = some b → b ∈ cs ∧ validChain net b = true) := by
  refine ⟨?_, fun b hb => ?_⟩
  · rintro ⟨c, hc_mem, hc_val⟩
    unfold bestChain
    have hne : cs.filter (validChain net) ≠ [] := by
      intro hemp
      have : c ∈ ([] : List HeaderChain) := hemp ▸ List.mem_filter.mpr ⟨hc_mem, hc_val⟩
      cases this
    obtain ⟨b, hb, _, _⟩ := (pickBest_spec net _).2 hne
    exact ⟨b, hb⟩
  · obtain ⟨h1, h2, _⟩ := bestChain_characterization net hb
    exact ⟨h1, h2⟩

/-- **Heaviest Valid Chain (`best_mostWork`)**:
The chain selected by `bestChain` has cumulative work `≥` every valid chain in `cs`. -/
theorem best_mostWork (net : NetParams) {cs : List HeaderChain} {b : HeaderChain}
    (hb : bestChain net cs = some b) :
    ∀ c ∈ cs, validChain net c = true → cumWork net c ≤ cumWork net b := by
  obtain ⟨_, _, hdom⟩ := bestChain_characterization net hb
  intro c hc hval
  rcases hdom c hc hval with rfl | hbet
  · exact Nat.le_refl _
  · exact chainBetter_work_ge net hbet

/-- **Arrival-Order Agreement (`best_agree`)**:
Any two candidate lists holding the same valid chains select the exact same `bestChain`,
independent of arrival order or duplicate announcements! -/
theorem best_agree (net : NetParams) (cs cs' : List HeaderChain)
    (hsame : ∀ c, (c ∈ cs ∧ validChain net c = true) ↔ (c ∈ cs' ∧ validChain net c = true)) :
    bestChain net cs = bestChain net cs' := by
  cases h1 : bestChain net cs with
  | none =>
    cases h2 : bestChain net cs' with
    | none => rfl
    | some b' =>
      obtain ⟨hb'_mem, hb'_val⟩ := (best_mem net cs').2 b' h2
      obtain ⟨hb_cs, hb_val⟩ := (hsame b').mpr ⟨hb'_mem, hb'_val⟩
      obtain ⟨b, hb⟩ := (best_mem net cs).1 ⟨b', hb_cs, hb_val⟩
      rw [h1] at hb; cases hb
  | some b =>
    obtain ⟨hb_cs, hb_val, hb_dom⟩ := bestChain_characterization net h1
    obtain ⟨hb_cs', _⟩ := (hsame b).mp ⟨hb_cs, hb_val⟩
    obtain ⟨b', h2⟩ := (best_mem net cs').1 ⟨b, hb_cs', hb_val⟩
    rw [h2]
    congr 1
    obtain ⟨hb'_cs', hb'_val, hb'_dom⟩ := bestChain_characterization net h2
    obtain ⟨hb'_cs, _⟩ := (hsame b').mpr ⟨hb'_cs', hb'_val⟩
    rcases hb_dom b' hb'_cs hb'_val with rfl | hbb'
    · rfl
    · rcases hb'_dom b hb_cs' hb_val with hbeq | hb'b
      · exact hbeq
      · have := chainBetter_asym net hbb'
        rw [this] at hb'b; cases hb'b

/-- **Stability / Independence of Irrelevant Alternatives (`best_stable`)**:
Learning of a new candidate chain `c` either leaves the node on its prior winner `b` or switches
it to `c` — a third chain `c` can NEVER flip a node between two chains it already knew! -/
theorem best_stable (net : NetParams) (cs : List HeaderChain) (c b : HeaderChain)
    (hb : bestChain net cs = some b) :
    bestChain net (c :: cs) = some b ∨ bestChain net (c :: cs) = some c := by
  unfold bestChain at hb ⊢
  rw [List.filter_cons]
  cases hvc : validChain net c
  · simp [hb]
  · simp only [↓reduceIte, pickBest, hb]
    cases chainBetter net c b
    · exact .inl rfl
    · exact .inr rfl

/-! ## §4. Negative Floors (`firstSeen`, `flipBest`, `zeroWork`, `u128Wrap`) -/

/-- First-seen tie-breaking (`SPEC.md` §11): keeps the earlier chain unless the new chain has
*strictly* greater work (`cumWork old < cumWork new`). -/
def firstSeenBest (work : α → Nat) : List α → Option α
  | [] => none
  | c :: cs =>
    match firstSeenBest work cs with
    | none => some c
    | some b => if work c > work b then some c else some b

/-- **Floor 1 (`firstSeen_refutes_agree`)**:
First-seen tie-breaking violates arrival-order agreement on two equal-work sibling chains (`[false, true]`
picks `true`, while `[true, false]` picks `false`). -/
theorem firstSeen_refutes_agree :
    let w : Bool → Nat := fun _ => 1
    (∀ x, x ∈ [false, true] ↔ x ∈ [true, false]) ∧
    firstSeenBest w [false, true] ≠ firstSeenBest w [true, false] := by
  refine ⟨fun x => by cases x <;> simp, by decide⟩

/-- Three-chain counterexample demonstrating why `mostWork` + `agree` alone do NOT imply `stable`. -/
inductive C3 where
  | a | b | junk
  deriving DecidableEq, Repr

def flipBest (cs : List C3) : Option C3 :=
  if C3.junk ∈ cs then
    if C3.b ∈ cs then some .b else if C3.a ∈ cs then some .a else some .junk
  else
    if C3.a ∈ cs then some .a else if C3.b ∈ cs then some .b else none

/-- **Floor 2 (`flipBest_refutes_stable`)**:
`flipBest` is arrival-order independent (`agree`), yet adding `junk` flips `[a, b]` from `a` to `b`! -/
theorem flipBest_refutes_stable :
    (∀ cs cs', (∀ x, x ∈ cs ↔ x ∈ cs') → flipBest cs = flipBest cs') ∧
    ¬ (∀ cs c w, flipBest cs = some w →
        flipBest (c :: cs) = some w ∨ flipBest (c :: cs) = some c) := by
  refine ⟨?_, ?_⟩
  · intro cs cs' hsame
    simp only [flipBest, hsame .junk, hsame .a, hsame .b]
  · intro hstab
    have h1 : flipBest [.a, .b] = some .a := by decide
    have h2 : flipBest [.junk, .a, .b] = some .b := by decide
    rcases hstab [.a, .b] .junk .a h1 with ha | hj <;> rw [h2] at * <;> cases ‹_›

/-- **Floor 3 (`zeroWork_fails_extension_heavier`)**:
Allowing zero block difficulty (`blockDiff := 0`) breaks strict extension growth. -/
def zeroDiffCumWork : List Unit → Nat
  | [] => 0
  | _ :: bs => zeroDiffCumWork bs + 0

theorem zeroWork_fails_extension_heavier :
    ¬ (∀ (bs : List Unit) (b : Unit), zeroDiffCumWork bs < zeroDiffCumWork (bs ++ [b])) := by
  intro h
  have := h [] ()
  simp [zeroDiffCumWork] at this

/-- **Floor 4 (`u128Wrap_fails_extension_heavier`)**:
Modular 128-bit cumulative work (`clang/block.c` Gap 15) wraps at `2^128 - 1 + 1 ≡ 0`, inverting
heaviest-chain preference! -/
def u128Add (w diff : Nat) : Nat := (w + diff) % (2 ^ 128)

theorem u128Wrap_fails_extension_heavier :
    u128Add (2 ^ 128 - 1) 1 < 2 ^ 128 - 1 := by
  decide

end Kindliad.Chain
