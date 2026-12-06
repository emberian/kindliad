import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.Chain.Difficulty
import Kindliad.Chain.ForkChoice
import Kindliad.Chain.Backbone

/-!
# Variable-Difficulty ASERT `cumWork` Backbone, Clock-Skew Quarantine, and Ancestry Extraction

Upgrades `Kindliad.Chain.Backbone` from constant-difficulty `c.length` (refuted under ASERT by
`asert_timestampJump_refutes_lengthForkChoice` in `Kindliad.Chain.Difficulty`) to Kindelia's real
variable-difficulty ASERT cumulative-work (`cumWork`) fork choice, plus two protocol-level bridges:

1. **`LEAD = 8s` Clock-Skew Quarantine Amplification (`lead_quarantine_indep_and_breaks_dembo`)**:
   Proves that under Kindelia's future-block quarantine (`time > localClock + LEAD`, `clang/chain.c`)
   and timestamp monotonicity (`parentTime ≤ childTime`, `validHeaderStep`), stamping a block at
   `clockFast + lead` quarantines the block *and every valid descendant* at `clockSlow` for exactly
   `clockFast - clockSlow` seconds — completely independent of `lead` — breaking Dembo's 46%
   threshold (`demboNakamotoHolds 54 46 1000`) at `≥ 1s` skew and even 33% (`demboNakamotoHolds 67 33 1000`)
   at `≥ 3s` skew.
2. **Constructive Ancestry Extraction (`headerChain_ancestry_or_collision`)**:
   `Type`-valued extractor (`[propext, Quot.sound]`, `0 Classical.choice`) discharging `tree_ancestry`
   directly from `Chain.validChain`: any two valid ASERT header chains sharing `c1[i] = c2[i]` with
   diverging prefixes constructively yield an explicit `Crypto.HashBreak Crypto.sha3_256`.
3. **Variable-Difficulty ASERT `cumWork` Backbone (`VarDiffDeltaTreeExec` + `VarDiffTypicalExecution`)**:
   Garay–Kiayias–Leonardos (CRYPTO 2017) integer work-interval combinatorics wired directly to
   `Chain.validChain` and `Chain.cumWork`, proving:
   - `convBlock_work_interval_disjoint_honest`
   - `varDiff_typical_implies_workChainGrowth`
   - `varDiff_typical_implies_workChainQuality`
   - `varDiff_typical_implies_commonPrefix` (integer work-unit injection `(b_adv, x - workLo b_adv)`)
   - `honestAsertLineExec` & `honestAsertLineExec_typical`: concrete adversary-free (`adv = []`,
     `delta = 1`), unit-difficulty (`asertUnitNet = ⟨0, 0⟩`, `blockWork = 1`) steady-state witness
     discharging axiom consistency and non-vacuity of `VarDiffDeltaTreeExec` + `VarDiffTypicalExecution`
     over real `validChain` / `headHash` (`sha3_256`) / `asertDiff` / `cumWork` for any horizon `< 2^64`.
   - **Modeling note on `chain_strict_rounds` vs 1-second timestamps**: `VarDiffDeltaTreeExec` indexes
     discrete synchronous execution rounds `minedRound : Nat` with `chain_strict_rounds`
     (`(chain r p)[i].minedRound < (chain r p)[i+1].minedRound`), which converts block-count slices
     (`sliceLen ≥ minWindow`, `k ≥ minWindow`) directly into round spans (`wlen ≥ minWindow`). In
     Kindelia's wire header rules (`validHeaderStep`, `clang/chain.c:408`: `parentTime ≤ b.time.toNat`),
     multiple consecutive blocks may share the same coarse 1-second `b.time` (e.g. during a post-jump
     difficulty drop or sub-second mining burst); `minedRound` therefore represents fine-grained
     sequential mining slots rather than raw 1-second `b.time` (whereas allowing multi-block bursts
     within a single `minedRound` requires cumulative-work-depth `W`-deep Common Prefix / Chain Quality
     phrasing as in full GKL'17).
-/

namespace Kindliad.Chain

/-! ## §1. `LEAD` Clock-Skew Quarantine Amplification & Dembo Refutation -/

/-- Exact quarantine delay (in seconds) suffered by a slow-clock honest node (`clockSlow`) when an
adversary stamps a block at `bTime = clockFast + lead` (accepted immediately by `clockFast`). -/
def clockSkewQuarantineSec (clockSlow clockFast lead : Nat) : Nat :=
  (clockFast + lead) - (clockSlow + lead)

/-- Kindelia `clang/chain.c` future-block quarantine gate: `time > localClock + lead` returns `SOON`. -/
def isQuarantined (localClock lead blockTime : Nat) : Bool :=
  decide (localClock + lead < blockTime)

/-- Timestamp monotonicity across any valid descendant chain (`validChainFrom`): every header `c` in
a valid chain built atop `parentTime` satisfies `parentTime ≤ c.time.toNat`. -/
theorem validChainFrom_time_ge (net : NetParams) :
    ∀ (h : Nat) (prevH : Hash) (parentTime : Nat) (cs : HeaderChain),
      validChainFrom net h prevH parentTime cs = true →
      ∀ c ∈ cs, parentTime ≤ c.time.toNat
  | _, _, _, [], _, _, hc => nomatch hc
  | h, prevH, parentTime, b :: bs, hval, c, hc => by
    simp only [validChainFrom, Bool.and_eq_true] at hval
    obtain ⟨hstep, hrest⟩ := hval
    simp only [validHeaderStep, Bool.and_eq_true, decide_eq_true_eq] at hstep
    have hb_ge : parentTime ≤ b.time.toNat := hstep.1.2
    rcases List.mem_cons.mp hc with rfl | htail
    · exact hb_ge
    · exact Nat.le_trans hb_ge (validChainFrom_time_ge net (h + 1) (headHash b) b.time.toNat bs hrest c htail)

/-- **Sharp Refutation Theorem (`lead_quarantine_indep_and_breaks_dembo`)**:
Under Kindelia's `LEAD` future-block quarantine + `parentTime ≤ childTime` monotonicity:
1. `clockSkewQuarantineSec clockSlow clockFast lead = clockFast - clockSlow` (independent of `lead`);
2. Stamping `b.time = clockFast + lead` (accepted immediately at `clockFast`) quarantines `b` *and
   every valid descendant header built on `b`* at `clockSlow` for all `dt < clockFast - clockSlow`
   seconds, independently of `lead`;
3. Even a `1`-second integer clock skew (`1000 ms`) breaks Kindelia's 46% Dembo threshold
   (`demboNakamotoHolds 54 46 1000`) at zero network/verify delay;
4. Any `≥ 3`-second skew breaks even a 33% adversary (`demboNakamotoHolds 67 33 1000`). -/
theorem lead_quarantine_indep_and_breaks_dembo
    (clockSlow clockFast lead deltaNetMs verifyMs : Nat) (hskew : clockSlow + 1 ≤ clockFast) :
    clockSkewQuarantineSec clockSlow clockFast lead = clockFast - clockSlow ∧
    (∀ (net : NetParams) (h : Nat) (b : BlockHead) (desc : HeaderChain),
      b.time.toNat = clockFast + lead →
      validChainFrom net (h + 1) (headHash b) b.time.toNat desc = true →
      isQuarantined clockFast lead b.time.toNat = false ∧
      ∀ c ∈ b :: desc, ∀ dt, dt < clockFast - clockSlow →
        isQuarantined (clockSlow + dt) lead c.time.toNat = true) ∧
    ¬ demboNakamotoHolds 54 46 kindeliaBlockIntervalMs
        (effectiveDelayMs deltaNetMs verifyMs + 1000 * clockSkewQuarantineSec clockSlow clockFast lead) ∧
    (clockSlow + 3 ≤ clockFast →
      ¬ demboNakamotoHolds 67 33 kindeliaBlockIntervalMs
          (effectiveDelayMs deltaNetMs verifyMs + 1000 * clockSkewQuarantineSec clockSlow clockFast lead)) := by
  have hq : clockSkewQuarantineSec clockSlow clockFast lead = clockFast - clockSlow := by
    unfold clockSkewQuarantineSec
    omega
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro net h b desc hbTime hdesc
    refine ⟨?_, fun c hc dt hdt => ?_⟩
    · unfold isQuarantined
      simp [hbTime]
    · have hc_ge : b.time.toNat ≤ c.time.toNat := by
        rcases List.mem_cons.mp hc with rfl | htail
        · exact Nat.le_refl _
        · exact validChainFrom_time_ge net (h + 1) (headHash b) b.time.toNat desc hdesc c htail
      unfold isQuarantined
      rw [decide_eq_true_iff]
      omega
  · intro hdembo
    rw [hq] at hdembo
    unfold demboNakamotoHolds kindeliaBlockIntervalMs effectiveDelayMs at hdembo
    omega
  · intro hskew3 hdembo
    rw [hq] at hdembo
    unfold demboNakamotoHolds kindeliaBlockIntervalMs effectiveDelayMs at hdembo
    omega

/-- Corollary (`SPEC.md` Gap 7): the measured `2100 ms` Mac cluster clock skew alone breaks even a
39% adversary (`demboNakamotoHolds 61 39 1000`) at zero network and verification delay. -/
theorem gap7_clockSkew_breaks_39_threshold (deltaNetMs verifyMs : Nat) :
    ¬ demboNakamotoHolds 61 39 kindeliaBlockIntervalMs
        (effectiveDelayMs deltaNetMs verifyMs + 2100) := by
  intro h
  unfold demboNakamotoHolds kindeliaBlockIntervalMs effectiveDelayMs at h
  omega

/-! ## §2. Constructive Header-Chain Ancestry Extractor (`headerChain_ancestry_or_collision`) -/

private theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

private theorem byteArray_push_inj {a b : ByteArray} {x y : UInt8}
    (h : a.push x = b.push y) : a = b ∧ x = y := by
  have hd : a.data.push x = b.data.push y := congrArg ByteArray.data h
  have hl : a.data.toList ++ [x] = b.data.toList ++ [y] := by
    simpa [Array.toList_push] using congrArg Array.toList hd
  have hlen : a.data.toList.length = b.data.toList.length := by
    have := congrArg List.length hl
    simp only [List.length_append, List.length_singleton] at this
    omega
  have ⟨hl1, hl2⟩ := List.append_inj hl hlen
  have ha : a.data = b.data := Array.ext' hl1
  have hxy : x = y := by simpa using hl2
  exact ⟨byteArray_ext_data ha, hxy⟩

private theorem putU64LE_inj {a b : ByteArray} {n1 n2 : UInt64}
    (h : putU64LE a n1 = putU64LE b n2) : a = b ∧ n1 = n2 := by
  unfold putU64LE at h
  obtain ⟨h7, e7⟩ := byteArray_push_inj h
  obtain ⟨h6, e6⟩ := byteArray_push_inj h7
  obtain ⟨h5, e5⟩ := byteArray_push_inj h6
  obtain ⟨h4, e4⟩ := byteArray_push_inj h5
  obtain ⟨h3, e3⟩ := byteArray_push_inj h4
  obtain ⟨h2, e2⟩ := byteArray_push_inj h3
  obtain ⟨h1, e1⟩ := byteArray_push_inj h2
  obtain ⟨h0, e0⟩ := byteArray_push_inj h1
  refine ⟨h0, ?_⟩
  rw [← ofLE64_put n1, ← ofLE64_put n2, e0, e1, e2, e3, e4, e5, e6, e7]

private theorem hashPut_inj {a b : ByteArray} {h1 h2 : Hash}
    (h : Hash.put a h1 = Hash.put b h2) : a = b ∧ h1 = h2 := by
  unfold Hash.put at h
  have hd : a.data ++ h1.bytes.data = b.data ++ h2.bytes.data := by
    simpa [ByteArray.data_append] using congrArg ByteArray.data h
  have hl : a.data.toList ++ h1.bytes.data.toList = b.data.toList ++ h2.bytes.data.toList := by
    simpa [Array.toList_append] using congrArg Array.toList hd
  have hsz1 : h1.bytes.data.toList.length = 32 := by
    rw [Array.length_toList]
    exact h1.size_eq
  have hsz2 : h2.bytes.data.toList.length = 32 := by
    rw [Array.length_toList]
    exact h2.size_eq
  have hlen : a.data.toList.length = b.data.toList.length := by
    have := congrArg List.length hl
    simp only [List.length_append, hsz1, hsz2] at this
    omega
  have ⟨hl1, hl2⟩ := List.append_inj hl hlen
  exact ⟨byteArray_ext_data (Array.ext' hl1), Hash.ext (byteArray_ext_data (Array.ext' hl2))⟩

private theorem headCoreBytes_inj {b1 b2 : BlockHead}
    (h : headCoreBytes b1 = headCoreBytes b2) :
    b1.prev = b2.prev ∧ b1.time = b2.time ∧ b1.mine = b2.mine ∧ b1.pack = b2.pack := by
  unfold headCoreBytes at h
  obtain ⟨h3, hpack⟩ := hashPut_inj h
  obtain ⟨h2, hmine⟩ := hashPut_inj h3
  obtain ⟨h1, htime⟩ := putU64LE_inj h2
  obtain ⟨_, hprev⟩ := hashPut_inj h1
  exact ⟨hprev, htime, hmine, hpack⟩

/-- Constructive (`Type`-valued) extractor turning any two distinct `BlockHead`s with identical
`headHash` into an explicit SHA3-256 collision (`Crypto.HashBreak Crypto.sha3_256`). -/
def headHash_collision_extract (b1 b2 : BlockHead)
    (hne : b1 ≠ b2) (heq : headHash b1 = headHash b2) :
    Crypto.HashBreak Crypto.sha3_256 (fun _ => False) :=
  if hcore : headCore b1 = headCore b2 then
    if hnonc : b1.nonc = b2.nonc then
      have hne_bytes : headCoreBytes b1 ≠ headCoreBytes b2 := by
        intro hbytes
        have ⟨hprev, htime, hmine, hpack⟩ := headCoreBytes_inj hbytes
        apply hne
        cases b1; cases b2
        simp only at hprev htime hmine hpack hnonc
        subst hprev; subst htime; subst hnonc; subst hmine; subst hpack
        rfl
      Crypto.HashBreak.collision (headCoreBytes b1) (headCoreBytes b2) hne_bytes hcore
    else
      have hne_bytes : putU64LE (headCore b1).bytes b1.nonc ≠ putU64LE (headCore b2).bytes b2.nonc := by
        intro hbytes
        exact hnonc (putU64LE_inj hbytes).2
      Crypto.HashBreak.collision
        (putU64LE (headCore b1).bytes b1.nonc)
        (putU64LE (headCore b2).bytes b2.nonc)
        hne_bytes heq
  else
    have hne_bytes : putU64LE (headCore b1).bytes b1.nonc ≠ putU64LE (headCore b2).bytes b2.nonc := by
      intro hbytes
      exact hcore (Hash.ext (putU64LE_inj hbytes).1)
    Crypto.HashBreak.collision
      (putU64LE (headCore b1).bytes b1.nonc)
      (putU64LE (headCore b2).bytes b2.nonc)
      hne_bytes heq

private theorem validChainFrom_prev_eq (net : NetParams) :
    ∀ (h : Nat) (prevH : Hash) (prevT : Nat) (c : HeaderChain),
      validChainFrom net h prevH prevT c = true →
      ∀ (j : Nat) (hj : j + 1 < c.length),
        (c[j + 1]'hj).prev = headHash (c[j]'(by omega))
  | _, _, _, [], _, _, hj => nomatch hj
  | _, _, _, [_], _, _, hj => by simp at hj
  | h, prevH, prevT, b0 :: b1 :: bs, hval, j, hj => by
    rw [validChainFrom, Bool.and_eq_true] at hval
    obtain ⟨_, hrest⟩ := hval
    cases j with
    | zero =>
      rw [validChainFrom, Bool.and_eq_true] at hrest
      obtain ⟨hstep1, _⟩ := hrest
      simp only [validHeaderStep, Bool.and_eq_true, beq_iff_eq] at hstep1
      exact hstep1.1.1
    | succ k =>
      exact validChainFrom_prev_eq net (h + 1) (headHash b0) b0.time.toNat (b1 :: bs) hrest k
        (by simpa using hj)

private theorem take_succ_eq_append {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  apply List.ext_getElem
  · simp [List.length_take]
  · intro m hm1 hm2
    simp only [List.length_take] at hm1
    rw [List.getElem_take]
    have hlen_tk : (l.take k).length = k := List.length_take_of_le (by omega)
    if hmk : m < k then
      rw [List.getElem_append_left (by omega), List.getElem_take]
    else
      have hmeq : m = k := by omega
      subst hmeq
      rw [List.getElem_append_right (by omega)]
      simp [hlen_tk]

private def headerChain_ancestry_aux (net : NetParams) (c1 c2 : HeaderChain)
    (hv1 : validChain net c1 = true) (hv2 : validChain net c2 = true) :
    ∀ (i : Nat), (h1 : i < c1.length) → (h2 : i < c2.length) →
      c1[i] = c2[i] → c1.take (i + 1) ≠ c2.take (i + 1) →
      Crypto.HashBreak Crypto.sha3_256 (fun _ => False)
  | 0, h1, h2, hsame, hdiff =>
    False.elim (hdiff (by
      rw [take_succ_eq_append c1 0 h1, take_succ_eq_append c2 0 h2]
      simp [hsame]))
  | k + 1, h1, h2, hsame, hdiff =>
    have hk1 : k < c1.length := by omega
    have hk2 : k < c2.length := by omega
    if hprev : c1[k] = c2[k] then
      have hdiff_k : c1.take (k + 1) ≠ c2.take (k + 1) := by
        intro heq_k
        apply hdiff
        rw [take_succ_eq_append c1 (k + 1) h1, take_succ_eq_append c2 (k + 1) h2, heq_k, hsame]
      headerChain_ancestry_aux net c1 c2 hv1 hv2 k hk1 hk2 hprev hdiff_k
    else
      have hp1 : (c1[k + 1]'h1).prev = headHash (c1[k]'hk1) :=
        validChainFrom_prev_eq net 0 Hash.zero net.start.toNat c1 hv1 k h1
      have hp2 : (c2[k + 1]'h2).prev = headHash (c2[k]'hk2) :=
        validChainFrom_prev_eq net 0 Hash.zero net.start.toNat c2 hv2 k h2
      have hhash : headHash (c1[k]'hk1) = headHash (c2[k]'hk2) := by
        rw [← hp1, ← hp2, hsame]
      headHash_collision_extract (c1[k]'hk1) (c2[k]'hk2) hprev hhash

/-- **Constructive Ancestry Bridge (`headerChain_ancestry_or_collision`, `Type`, `0 Classical.choice`)**:
Discharges `tree_ancestry` directly from `Chain.validChain`: any two valid ASERT header chains
sharing a header `c1[i] = c2[i]` whose `take (i + 1)` prefixes differ constructively yield an
explicit SHA3-256 collision (`Crypto.HashBreak Crypto.sha3_256 (fun _ => False)`). -/
def headerChain_ancestry_or_collision (net : NetParams) (c1 c2 : HeaderChain)
    (hv1 : validChain net c1 = true) (hv2 : validChain net c2 = true)
    (i : Nat) (h1 : i < c1.length) (h2 : i < c2.length)
    (hsame : c1[i] = c2[i]) (hdiff : c1.take (i + 1) ≠ c2.take (i + 1)) :
    Crypto.HashBreak Crypto.sha3_256 (fun _ => False) :=
  headerChain_ancestry_aux net c1 c2 hv1 hv2 i h1 h2 hsame hdiff

/-! ## §3. Finite List, Sum, and Slice Combinatorics Helpers -/

private def eraseDec {β : Type} [DecidableEq β] (x : β) : List β → List β
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseDec x ys

private theorem mem_eraseDec_of_ne {β : Type} [DecidableEq β] {x a : β} (hne : a ≠ x) :
    ∀ {ys : List β}, a ∈ ys → a ∈ eraseDec x ys
  | [], ha => nomatch ha
  | y :: ys, ha => by
    simp only [eraseDec]
    if hyx : y = x then
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | htail
      · exact absurd hyx hne
      · exact htail
    else
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_eraseDec_of_ne hne htail)

private theorem length_eraseDec_of_mem {β : Type} [DecidableEq β] {x : β} :
    ∀ {ys : List β}, x ∈ ys → (eraseDec x ys).length + 1 = ys.length
  | [], hx => nomatch hx
  | y :: ys, hx => by
    simp only [eraseDec]
    if hyx : y = x then
      simp only [hyx, ↓reduceIte, List.length_cons]
    else
      simp only [hyx, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | htail
      · exact absurd rfl hyx
      · have ih := length_eraseDec_of_mem htail
        omega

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
    have hsub : xs.length ≤ (eraseDec (f x) ys).length := by
      apply ih hnd_xs
      · intro a ha b hb hab
        exact hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab
      · intro a ha
        have hne : f a ≠ f x := fun heq =>
          hx_not (hinj a (List.mem_cons_of_mem x ha) x List.mem_cons_self heq ▸ ha)
        exact mem_eraseDec_of_ne hne (hmem a (List.mem_cons_of_mem x ha))
    have herase := length_eraseDec_of_mem hfx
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
    (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b, b ∈ f x → b ∈ f y → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self,
      ih hxs
        (fun y hy => hf y (List.mem_cons_of_mem x hy))
        (fun a ha b hb hne c hc1 hc2 =>
          hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne c hc1 hc2),
      ?_⟩
    intro b hb1 b' hb2 hbb
    subst hbb
    rcases List.mem_flatMap.mp hb2 with ⟨y, hy, hby⟩
    exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy)
      (fun heq => hx (heq ▸ hy)) b hb1 hby

private theorem length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun x => (f x).length)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem filter_split_sum {α : Type} (l : List α) (p : α → Bool) (w : α → Nat) :
    (l.map w).sum = ((l.filter p).map w).sum + ((l.filter (!p ·)).map w).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p x <;> simp [ih] <;> omega

private theorem sum_map_eraseDec {α : Type} [DecidableEq α] (w : α → Nat) :
    ∀ (ys : List α) (x : α), x ∈ ys →
      (ys.map w).sum = w x + ((eraseDec x ys).map w).sum
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
    simp only [eraseDec]
    if hyx : y = x then
      subst hyx
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
    else
      have hx_tail : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact absurd rfl hyx
        · exact ht
      simp only [hyx, ↓reduceIte, List.map_cons, List.sum_cons]
      have ih := sum_map_eraseDec w ys x hx_tail
      omega

private theorem sum_map_le_of_nodup_subset {α : Type} [DecidableEq α] (w : α → Nat) :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      (xs.map w).sum ≤ (ys.map w).sum
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_ys : x ∈ ys := hsub x List.mem_cons_self
    have herase := sum_map_eraseDec w ys x hx_ys
    have hrest : (xs.map w).sum ≤ ((eraseDec x ys).map w).sum := by
      apply sum_map_le_of_nodup_subset w hnd_xs
      intro a ha
      have hne : a ≠ x := fun h => hx_not (h ▸ ha)
      exact mem_eraseDec_of_ne hne (hsub a (List.mem_cons_of_mem x ha))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem filter_eq_nil_of_forall {α : Type} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: xs, hall => by
    rw [List.filter_cons, hall x List.mem_cons_self]
    exact filter_eq_nil_of_forall (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem foldl_max_ge_init (f : Nat → Nat) :
    ∀ (l : List Nat) (acc : Nat), acc ≤ l.foldl (fun m r => Nat.max m (f r)) acc
  | [], acc => Nat.le_refl acc
  | x :: xs, acc =>
    Nat.le_trans (Nat.le_max_left acc (f x)) (foldl_max_ge_init f xs (Nat.max acc (f x)))

private theorem foldl_max_ge_mem (f : Nat → Nat) :
    ∀ (l : List Nat) (acc r : Nat), r ∈ l → f r ≤ l.foldl (fun m x => Nat.max m (f x)) acc
  | [], _, _, hr => nomatch hr
  | x :: xs, acc, r, hr => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | htail
    · exact Nat.le_trans (Nat.le_max_right acc (f r)) (foldl_max_ge_init f xs _)
    · exact foldl_max_ge_mem f xs (Nat.max acc (f x)) r htail

private theorem sum_le_of_len_le_one {α : Type} (w : α → Nat) (M : Nat)
    {l : List α} (hlen : l.length ≤ 1) (hbd : ∀ x ∈ l, w x ≤ M) :
    (l.map w).sum ≤ M := by
  cases l with
  | nil => exact Nat.zero_le M
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact hbd x List.mem_cons_self
    | cons _ _ => simp at hlen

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
      exact ⟨fun h => by omega, fun h => by omega⟩
    else
      simp only [hab, ↓reduceIte, false_and]
      exact ⟨fun h => False.elim h, fun h => by omega⟩

private theorem take_append_drop_slice {α : Type} (c : List α) {a b d : Nat}
    (hab : a ≤ b) (hbd : b ≤ d) (hd : d ≤ c.length) :
    (c.drop a).take (d - a) = (c.drop a).take (b - a) ++ (c.drop b).take (d - b) := by
  apply List.ext_getElem
  · simp [List.length_append, List.length_take, List.length_drop]; omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_drop] at hk1
    rw [List.getElem_take, List.getElem_drop]
    if hkb : k < b - a then
      have hl : k < ((c.drop a).take (b - a)).length := by
        simp [List.length_take, List.length_drop]; omega
      rw [List.getElem_append_left hl, List.getElem_take, List.getElem_drop]
    else
      have hl : ((c.drop a).take (b - a)).length = b - a := by
        simp [List.length_take, List.length_drop]; omega
      rw [List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop]
      congr 1; omega

private theorem nodup_range_constructive : ∀ n : Nat, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [List.range_succ, List.nodup_append]
    refine ⟨nodup_range_constructive n, List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil, ?_⟩
    intro a ha b hb heq
    subst heq
    have h1 : a < n := List.mem_range.mp ha
    have h2 : a = n := List.mem_singleton.mp hb
    omega

private def vdWindowRounds (a len : Nat) : List Nat :=
  (List.range len).map (· + a)

private theorem vdWindowRounds_nodup (a len : Nat) : (vdWindowRounds a len).Nodup :=
  nodup_map_inj (fun _ _ h => by omega) (nodup_range_constructive len)

private theorem mem_vdWindowRounds {a len r : Nat} :
    r ∈ vdWindowRounds a len ↔ a ≤ r ∧ r < a + len := by
  unfold vdWindowRounds
  rw [List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hdlt : d < len := List.mem_range.mp hd
    exact ⟨Nat.le_add_left a d, by omega⟩
  · intro ⟨h1, h2⟩
    exact ⟨r - a, List.mem_range.mpr (by omega), by omega⟩

private def vdLastHonestBefore (c : TreeChain) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if hk : k < c.length then
      if c[k].honest then k + 1 else vdLastHonestBefore c k
    else
      vdLastHonestBefore c k

private theorem vdLastHonestBefore_le (c : TreeChain) : ∀ m, vdLastHonestBefore c m ≤ m
  | 0 => Nat.le_refl 0
  | k + 1 => by
    simp only [vdLastHonestBefore]
    have ih := vdLastHonestBefore_le c k
    split
    · split <;> omega
    · omega

private theorem vdLastHonestBefore_honest (c : TreeChain) :
    ∀ (m : Nat) (hm : m ≤ c.length) (hpos : 0 < vdLastHonestBefore c m),
      (c[vdLastHonestBefore c m - 1]'(by have := vdLastHonestBefore_le c m; omega)).honest = true
  | 0, _, hpos => nomatch hpos
  | k + 1, hm, hpos => by
    have hk : k < c.length := by omega
    simp only [vdLastHonestBefore, hk, ↓reduceDIte] at hpos ⊢
    if hhon : c[k].honest = true then
      simp only [hhon, ↓reduceIte]
      exact hhon
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      exact vdLastHonestBefore_honest c k (by omega) hpos

private theorem vdLastHonestBefore_adv (c : TreeChain) :
    ∀ (m : Nat) (hm : m ≤ c.length) (j : Nat),
      vdLastHonestBefore c m ≤ j → (hj : j < m) → (c[j]'(by omega)).honest = false
  | 0, _, _, _, hj => nomatch hj
  | k + 1, hm, j, hge, hj => by
    have hk : k < c.length := by omega
    simp only [vdLastHonestBefore, hk, ↓reduceDIte] at hge
    if hhon : c[k].honest = true then
      simp only [hhon, ↓reduceIte] at hge
      omega
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hge
      if hjk : j < k then
        exact vdLastHonestBefore_adv c k (by omega) j hge hjk
      else
        have hjeq : j = k := by omega
        subst hjeq
        exact Bool.eq_false_iff.mpr hhon

private def vdFirstHonestGo (c : TreeChain) : Nat → Nat → Nat
  | 0, _ => c.length
  | f + 1, idx =>
    if h : idx < c.length then
      if c[idx].honest then idx else vdFirstHonestGo c f (idx + 1)
    else
      c.length

private def vdFirstHonestFrom (c : TreeChain) (start : Nat) : Nat :=
  vdFirstHonestGo c (c.length - start) start

private theorem vdFirstHonestGo_bounds (c : TreeChain) :
    ∀ (fuel idx : Nat), idx + fuel = c.length →
      idx ≤ vdFirstHonestGo c fuel idx ∧ vdFirstHonestGo c fuel idx ≤ c.length
  | 0, idx, hsum => by simp [vdFirstHonestGo]; omega
  | f + 1, idx, hsum => by
    have hlt : idx < c.length := by omega
    simp only [vdFirstHonestGo, hlt, ↓reduceDIte]
    cases c[idx].honest
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2⟩ := vdFirstHonestGo_bounds c f (idx + 1) (by omega)
      exact ⟨by omega, h2⟩
    · simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, Nat.le_of_lt hlt⟩

private theorem vdFirstHonestGo_adv (c : TreeChain) :
    ∀ (fuel idx : Nat) (hsum : idx + fuel = c.length) (j : Nat),
      idx ≤ j → (hlt : j < vdFirstHonestGo c fuel idx) →
      (c[j]'(by have := (vdFirstHonestGo_bounds c fuel idx hsum).2; omega)).honest = false
  | 0, idx, hsum, j, hge, hlt => by simp [vdFirstHonestGo] at hlt; omega
  | f + 1, idx, hsum, j, hge, hlt => by
    have hi : idx < c.length := by omega
    simp only [vdFirstHonestGo, hi, ↓reduceDIte] at hlt
    if hhon : c[idx].honest = true then
      simp only [hhon, ↓reduceIte] at hlt; omega
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hlt
      if hji : j = idx then
        subst hji; exact Bool.eq_false_iff.mpr hhon
      else
        exact vdFirstHonestGo_adv c f (idx + 1) (by omega) j (by omega) hlt

private theorem vdFirstHonestGo_honest (c : TreeChain) :
    ∀ (fuel idx : Nat) (_hsum : idx + fuel = c.length)
      (hres : vdFirstHonestGo c fuel idx < c.length),
      (c[vdFirstHonestGo c fuel idx]'hres).honest = true
  | 0, idx, _, hres => by simp [vdFirstHonestGo] at hres
  | f + 1, idx, hsum, hres => by
    have hi : idx < c.length := by omega
    simp only [vdFirstHonestGo, hi, ↓reduceDIte] at hres ⊢
    if hhon : c[idx].honest = true then
      simp [hhon]
    else
      simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      exact vdFirstHonestGo_honest c f (idx + 1) (by omega) hres

/-! ## §4. Variable-Difficulty ASERT `cumWork` Block-Tree Executions (`VarDiffDeltaTreeExec`) -/

/-- Variable-difficulty $\Delta$-synchronous execution where every adopted chain is a valid ASERT
header chain (`validChain net = true`) and $\Delta$-delivery operates in exact unbounded `cumWork net`
(derived from `ForkChoice.bestChain` / `best_mostWork`). -/
structure VarDiffDeltaTreeExec (net : NetParams) where
  Party : Type
  [inhabitedParty : Inhabited Party]
  delta : Nat
  delta_pos : 1 ≤ delta
  chain : Nat → Party → TreeChain
  minedAt : Nat → List TreeBlock
  minedAt_zero : minedAt 0 = []
  minedAt_nodup : ∀ t, (minedAt t).Nodup
  minedAt_round : ∀ t b, b ∈ minedAt t → b.minedRound = t
  /-- Every adopted chain is a valid ASERT header chain (`validChain net = true`). -/
  chain_valid : ∀ r p, validChain net ((chain r p).map (·.header)) = true
  chain_heights : ∀ r p (i : Nat) (hi : i < (chain r p).length), (chain r p)[i].height = i + 1
  chain_origin : ∀ r p b, b ∈ chain r p → 1 ≤ b.minedRound ∧ b.minedRound < r ∧ b ∈ minedAt b.minedRound
  /-- Strictly increasing discrete mining rounds along any adopted chain (`minedRound` indexes
  sequential synchronous slots rather than coarse 1-second `header.time`, which satisfies
  non-strict `parentTime ≤ b.time.toNat` in `validHeaderStep` / `clang/chain.c:408`). -/
  chain_strict_rounds : ∀ r p (i : Nat) (hi : i + 1 < (chain r p).length),
    (chain r p)[i].minedRound < (chain r p)[i + 1].minedRound
  /-- Unique tree ancestry (discharged constructively up to `HashBreak` by `headerChain_ancestry_or_collision`). -/
  tree_ancestry : ∀ r1 p1 r2 p2 (i : Nat) (h1 : i < (chain r1 p1).length) (h2 : i < (chain r2 p2).length),
    (chain r1 p1)[i] = (chain r2 p2)[i] → (chain r1 p1).take (i + 1) = (chain r2 p2).take (i + 1)
  /-- Each mined block carries its parent-chain cumulative work `workLo b` and exact ASERT
  difficulty `blockWork b ≥ 1` matching its position in every chain containing it. -/
  workLo : TreeBlock → Nat
  blockWork : TreeBlock → Nat
  blockWork_pos : ∀ b, 1 ≤ blockWork b
  chain_work_match : ∀ r p (i : Nat) (hi : i < (chain r p).length),
    let hdrs := (chain r p).map (·.header)
    workLo (chain r p)[i] = cumWork net (hdrs.take i) ∧
    workLo (chain r p)[i] + blockWork (chain r p)[i] = cumWork net (hdrs.take (i + 1))
  /-- Honest mining extends `chain t miner`, so `workLo b = cumWork (chain t miner)`. -/
  honest_parent : ∀ t b, b ∈ minedAt t → b.honest = true →
    1 ≤ t ∧ ∃ miner : Party,
      workLo b = cumWork net ((chain t miner).map (·.header)) ∧
      ∀ r' p', b ∈ chain r' p' → chain t miner <+: chain r' p'
  /-- $\Delta$-synchronous heaviest-chain delivery (`best_mostWork` + `extension_strictly_heavier`). -/
  honest_block_work_delivery : ∀ t b, b ∈ minedAt t → b.honest = true →
    ∀ r' p', t + delta ≤ r' →
      workLo b + blockWork b ≤ cumWork net ((chain r' p').map (·.header))
  chain_work_delivery : ∀ r r' p p', r + delta ≤ r' →
    cumWork net ((chain r p).map (·.header)) ≤ cumWork net ((chain r' p').map (·.header))

attribute [instance] VarDiffDeltaTreeExec.inhabitedParty

namespace VarDiffDeltaTreeExec

/-- Honest blocks mined in round `t`. -/
def honestMinedAt {net : NetParams} (E : VarDiffDeltaTreeExec net) (t : Nat) : List TreeBlock :=
  (E.minedAt t).filter (·.honest)

/-- Adversarial blocks mined in round `t`. -/
def advMinedAt {net : NetParams} (E : VarDiffDeltaTreeExec net) (t : Nat) : List TreeBlock :=
  (E.minedAt t).filter (!·.honest)

/-- Round `r` is a $\Delta$-isolated honest convergence opportunity. -/
def isConvRound {net : NetParams} (E : VarDiffDeltaTreeExec net) (r : Nat) : Bool :=
  decide (1 ≤ r) &&
  ((E.honestMinedAt r).length == 1) &&
  (List.range E.delta).all fun d =>
    (d == 0) ||
    (((E.honestMinedAt (r + d)).isEmpty) &&
     (decide (r ≤ d) || (E.honestMinedAt (r - d)).isEmpty))

/-- The unique honest convergence block mined in convergence round `r`. -/
def convBlock {net : NetParams} (E : VarDiffDeltaTreeExec net) (r : Nat) : TreeBlock :=
  (E.honestMinedAt r).headD default

/-- $\Delta$-isolated honest convergence rounds in `[a, a + len)`. -/
def convRoundsIn {net : NetParams} (E : VarDiffDeltaTreeExec net) (a len : Nat) : List Nat :=
  (vdWindowRounds a len).filter E.isConvRound

/-- All adversarial blocks mined during `[a, a + len)`. -/
def advBlocksIn {net : NetParams} (E : VarDiffDeltaTreeExec net) (a len : Nat) : List TreeBlock :=
  (vdWindowRounds a len).flatMap E.advMinedAt

/-- Total ASERT work of $\Delta$-isolated honest convergence blocks in `[a, a + len)`. -/
def convWork {net : NetParams} (E : VarDiffDeltaTreeExec net) (a len : Nat) : Nat :=
  ((E.convRoundsIn a len).map fun r => E.blockWork (E.convBlock r)).sum

/-- Total ASERT work of adversarial blocks mined in `[a, a + len)`. -/
def advWork {net : NetParams} (E : VarDiffDeltaTreeExec net) (a len : Nat) : Nat :=
  ((E.advBlocksIn a len).map E.blockWork).sum

/-- Maximum single-block ASERT work among convergence blocks in `[a, a + len)`. -/
def maxConvWork {net : NetParams} (E : VarDiffDeltaTreeExec net) (a len : Nat) : Nat :=
  (E.convRoundsIn a len).foldl (fun m r => Nat.max m (E.blockWork (E.convBlock r))) 0

/-- **Work-denominated Typical Execution over finite execution horizon `horizon`** (GKL'17 / PSS'17;
finite horizon `horizon < 2^64` is required by Kindelia's `UInt64` header timestamps + `asertDiff`
+ `sha3_256`, covering up to 584 billion years of 1-second blocks):
1. Total $\Delta$-isolated honest convergence work in `[a, a + len)` (`a + len ≤ horizon`) is at
   least `minConvWork > 0`;
2. Convergence work dominates adversarial work plus `boundaryCount * maxConvWork` plus `extraWork`. -/
structure VarDiffTypicalExecution {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (horizon minWindow minConvWork boundaryCount extraWork : Nat) : Prop where
  minWindow_pos   : 1 ≤ minWindow
  minConvWork_pos : 0 < minConvWork
  convWork_lower  : ∀ a len, 1 ≤ a → minWindow ≤ len → a + len ≤ horizon →
    minConvWork ≤ E.convWork a len
  convWork_dom    : ∀ a len, 1 ≤ a → minWindow ≤ len → a + len ≤ horizon →
    E.advWork a len + boundaryCount * E.maxConvWork a len + extraWork ≤ E.convWork a len

/-! ### Core Work-Interval Structural Lemmas -/

private theorem convRoundsIn_nodup {net : NetParams} (E : VarDiffDeltaTreeExec net) (a len : Nat) :
    (E.convRoundsIn a len).Nodup :=
  nodup_filter _ (vdWindowRounds_nodup a len)

private theorem nat_beq_eq {a b : Nat} : (a == b) = true ↔ a = b :=
  Iff.of_eq (@Nat.beq_eq a b)

private theorem isConvRound_unpack {net : NetParams} {E : VarDiffDeltaTreeExec net} {r : Nat}
    (hc : E.isConvRound r = true) :
    1 ≤ r ∧
    (E.honestMinedAt r).length = 1 ∧
    ∀ d, 1 ≤ d → d < E.delta →
      E.honestMinedAt (r + d) = [] ∧ (d < r → E.honestMinedAt (r - d) = []) := by
  unfold isConvRound at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, nat_beq_eq, List.all_eq_true] at hc
  obtain ⟨⟨hr, hlen⟩, hall⟩ := hc
  refine ⟨hr, hlen, fun d hd1 hdd => ?_⟩
  have hd_spec := hall d (List.mem_range.mpr hdd)
  simp only [Bool.or_eq_true, Bool.and_eq_true, nat_beq_eq, List.isEmpty_iff, decide_eq_true_eq] at hd_spec
  rcases hd_spec with hd0 | ⟨hplus, hminus⟩
  · omega
  · refine ⟨hplus, fun hlt => ?_⟩
    rcases hminus with hle | hm
    · omega
    · exact hm

private theorem convBlock_mem {net : NetParams} {E : VarDiffDeltaTreeExec net} {r : Nat}
    (hc : E.isConvRound r = true) :
    E.convBlock r ∈ E.honestMinedAt r := by
  obtain ⟨_, hlen, _⟩ := isConvRound_unpack hc
  unfold convBlock
  cases hl : E.honestMinedAt r with
  | nil => rw [hl] at hlen; cases hlen
  | cons b bs => simp [List.headD]

private theorem honestMinedAt_unique_of_conv {net : NetParams} {E : VarDiffDeltaTreeExec net}
    {r : Nat} {b : TreeBlock} (hc : E.isConvRound r = true) (hb : b ∈ E.honestMinedAt r) :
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
      | cons _ _ => cases hlen
    subst hxs
    simp only [List.mem_singleton] at hb
    simp [hb, List.headD]

/-- Any two distinct convergence rounds are separated by at least `E.delta` rounds. -/
theorem convRounds_separated {net : NetParams} {E : VarDiffDeltaTreeExec net} {r1 r2 : Nat}
    (hc1 : E.isConvRound r1 = true) (hc2 : E.isConvRound r2 = true) (hlt : r1 < r2) :
    r1 + E.delta ≤ r2 := by
  obtain ⟨_, _, hall1⟩ := isConvRound_unpack hc1
  obtain ⟨_, hlen2, _⟩ := isConvRound_unpack hc2
  if hsep : r1 + E.delta ≤ r2 then
    exact hsep
  else
    have hemp := (hall1 (r2 - r1) (by omega) (by omega)).1
    have heq : r1 + (r2 - r1) = r2 := by omega
    rw [heq] at hemp
    rw [hemp] at hlen2
    cases hlen2

/-- **Keystone Lemma (`convBlock_work_interval_disjoint_honest`)**:
No honest block `b' ≠ convBlock r` anywhere in the execution has a work interval
`[workLo b', workLo b' + blockWork b')` intersecting `[workLo (convBlock r), workLo (convBlock r) + blockWork (convBlock r))`. -/
theorem convBlock_work_interval_disjoint_honest {net : NetParams} (E : VarDiffDeltaTreeExec net)
    {r t : Nat} {b' : TreeBlock} (hc : E.isConvRound r = true)
    (hb'_mined : b' ∈ E.minedAt t) (hb'_hon : b'.honest = true) (hne : b' ≠ E.convBlock r) :
    E.workLo b' + E.blockWork b' ≤ E.workLo (E.convBlock r) ∨
    E.workLo (E.convBlock r) + E.blockWork (E.convBlock r) ≤ E.workLo b' := by
  have hbm : b' ∈ E.honestMinedAt t := List.mem_filter.mpr ⟨hb'_mined, hb'_hon⟩
  obtain ⟨_, _, hall⟩ := isConvRound_unpack hc
  obtain ⟨_, miner_b, hlo_b, _⟩ := E.honest_parent t b' hb'_mined hb'_hon
  have hcb_f := List.mem_filter.mp (convBlock_mem hc)
  obtain ⟨_, miner_r, hlo_r, _⟩ :=
    E.honest_parent r (E.convBlock r) hcb_f.1 (by simpa using hcb_f.2)
  if htr : t = r then
    subst htr
    exact absurd (honestMinedAt_unique_of_conv hc hbm) hne
  else if hlt : t < r then
    if hgap : r - t < E.delta then
      have hemp := (hall (r - t) (by omega) hgap).2 (by omega)
      have hsub : r - (r - t) = t := by omega
      rw [hsub] at hemp
      rw [hemp] at hbm
      cases hbm
    else
      have hdel := E.honest_block_work_delivery t b' hb'_mined hb'_hon r miner_r (by omega)
      exact .inl (by omega)
  else
    if hgap : t - r < E.delta then
      have hemp := (hall (t - r) (by omega) hgap).1
      have hadd : r + (t - r) = t := by omega
      rw [hadd] at hemp
      rw [hemp] at hbm
      cases hbm
    else
      have hdel := E.honest_block_work_delivery r (E.convBlock r) hcb_f.1
        (by simpa using hcb_f.2) t miner_b (by omega)
      exact .inr (by omega)

/-- Strict work-interval ordering across convergence rounds: `r1 < r2` implies
`workLo (convBlock r1) + blockWork (convBlock r1) ≤ workLo (convBlock r2)`. -/
theorem convBlock_work_strict_mono {net : NetParams} {E : VarDiffDeltaTreeExec net} {r1 r2 : Nat}
    (hc1 : E.isConvRound r1 = true) (hc2 : E.isConvRound r2 = true) (hlt : r1 < r2) :
    E.workLo (E.convBlock r1) + E.blockWork (E.convBlock r1) ≤ E.workLo (E.convBlock r2) := by
  have hsep := convRounds_separated hc1 hc2 hlt
  have hb1 := List.mem_filter.mp (convBlock_mem hc1)
  have hb2 := List.mem_filter.mp (convBlock_mem hc2)
  obtain ⟨_, miner2, hlo2, _⟩ := E.honest_parent r2 (E.convBlock r2) hb2.1 (by simpa using hb2.2)
  have hdel := E.honest_block_work_delivery r1 (E.convBlock r1) hb1.1 (by simpa using hb1.2) r2 miner2 hsep
  omega

/-- If an honest block `b'` covers the same work unit `x` as `convBlock r`, then `b' = convBlock r`. -/
private theorem convBlock_unique_honest_at_work {net : NetParams} {E : VarDiffDeltaTreeExec net}
    {r t x : Nat} {b' : TreeBlock} (hc : E.isConvRound r = true)
    (hb'_mined : b' ∈ E.minedAt t) (hb'_hon : b'.honest = true)
    (h1 : E.workLo (E.convBlock r) ≤ x ∧ x < E.workLo (E.convBlock r) + E.blockWork (E.convBlock r))
    (h2 : E.workLo b' ≤ x ∧ x < E.workLo b' + E.blockWork b') :
    b' = E.convBlock r := by
  if heq : b' = E.convBlock r then
    exact heq
  else
    rcases convBlock_work_interval_disjoint_honest E hc hb'_mined hb'_hon heq with hle | hge <;> omega

private theorem convRounds_short_le_one {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (a len : Nat) (hlen : len ≤ E.delta) :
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
      have ⟨hx1, hx2⟩ := mem_vdWindowRounds.mp hx_w
      have ⟨hy1, hy2⟩ := mem_vdWindowRounds.mp hy_w
      if hlt : x < y then
        have := convRounds_separated hxc hyc hlt; omega
      else
        have := convRounds_separated hyc hxc (by omega); omega

/-! ### Chain Cumulative-Work Prefix Sums & `blockAtWork` Locator -/

private theorem chain_nodup {net : NetParams} (E : VarDiffDeltaTreeExec net) (r : Nat) (p : E.Party) :
    (E.chain r p).Nodup := by
  have haux : ∀ (l : List TreeBlock),
      (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons x xs ih =>
      intro hinj
      rw [List.nodup_cons]
      refine ⟨?_, ih (fun i j hi hj heq => ?_)⟩
      · intro hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hget⟩
        have h0 := hinj 0 (j + 1) (by simp) (by simp; omega) (by simpa using hget.symm)
        omega
      · have := hinj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by simpa using heq)
        omega
  apply haux (E.chain r p)
  intro i j hi hj heq
  have hhi := E.chain_heights r p i hi
  have hhj := E.chain_heights r p j hj
  rw [heq] at hhi
  omega

private theorem chain_round_mono {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) :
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

private theorem cumWork_take_eq_sum {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) :
    ∀ m, m ≤ (E.chain r p).length →
      cumWork net (((E.chain r p).map (·.header)).take m) =
        (((E.chain r p).take m).map E.blockWork).sum
  | 0, _ => by simp [cumWork, cumWorkFrom]
  | m + 1, hm => by
    have hm_lt : m < (E.chain r p).length := by omega
    have ⟨hlo, hhi⟩ := E.chain_work_match r p m hm_lt
    have ih := cumWork_take_eq_sum E r p m (by omega)
    rw [take_succ_eq_append (E.chain r p) m hm_lt, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    omega

private theorem cumWork_take_mono {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) {a b : Nat} (hab : a ≤ b) (hb : b ≤ (E.chain r p).length) :
    cumWork net (((E.chain r p).map (·.header)).take b) =
      cumWork net (((E.chain r p).map (·.header)).take a) +
        ((((E.chain r p).drop a).take (b - a)).map E.blockWork).sum := by
  rw [cumWork_take_eq_sum E r p b hb, cumWork_take_eq_sum E r p a (by omega)]
  have hsp := take_append_drop_slice (E.chain r p) (Nat.zero_le a) hab hb
  simp only [List.drop_zero, Nat.sub_zero] at hsp
  rw [hsp, List.map_append, List.sum_append]

private theorem cumWork_take_le {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) {a b : Nat} (hab : a ≤ b) (hb : b ≤ (E.chain r p).length) :
    cumWork net (((E.chain r p).map (·.header)).take a) ≤
      cumWork net (((E.chain r p).map (·.header)).take b) := by
  rw [cumWork_take_mono E r p hab hb]
  omega

/-- Locate the unique block index `j < c.length` whose work interval `[workLo c[j], workLo c[j] + blockWork c[j])`
contains integer work unit `x`. -/
def blockAtWorkGo {net : NetParams} (E : VarDiffDeltaTreeExec net) (c : TreeChain) (x : Nat) :
    Nat → Nat → Nat
  | 0, _ => c.length
  | fuel + 1, idx =>
    if h : idx < c.length then
      if x < E.workLo c[idx] + E.blockWork c[idx] then idx
      else blockAtWorkGo E c x fuel (idx + 1)
    else c.length

def blockAtWork {net : NetParams} (E : VarDiffDeltaTreeExec net) (c : TreeChain) (x : Nat) : Nat :=
  blockAtWorkGo E c x c.length 0

private theorem blockAtWorkGo_spec {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) (x : Nat)
    (hx_hi : x < cumWork net ((E.chain r p).map (·.header))) :
    ∀ (fuel idx : Nat), idx + fuel = (E.chain r p).length →
      cumWork net (((E.chain r p).map (·.header)).take idx) ≤ x →
      let j := blockAtWorkGo E (E.chain r p) x fuel idx
      ∃ hj : j < (E.chain r p).length,
        E.workLo ((E.chain r p)[j]'hj) ≤ x ∧
        x < E.workLo ((E.chain r p)[j]'hj) + E.blockWork ((E.chain r p)[j]'hj)
  | 0, idx, hsum, hx_lo => by
    exfalso
    have htake : ((E.chain r p).map (·.header)).take idx = (E.chain r p).map (·.header) :=
      List.take_of_length_le (by simp; omega)
    rw [htake] at hx_lo
    omega
  | fuel + 1, idx, hsum, hx_lo => by
    have hidx : idx < (E.chain r p).length := by omega
    have ⟨hlo, hhi⟩ := E.chain_work_match r p idx hidx
    dsimp only [blockAtWorkGo]
    simp only [hidx, ↓reduceDIte]
    if hlt : x < E.workLo ((E.chain r p)[idx]'hidx) + E.blockWork ((E.chain r p)[idx]'hidx) then
      simp only [hlt, ↓reduceIte]
      exact ⟨hidx, by omega, trivial⟩
    else
      simp only [hlt, ↓reduceIte]
      exact blockAtWorkGo_spec E r p x hx_hi fuel (idx + 1) (by omega) (by omega)

private theorem blockAtWork_spec {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) (x : Nat)
    (hx_hi : x < cumWork net ((E.chain r p).map (·.header))) :
    let j := blockAtWork E (E.chain r p) x
    ∃ hj : j < (E.chain r p).length,
      E.workLo ((E.chain r p)[j]'hj) ≤ x ∧
      x < E.workLo ((E.chain r p)[j]'hj) + E.blockWork ((E.chain r p)[j]'hj) :=
  blockAtWorkGo_spec E r p x hx_hi (E.chain r p).length 0 (Nat.zero_add _)
    (by simp [cumWork, cumWorkFrom])

private theorem blockAtWork_ge_of_work_ge {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) (x a : Nat)
    (ha : a ≤ (E.chain r p).length)
    (hx_lo : cumWork net (((E.chain r p).map (·.header)).take a) ≤ x)
    (hx_hi : x < cumWork net ((E.chain r p).map (·.header))) :
    a ≤ blockAtWork E (E.chain r p) x := by
  obtain ⟨hj, _, hhi_j⟩ := blockAtWork_spec E r p x hx_hi
  if hge : a ≤ blockAtWork E (E.chain r p) x then
    exact hge
  else
    exfalso
    have hmatch := (E.chain_work_match r p (blockAtWork E (E.chain r p) x) hj).2
    have hle := cumWork_take_le E r p (a := blockAtWork E (E.chain r p) x + 1) (b := a)
      (by omega) ha
    omega

private theorem blockAtWork_lt_of_work_lt {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (r : Nat) (p : E.Party) (x b : Nat)
    (hb : b ≤ (E.chain r p).length)
    (hx_lt : x < cumWork net (((E.chain r p).map (·.header)).take b)) :
    blockAtWork E (E.chain r p) x < b := by
  have hx_hi : x < cumWork net ((E.chain r p).map (·.header)) := by
    have hle := cumWork_take_le E r p hb (Nat.le_refl _)
    have hfull : ((E.chain r p).map (·.header)).take (E.chain r p).length =
        (E.chain r p).map (·.header) :=
      List.take_of_length_le (by simp)
    rw [hfull] at hle
    omega
  obtain ⟨hj, hlo_j, _⟩ := blockAtWork_spec E r p x hx_hi
  if hlt : blockAtWork E (E.chain r p) x < b then
    exact hlt
  else
    exfalso
    have hmatch := (E.chain_work_match r p (blockAtWork E (E.chain r p) x) hj).1
    have hle := cumWork_take_le E r p (a := b) (b := blockAtWork E (E.chain r p) x)
      (by omega) (by omega)
    omega

/-- Work-interval packing helper: any duplicate-free list of convergence rounds `rs` whose work
intervals all lie inside `[W_lo, W_hi)` has total work `≤ W_hi - W_lo`. -/
private theorem convRounds_work_sum_le_span {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (rs : List Nat) (W_lo W_hi : Nat)
    (hnd : rs.Nodup)
    (hconv : ∀ r ∈ rs, E.isConvRound r = true)
    (hbounds : ∀ r ∈ rs,
      W_lo ≤ E.workLo (E.convBlock r) ∧
      E.workLo (E.convBlock r) + E.blockWork (E.convBlock r) ≤ W_hi) :
    (rs.map fun r => E.blockWork (E.convBlock r)).sum ≤ W_hi - W_lo := by
  let units : List Nat :=
    rs.flatMap fun r => vdWindowRounds (E.workLo (E.convBlock r)) (E.blockWork (E.convBlock r))
  have hlen_units : units.length = (rs.map fun r => E.blockWork (E.convBlock r)).sum := by
    dsimp only [units]
    rw [length_flatMap]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [vdWindowRounds]
  have hnd_units : units.Nodup := by
    apply nodup_flatMap_disj hnd
    · intro r _
      exact vdWindowRounds_nodup _ _
    · intro r1 hr1 r2 hr2 hne x hx1 hx2
      have ⟨h1a, h1b⟩ := mem_vdWindowRounds.mp hx1
      have ⟨h2a, h2b⟩ := mem_vdWindowRounds.mp hx2
      if hlt : r1 < r2 then
        have hsep := convBlock_work_strict_mono (hconv r1 hr1) (hconv r2 hr2) hlt
        omega
      else
        have hsep := convBlock_work_strict_mono (hconv r2 hr2) (hconv r1 hr1) (by omega)
        omega
  have hfit : units.length ≤ (vdWindowRounds W_lo (W_hi - W_lo)).length := by
    apply length_le_of_inj_mem hnd_units (f := fun x => x)
    · intro _ _ _ _ h; exact h
    · intro x hx
      rcases List.mem_flatMap.mp hx with ⟨r, hr, hxr⟩
      have ⟨hxa, hxb⟩ := mem_vdWindowRounds.mp hxr
      have ⟨hlo, hhi⟩ := hbounds r hr
      exact mem_vdWindowRounds.mpr ⟨by omega, by omega⟩
  simp only [vdWindowRounds, List.length_map, List.length_range] at hfit
  omega

/-! ## §5. Theorem 1: `varDiff_typical_implies_workChainGrowth` -/

/-- **Positive Theorem (`varDiff_typical_implies_workChainGrowth`)**:
Honest cumulative ASERT work grows by at least `minConvWork` over every `(minWindow + 2 * delta)`
round span within the execution horizon `horizon`. -/
theorem varDiff_typical_implies_workChainGrowth {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (horizon minWindow minConvWork boundaryCount extraWork : Nat)
    (htyp : E.VarDiffTypicalExecution horizon minWindow minConvWork boundaryCount extraWork) :
    ∀ r s p q, minWindow + 2 * E.delta ≤ s → r + s ≤ horizon →
      cumWork net ((E.chain r p).map (·.header)) + minConvWork ≤
        cumWork net ((E.chain (r + s) q).map (·.header)) := by
  intro r s p q hs hhor
  have hdel_pos := E.delta_pos
  have ha1 : 1 ≤ r + E.delta := by omega
  have hlen : minWindow ≤ s - 2 * E.delta := by omega
  have hspan_hor : (r + E.delta) + (s - 2 * E.delta) ≤ horizon := by omega
  have hconv_lb := htyp.convWork_lower (r + E.delta) (s - 2 * E.delta) ha1 hlen hspan_hor
  have hle_work :
      cumWork net ((E.chain r p).map (·.header)) ≤
        cumWork net ((E.chain (r + s) q).map (·.header)) :=
    E.chain_work_delivery r (r + s) p q (by omega)
  have hpack := convRounds_work_sum_le_span E
    (E.convRoundsIn (r + E.delta) (s - 2 * E.delta))
    (cumWork net ((E.chain r p).map (·.header)))
    (cumWork net ((E.chain (r + s) q).map (·.header)))
    (convRoundsIn_nodup E _ _)
    (fun rStar hr => (List.mem_filter.mp hr).2)
    (fun rStar hr => by
      obtain ⟨hr_w, hrc⟩ := List.mem_filter.mp hr
      have ⟨hr_lo, hr_hi⟩ := mem_vdWindowRounds.mp hr_w
      have hb := List.mem_filter.mp (convBlock_mem hrc)
      obtain ⟨_, miner, hlo_m, _⟩ := E.honest_parent rStar (E.convBlock rStar) hb.1 (by simpa using hb.2)
      have h1 := E.chain_work_delivery r rStar p miner hr_lo
      have h2 := E.honest_block_work_delivery rStar (E.convBlock rStar) hb.1
        (by simpa using hb.2) (r + s) q (by omega)
      exact ⟨by omega, h2⟩)
  unfold convWork at hconv_lb
  omega

/-! ## §6. Theorem 2: `varDiff_typical_implies_workChainQuality` -/

/-- **Positive Theorem (`varDiff_typical_implies_workChainQuality`)**:
Every chain slice of `sliceLen ≥ minWindow` blocks within `horizon` contains at least
`minHonestWork` of honest ASERT cumulative work (not merely block count). -/
theorem varDiff_typical_implies_workChainQuality {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (horizon minWindow minConvWork minHonestWork : Nat) (_hpos : 0 < minHonestWork)
    (htyp : E.VarDiffTypicalExecution horizon minWindow minConvWork 2 minHonestWork)
    {sliceLen : Nat} (hslice : minWindow ≤ sliceLen) :
    ∀ r p i, r ≤ horizon → i + sliceLen ≤ (E.chain r p).length →
      minHonestWork ≤
        (((((E.chain r p).drop i).take sliceLen).filter (·.honest)).map E.blockWork).sum := by
  intro r p i hr_hor hi
  obtain ⟨lh, hlh_eq⟩ : ∃ lh, lh = vdLastHonestBefore (E.chain r p) i := ⟨_, rfl⟩
  have hlh_le : lh ≤ i := hlh_eq ▸ vdLastHonestBefore_le (E.chain r p) i
  have hlh_hon : ∀ (h0 : 0 < lh), ((E.chain r p)[lh - 1]'(by omega)).honest = true := by
    intro h0; subst hlh_eq; exact vdLastHonestBefore_honest (E.chain r p) i (by omega) h0
  have hlh_adv : ∀ j, lh ≤ j → (hj : j < i) → ((E.chain r p)[j]'(by omega)).honest = false := by
    intro j hj1 hj2; subst hlh_eq; exact vdLastHonestBefore_adv (E.chain r p) i (by omega) j hj1 hj2
  obtain ⟨rh, hrh_eq⟩ : ∃ rh, rh = vdFirstHonestFrom (E.chain r p) (i + sliceLen) := ⟨_, rfl⟩
  have hrh_bds := vdFirstHonestGo_bounds (E.chain r p) ((E.chain r p).length - (i + sliceLen)) (i + sliceLen) (by omega)
  have hrh_ge : i + sliceLen ≤ rh := by rw [hrh_eq, vdFirstHonestFrom]; exact hrh_bds.1
  have hrh_le : rh ≤ (E.chain r p).length := by rw [hrh_eq, vdFirstHonestFrom]; exact hrh_bds.2
  have hrh_adv : ∀ j, i + sliceLen ≤ j → (hj : j < rh) → ((E.chain r p)[j]'(by omega)).honest = false := by
    intro j hj1 hj2; rw [hrh_eq, vdFirstHonestFrom] at hj2
    exact vdFirstHonestGo_adv (E.chain r p) _ _ (by omega) j hj1 hj2
  have hrh_hon : ∀ (hr : rh < (E.chain r p).length), ((E.chain r p)[rh]'hr).honest = true := by
    intro hr; subst hrh_eq; exact vdFirstHonestGo_honest (E.chain r p) _ _ (by omega) hr
  obtain ⟨th, hth_eq⟩ : ∃ th, th = (if h0 : 0 < lh then ((E.chain r p)[lh - 1]'(by omega)).minedRound else 0) :=
    ⟨_, rfl⟩
  obtain ⟨tend, htend_eq⟩ : ∃ tend, tend = (if hr : rh < (E.chain r p).length then ((E.chain r p)[rh]'hr).minedRound else r) :=
    ⟨_, rfl⟩
  have hmw_pos : 1 ≤ minWindow := htyp.minWindow_pos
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
  have htend_le_r : tend ≤ r := by
    rw [htend_eq]
    if hr : rh < (E.chain r p).length then
      simp only [hr, ↓reduceDIte]
      have hb := E.chain_origin r p ((E.chain r p)[rh]'hr) (List.getElem_mem _)
      omega
    else
      simp only [hr, ↓reduceDIte]; exact Nat.le_refl r
  have hwlen_ge_L : rh - lh ≤ (tend - 1) - th := by
    have hfirst := hround_lo lh (Nat.le_refl lh) hlh_lt_rh
    have hfirst_hi := hround_hi lh (Nat.le_refl lh) hlh_lt_rh
    if h1 : rh - lh = 1 then
      omega
    else
      have hlast_hi := hround_hi (rh - 1) (by omega) (by omega)
      have hspan := chain_round_mono E r p (i := lh) (j := rh - 1) (by omega) (by omega)
      omega
  let wlen := (tend - 1) - th
  have hwlen_min : minWindow ≤ wlen := by omega
  have hwlen_hor : (th + 1) + wlen ≤ horizon := by
    have hfirst := hround_lo lh (Nat.le_refl lh) hlh_lt_rh
    have hfirst_hi := hround_hi lh (Nat.le_refl lh) hlh_lt_rh
    omega
  let W_lh := cumWork net (((E.chain r p).map (·.header)).take lh)
  let W_rh := cumWork net (((E.chain r p).map (·.header)).take rh)
  have hW_diff : W_rh = W_lh + ((((E.chain r p).drop lh).take (rh - lh)).map E.blockWork).sum :=
    cumWork_take_mono E r p (Nat.le_of_lt hlh_lt_rh) hrh_le
  -- Split slice `[lh, rh)` work into honest vs adversarial blocks:
  have hsplit_slice := filter_split_sum (((E.chain r p).drop lh).take (rh - lh)) (·.honest) E.blockWork
  -- Step A: Honest blocks in `[lh, rh)` are identical to honest blocks in `[i, i + sliceLen)`:
  have hhon_filter_eq :
      (((E.chain r p).drop lh).take (rh - lh)).filter (·.honest) =
        (((E.chain r p).drop i).take sliceLen).filter (·.honest) := by
    have hsp1 := take_append_drop_slice (E.chain r p) hlh_le (by omega : i ≤ rh) hrh_le
    have hsp2 := take_append_drop_slice (E.chain r p) (by omega : i ≤ i + sliceLen) hrh_ge hrh_le
    have hsub_s : i + sliceLen - i = sliceLen := by omega
    rw [hsub_s] at hsp2
    have hfull :
        ((E.chain r p).drop lh).take (rh - lh) =
          ((E.chain r p).drop lh).take (i - lh) ++
            (((E.chain r p).drop i).take sliceLen ++ ((E.chain r p).drop (i + sliceLen)).take (rh - (i + sliceLen))) := by
      rw [hsp1, hsp2]
    rw [hfull, List.filter_append, List.filter_append]
    have hleft_nil : (((E.chain r p).drop lh).take (i - lh)).filter (·.honest) = [] := by
      apply filter_eq_nil_of_forall
      intro b hb
      rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
      simp only [List.length_take, List.length_drop] at hk
      rw [List.getElem_take, List.getElem_drop]
      exact hlh_adv (lh + k) (by omega) (by omega)
    have hright_nil : (((E.chain r p).drop (i + sliceLen)).take (rh - (i + sliceLen))).filter (·.honest) = [] := by
      apply filter_eq_nil_of_forall
      intro b hb
      rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
      simp only [List.length_take, List.length_drop] at hk
      rw [List.getElem_take, List.getElem_drop]
      exact hrh_adv (i + sliceLen + k) (by omega) (by omega)
    rw [hleft_nil, hright_nil, List.nil_append, List.append_nil]
  -- Step B: Adversarial blocks in `[lh, rh)` are a Nodup subset of `E.advBlocksIn (th + 1) wlen`:
  have hslice_nodup : (((E.chain r p).drop lh).take (rh - lh)).Nodup := by
    have hnd_c : (E.chain r p).Nodup := chain_nodup E r p
    have hnd_drop : ((E.chain r p).drop lh).Nodup := by
      have hsp := List.take_append_drop lh (E.chain r p)
      exact (List.nodup_append.mp (hsp ▸ hnd_c)).2.1
    have hsp2 := List.take_append_drop (rh - lh) ((E.chain r p).drop lh)
    exact (List.nodup_append.mp (hsp2 ▸ hnd_drop)).1
  have hadv_work_le :
      (((((E.chain r p).drop lh).take (rh - lh)).filter (!·.honest)).map E.blockWork).sum ≤
        E.advWork (th + 1) wlen := by
    unfold advWork
    apply sum_map_le_of_nodup_subset E.blockWork (nodup_filter _ hslice_nodup)
    intro b hb
    obtain ⟨hb_sl, hb_adv⟩ := List.mem_filter.mp hb
    rcases List.mem_iff_getElem.mp hb_sl with ⟨k, hk, rfl⟩
    simp only [List.length_take, List.length_drop] at hk
    rw [List.getElem_take, List.getElem_drop] at hb_adv ⊢
    have hj_lt : lh + k < rh := by omega
    have hlo := hround_lo (lh + k) (by omega) hj_lt
    have hhi := hround_hi (lh + k) (by omega) hj_lt
    have horig := E.chain_origin r p ((E.chain r p)[lh + k]'(by omega)) (List.getElem_mem _)
    exact List.mem_flatMap.mpr ⟨((E.chain r p)[lh + k]'(by omega)).minedRound,
      mem_vdWindowRounds.mpr ⟨hlo, by dsimp only [wlen]; omega⟩,
      List.mem_filter.mpr ⟨horig.2.2, hb_adv⟩⟩
  -- Step C: `E.convWork (th + 1) wlen ≤ (W_rh - W_lh) + 2 * E.maxConvWork (th + 1) wlen`:
  have hconv_ub :
      E.convWork (th + 1) wlen ≤ (W_rh - W_lh) + 2 * E.maxConvWork (th + 1) wlen := by
    let R := E.convRoundsIn (th + 1) wlen
    let wFun (t : Nat) : Nat := E.blockWork (E.convBlock t)
    let pLeft (t : Nat) : Bool := decide (t < th + E.delta)
    let pRight (t : Nat) : Bool := decide (tend - E.delta < t)
    have hsp1 := filter_split_sum R pLeft wFun
    have hsp2 := filter_split_sum (R.filter (!pLeft ·)) pRight wFun
    have hleft_len : (R.filter pLeft).length ≤ 1 := by
      refine Nat.le_trans ?_ (convRounds_short_le_one E (th + 1) (E.delta - 1) (by omega))
      apply length_le_of_inj_mem (nodup_filter _ (convRoundsIn_nodup E _ _)) (f := fun t => t)
      · intro _ _ _ _ h; exact h
      · intro t ht
        obtain ⟨ht_all, ht_lt⟩ := List.mem_filter.mp ht
        obtain ⟨ht_w, htc⟩ := List.mem_filter.mp ht_all
        have ⟨ht1, _⟩ := mem_vdWindowRounds.mp ht_w
        have hlt' : t < th + E.delta := of_decide_eq_true ht_lt
        exact List.mem_filter.mpr ⟨mem_vdWindowRounds.mpr ⟨ht1, by have := E.delta_pos; omega⟩, htc⟩
    have hright_len : ((R.filter (!pLeft ·)).filter pRight).length ≤ 1 := by
      refine Nat.le_trans ?_ (convRounds_short_le_one E (tend - E.delta + 1) (E.delta - 1) (by omega))
      apply length_le_of_inj_mem
        (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _))) (f := fun t => t)
      · intro _ _ _ _ h; exact h
      · intro t ht
        obtain ⟨ht_rem, ht_gt⟩ := List.mem_filter.mp ht
        obtain ⟨ht_all, _⟩ := List.mem_filter.mp ht_rem
        obtain ⟨ht_w, htc⟩ := List.mem_filter.mp ht_all
        have ⟨ht1, ht2⟩ := mem_vdWindowRounds.mp ht_w
        have hgt' : tend - E.delta < t := of_decide_eq_true ht_gt
        have hdel_pos := E.delta_pos
        exact List.mem_filter.mpr ⟨mem_vdWindowRounds.mpr ⟨by omega, by dsimp only [wlen] at ht2; omega⟩, htc⟩
    have hleft_work : ((R.filter pLeft).map wFun).sum ≤ E.maxConvWork (th + 1) wlen :=
      sum_le_of_len_le_one wFun (E.maxConvWork (th + 1) wlen) hleft_len fun t ht =>
        foldl_max_ge_mem wFun R 0 t (List.mem_filter.mp ht).1
    have hright_work : (((R.filter (!pLeft ·)).filter pRight).map wFun).sum ≤ E.maxConvWork (th + 1) wlen :=
      sum_le_of_len_le_one wFun (E.maxConvWork (th + 1) wlen) hright_len fun t ht =>
        foldl_max_ge_mem wFun R 0 t (List.mem_filter.mp (List.mem_filter.mp ht).1).1
    have hmid_work :
        (((R.filter (!pLeft ·)).filter (!pRight ·)).map wFun).sum ≤ W_rh - W_lh := by
      apply convRounds_work_sum_le_span E _ W_lh W_rh
        (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _)))
      · intro t ht
        exact (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp ht).1).1).2
      · intro rStar hrStar
        obtain ⟨hr_rem, hr_hi_b⟩ := List.mem_filter.mp hrStar
        obtain ⟨hr_all, hr_lo_b⟩ := List.mem_filter.mp hr_rem
        obtain ⟨hr_w, hrc⟩ := List.mem_filter.mp hr_all
        have ⟨ht1, ht_end⟩ := mem_vdWindowRounds.mp hr_w
        have hr_ge : th + E.delta ≤ rStar := by
          dsimp only [pLeft] at hr_lo_b
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr_lo_b
          omega
        have hr_le : rStar + E.delta ≤ tend := by
          dsimp only [pRight] at hr_hi_b
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hr_hi_b
          omega
        have hb := List.mem_filter.mp (convBlock_mem hrc)
        obtain ⟨_, miner, hlo_m, _⟩ :=
          E.honest_parent rStar (E.convBlock rStar) hb.1 (by simpa using hb.2)
        have hlo_w : W_lh ≤ E.workLo (E.convBlock rStar) := by
          if h0 : 0 < lh then
            have hb_lh_orig := E.chain_origin r p ((E.chain r p)[lh - 1]'(by omega)) (List.getElem_mem _)
            have hb_lh_hon : ((E.chain r p)[lh - 1]'(by omega)).honest = true := hlh_hon h0
            have hmatch := (E.chain_work_match r p (lh - 1) (by omega)).2
            have hlh_sub : (lh - 1) + 1 = lh := by omega
            have hth_val : th = ((E.chain r p)[lh - 1]'(by omega)).minedRound := by simp [hth_eq, h0]
            have hmem_th : (E.chain r p)[lh - 1]'(by omega) ∈ E.minedAt th :=
              Eq.mp (congrArg (fun m => (E.chain r p)[lh - 1]'(by omega) ∈ E.minedAt m) hth_val.symm) hb_lh_orig.2.2
            have hdel := E.honest_block_work_delivery th ((E.chain r p)[lh - 1]'(by omega))
              hmem_th hb_lh_hon rStar miner hr_ge
            rw [hlh_sub] at hmatch
            dsimp only [W_lh] at ⊢
            omega
          else
            have hlh0 : lh = 0 := by omega
            dsimp only [W_lh]
            rw [hlh0]
            simp [cumWork, cumWorkFrom]
        have hhi_w : E.workLo (E.convBlock rStar) + E.blockWork (E.convBlock rStar) ≤ W_rh := by
          if hr : rh < (E.chain r p).length then
            have hb_rh_orig := E.chain_origin r p ((E.chain r p)[rh]'hr) (List.getElem_mem _)
            have hb_rh_hon : ((E.chain r p)[rh]'hr).honest = true := hrh_hon hr
            have hmatch := (E.chain_work_match r p rh hr).1
            obtain ⟨_, miner_end, hrh_m, _⟩ :=
              E.honest_parent ((E.chain r p)[rh]'hr).minedRound ((E.chain r p)[rh]'hr) hb_rh_orig.2.2 hb_rh_hon
            have htend_val : tend = ((E.chain r p)[rh]'hr).minedRound := by simp [htend_eq, hr]
            have hdel := E.honest_block_work_delivery rStar (E.convBlock rStar) hb.1
              (by simpa using hb.2) tend miner_end hr_le
            rw [← htend_val] at hrh_m
            dsimp only [W_rh] at ⊢
            omega
          else
            have htend_val : tend = r := by rw [htend_eq]; simp [hr]
            have htake_full : ((E.chain r p).map (·.header)).take rh = (E.chain r p).map (·.header) :=
              List.take_of_length_le (by simp; omega)
            have hdel := E.honest_block_work_delivery rStar (E.convBlock rStar) hb.1
              (by simpa using hb.2) r p (htend_val ▸ hr_le)
            dsimp only [W_rh]
            rw [htake_full]
            exact hdel
        exact ⟨hlo_w, hhi_w⟩
    change (R.map wFun).sum ≤ (W_rh - W_lh) + 2 * E.maxConvWork (th + 1) wlen
    omega
  have hdom := htyp.convWork_dom (th + 1) wlen (by omega) hwlen_min hwlen_hor
  rw [hhon_filter_eq] at hsplit_slice
  omega

/-! ## §7. Theorem 3: `varDiff_typical_implies_commonPrefix` (GKL'17 Work-Unit Injection) -/

/-- **Positive Theorem (`varDiff_typical_implies_commonPrefix`)**:
Pruning the last `k ≥ minWindow` blocks stabilizes a common prefix across all honest parties and
all future rounds within `horizon` under variable-difficulty ASERT `cumWork` fork choice! -/
theorem varDiff_typical_implies_commonPrefix {net : NetParams} (E : VarDiffDeltaTreeExec net)
    (horizon minWindow minConvWork : Nat)
    (htyp : E.VarDiffTypicalExecution horizon minWindow minConvWork 3 1)
    {k : Nat} (hk : minWindow ≤ k) :
    ∀ r1 r2 p1 p2, r1 ≤ r2 → r2 ≤ horizon → pruneLast k (E.chain r1 p1) <+: E.chain r2 p2 := by
  intro r1 r2 p1 p2 hr12 hr2_hor
  suffices hstrong : ∀ d : Nat, r1 + d ≤ horizon → ∀ q : E.Party,
      pruneLast k (E.chain r1 p1) <+: E.chain (r1 + d) q by
    have hd : r2 = r1 + (r2 - r1) := by omega
    rw [hd]
    exact hstrong (r2 - r1) (by omega) p2
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd_hor p2
    if hle_lcp : (E.chain r1 p1).length - k ≤ lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) then
      exact (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2)
        ((E.chain r1 p1).length - k) (Nat.sub_le _ _)).mpr hle_lcp
    else
      have hpfx : ¬ pruneLast k (E.chain r1 p1) <+: E.chain (r1 + d) p2 := fun h =>
        hle_lcp ((take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2)
          ((E.chain r1 p1).length - k) (Nat.sub_le _ _)).mp h)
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
      have hl0_le_c2 : l0 ≤ (E.chain (r1 + d) p2).length := by
        have hp_l0 : (E.chain r1 p1).take l0 <+: E.chain (r1 + d) p2 :=
          (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) l0 (by omega)).mpr (Nat.le_of_eq hl0_eq)
        have := List.IsPrefix.length_le hp_l0
        rw [List.length_take_of_le (by omega)] at this
        exact this
      have hc1_take_l0_eq : (E.chain r1 p1).take l0 = (E.chain (r1 + d) p2).take l0 := by
        have hp_l0 : (E.chain r1 p1).take l0 <+: E.chain (r1 + d) p2 :=
          (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) l0 (by omega)).mpr (Nat.le_of_eq hl0_eq)
        rcases hp_l0 with ⟨suf, hsuf⟩
        have hlen_t : ((E.chain r1 p1).take l0).length = l0 := List.length_take_of_le (by omega)
        rw [← hsuf, List.take_left' hlen_t]
      have hW_l0_eq :
          cumWork net (((E.chain r1 p1).map (·.header)).take l0) =
            cumWork net (((E.chain (r1 + d) p2).map (·.header)).take l0) := by
        rw [← List.map_take, ← List.map_take, hc1_take_l0_eq]
      have hc1_eq_c2_lt_l0 : ∀ j, (hj : j < l0) →
          (E.chain r1 p1)[j]'(by omega) = (E.chain (r1 + d) p2)[j]'(by omega) := by
        intro j hj
        have h1 : ((E.chain r1 p1).take l0)[j]'(by rw [List.length_take_of_le (by omega)]; exact hj) =
            (E.chain r1 p1)[j]'(by omega) := List.getElem_take
        have h2 : ((E.chain (r1 + d) p2).take l0)[j]'(by rw [List.length_take_of_le (by omega)]; exact hj) =
            (E.chain (r1 + d) p2)[j]'(by omega) := List.getElem_take
        rw [← h1, ← h2]
        simp [hc1_take_l0_eq]
      -- Any two blocks past `l0` (even at *different* heights!) on `c1` and `c2` must be distinct.
      have hdiverge_any : ∀ j1 j2, l0 ≤ j1 → l0 ≤ j2 →
          (hj1 : j1 < (E.chain r1 p1).length) → (hj2 : j2 < (E.chain (r1 + d) p2).length) →
          (E.chain r1 p1)[j1] ≠ (E.chain (r1 + d) p2)[j2] := by
        intro j1 j2 hj1_ge hj2_ge hj1 hj2 heq
        have hh1 := E.chain_heights r1 p1 j1 hj1
        have hh2 := E.chain_heights (r1 + d) p2 j2 hj2
        have hj_eq : j1 = j2 := by
          have := congrArg TreeBlock.height heq
          omega
        subst hj_eq
        have hanc := E.tree_ancestry r1 p1 (r1 + d) p2 j1 hj1 hj2 heq
        have hp_take : (E.chain r1 p1).take (j1 + 1) <+: E.chain (r1 + d) p2 := by
          rw [hanc]; exact List.take_prefix (j1 + 1) _
        have hle_l0 := (take_prefix_iff_le_lcpLen (E.chain r1 p1) (E.chain (r1 + d) p2) (j1 + 1) (by omega)).mp hp_take
        rw [← hl0_eq] at hle_l0
        omega
      obtain ⟨lh, hlh_eq⟩ : ∃ lh, lh = vdLastHonestBefore (E.chain r1 p1) l0 := ⟨_, rfl⟩
      have hlh_le : lh ≤ l0 := hlh_eq ▸ vdLastHonestBefore_le (E.chain r1 p1) l0
      have hlh_hon : ∀ (h0 : 0 < lh), ((E.chain r1 p1)[lh - 1]'(by omega)).honest = true := by
        intro h0; subst hlh_eq; exact vdLastHonestBefore_honest (E.chain r1 p1) l0 (by omega) h0
      have hlh_adv : ∀ j, lh ≤ j → (hj : j < l0) → ((E.chain r1 p1)[j]'(by omega)).honest = false := by
        intro j hj1 hj2; subst hlh_eq; exact vdLastHonestBefore_adv (E.chain r1 p1) l0 (by omega) j hj1 hj2
      obtain ⟨th, hth_eq⟩ : ∃ th, th = (if h0 : 0 < lh then ((E.chain r1 p1)[lh - 1]'(by omega)).minedRound else 0) :=
        ⟨_, rfl⟩
      have hfirst_lh : th + 1 ≤ ((E.chain r1 p1)[lh]'(by omega)).minedRound := by
        if h0 : 0 < lh then
          have hm := chain_round_mono E r1 p1 (i := lh - 1) (j := lh) (by omega) (by omega)
          rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
        else
          obtain ⟨ho1, _, _⟩ := E.chain_origin r1 p1 ((E.chain r1 p1)[lh]'(by omega)) (List.getElem_mem _)
          rw [hth_eq]; simp only [h0, ↓reduceDIte]; omega
      have hr1_span_k : k + 1 ≤ (r1 - 1) - th := by
        obtain ⟨_, hf2, _⟩ := E.chain_origin r1 p1 ((E.chain r1 p1)[lh]'(by omega)) (List.getElem_mem _)
        obtain ⟨_, hl2, _⟩ := E.chain_origin r1 p1 ((E.chain r1 p1)[(E.chain r1 p1).length - 1]'(by omega)) (List.getElem_mem _)
        if hk0 : lh = (E.chain r1 p1).length - 1 then
          omega
        else
          have hmono := chain_round_mono E r1 p1 (i := lh) (j := (E.chain r1 p1).length - 1) (by omega) (by omega)
          omega
      have hr1_span_th : th + 1 < r1 := by
        obtain ⟨_, hf2, _⟩ := E.chain_origin r1 p1 ((E.chain r1 p1)[lh]'(by omega)) (List.getElem_mem _)
        omega
      let wlen := ((r1 + d) - 1) - th
      have hwlen_min : minWindow ≤ wlen := by omega
      have hwlen_hor : (th + 1) + wlen ≤ horizon := by omega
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
          have heq_lh := hc1_eq_c2_lt_l0 (lh - 1) (by omega)
          have hm := chain_round_mono E (r1 + d) p2 (i := lh - 1) (j := j) (by omega) hj
          rw [hth_eq]; simp only [h0, ↓reduceDIte, heq_lh]; omega
        else
          rw [hth_eq]; simp only [h0, ↓reduceDIte]; exact ho.1
      -- Partition `E.convRoundsIn (th + 1) wlen` into 3 `< delta` boundary strips + core:
      let R := E.convRoundsIn (th + 1) wlen
      let wFun (t : Nat) : Nat := E.blockWork (E.convBlock t)
      let cap1Pred (t : Nat) : Bool := decide (t < th + E.delta)
      let cap2Pred (t : Nat) : Bool := decide ((r1 + d) - E.delta < t)
      let cap3Pred (t : Nat) : Bool := decide (r1 - E.delta < t ∧ t < r1)
      have hsp1 := filter_split_sum R cap1Pred wFun
      have hsp2 := filter_split_sum (R.filter (!cap1Pred ·)) cap2Pred wFun
      have hsp3 := filter_split_sum ((R.filter (!cap1Pred ·)).filter (!cap2Pred ·)) cap3Pred wFun
      have hcap1_len : (R.filter cap1Pred).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E (th + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem (nodup_filter _ (convRoundsIn_nodup E _ _)) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨hta, htp⟩ := List.mem_filter.mp ht
          obtain ⟨htw, htc⟩ := List.mem_filter.mp hta
          have ⟨ht1, _⟩ := mem_vdWindowRounds.mp htw
          have hlt : t < th + E.delta := of_decide_eq_true htp
          exact List.mem_filter.mpr ⟨mem_vdWindowRounds.mpr ⟨ht1, by have := E.delta_pos; omega⟩, htc⟩
      have hcap2_len : ((R.filter (!cap1Pred ·)).filter cap2Pred).length ≤ 1 := by
        refine Nat.le_trans ?_ (convRounds_short_le_one E ((r1 + d) - E.delta + 1) (E.delta - 1) (by omega))
        apply length_le_of_inj_mem
          (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _))) (f := fun t => t)
        · intro _ _ _ _ h; exact h
        · intro t ht
          obtain ⟨htr1, htp⟩ := List.mem_filter.mp ht
          obtain ⟨hta, _⟩ := List.mem_filter.mp htr1
          obtain ⟨htw, htc⟩ := List.mem_filter.mp hta
          have ⟨ht1, ht2⟩ := mem_vdWindowRounds.mp htw
          have hgt : (r1 + d) - E.delta < t := of_decide_eq_true htp
          have hdel_pos := E.delta_pos
          exact List.mem_filter.mpr ⟨mem_vdWindowRounds.mpr ⟨by omega, by dsimp only [wlen] at ht2; omega⟩, htc⟩
      have hcap3_len :
          (((R.filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter cap3Pred).length ≤ 1 := by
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
          exact List.mem_filter.mpr ⟨mem_vdWindowRounds.mpr ⟨by omega, by omega⟩, htc⟩
      have hcap1_work : ((R.filter cap1Pred).map wFun).sum ≤ E.maxConvWork (th + 1) wlen :=
        sum_le_of_len_le_one wFun _ hcap1_len fun t ht =>
          foldl_max_ge_mem wFun R 0 t (List.mem_filter.mp ht).1
      have hcap2_work :
          (((R.filter (!cap1Pred ·)).filter cap2Pred).map wFun).sum ≤ E.maxConvWork (th + 1) wlen :=
        sum_le_of_len_le_one wFun _ hcap2_len fun t ht =>
          foldl_max_ge_mem wFun R 0 t (List.mem_filter.mp (List.mem_filter.mp ht).1).1
      have hcap3_work :
          ((((R.filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter cap3Pred).map wFun).sum ≤
            E.maxConvWork (th + 1) wlen :=
        sum_le_of_len_le_one wFun _ hcap3_len fun t ht =>
          foldl_max_ge_mem wFun R 0 t
            (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp ht).1).1).1
      -- Core convergence integer work-unit list `corePairs : List (Nat × Nat)`:
      let corePairs : List (Nat × Nat) :=
        (((R.filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter (!cap3Pred ·)).flatMap fun rStar =>
          (vdWindowRounds (E.workLo (E.convBlock rStar)) (E.blockWork (E.convBlock rStar))).map
            (fun x => (rStar, x))
      let advUnits : List (TreeBlock × Nat) :=
        (E.advBlocksIn (th + 1) wlen).flatMap fun b =>
          (List.range (E.blockWork b)).map (fun off => (b, off))
      have hlen_core : corePairs.length =
          ((((R.filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter (!cap3Pred ·)).map wFun).sum := by
        dsimp only [corePairs, wFun]
        rw [length_flatMap]
        congr 1
        apply List.map_congr_left
        intro rStar _
        simp [vdWindowRounds]
      have hlen_adv : advUnits.length = E.advWork (th + 1) wlen := by
        dsimp only [advUnits, advWork]
        rw [length_flatMap]
        congr 1
        apply List.map_congr_left
        intro b _
        simp
      have hR_core_nd : (((R.filter (!cap1Pred ·)).filter (!cap2Pred ·)).filter (!cap3Pred ·)).Nodup :=
        nodup_filter _ (nodup_filter _ (nodup_filter _ (convRoundsIn_nodup E _ _)))
      have hcore_nd : corePairs.Nodup := by
        apply nodup_flatMap_disj hR_core_nd
        · intro rStar _
          exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) (vdWindowRounds_nodup _ _)
        · intro r1s _ r2s _ hne p hp1 hp2
          rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hW_lh_eq :
          cumWork net (((E.chain r1 p1).map (·.header)).take lh) =
            cumWork net (((E.chain (r1 + d) p2).map (·.header)).take lh) := by
        have htake_lh : (E.chain r1 p1).take lh = (E.chain (r1 + d) p2).take lh := by
          have h1 : (E.chain r1 p1).take lh = ((E.chain r1 p1).take l0).take lh := by
            rw [List.take_take, Nat.min_eq_left hlh_le]
          have h2 : (E.chain (r1 + d) p2).take lh = ((E.chain (r1 + d) p2).take l0).take lh := by
            rw [List.take_take, Nat.min_eq_left hlh_le]
          rw [h1, h2, hc1_take_l0_eq]
        rw [← List.map_take, ← List.map_take, htake_lh]
      -- GKL'17 work-unit map `(rStar, x) ↦ (b_adv, x - workLo b_adv)`:
      let pickAdvUnit (rx : Nat × Nat) : TreeBlock × Nat :=
        if rx.2 < cumWork net (((E.chain r1 p1).map (·.header)).take l0) then
          if hj1 : blockAtWork E (E.chain r1 p1) rx.2 < (E.chain r1 p1).length then
            ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) rx.2],
              rx.2 - E.workLo (E.chain r1 p1)[blockAtWork E (E.chain r1 p1) rx.2])
          else (default, 0)
        else if rx.1 + E.delta ≤ r1 then
          if hj1 : blockAtWork E (E.chain r1 p1) rx.2 < (E.chain r1 p1).length then
            if !((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) rx.2]).honest then
              ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) rx.2],
                rx.2 - E.workLo (E.chain r1 p1)[blockAtWork E (E.chain r1 p1) rx.2])
            else if hj2 : blockAtWork E (E.chain (r1 + d) p2) rx.2 < (E.chain (r1 + d) p2).length then
              ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) rx.2],
                rx.2 - E.workLo (E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) rx.2])
            else (default, 0)
          else (default, 0)
        else
          if hj2 : blockAtWork E (E.chain (r1 + d) p2) rx.2 < (E.chain (r1 + d) p2).length then
            ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) rx.2],
              rx.2 - E.workLo (E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) rx.2])
          else (default, 0)
      have hcore_spec : ∀ rx ∈ corePairs,
          E.workLo (pickAdvUnit rx).1 + (pickAdvUnit rx).2 = rx.2 ∧
          pickAdvUnit rx ∈ advUnits := by
        intro rx hrx
        rcases List.mem_flatMap.mp hrx with ⟨rStar, hrStar, hrx_map⟩
        rcases List.mem_map.mp hrx_map with ⟨x, hx_win, rfl⟩
        have ⟨hx_lo, hx_hi⟩ := mem_vdWindowRounds.mp hx_win
        obtain ⟨hr2, hnc3⟩ := List.mem_filter.mp hrStar
        obtain ⟨hr1, hnc2⟩ := List.mem_filter.mp hr2
        obtain ⟨hra, hnc1⟩ := List.mem_filter.mp hr1
        obtain ⟨hrw, hrc⟩ := List.mem_filter.mp hra
        have hr_ge : th + E.delta ≤ rStar := by
          dsimp only [cap1Pred] at hnc1
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnc1
          omega
        have hr_le : rStar + E.delta ≤ r1 + d := by
          dsimp only [cap2Pred] at hnc2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnc2
          omega
        have hb := List.mem_filter.mp (convBlock_mem hrc)
        obtain ⟨_, miner, hlo_m, hparent_pfx⟩ :=
          E.honest_parent rStar (E.convBlock rStar) hb.1 (by simpa using hb.2)
        have hx_ge_Wlh : cumWork net (((E.chain r1 p1).map (·.header)).take lh) ≤ x := by
          if h0 : 0 < lh then
            obtain ⟨_, _, hb_lh_mem⟩ := E.chain_origin r1 p1 ((E.chain r1 p1)[lh - 1]'(by omega)) (List.getElem_mem _)
            have hb_lh_hon : ((E.chain r1 p1)[lh - 1]'(by omega)).honest = true := hlh_hon h0
            have hmatch := (E.chain_work_match r1 p1 (lh - 1) (by omega)).2
            have hlh_sub : (lh - 1) + 1 = lh := by omega
            have hth_val : th = ((E.chain r1 p1)[lh - 1]'(by omega)).minedRound := by simp [hth_eq, h0]
            have hmem_th : (E.chain r1 p1)[lh - 1]'(by omega) ∈ E.minedAt th :=
              Eq.mp (congrArg (fun m => (E.chain r1 p1)[lh - 1]'(by omega) ∈ E.minedAt m) hth_val.symm) hb_lh_mem
            have hdel := E.honest_block_work_delivery th ((E.chain r1 p1)[lh - 1]'(by omega))
              hmem_th hb_lh_hon rStar miner hr_ge
            rw [hlh_sub] at hmatch
            omega
          else
            have hlh0 : lh = 0 := by omega
            rw [hlh0]
            simp [cumWork, cumWorkFrom]
        have hx_lt_c2 : x < cumWork net ((E.chain (r1 + d) p2).map (·.header)) := by
          have hdel := E.honest_block_work_delivery rStar (E.convBlock rStar) hb.1
            (by simpa using hb.2) (r1 + d) p2 hr_le
          omega
        have hlh_le_c1 : lh ≤ (E.chain r1 p1).length := Nat.le_trans hlh_le (by omega)
        have hlh_le_c2 : lh ≤ (E.chain (r1 + d) p2).length := Nat.le_trans hlh_le hl0_le_c2
        have hl0_le_c1 : l0 ≤ (E.chain r1 p1).length := by omega
        have hwlen_end : r1 + d = th + 1 + wlen := by dsimp only [wlen]; omega
        have mk_unit_c1 (hx_lt_c1 : x < cumWork net ((E.chain r1 p1).map (·.header)))
            (hj1 : blockAtWork E (E.chain r1 p1) x < (E.chain r1 p1).length)
            (hadv : ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1).honest = false) :
            E.workLo ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1) +
                (x - E.workLo ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1)) = x ∧
            ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1,
                x - E.workLo ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1)) ∈ advUnits := by
          obtain ⟨_, hlo_j1, hhi_j1⟩ := blockAtWork_spec E r1 p1 x hx_lt_c1
          have hj1_ge_lh : lh ≤ blockAtWork E (E.chain r1 p1) x :=
            blockAtWork_ge_of_work_ge E r1 p1 x lh hlh_le_c1 hx_ge_Wlh hx_lt_c1
          obtain ⟨_, _, ho_mem⟩ := E.chain_origin r1 p1 ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1) (List.getElem_mem _)
          have ⟨hlo_r, hhi_r⟩ := hc1_rounds (blockAtWork E (E.chain r1 p1) x) hj1_ge_lh hj1
          have hhi_w : ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1).minedRound < th + 1 + wlen :=
            hwlen_end ▸ hhi_r
          have hb_adv_in : ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1) ∈ E.advBlocksIn (th + 1) wlen :=
            List.mem_flatMap.mpr ⟨((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1).minedRound,
              mem_vdWindowRounds.mpr ⟨hlo_r, hhi_w⟩,
              List.mem_filter.mpr ⟨ho_mem, by simp [hadv]⟩⟩
          have hoff_lt : x - E.workLo ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1) <
              E.blockWork ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1) :=
            Nat.sub_lt_left_of_lt_add hlo_j1 hhi_j1
          refine ⟨Nat.add_sub_of_le hlo_j1,
            List.mem_flatMap.mpr ⟨(E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1, hb_adv_in, ?_⟩⟩
          exact List.mem_map.mpr ⟨x - E.workLo ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1),
            List.mem_range.mpr hoff_lt, rfl⟩
        have mk_unit_c2
            (hj2 : blockAtWork E (E.chain (r1 + d) p2) x < (E.chain (r1 + d) p2).length)
            (hadv : ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2).honest = false) :
            E.workLo ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) +
                (x - E.workLo ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2)) = x ∧
            ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2,
                x - E.workLo ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2)) ∈ advUnits := by
          obtain ⟨_, hlo_j2, hhi_j2⟩ := blockAtWork_spec E (r1 + d) p2 x hx_lt_c2
          have hj2_ge_lh : lh ≤ blockAtWork E (E.chain (r1 + d) p2) x :=
            blockAtWork_ge_of_work_ge E (r1 + d) p2 x lh hlh_le_c2 (hW_lh_eq ▸ hx_ge_Wlh) hx_lt_c2
          obtain ⟨_, _, ho_mem⟩ := E.chain_origin (r1 + d) p2 ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) (List.getElem_mem _)
          have ⟨hlo_r, hhi_r⟩ := hc2_rounds (blockAtWork E (E.chain (r1 + d) p2) x) hj2_ge_lh hj2
          have hhi_w : ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2).minedRound < th + 1 + wlen :=
            hwlen_end ▸ hhi_r
          have hb_adv_in : ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) ∈ E.advBlocksIn (th + 1) wlen :=
            List.mem_flatMap.mpr ⟨((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2).minedRound,
              mem_vdWindowRounds.mpr ⟨hlo_r, hhi_w⟩,
              List.mem_filter.mpr ⟨ho_mem, by simp [hadv]⟩⟩
          have hoff_lt : x - E.workLo ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) <
              E.blockWork ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) :=
            Nat.sub_lt_left_of_lt_add hlo_j2 hhi_j2
          refine ⟨Nat.add_sub_of_le hlo_j2,
            List.mem_flatMap.mpr ⟨(E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2, hb_adv_in, ?_⟩⟩
          exact List.mem_map.mpr ⟨x - E.workLo ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2),
            List.mem_range.mpr hoff_lt, rfl⟩
        dsimp only [pickAdvUnit]
        if hxl0 : x < cumWork net (((E.chain r1 p1).map (·.header)).take l0) then
          have hx_lt_c1 : x < cumWork net ((E.chain r1 p1).map (·.header)) := by
            have hle := cumWork_take_le E r1 p1 (a := l0) (b := (E.chain r1 p1).length) hl0_le_c1 (Nat.le_refl _)
            have hfull : ((E.chain r1 p1).map (·.header)).take (E.chain r1 p1).length =
                (E.chain r1 p1).map (·.header) := List.take_of_length_le (by simp)
            rw [hfull] at hle
            exact Nat.lt_of_lt_of_le hxl0 hle
          obtain ⟨hj1, _, _⟩ := blockAtWork_spec E r1 p1 x hx_lt_c1
          have hj1_ge_lh : lh ≤ blockAtWork E (E.chain r1 p1) x :=
            blockAtWork_ge_of_work_ge E r1 p1 x lh hlh_le_c1 hx_ge_Wlh hx_lt_c1
          have hj1_lt_l0 : blockAtWork E (E.chain r1 p1) x < l0 :=
            blockAtWork_lt_of_work_lt E r1 p1 x l0 hl0_le_c1 hxl0
          simp only [hxl0, hj1, ↓reduceIte, ↓reduceDIte]
          exact mk_unit_c1 hx_lt_c1 hj1 (hlh_adv _ hj1_ge_lh hj1_lt_l0)
        else
          simp only [hxl0, ↓reduceIte]
          have hx_ge_Wl0 : cumWork net (((E.chain r1 p1).map (·.header)).take l0) ≤ x :=
            Nat.le_of_not_lt hxl0
          if hr_le_r1 : rStar + E.delta ≤ r1 then
            have hx_lt_c1 : x < cumWork net ((E.chain r1 p1).map (·.header)) := by
              have hdel := E.honest_block_work_delivery rStar (E.convBlock rStar) hb.1
                (by simpa using hb.2) r1 p1 hr_le_r1
              exact Nat.lt_of_lt_of_le hx_hi hdel
            obtain ⟨hj1, hlo_j1, hhi_j1⟩ := blockAtWork_spec E r1 p1 x hx_lt_c1
            obtain ⟨hj2, hlo_j2, hhi_j2⟩ := blockAtWork_spec E (r1 + d) p2 x hx_lt_c2
            have hj1_ge_l0 : l0 ≤ blockAtWork E (E.chain r1 p1) x :=
              blockAtWork_ge_of_work_ge E r1 p1 x l0 hl0_le_c1 hx_ge_Wl0 hx_lt_c1
            have hj2_ge_l0 : l0 ≤ blockAtWork E (E.chain (r1 + d) p2) x :=
              blockAtWork_ge_of_work_ge E (r1 + d) p2 x l0 hl0_le_c2 (hW_l0_eq ▸ hx_ge_Wl0) hx_lt_c2
            simp only [hr_le_r1, hj1, ↓reduceIte, ↓reduceDIte]
            cases hc1h : ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1).honest
            · simp only [Bool.not_false, ↓reduceIte]
              exact mk_unit_c1 hx_lt_c1 hj1 hc1h
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hj2, ↓reduceDIte]
              have ho1 := E.chain_origin r1 p1 ((E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1) (List.getElem_mem _)
              have hc1_eq_cb : (E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1 = E.convBlock rStar :=
                convBlock_unique_honest_at_work hrc ho1.2.2 hc1h ⟨hx_lo, hx_hi⟩ ⟨hlo_j1, hhi_j1⟩
              have hc1_ne_c2 :
                  (E.chain r1 p1)[blockAtWork E (E.chain r1 p1) x]'hj1 ≠
                    (E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2 :=
                hdiverge_any (blockAtWork E (E.chain r1 p1) x) (blockAtWork E (E.chain (r1 + d) p2) x)
                  hj1_ge_l0 hj2_ge_l0 hj1 hj2
              cases hc2h : ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2).honest
              · exact mk_unit_c2 hj2 hc2h
              · have ho2 := E.chain_origin (r1 + d) p2 ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) (List.getElem_mem _)
                have hc2_eq_cb : (E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2 = E.convBlock rStar :=
                  convBlock_unique_honest_at_work hrc ho2.2.2 hc2h ⟨hx_lo, hx_hi⟩ ⟨hlo_j2, hhi_j2⟩
                exact absurd (hc1_eq_cb.trans hc2_eq_cb.symm) hc1_ne_c2
          else
            obtain ⟨hj2, hlo_j2, hhi_j2⟩ := blockAtWork_spec E (r1 + d) p2 x hx_lt_c2
            simp only [hr_le_r1, ↓reduceIte, hj2, ↓reduceDIte]
            have hr_ge_r1 : r1 ≤ rStar := by
              dsimp only [cap3Pred] at hnc3
              simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnc3
              if hlt_r1 : rStar < r1 then
                exact absurd ⟨by omega, hlt_r1⟩ hnc3
              else
                exact Nat.le_of_not_lt hlt_r1
            have hdel_pos := E.delta_pos
            have hd' : rStar - r1 < d := Nat.sub_lt_left_of_lt_add hr_ge_r1 (by omega)
            have hrStar_eq : rStar = r1 + (rStar - r1) := (Nat.add_sub_of_le hr_ge_r1).symm
            have hrStar_hor : r1 + (rStar - r1) ≤ horizon := by rw [← hrStar_eq]; exact Nat.le_trans (by omega : rStar ≤ r1 + d) hd_hor
            have hpfx_miner : pruneLast k (E.chain r1 p1) <+: E.chain rStar miner := by
              rw [hrStar_eq]
              exact ih (rStar - r1) hd' hrStar_hor miner
            cases hc2h : ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2).honest
            · exact mk_unit_c2 hj2 hc2h
            · exfalso
              have ho2 := E.chain_origin (r1 + d) p2 ((E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2) (List.getElem_mem _)
              have hc2_eq_cb : (E.chain (r1 + d) p2)[blockAtWork E (E.chain (r1 + d) p2) x]'hj2 = E.convBlock rStar :=
                convBlock_unique_honest_at_work hrc ho2.2.2 hc2h ⟨hx_lo, hx_hi⟩ ⟨hlo_j2, hhi_j2⟩
              have hcb_mem_c2 : E.convBlock rStar ∈ E.chain (r1 + d) p2 :=
                hc2_eq_cb ▸ List.getElem_mem hj2
              have hminer_pfx_c2 : E.chain rStar miner <+: E.chain (r1 + d) p2 :=
                hparent_pfx (r1 + d) p2 hcb_mem_c2
              exact hpfx (hpfx_miner.trans hminer_pfx_c2)
      -- Injectivity of `pickAdvUnit` on `corePairs`:
      have hcore_le : corePairs.length ≤ advUnits.length := by
        apply length_le_of_inj_mem hcore_nd (f := pickAdvUnit)
        · intro rx1 hrx1 rx2 hrx2 hfeq
          have ⟨hsum1, _⟩ := hcore_spec rx1 hrx1
          have ⟨hsum2, _⟩ := hcore_spec rx2 hrx2
          have hx_eq : rx1.2 = rx2.2 := by
            rw [← hsum1, ← hsum2, hfeq]
          rcases List.mem_flatMap.mp hrx1 with ⟨r1s, hr1s, hm1⟩
          rcases List.mem_map.mp hm1 with ⟨x1, hx1, hrx1_eq⟩
          rcases List.mem_flatMap.mp hrx2 with ⟨r2s, hr2s, hm2⟩
          rcases List.mem_map.mp hm2 with ⟨x2, hx2, hrx2_eq⟩
          rw [← hrx1_eq, ← hrx2_eq] at hx_eq ⊢
          dsimp only at hx_eq
          subst hx_eq
          have hrc1 := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr1s).1).1).1).2
          have hrc2 := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hr2s).1).1).1).2
          have ⟨h1a, h1b⟩ := mem_vdWindowRounds.mp hx1
          have ⟨h2a, h2b⟩ := mem_vdWindowRounds.mp hx2
          have hr_eq : r1s = r2s := by
            if hlt : r1s < r2s then
              have := convBlock_work_strict_mono hrc1 hrc2 hlt; omega
            else if hgt : r2s < r1s then
              have := convBlock_work_strict_mono hrc2 hrc1 hgt; omega
            else omega
          rw [hr_eq]
        · intro rx hrx
          exact (hcore_spec rx hrx).2
      have hdom := htyp.convWork_dom (th + 1) wlen (by omega) hwlen_min hwlen_hor
      change E.advWork (th + 1) wlen + 3 * E.maxConvWork (th + 1) wlen + 1 ≤ (R.map wFun).sum at hdom
      rw [hlen_core, hlen_adv] at hcore_le
      omega

/-! ## §8. Non-Vacuity Witness: Concrete ASERT `validChain` Execution Inhabiting `VarDiffTypicalExecution` -/

/-- Canonical genesis-anchored network parameters `(start = 0, level = 0)` where on-schedule ASERT
difficulty equals `1` (`asertOfX 0 0 = 1`), discharged by `diffMeets_one`. -/
def asertUnitNet : NetParams := ⟨0, 0⟩

/-- Genuine SHA3-256-linked `BlockHead` chain at 1-second on-schedule cadence (`time = k + 1`). -/
def honestAsertHeader : Nat → BlockHead
  | 0 => { prev := Hash.zero, time := UInt64.ofNat 1, nonc := 0, mine := Hash.zero, pack := Hash.zero }
  | k + 1 =>
    { prev := headHash (honestAsertHeader k)
    , time := UInt64.ofNat (k + 2)
    , nonc := 0
    , mine := Hash.zero
    , pack := Hash.zero }

private theorem honestAsertHeader_time_toNat {k : Nat} (hk : k + 1 < UInt64.size) :
    (honestAsertHeader k).time.toNat = k + 1 := by
  cases k with
  | zero => exact UInt64.toNat_ofNat_of_lt hk
  | succ m => exact UInt64.toNat_ofNat_of_lt hk

private theorem asertDiff_unit_zero (k : Nat) : asertDiff 0 0 k k = 1 := by
  unfold asertDiff
  have hx : ((k : Int) - ((k : Int) - ((0 : Nat) : Int))) = 0 := by omega
  rw [hx]
  decide

private theorem validChainFrom_honestAsert_aux :
    ∀ (n startIdx : Nat), startIdx + n < UInt64.size →
      validChainFrom asertUnitNet startIdx
        (if startIdx = 0 then Hash.zero else headHash (honestAsertHeader (startIdx - 1)))
        startIdx
        ((List.range n).map (fun d => honestAsertHeader (startIdx + d))) = true
  | 0, _, _ => rfl
  | n + 1, startIdx, hlt => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, validChainFrom, Bool.and_eq_true]
    have h0 : startIdx + 0 = startIdx := Nat.add_zero startIdx
    rw [h0]
    have htime : (honestAsertHeader startIdx).time.toNat = startIdx + 1 :=
      honestAsertHeader_time_toNat (by omega)
    constructor
    · unfold validHeaderStep
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      have hprev : (honestAsertHeader startIdx).prev =
          if startIdx = 0 then Hash.zero else headHash (honestAsertHeader (startIdx - 1)) := by
        cases startIdx with
        | zero => rfl
        | succ m => rfl
      have hdiff : asertDiff asertUnitNet.start.toNat asertUnitNet.level.toNat startIdx startIdx = 1 :=
        asertDiff_unit_zero startIdx
      refine ⟨⟨hprev, by omega⟩, ?_⟩
      rw [hdiff]
      exact diffMeets_one _
    · have htail_eq :
          List.map ((fun d => honestAsertHeader (startIdx + d)) ∘ (· + 1)) (List.range n) =
            (List.range n).map (fun d => honestAsertHeader ((startIdx + 1) + d)) := by
        apply List.map_congr_left
        intro d _
        dsimp only [Function.comp]
        congr 1
        omega
      rw [htime, htail_eq]
      have ih := validChainFrom_honestAsert_aux n (startIdx + 1) (by omega)
      simpa using ih

private theorem cumWorkFrom_honestAsert_aux :
    ∀ (n startIdx : Nat), startIdx + n < UInt64.size →
      cumWorkFrom asertUnitNet startIdx startIdx
        ((List.range n).map (fun d => honestAsertHeader (startIdx + d))) = n
  | 0, _, _ => rfl
  | n + 1, startIdx, hlt => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, cumWorkFrom]
    have h0 : startIdx + 0 = startIdx := Nat.add_zero startIdx
    rw [h0]
    have htime : (honestAsertHeader startIdx).time.toNat = startIdx + 1 :=
      honestAsertHeader_time_toNat (by omega)
    have hdiff : asertDiff asertUnitNet.start.toNat asertUnitNet.level.toNat startIdx startIdx = 1 :=
      asertDiff_unit_zero startIdx
    have htail_eq :
        List.map ((fun d => honestAsertHeader (startIdx + d)) ∘ (· + 1)) (List.range n) =
          (List.range n).map (fun d => honestAsertHeader ((startIdx + 1) + d)) := by
      apply List.map_congr_left
      intro d _
      dsimp only [Function.comp]
      congr 1
      omega
    rw [hdiff, htime, htail_eq, cumWorkFrom_honestAsert_aux n (startIdx + 1) (by omega)]
    omega

private theorem validChain_honestAsert (n : Nat) (hn : n < UInt64.size) :
    validChain asertUnitNet ((List.range n).map honestAsertHeader) = true := by
  have h := validChainFrom_honestAsert_aux n 0 (by omega)
  have hmap : (List.range n).map (fun d => honestAsertHeader (0 + d)) =
      (List.range n).map honestAsertHeader := by
    apply List.map_congr_left
    intro d _; simp
  rw [hmap] at h
  simpa [validChain, asertUnitNet] using h

private theorem cumWork_honestAsert (n : Nat) (hn : n < UInt64.size) :
    cumWork asertUnitNet ((List.range n).map honestAsertHeader) = n := by
  have h := cumWorkFrom_honestAsert_aux n 0 (by omega)
  have hmap : (List.range n).map (fun d => honestAsertHeader (0 + d)) =
      (List.range n).map honestAsertHeader := by
    apply List.map_congr_left
    intro d _; simp
  rw [hmap] at h
  simpa [cumWork, asertUnitNet] using h

private def honestAsertBlock (t : Nat) : TreeBlock :=
  ⟨t, t, t, true, honestAsertHeader (t - 1)⟩

/-- Concrete adversary-free (`adv = []`, `delta = 1`), steady-state unit-difficulty
(`asertUnitNet = ⟨0, 0⟩`, `blockWork = 1`) witness inhabiting `VarDiffDeltaTreeExec asertUnitNet`
for any finite horizon `horizon < UInt64.size` (up to `2^64 - 1` seconds ≈ 584 billion years),
discharging axiom consistency over genuine SHA3-256 header linking, monotone `UInt64` timestamps,
`validChain`, and `cumWork`. -/
def honestAsertLineExec (horizon : Nat) (hhor : horizon < UInt64.size) :
    VarDiffDeltaTreeExec asertUnitNet where
  Party := Unit
  delta := 1
  delta_pos := Nat.le_refl 1
  chain := fun r _ => (List.range (min (r - 1) horizon)).map (fun k => honestAsertBlock (k + 1))
  minedAt := fun t => if 1 ≤ t ∧ t ≤ horizon then [honestAsertBlock t] else []
  minedAt_zero := by simp
  minedAt_nodup := fun t => by split <;> simp
  minedAt_round := fun t b hb => by
    split at hb
    · simp only [List.mem_singleton] at hb; subst hb; rfl
    · cases hb
  chain_valid := fun r _ => by
    have hmap :
        ((List.range (min (r - 1) horizon)).map (fun k => honestAsertBlock (k + 1))).map (·.header) =
          (List.range (min (r - 1) horizon)).map honestAsertHeader := by
      rw [List.map_map]
      apply List.map_congr_left
      intro k _
      rfl
    rw [hmap]
    exact validChain_honestAsert (min (r - 1) horizon) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hhor)
  chain_heights := fun r _ i hi => by simp [honestAsertBlock]
  chain_origin := fun r _ b hb => by
    rcases List.mem_map.mp hb with ⟨k, hk, rfl⟩
    have hkr := List.mem_range.mp hk
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : k + 1 < r := by omega
    have h3 : k + 1 ≤ horizon := by omega
    refine ⟨h1, h2, ?_⟩
    simp [honestAsertBlock, h1, h3]
  chain_strict_rounds := fun r _ i hi => by simp [honestAsertBlock]
  tree_ancestry := fun r1 _ r2 _ i h1 h2 _ => by
    simp only [List.length_map, List.length_range] at h1 h2
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro m _ _; simp [honestAsertBlock]
  workLo := fun b => b.height - 1
  blockWork := fun _ => 1
  blockWork_pos := fun _ => Nat.le_refl 1
  chain_work_match := fun r _ i hi => by
    simp only [List.length_map, List.length_range] at hi
    have htake_eq : ∀ m, m ≤ min (r - 1) horizon →
        (((List.range (min (r - 1) horizon)).map (fun k => honestAsertBlock (k + 1))).map (·.header)).take m =
          (List.range m).map honestAsertHeader := by
      intro m hm
      apply List.ext_getElem
      · simp [List.length_take]; omega
      · intro k hk1 hk2
        simp only [List.length_take, List.length_map, List.length_range] at hk1
        rw [List.getElem_take, List.getElem_map, List.getElem_map, List.getElem_range,
            List.getElem_map, List.getElem_range]
        rfl
    have hi_le : i ≤ min (r - 1) horizon := by omega
    have hi1_le : i + 1 ≤ min (r - 1) horizon := by omega
    dsimp only
    rw [htake_eq i hi_le, htake_eq (i + 1) hi1_le]
    have hc1 := cumWork_honestAsert i (by omega)
    have hc2 := cumWork_honestAsert (i + 1) (by omega)
    simp [honestAsertBlock, hc1, hc2]
  honest_parent := fun t b hb _ => by
    split at hb
    · rename_i ht
      simp only [List.mem_singleton] at hb; subst hb
      have hmin : min (t - 1) horizon = t - 1 := by omega
      refine ⟨ht.1, (), ?_, fun r' _ hmem => ?_⟩
      · have hmap :
            ((List.range (min (t - 1) horizon)).map (fun k => honestAsertBlock (k + 1))).map (·.header) =
              (List.range (t - 1)).map honestAsertHeader := by
          rw [hmin, List.map_map]
          apply List.map_congr_left
          intro k _; rfl
        rw [hmap, cumWork_honestAsert (t - 1) (by omega)]
        rfl
      · rcases List.mem_map.mp hmem with ⟨k, hk, heq⟩
        have hkr := List.mem_range.mp hk
        have hkt : k + 1 = t := congrArg TreeBlock.minedRound heq
        rw [hmin]
        refine ⟨((List.range (min (r' - 1) horizon)).drop (t - 1)).map (fun m => honestAsertBlock (m + 1)), ?_⟩
        rw [← List.map_append]
        congr 1
        conv => rhs; rw [← List.take_append_drop (t - 1) (List.range (min (r' - 1) horizon))]
        congr 1
        apply List.ext_getElem (by simp; omega)
        intro m _ _; simp
    · cases hb
  honest_block_work_delivery := fun t b hb _ r' _ hdel => by
    split at hb
    · rename_i ht
      simp only [List.mem_singleton] at hb; subst hb
      have hmap :
          ((List.range (min (r' - 1) horizon)).map (fun k => honestAsertBlock (k + 1))).map (·.header) =
            (List.range (min (r' - 1) horizon)).map honestAsertHeader := by
        rw [List.map_map]
        apply List.map_congr_left
        intro k _; rfl
      rw [hmap, cumWork_honestAsert (min (r' - 1) horizon) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hhor)]
      dsimp only [honestAsertBlock]
      omega
    · cases hb
  chain_work_delivery := fun r r' _ _ hdel => by
    have hmap : ∀ n,
        ((List.range n).map (fun k => honestAsertBlock (k + 1))).map (·.header) =
          (List.range n).map honestAsertHeader := by
      intro n
      rw [List.map_map]
      apply List.map_congr_left
      intro k _; rfl
    rw [hmap, hmap,
        cumWork_honestAsert (min (r - 1) horizon) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hhor),
        cumWork_honestAsert (min (r' - 1) horizon) (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hhor)]
    omega

/-- **Adversary-Free Baseline Witness (`honestAsertLineExec_typical`)**:
Concrete adversary-free baseline execution (`advWork = 0`): for any finite horizon
`horizon < UInt64.size` (e.g. `2^60` rounds ≈ 36 billion years of 1-second Kindelia blocks)
and any parameters with `1 ≤ minWindow` and `boundaryCount + extraWork ≤ minWindow`,
`honestAsertLineExec horizon hhor` satisfies `VarDiffTypicalExecution`! -/
theorem honestAsertLineExec_typical (horizon : Nat) (hhor : horizon < UInt64.size)
    (minWindow boundaryCount extraWork : Nat)
    (hmw : 1 ≤ minWindow) (hbudget : boundaryCount + extraWork ≤ minWindow) :
    (honestAsertLineExec horizon hhor).VarDiffTypicalExecution
      horizon minWindow minWindow boundaryCount extraWork := by
  have hconv_every : ∀ t, 1 ≤ t → t ≤ horizon →
      (honestAsertLineExec horizon hhor).isConvRound t = true := by
    intro t ht1 ht2
    unfold isConvRound honestMinedAt
    have hcond : 1 ≤ t ∧ t ≤ horizon := ⟨ht1, ht2⟩
    simp only [honestAsertLineExec, hcond, and_self, ↓reduceIte, honestAsertBlock,
      List.filter_cons, List.filter_nil, List.length_cons, List.length_nil,
      List.range_one, List.all_cons, List.all_nil, Bool.and_true]
    have h0 : (0 == 0) = true := rfl
    have hlen1 : (0 + 1 == 1) = true := rfl
    rw [hlen1, h0, Bool.true_or]
    rfl
  have hconvRounds_eq : ∀ a len, 1 ≤ a → a + len ≤ horizon →
      (honestAsertLineExec horizon hhor).convRoundsIn a len = vdWindowRounds a len := by
    intro a len ha hle
    unfold convRoundsIn
    rw [List.filter_eq_self]
    intro t ht
    have ⟨ht1, ht2⟩ := mem_vdWindowRounds.mp ht
    exact hconv_every t (by omega) (by omega)
  have hconvWork_eq : ∀ a len, 1 ≤ a → a + len ≤ horizon →
      (honestAsertLineExec horizon hhor).convWork a len = len := by
    intro a len ha hle
    unfold convWork
    rw [hconvRounds_eq a len ha hle]
    have hsum1 : ∀ l : List Nat, (l.map (fun _ => (1 : Nat))).sum = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ xs ih => simp [ih]; omega
    change ((vdWindowRounds a len).map (fun _ => (1 : Nat))).sum = len
    rw [hsum1]
    simp [vdWindowRounds]
  have hadvWork_zero : ∀ a len, (honestAsertLineExec horizon hhor).advWork a len = 0 := by
    intro a len
    unfold advWork advBlocksIn
    suffices h : (vdWindowRounds a len).flatMap (honestAsertLineExec horizon hhor).advMinedAt = [] by
      simp [h]
    rw [List.flatMap_eq_nil_iff]
    intro t _
    unfold advMinedAt
    if ht : 1 ≤ t ∧ t ≤ horizon then
      simp [honestAsertLineExec, ht, honestAsertBlock]
    else
      simp [honestAsertLineExec, ht]
  have hmaxConv_le : ∀ a len, (honestAsertLineExec horizon hhor).maxConvWork a len ≤ 1 := by
    intro a len
    unfold maxConvWork
    have hfold : ∀ (l : List Nat) (acc : Nat), acc ≤ 1 →
        l.foldl (fun m _ => Nat.max m 1) acc ≤ 1 := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons _ xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        exact ih (Nat.max acc 1) (Nat.max_le.mpr ⟨h, Nat.le_refl 1⟩)
    exact hfold _ 0 (by omega)
  exact {
    minWindow_pos := hmw
    minConvWork_pos := by omega
    convWork_lower := fun a len ha hlen hhor' => by
      rw [hconvWork_eq a len ha hhor']
      exact hlen
    convWork_dom := fun a len ha hlen hhor' => by
      rw [hconvWork_eq a len ha hhor', hadvWork_zero]
      have hm := hmaxConv_le a len
      have hmul : boundaryCount * (honestAsertLineExec horizon hhor).maxConvWork a len ≤ boundaryCount := by
        simpa using Nat.mul_le_mul_left boundaryCount hm
      omega
  }

/-- Ground-term adversary-free baseline check (`advWork = 0`): `honestAsertLineExec (2 ^ 60)`
(36 billion years of 1-second Kindelia blocks) satisfies `VarDiffTypicalExecution` for Common
Prefix (`3, 1`), Chain Quality (`2, 2`), and Chain Growth (`minConvWork = 4`) simultaneously! -/
theorem honestAsertLineExec_36Byear_typical :
    let E := honestAsertLineExec (2 ^ 60) (by decide)
    E.VarDiffTypicalExecution (2 ^ 60) 4 4 3 1 ∧
    E.VarDiffTypicalExecution (2 ^ 60) 4 4 2 2 :=
  ⟨honestAsertLineExec_typical (2 ^ 60) (by decide) 4 3 1 (by decide) (by decide),
   honestAsertLineExec_typical (2 ^ 60) (by decide) 4 2 2 (by decide) (by decide)⟩

end VarDiffDeltaTreeExec

export VarDiffDeltaTreeExec (
  VarDiffTypicalExecution
  convBlock_work_interval_disjoint_honest
  convBlock_work_strict_mono
  varDiff_typical_implies_workChainGrowth
  varDiff_typical_implies_workChainQuality
  varDiff_typical_implies_commonPrefix
  asertUnitNet
  honestAsertHeader
  honestAsertLineExec
  honestAsertLineExec_typical
  honestAsertLineExec_36Byear_typical
)

end Kindliad.Chain
