import Kindliad.Machine.Ir

/-!
# Cycle-Breaking Parallel Slot-Move Scheduler (`Kindliad.Machine.ParallelMoves`)

Mechanizes pure `emitParallelMoves (fromSlot top : Nat) (src : Array Nat) : Array IrOp × Nat`
(matching `nanobend.c:moves_emit` / `lower.rs:emit_parallel_moves`) with zero `partial def`,
and proves its complete functional-graph specification (`execMoves_spec` and `execMoves_spec_nonFixed`):

1. **Exact Simultaneous Assignment:** Under `NonFixedDistinctInDest` (in particular, `SrcDistinctInDest`),
   executing the emitted `IrOp.mov` sequence maps `σ' (fromSlot + i) = σ src[i]` for all `i < src.size`.
2. **Exact Frame Preservation:** Every slot outside `[fromSlot, fromSlot + src.size) ∪ [top, newTop)`
   (in particular every slot `< fromSlot` or `≥ newTop`, and every slot in `[fromSlot + src.size, top)`)
   is completely untouched.
3. **Tight Linear Op & Temp-Slot Bounds:** `ops.size ≤ (3 * src.size) / 2` (hence `≤ 2 * src.size`)
   and `newTop ≤ top + src.size / 2`.
4. **IR Execution Bridge (`evalIrSteps_execMoves`):** Every emitted `IrOp.mov` only reads populated
   slots whenever all non-fixed inputs are populated, so `evalIrSteps` executes the emitted moves
   straight-line in `ops.size` steps without touching `EvalState`.
-/

namespace Kindliad.Machine

open Kindliad.NanoBend

/-! ## 1. Pure Parallel Move Scheduler (`emitParallelMoves`) -/

/-- Internal scheduler state threading current source locations, reverse-reader map `byArr`,
temp-slot watermark `curTop`, and emitted `IrOp.mov` buffer. -/
structure PMState where
  curSrc : Array Nat
  byArr  : Array Nat
  curTop : Nat
  ops    : Array IrOp
  deriving Repr, Inhabited

/-- Populate `byArr[src[j] - fromSlot] := j` for indices `0 .. k - 1` where `src[j]` lies in
`[fromSlot, fromSlot + n)` and `src[j] ≠ fromSlot + j`. -/
def initByAux (fromSlot : Nat) (src : Array Nat) : Nat → Array Nat → Array Nat
  | 0, byArr => byArr
  | k + 1, byArr =>
    let by1 := initByAux fromSlot src k byArr
    let n := src.size
    if hk : k < n then
      let s := src[k]
      if fromSlot ≤ s ∧ s < fromSlot + n ∧ s ≠ fromSlot + k then
        by1.setIfInBounds (s - fromSlot) k
      else by1
    else by1

def initBy (fromSlot : Nat) (src : Array Nat) : Array Nat :=
  initByAux fromSlot src src.size (Array.replicate src.size src.size)

/-- Drain a single move chain starting at target index `j`, emitting `Mov (fromSlot + j) curSrc[j]`
and following back-edges inside `[fromSlot, fromSlot + n)` until hitting a fixed index or an external
source. Structurally recursive on `fuel` (`fuel = n` always suffices since each step fixes one index). -/
def drainChain (fromSlot n : Nat) : Nat → Nat → PMState → PMState
  | 0, _, st => st
  | fuel + 1, j, st =>
    if hj : j < st.curSrc.size then
      let d := fromSlot + j
      let s := st.curSrc[j]
      if s == d then st
      else
        let ops1 := st.ops.push (.mov d s)
        let curSrc1 := st.curSrc.set j d hj
        if fromSlot ≤ s ∧ s < fromSlot + n then
          let j' := s - fromSlot
          let by1 := st.byArr.setIfInBounds j' n
          drainChain fromSlot n fuel j' { st with curSrc := curSrc1, byArr := by1, ops := ops1 }
        else
          { st with curSrc := curSrc1, ops := ops1 }
    else st

/-- Phase 1 (`i = 0 .. k - 1`): drain every acyclic chain rooted at an unread destination (`byArr[j] == n`). -/
def phase1Aux (fromSlot n : Nat) : Nat → PMState → PMState
  | 0, st => st
  | k + 1, st =>
    let st1 := phase1Aux fromSlot n k st
    if hk : k < st1.byArr.size then
      if st1.byArr[k] == n then
        drainChain fromSlot n n k st1
      else st1
    else st1

/-- Phase 2 (`i = 0 .. k - 1`): break every remaining cycle by saving `fromSlot + j` to a fresh
temp slot `curTop`, redirecting `byArr[j]` to `curTop`, and draining the resulting open chain. -/
def phase2Aux (fromSlot n : Nat) : Nat → PMState → PMState
  | 0, st => st
  | k + 1, st =>
    let st1 := phase2Aux fromSlot n k st
    if hk : k < st1.byArr.size then
      let r := st1.byArr[k]
      if r < n then
        let tmp := st1.curTop
        let ops1 := st1.ops.push (.mov tmp (fromSlot + k))
        let curSrc1 := st1.curSrc.setIfInBounds r tmp
        let by1 := st1.byArr.set k n hk
        drainChain fromSlot n n k
          { curSrc := curSrc1, byArr := by1, curTop := tmp + 1, ops := ops1 }
      else
        drainChain fromSlot n n k st1
    else st1

/-- Pure parallel slot-move scheduler (`moves_emit`), moving `src[i] ↦ fromSlot + i` simultaneously
using fresh temp slots starting at `top`. Returns `(emittedMoves, newTop)`. -/
def emitParallelMoves (fromSlot top : Nat) (src : Array Nat) : Array IrOp × Nat :=
  let n := src.size
  let st0 : PMState :=
    { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] }
  let st1 := phase1Aux fromSlot n n st0
  let st2 := phase2Aux fromSlot n n st1
  (st2.ops, st2.curTop)

/-! ## 2. Pure Move Execution and Preconditions -/

/-- Pure semantic effect of a single `IrOp.mov` on `SlotEnv`. -/
def execMovOp (op : IrOp) (σ : SlotEnv) : SlotEnv :=
  match op with
  | .mov dst src => fun k => if k == dst then σ src else σ k
  | _ => σ

/-- Execute an array of `IrOp.mov` instructions left-to-right on `σ`. -/
def execMoves (ops : Array IrOp) (σ : SlotEnv) : SlotEnv :=
  ops.foldl (fun acc op => execMovOp op acc) σ

@[simp] theorem execMoves_empty (σ : SlotEnv) : execMoves #[] σ = σ := rfl

theorem execMoves_push (ops : Array IrOp) (op : IrOp) (σ : SlotEnv) :
    execMoves (ops.push op) σ = execMovOp op (execMoves ops σ) := by
  simp [execMoves]

@[simp] theorem execMovOp_mov_self (dst src : Slot) (σ : SlotEnv) :
    execMovOp (.mov dst src) σ dst = σ src := by
  simp [execMovOp]

@[simp] theorem execMovOp_mov_ne (dst src : Slot) (σ : SlotEnv) {k : Slot} (h : k ≠ dst) :
    execMovOp (.mov dst src) σ k = σ k := by
  simp [execMovOp, beq_eq_false_iff_ne.mpr h]

/-- Strict distinctness inside the destination range `[fromSlot, fromSlot + n)`. -/
def SrcDistinctInDest (fromSlot : Nat) (src : Array Nat) : Prop :=
  ∀ i j (hi : i < src.size) (hj : j < src.size),
    i ≠ j → fromSlot ≤ src[i] → src[i] < fromSlot + src.size → src[i] ≠ src[j]

/-- Relaxed distinctness only on non-fixed indices (`src[i] ≠ fromSlot + i`): allows dummy fixed
self-moves `src[i] = fromSlot + i` (as in D6 unboxed spine calls) to share slot numbers with a
non-fixed source. -/
def NonFixedDistinctInDest (fromSlot : Nat) (src : Array Nat) : Prop :=
  ∀ i j (hi : i < src.size) (hj : j < src.size),
    i ≠ j → src[i] ≠ fromSlot + i → src[j] ≠ fromSlot + j →
    fromSlot ≤ src[i] → src[i] < fromSlot + src.size → src[i] ≠ src[j]

theorem NonFixedDistinctInDest.of_srcDistinct {fromSlot : Nat} {src : Array Nat}
    (h : SrcDistinctInDest fromSlot src) : NonFixedDistinctInDest fromSlot src :=
  fun i j hi hj hne _ _ hlo hhi => h i j hi hj hne hlo hhi

/-- Every emitted op in `ops` is an `IrOp.mov` reading a populated slot on the intermediate `SlotEnv`. -/
def MovesDefined (ops : Array IrOp) (σ0 : SlotEnv) : Prop :=
  ∀ i (hi : i < ops.size),
    ∃ dst s, ops[i] = .mov dst s ∧ ((execMoves (ops.extract 0 i) σ0) s).isSome = true

theorem MovesDefined.empty (σ0 : SlotEnv) : MovesDefined #[] σ0 :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

private theorem extract_push_lt {α : Type} (xs : Array α) (x : α) {i : Nat} (hi : i < xs.size) :
    (xs.push x).extract 0 i = xs.extract 0 i := by
  apply Array.ext
  · simp [Array.size_extract, Array.size_push]; omega
  · intro j h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    have hj : j < xs.size := by simp [Array.size_extract] at h2; omega
    exact Array.getElem_push_lt hj

private theorem extract_push_size {α : Type} (xs : Array α) (x : α) :
    (xs.push x).extract 0 xs.size = xs := by
  apply Array.ext
  · simp [Array.size_push]
  · intro j h1 h2
    simp only [Array.getElem_extract, Nat.zero_add]
    exact Array.getElem_push_lt h2

theorem MovesDefined.push_mov {ops : Array IrOp} {σ0 : SlotEnv} {dst s : Slot}
    (h : MovesDefined ops σ0) (hs : (execMoves ops σ0 s).isSome = true) :
    MovesDefined (ops.push (.mov dst s)) σ0 := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hlt : i < ops.size
  · rw [Array.getElem_push_lt hlt, extract_push_lt ops _ hlt]
    exact h i hlt
  · have heq : i = ops.size := by omega
    subst heq
    rw [Array.getElem_push_eq, extract_push_size]
    exact ⟨dst, s, rfl, hs⟩

/-! ## 3. Finite-Set Counting & Pigeonhole Helpers (Zero Mathlib) -/

/-- Count of fixed indices `k < arr.size` satisfying `arr[k] == fromSlot + k`. -/
def fixedCount (fromSlot : Nat) (arr : Array Nat) : Nat :=
  ((List.range arr.size).filter fun k =>
    match arr[k]? with
    | some v => v == fromSlot + k
    | none => false).length

private theorem fixedCount_le (fromSlot : Nat) (arr : Array Nat) :
    fixedCount fromSlot arr ≤ arr.size := by
  unfold fixedCount
  have h1 := List.length_filter_le
    (fun k => match arr[k]? with | some v => v == fromSlot + k | none => false)
    (List.range arr.size)
  simpa [List.length_range] using h1

private theorem list_filter_length_point_change (l : List Nat) (hnd : l.Nodup)
    (p q : Nat → Bool) (j : Nat) (hmem : j ∈ l)
    (hother : ∀ x ∈ l, x ≠ j → p x = q x) :
    (l.filter q).length + (if p j then 1 else 0) =
      (l.filter p).length + (if q j then 1 else 0) := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hja | hmem'
    · subst hja
      have hEq : rest.filter q = rest.filter p :=
        List.filter_congr fun x hx => (hother x (List.mem_cons_of_mem j hx)
          (fun hxj => hnd.1 (hxj ▸ hx))).symm
      simp only [List.filter_cons, hEq]
      cases p j <;> cases q j <;> simp <;> omega
    · have hne : a ≠ j := fun h => hnd.1 (h ▸ hmem')
      have ha : p a = q a := hother a (List.mem_cons_self ..) hne
      have hsub := ih hnd.2 hmem' (fun x hx => hother x (List.mem_cons_of_mem a hx))
      simp only [List.filter_cons, ha]
      cases q a <;> simp <;> omega

private theorem getElem_set_ne' {α : Type} {xs : Array α} {i j : Nat} {v : α}
    {hi : i < xs.size} {hj : j < (xs.set i v hi).size} (h : i ≠ j) :
    (xs.set i v hi)[j]'hj = xs[j]'(by rw [Array.size_set] at hj; exact hj) :=
  Array.getElem_set_ne hi (by rw [Array.size_set] at hj; exact hj) h

private theorem fixedCount_set_fix {fromSlot : Nat} {arr : Array Nat} {j : Nat}
    (hj : j < arr.size) (hne : arr[j] ≠ fromSlot + j) :
    fixedCount fromSlot (arr.set j (fromSlot + j) hj) = fixedCount fromSlot arr + 1 := by
  unfold fixedCount
  rw [Array.size_set]
  let p : Nat → Bool := fun k => match arr[k]? with | some v => v == fromSlot + k | none => false
  let q : Nat → Bool := fun k =>
    match (arr.set j (fromSlot + j) hj)[k]? with | some v => v == fromSlot + k | none => false
  have hchg := list_filter_length_point_change (List.range arr.size) List.nodup_range p q j
    (List.mem_range.mpr hj) fun x hx hxj => by
      have hxlt := List.mem_range.mp hx
      have hxlt' : x < (arr.set j (fromSlot + j) hj).size := by rw [Array.size_set]; exact hxlt
      dsimp only [p, q]
      rw [Array.getElem?_eq_getElem hxlt, Array.getElem?_eq_getElem hxlt',
          getElem_set_ne' (Ne.symm hxj)]
  have hpj : p j = false := by
    dsimp only [p]
    rw [Array.getElem?_eq_getElem hj]
    exact beq_eq_false_iff_ne.mpr hne
  have hqj : q j = true := by
    have hj' : j < (arr.set j (fromSlot + j) hj).size := by rw [Array.size_set]; exact hj
    dsimp only [q]
    rw [Array.getElem?_eq_getElem hj', Array.getElem_set_self]
    simp
  simp only [hpj, hqj, Bool.false_eq_true, ↓reduceIte] at hchg
  change ((List.range arr.size).filter q).length = ((List.range arr.size).filter p).length + 1
  omega

private theorem fixedCount_set_nonfix {fromSlot : Nat} {arr : Array Nat} {j v : Nat}
    (hj : j < arr.size) (hne1 : arr[j] ≠ fromSlot + j) (hne2 : v ≠ fromSlot + j) :
    fixedCount fromSlot (arr.set j v hj) = fixedCount fromSlot arr := by
  unfold fixedCount
  rw [Array.size_set]
  let p : Nat → Bool := fun k => match arr[k]? with | some x => x == fromSlot + k | none => false
  let q : Nat → Bool := fun k =>
    match (arr.set j v hj)[k]? with | some x => x == fromSlot + k | none => false
  have hchg := list_filter_length_point_change (List.range arr.size) List.nodup_range p q j
    (List.mem_range.mpr hj) fun x hx hxj => by
      have hxlt := List.mem_range.mp hx
      have hxlt' : x < (arr.set j v hj).size := by rw [Array.size_set]; exact hxlt
      dsimp only [p, q]
      rw [Array.getElem?_eq_getElem hxlt, Array.getElem?_eq_getElem hxlt',
          getElem_set_ne' (Ne.symm hxj)]
  have hpj : p j = false := by
    dsimp only [p]
    rw [Array.getElem?_eq_getElem hj]
    exact beq_eq_false_iff_ne.mpr hne1
  have hqj : q j = false := by
    have hj' : j < (arr.set j v hj).size := by rw [Array.size_set]; exact hj
    dsimp only [q]
    rw [Array.getElem?_eq_getElem hj', Array.getElem_set_self]
    exact beq_eq_false_iff_ne.mpr hne2
  simp only [hpj, hqj, Bool.false_eq_true, ↓reduceIte] at hchg
  change ((List.range arr.size).filter q).length = ((List.range arr.size).filter p).length
  omega

private theorem fixedCount_lt_of_unfixed {fromSlot : Nat} {arr : Array Nat} {j : Nat}
    (hj : j < arr.size) (hne : arr[j] ≠ fromSlot + j) :
    fixedCount fromSlot arr + 1 ≤ arr.size := by
  have hinc := fixedCount_set_fix hj hne
  have hle := fixedCount_le fromSlot (arr.set j (fromSlot + j) hj)
  rw [Array.size_set] at hle
  omega

private theorem fixedCount_lt2_of_two_unfixed {fromSlot : Nat} {arr : Array Nat} {j k : Nat}
    (hj : j < arr.size) (hk : k < arr.size) (hjk : j ≠ k)
    (hnej : arr[j] ≠ fromSlot + j) (hnek : arr[k] ≠ fromSlot + k) :
    fixedCount fromSlot arr + 2 ≤ arr.size := by
  have hfc1 := fixedCount_set_fix hj hnej
  have hk1 : k < (arr.set j (fromSlot + j) hj).size := by rw [Array.size_set]; exact hk
  have hnek1 : (arr.set j (fromSlot + j) hj)[k]'hk1 ≠ fromSlot + k := by
    rw [getElem_set_ne' hjk]
    exact hnek
  have hfc2 := fixedCount_set_fix hk1 hnek1
  have hle := fixedCount_le fromSlot ((arr.set j (fromSlot + j) hj).set k (fromSlot + k) hk1)
  rw [Array.size_set, Array.size_set] at hle
  omega

private theorem mem_of_nodup_subset_eq_length {A B : List Nat}
    (hA : A.Nodup) (hB : B.Nodup) (hsub : ∀ x ∈ A, x ∈ B) (hlen : A.length = B.length) :
    ∀ y ∈ B, y ∈ A := by
  induction A generalizing B with
  | nil =>
    intro y hy
    cases B with
    | nil => simp at hy
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    let B' := B.erase a
    have hB'nd : B'.Nodup := hB.erase a
    have hB'len : rest.length = B'.length := by
      have he : B'.length = B.length - 1 := List.length_erase_of_mem haB
      simp only [List.length_cons] at hlen
      omega
    have hsub' : ∀ x ∈ rest, x ∈ B' := fun x hx =>
      (List.mem_erase_of_ne (fun hxa => hA.1 (by rw [← hxa]; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    intro y hy
    by_cases hya : y = a
    · exact hya ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem a (ih hA.2 hB'nd hsub' hB'len y ((List.mem_erase_of_ne hya).mpr hy))

private theorem nodup_map_of_inj_on {L : List Nat} {f : Nat → Nat}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hba ▸ hb)

/-- Finite pigeonhole surjectivity on `{m < n | P m = true}`: any injective endomap is surjective. -/
private theorem fin_inj_surj {n : Nat} {P : Nat → Bool} {f : Nat → Nat}
    (hmap : ∀ m < n, P m = true → f m < n ∧ P (f m) = true)
    (hinj : ∀ m1 m2, m1 < n → m2 < n → P m1 = true → P m2 = true → f m1 = f m2 → m1 = m2) :
    ∀ y < n, P y = true → ∃ x < n, P x = true ∧ f x = y := by
  let L := (List.range n).filter P
  have hLnd : L.Nodup := List.nodup_range.filter P
  have hMnd : (L.map f).Nodup := by
    apply nodup_map_of_inj_on hLnd
    intro x hx y hy hxy
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    exact hinj x y (List.mem_range.mp hx'.1) (List.mem_range.mp hy'.1) hx'.2 hy'.2 hxy
  have hsub : ∀ z ∈ L.map f, z ∈ L := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
    have hm' := List.mem_filter.mp hm
    obtain ⟨hfm, hPfm⟩ := hmap m (List.mem_range.mp hm'.1) hm'.2
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hfm, hPfm⟩
  have hlen : (L.map f).length = L.length := List.length_map f
  intro y hy hPy
  have hyL : y ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr hy, hPy⟩
  have hyM : y ∈ L.map f := mem_of_nodup_subset_eq_length hMnd hLnd hsub hlen y hyL
  rcases List.mem_map.mp hyM with ⟨x, hx, hfx⟩
  have hx' := List.mem_filter.mp hx
  exact ⟨x, List.mem_range.mp hx'.1, hx'.2, hfx⟩

/-! ## 4. Loop Invariant (`PMInv`) and Step Preservation Proofs -/

/-- Master invariant maintained across `initBy`, `drainChain`, `phase1Aux`, and `phase2Aux`.
`slack` is `0` at every outer loop boundary and temporarily `2` between saving a cycle head to `tmp`
and draining its cycle (which fixes ≥ 2 vertices, restoring `slack = 0`). -/
structure PMInv (fromSlot top : Nat) (src0 : Array Nat) (σ0 : SlotEnv) (slack : Nat) (st : PMState) : Prop where
  src_size      : st.curSrc.size = src0.size
  by_size       : st.byArr.size = src0.size
  top_ge        : fromSlot + src0.size ≤ top
  curTop_ge     : top ≤ st.curTop
  src_lt        : ∀ j (hj : j < st.curSrc.size), st.curSrc[j] < st.curTop
  distinct      : NonFixedDistinctInDest fromSlot st.curSrc
  fixed_of_init : ∀ j (hj : j < src0.size),
    src0[j] = fromSlot + j → st.curSrc[j]'(by rw [src_size]; exact hj) = fromSlot + j
  by_le         : ∀ k (hk : k < st.byArr.size), st.byArr[k] ≤ src0.size
  by_sound      : ∀ k (hk : k < st.byArr.size), st.byArr[k] < src0.size →
    ∃ hbk : st.byArr[k] < st.curSrc.size,
      st.curSrc[st.byArr[k]]'hbk = fromSlot + k ∧ st.byArr[k] ≠ k
  by_complete   : ∀ j k (hj : j < st.curSrc.size) (hk : k < st.byArr.size),
    st.curSrc[j] = fromSlot + k → j ≠ k → st.byArr[k] = j
  val_eq        : ∀ j (hj : j < st.curSrc.size),
    execMoves st.ops σ0 (st.curSrc[j]) = σ0 (src0[j]'(by omega))
  frame         : ∀ s,
    (s < fromSlot ∨ (fromSlot + src0.size ≤ s ∧ s < top) ∨ st.curTop ≤ s) →
    execMoves st.ops σ0 s = σ0 s
  ops_le        : st.ops.size ≤ fixedCount fromSlot st.curSrc + (st.curTop - top)
  temps_le      : 2 * (st.curTop - top) ≤ fixedCount fromSlot st.curSrc + slack
  defined       : (∀ j (hj : j < src0.size), src0[j] ≠ fromSlot + j → (σ0 src0[j]).isSome = true) →
    MovesDefined st.ops σ0

private theorem initByAux_inv (fromSlot : Nat) (src : Array Nat)
    (hdist : NonFixedDistinctInDest fromSlot src) :
    ∀ k (hk : k ≤ src.size),
      let b := initByAux fromSlot src k (Array.replicate src.size src.size)
      b.size = src.size ∧
      (∀ m (hm : m < b.size), b[m] ≤ src.size) ∧
      (∀ m (hm : m < b.size), b[m] < src.size →
        ∃ hbm : b[m] < src.size, b[m] < k ∧ src[b[m]]'hbm = fromSlot + m ∧ b[m] ≠ m) ∧
      (∀ j m (hj : j < k) (hm : m < b.size),
        src[j]'(by omega) = fromSlot + m → j ≠ m → b[m] = j)
  | 0, _ => by
    refine ⟨by simp [initByAux], ?_, ?_, fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    · intro m hm; simp [initByAux]
    · intro m hm hlt; simp [initByAux] at hlt
  | k + 1, hk => by
    have ih := initByAux_inv fromSlot src hdist k (by omega)
    rcases ih with ⟨hsz, hle, hsound, hcomp⟩
    generalize hb1 : initByAux fromSlot src k (Array.replicate src.size src.size) = b1 at hsz hle hsound hcomp
    have hklt : k < src.size := by omega
    by_cases hcond : fromSlot ≤ src[k] ∧ src[k] < fromSlot + src.size ∧ src[k] ≠ fromSlot + k
    · obtain ⟨hlo, hhi, hne⟩ := hcond
      let idx := src[k] - fromSlot
      have hidx : idx < b1.size := by dsimp only [idx]; omega
      have hstep : initByAux fromSlot src (k + 1) (Array.replicate src.size src.size) =
          b1.set idx k hidx := by
        simp only [initByAux, hklt, ↓reduceDIte, hb1]
        split
        · simp [idx, Array.setIfInBounds, hidx]
        · rename_i hneg; exact absurd ⟨hlo, hhi, hne⟩ hneg
      dsimp only
      rw [hstep]
      refine ⟨by rw [Array.size_set, hsz], ?_, ?_, ?_⟩
      · intro m hm
        by_cases hmi : m = idx
        · subst hmi; rw [Array.getElem_set_self]; omega
        · rw [getElem_set_ne' (Ne.symm hmi)]; exact hle m (by rw [Array.size_set] at hm; exact hm)
      · intro m hm hlt
        by_cases hmi : m = idx
        · subst hmi
          rw [Array.getElem_set_self]
          exact ⟨hklt, by omega, by dsimp [idx]; omega, by dsimp [idx]; omega⟩
        · rw [getElem_set_ne' (Ne.symm hmi)] at hlt ⊢
          obtain ⟨hbm, hblt, hsrc, hbne⟩ := hsound m (by rw [Array.size_set] at hm; exact hm) hlt
          exact ⟨hbm, by omega, hsrc, hbne⟩
      · intro j m hj hm hsrc hjm
        by_cases hmi : m = idx
        · subst hmi
          rw [Array.getElem_set_self]
          by_cases hjk : j = k
          · exact hjk.symm
          · exfalso
            have hsrc_eq : src[j]'(by omega) = src[k] := by dsimp [idx] at hsrc; omega
            have hne_j : src[j]'(by omega) ≠ fromSlot + j := by dsimp [idx] at hsrc; omega
            exact hdist j k (by omega) hklt hjk hne_j hne (by omega) (by omega) hsrc_eq
        · rw [getElem_set_ne' (Ne.symm hmi)]
          have hjk : j ≠ k := by intro heq; subst heq; dsimp [idx] at hmi; omega
          exact hcomp j m (by omega) (by rw [Array.size_set] at hm; exact hm) hsrc hjm
    · have hstep : initByAux fromSlot src (k + 1) (Array.replicate src.size src.size) = b1 := by
        simp only [initByAux, hklt, ↓reduceDIte, hb1, hcond, ↓reduceIte]
      dsimp only
      rw [hstep]
      refine ⟨hsz, hle, ?_, ?_⟩
      · intro m hm hlt
        obtain ⟨hbm, hblt, hsrc, hbne⟩ := hsound m hm hlt
        exact ⟨hbm, by omega, hsrc, hbne⟩
      · intro j m hj hm hsrc hjm
        by_cases hjk : j = k
        · subst hjk
          exfalso
          apply hcond
          exact ⟨by omega, by omega, by omega⟩
        · exact hcomp j m (by omega) hm hsrc hjm

private theorem pmInv_init {fromSlot top : Nat} {src : Array Nat} {σ0 : SlotEnv}
    (htop : fromSlot + src.size ≤ top)
    (hsrc : ∀ j (hj : j < src.size), src[j] < top)
    (hdist : NonFixedDistinctInDest fromSlot src) :
    PMInv fromSlot top src σ0 0
      { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] } := by
  obtain ⟨hsz, hle, hsound, hcomp⟩ := initByAux_inv fromSlot src hdist src.size (Nat.le_refl _)
  exact
    { src_size := rfl
      by_size := hsz
      top_ge := htop
      curTop_ge := Nat.le_refl _
      src_lt := hsrc
      distinct := hdist
      fixed_of_init := fun _ _ h => h
      by_le := hle
      by_sound := fun k hk hlt =>
        let ⟨hbk, _, hs, hne⟩ := hsound k hk hlt; ⟨hbk, hs, hne⟩
      by_complete := fun j k hj hk => hcomp j k hj hk
      val_eq := fun _ _ => rfl
      frame := fun _ _ => rfl
      ops_le := by simp
      temps_le := by simp
      defined := fun _ => MovesDefined.empty σ0 }

/-- `drainChain` preserves `PMInv`, keeps `curTop` unchanged, monotonically preserves fixed indices,
strictly increases `fixedCount` when `curSrc[j] ≠ fromSlot + j`, fixes `j`, and fixes every `k`
whose `byArr[k]` transitions from `< n` to `n`. -/
private theorem drainChain_preserves {fromSlot top : Nat} {src0 : Array Nat} {σ0 : SlotEnv} {slack : Nat} :
    ∀ (fuel j : Nat) (st : PMState) (hinv : PMInv fromSlot top src0 σ0 slack st)
      (hj : j < src0.size),
      st.byArr[j]'(by rw [hinv.by_size]; exact hj) = src0.size →
      src0.size - fixedCount fromSlot st.curSrc ≤ fuel →
      let st' := drainChain fromSlot src0.size fuel j st
      ∃ (hinv' : PMInv fromSlot top src0 σ0 slack st'),
        st'.curTop = st.curTop ∧
        fixedCount fromSlot st.curSrc ≤ fixedCount fromSlot st'.curSrc ∧
        (∀ k (hk : k < src0.size),
          st.curSrc[k]'(by rw [hinv.src_size]; exact hk) = fromSlot + k →
          st'.curSrc[k]'(by rw [hinv'.src_size]; exact hk) = fromSlot + k) ∧
        (st'.curSrc[j]'(by rw [hinv'.src_size]; exact hj) = fromSlot + j) ∧
        (∀ k (hk : k < src0.size),
          (st.byArr[k]'(by rw [hinv.by_size]; exact hk) = src0.size →
           st'.byArr[k]'(by rw [hinv'.by_size]; exact hk) = src0.size) ∧
          (st.byArr[k]'(by rw [hinv.by_size]; exact hk) < src0.size →
           st'.byArr[k]'(by rw [hinv'.by_size]; exact hk) = src0.size →
           st'.curSrc[k]'(by rw [hinv'.src_size]; exact hk) = fromSlot + k)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro j st hinv hj _ hfuel
    have hfc_le := fixedCount_le fromSlot st.curSrc
    rw [hinv.src_size] at hfc_le
    have hall : ∀ k (hk : k < src0.size), st.curSrc[k]'(by rw [hinv.src_size]; exact hk) = fromSlot + k := by
      intro k hk
      by_cases heq : st.curSrc[k]'(by rw [hinv.src_size]; exact hk) = fromSlot + k
      · exact heq
      · exfalso
        have hlt := fixedCount_lt_of_unfixed (fromSlot := fromSlot) (by rw [hinv.src_size]; exact hk) heq
        rw [hinv.src_size] at hlt
        omega
    exact ⟨hinv, rfl, Nat.le_refl _, fun _ _ h => h, hall j hj,
      fun k hk => ⟨fun h => h, fun _ _ => hall k hk⟩⟩
  | succ f ih =>
    intro j st hinv hj hbyj hfuel
    have hj_sz : j < st.curSrc.size := by rw [hinv.src_size]; exact hj
    let d := fromSlot + j
    let s := st.curSrc[j]'hj_sz
    by_cases hsd : s = d
    · have hstep : drainChain fromSlot src0.size (f + 1) j st = st := by
        simp only [drainChain, hj_sz, ↓reduceDIte]
        have hbeq : (st.curSrc[j]'hj_sz == fromSlot + j) = true := beq_iff_eq.mpr hsd
        simp only [hbeq, ↓reduceIte]
      dsimp only
      rw [hstep]
      exact ⟨hinv, rfl, Nat.le_refl _, fun _ _ h => h, hsd,
        fun k hk => ⟨fun h => h, fun hlt heq => absurd heq (Nat.ne_of_lt hlt)⟩⟩
    · let ops1 := st.ops.push (.mov d s)
      let curSrc1 := st.curSrc.set j d hj_sz
      have hno_other_reads_d : ∀ m (hm : m < st.curSrc.size), m ≠ j → st.curSrc[m] ≠ d := by
        intro m hm hmj heq
        have hbm := hinv.by_complete m j hm (by rw [hinv.by_size]; exact hj) heq hmj
        rw [hbyj] at hbm
        rw [hinv.src_size] at hm
        omega
      have hval1 : ∀ m (hm : m < curSrc1.size),
          execMoves ops1 σ0 (curSrc1[m]'hm) = σ0 (src0[m]'(by rw [Array.size_set, hinv.src_size] at hm; exact hm)) := by
        intro m hm
        rw [execMoves_push]
        by_cases hmj : m = j
        · subst hmj
          simp only [curSrc1, Array.getElem_set_self, execMovOp_mov_self]
          exact hinv.val_eq m hj_sz
        · have hm0 : m < st.curSrc.size := by rw [Array.size_set] at hm; exact hm
          simp only [curSrc1, getElem_set_ne' (Ne.symm hmj)]
          rw [execMovOp_mov_ne d s _ (hno_other_reads_d m hm0 hmj)]
          exact hinv.val_eq m hm0
      have hframe1 : ∀ x,
          (x < fromSlot ∨ (fromSlot + src0.size ≤ x ∧ x < top) ∨ st.curTop ≤ x) →
          execMoves ops1 σ0 x = σ0 x := by
        intro x hx
        have hxd : x ≠ d := by
          have := hinv.top_ge; have := hinv.curTop_ge
          dsimp only [d]
          rcases hx with h1 | ⟨h2, _⟩ | h3 <;> omega
        rw [execMoves_push, execMovOp_mov_ne d s _ hxd]
        exact hinv.frame x hx
      have hdist1 : NonFixedDistinctInDest fromSlot curSrc1 := by
        intro a b ha hb hab hna hnb hlo hhi
        have ha0 : a < st.curSrc.size := by rw [Array.size_set] at ha; exact ha
        have hb0 : b < st.curSrc.size := by rw [Array.size_set] at hb; exact hb
        have haj : a ≠ j := by intro heq; subst heq; simp [curSrc1, d] at hna
        have hbj : b ≠ j := by intro heq; subst heq; simp [curSrc1, d] at hnb
        simp only [curSrc1, getElem_set_ne' (Ne.symm haj), Array.size_set] at hna hlo hhi ⊢
        simp only [curSrc1, getElem_set_ne' (Ne.symm hbj)] at hnb ⊢
        exact hinv.distinct a b ha0 hb0 hab hna hnb hlo hhi
      have hfc1 : fixedCount fromSlot curSrc1 = fixedCount fromSlot st.curSrc + 1 :=
        fixedCount_set_fix hj_sz hsd
      have hfix_init1 : ∀ m (hm : m < src0.size), src0[m] = fromSlot + m →
          curSrc1[m]'(by simp [curSrc1, hinv.src_size, hm]) = fromSlot + m := by
        intro m hm hsrcm
        by_cases hmj : m = j
        · subst hmj; simp [curSrc1, d]
        · simp [curSrc1, getElem_set_ne' (Ne.symm hmj), hinv.fixed_of_init m hm hsrcm]
      have hdef1 : (∀ m (hm : m < src0.size), src0[m] ≠ fromSlot + m → (σ0 src0[m]).isSome = true) →
          MovesDefined ops1 σ0 := by
        intro hpop
        apply (hinv.defined hpop).push_mov
        rw [hinv.val_eq j hj_sz]
        apply hpop j hj
        intro hsrcj
        exact hsd (hinv.fixed_of_init j hj hsrcj)
      by_cases hs_in : fromSlot ≤ s ∧ s < fromSlot + src0.size
      · obtain ⟨hslo, hshi⟩ := hs_in
        let j' := s - fromSlot
        have hj'_lt : j' < src0.size := by dsimp only [j']; omega
        have hj'_by : j' < st.byArr.size := by rw [hinv.by_size]; exact hj'_lt
        have hby1_eq : st.byArr.setIfInBounds j' src0.size = st.byArr.set j' src0.size hj'_by := by
          simp [Array.setIfInBounds, hj'_by]
        let st1 : PMState := { st with curSrc := curSrc1, byArr := st.byArr.set j' src0.size hj'_by, ops := ops1 }
        have hstep : drainChain fromSlot src0.size (f + 1) j st = drainChain fromSlot src0.size f j' st1 := by
          simp only [drainChain, hj_sz, ↓reduceDIte]
          have hbeq : (st.curSrc[j]'hj_sz == fromSlot + j) = false := beq_eq_false_iff_ne.mpr hsd
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          split
          · simp only [st1, j', s, curSrc1, ops1, d, hby1_eq]
          · rename_i hneg; exact absurd ⟨hslo, hshi⟩ hneg
        dsimp only
        rw [hstep]
        have hinv1 : PMInv fromSlot top src0 σ0 slack st1 :=
          { src_size := by simp [st1, curSrc1, hinv.src_size]
            by_size := by simp [st1, hinv.by_size]
            top_ge := hinv.top_ge
            curTop_ge := hinv.curTop_ge
            src_lt := fun m hm => by
              by_cases hmj : m = j
              · subst hmj; simp only [st1, curSrc1, Array.getElem_set_self]
                have := hinv.top_ge; have := hinv.curTop_ge; dsimp only [d]; omega
              · simp only [st1, curSrc1, getElem_set_ne' (Ne.symm hmj)]
                exact hinv.src_lt m (by simpa [st1, curSrc1] using hm)
            distinct := hdist1
            fixed_of_init := hfix_init1
            by_le := fun k hk => by
              by_cases hkj' : k = j'
              · subst hkj'; simp [st1]
              · simp only [st1, getElem_set_ne' (Ne.symm hkj')]
                exact hinv.by_le k (by simpa [st1] using hk)
            by_sound := fun k hk hlt => by
              by_cases hkj' : k = j'
              · subst hkj'; simp [st1] at hlt
              · have hk0 : k < st.byArr.size := by simpa [st1] using hk
                simp only [st1, getElem_set_ne' (Ne.symm hkj')] at hlt ⊢
                obtain ⟨hbk, hsrc_bk, hne_bk⟩ := hinv.by_sound k hk0 hlt
                have hbk_ne_j : st.byArr[k]'hk0 ≠ j := by
                  intro heq
                  have hsj : st.curSrc[j]'hj_sz = fromSlot + k := by simpa [heq] using hsrc_bk
                  dsimp only [j', s] at hkj' ⊢
                  omega
                exact ⟨by simpa [st1, curSrc1] using hbk,
                  by simp [st1, curSrc1, getElem_set_ne' (Ne.symm hbk_ne_j), hsrc_bk], hne_bk⟩
            by_complete := fun m k hm hk hsrc_m hmk => by
              have hm0 : m < st.curSrc.size := by simpa [st1, curSrc1] using hm
              have hmj : m ≠ j := by
                intro heq; subst heq; simp only [st1, curSrc1, Array.getElem_set_self] at hsrc_m; dsimp only [d] at hsrc_m; omega
              simp only [st1, curSrc1, getElem_set_ne' (Ne.symm hmj)] at hsrc_m
              have hkj' : k ≠ j' := by
                intro heq; subst heq
                have hsrc_m_eq_s : st.curSrc[m]'hm0 = s := by omega
                have hnm : st.curSrc[m]'hm0 ≠ fromSlot + m := by omega
                exact hinv.distinct m j hm0 hj_sz hmj hnm hsd (by omega) (by rw [hinv.src_size]; omega) hsrc_m_eq_s
              simp only [st1, getElem_set_ne' (Ne.symm hkj')]
              exact hinv.by_complete m k hm0 (by simpa [st1] using hk) hsrc_m hmk
            val_eq := hval1
            frame := hframe1
            ops_le := by simp only [st1, ops1, Array.size_push, hfc1]; have := hinv.ops_le; omega
            temps_le := by simp only [st1, hfc1]; have := hinv.temps_le; omega
            defined := hdef1 }
        have hby1_j' : st1.byArr[j']'(by rw [hinv1.by_size]; exact hj'_lt) = src0.size := by
          simp [st1]
        obtain ⟨hinv', htop', hfc_mono', hfix_mono', hfix_j', hby_rel'⟩ :=
          ih j' st1 hinv1 hj'_lt hby1_j' (by change src0.size - fixedCount fromSlot curSrc1 ≤ f; omega)
        refine ⟨hinv', htop', by change fixedCount fromSlot st.curSrc ≤ _; have : fixedCount fromSlot curSrc1 ≤ _ := hfc_mono'; omega, ?_, ?_, ?_⟩
        · intro k hk hfk
          apply hfix_mono' k hk
          by_cases hkj : k = j
          · subst hkj; simp [st1, curSrc1, d]
          · simp [st1, curSrc1, getElem_set_ne' (Ne.symm hkj), hfk]
        · exact hfix_mono' j hj (by simp [st1, curSrc1, d])
        · intro k hk
          obtain ⟨hstay, hbecame⟩ := hby_rel' k hk
          by_cases hkj' : k = j'
          · subst hkj'
            refine ⟨fun _ => hstay hby1_j', fun _ _ => hfix_j'⟩
          · have hst1_k : st1.byArr[k]'(by rw [hinv1.by_size]; exact hk) =
                st.byArr[k]'(by rw [hinv.by_size]; exact hk) := by
              simp [st1, getElem_set_ne' (Ne.symm hkj')]
            rw [← hst1_k]
            exact ⟨hstay, hbecame⟩
      · let st1 : PMState := { st with curSrc := curSrc1, ops := ops1 }
        have hstep : drainChain fromSlot src0.size (f + 1) j st = st1 := by
          simp only [drainChain, hj_sz, ↓reduceDIte]
          have hbeq : (st.curSrc[j]'hj_sz == fromSlot + j) = false := beq_eq_false_iff_ne.mpr hsd
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i hpos; exact absurd hpos hs_in
          · rfl
        dsimp only
        rw [hstep]
        have hinv1 : PMInv fromSlot top src0 σ0 slack st1 :=
          { src_size := by simp [st1, curSrc1, hinv.src_size]
            by_size := hinv.by_size
            top_ge := hinv.top_ge
            curTop_ge := hinv.curTop_ge
            src_lt := fun m hm => by
              by_cases hmj : m = j
              · subst hmj; simp only [st1, curSrc1, Array.getElem_set_self]
                have := hinv.top_ge; have := hinv.curTop_ge; dsimp only [d]; omega
              · simp only [st1, curSrc1, getElem_set_ne' (Ne.symm hmj)]
                exact hinv.src_lt m (by simpa [st1, curSrc1] using hm)
            distinct := hdist1
            fixed_of_init := hfix_init1
            by_le := hinv.by_le
            by_sound := fun k hk hlt => by
              obtain ⟨hbk, hsrc_bk, hne_bk⟩ := hinv.by_sound k hk hlt
              have hbk_ne_j : st.byArr[k]'hk ≠ j := by
                intro heq
                have hsj : st.curSrc[j]'hj_sz = fromSlot + k := by simpa [heq] using hsrc_bk
                have : fromSlot ≤ s ∧ s < fromSlot + src0.size := by
                  dsimp only [s]; rw [hinv.by_size] at hk; omega
                exact hs_in this
              exact ⟨by simpa [st1, curSrc1] using hbk,
                by simp [st1, curSrc1, getElem_set_ne' (Ne.symm hbk_ne_j), hsrc_bk], hne_bk⟩
            by_complete := fun m k hm hk hsrc_m hmk => by
              have hm0 : m < st.curSrc.size := by simpa [st1, curSrc1] using hm
              have hmj : m ≠ j := by
                intro heq; subst heq; simp only [st1, curSrc1, Array.getElem_set_self] at hsrc_m; dsimp only [d] at hsrc_m; omega
              simp only [st1, curSrc1, getElem_set_ne' (Ne.symm hmj)] at hsrc_m
              exact hinv.by_complete m k hm0 hk hsrc_m hmk
            val_eq := hval1
            frame := hframe1
            ops_le := by simp only [st1, ops1, Array.size_push, hfc1]; have := hinv.ops_le; omega
            temps_le := by simp only [st1, hfc1]; have := hinv.temps_le; omega
            defined := hdef1 }
        refine ⟨hinv1, rfl, by change fixedCount fromSlot st.curSrc ≤ fixedCount fromSlot curSrc1; omega, ?_, by simp [st1, curSrc1, d], ?_⟩
        · intro k hk hfk
          by_cases hkj : k = j
          · subst hkj; simp [st1, curSrc1, d]
          · simp [st1, curSrc1, getElem_set_ne' (Ne.symm hkj), hfk]
        · intro k hk
          exact ⟨fun h => h, fun hlt heq => absurd heq (Nat.ne_of_lt hlt)⟩

/-- Extra 2-step progress lemma for `drainChain`: when `curSrc[j] = fromSlot + j'` with `j' ≠ j`
and BOTH `j` and `j'` are unfixed, `drainChain` increases `fixedCount` by AT LEAST `2`! -/
private theorem drainChain_fixes_at_least_two {fromSlot top : Nat} {src0 : Array Nat}
    {σ0 : SlotEnv} {slack : Nat} {st : PMState}
    (hinv : PMInv fromSlot top src0 σ0 slack st)
    {j j' : Nat} (hj : j < src0.size) (hj' : j' < src0.size) (hjj' : j ≠ j')
    (_hbyj : st.byArr[j]'(by rw [hinv.by_size]; exact hj) = src0.size)
    (hsrcj : st.curSrc[j]'(by rw [hinv.src_size]; exact hj) = fromSlot + j')
    (hnej' : st.curSrc[j']'(by rw [hinv.src_size]; exact hj') ≠ fromSlot + j') :
    fixedCount fromSlot st.curSrc + 2 ≤
      fixedCount fromSlot (drainChain fromSlot src0.size src0.size j st).curSrc := by
  have hj_sz : j < st.curSrc.size := by rw [hinv.src_size]; exact hj
  have hj'_sz : j' < st.curSrc.size := by rw [hinv.src_size]; exact hj'
  have hnej : st.curSrc[j]'hj_sz ≠ fromSlot + j := by omega
  have hn_ge2 : 2 ≤ src0.size := by
    have hlt := fixedCount_lt2_of_two_unfixed hj_sz hj'_sz hjj' hnej hnej'
    rw [hinv.src_size] at hlt
    omega
  obtain ⟨f2, hf2⟩ : ∃ f2, src0.size = f2 + 2 := ⟨src0.size - 2, by omega⟩
  let ops1 := st.ops.push (.mov (fromSlot + j) (fromSlot + j'))
  let curSrc1 := st.curSrc.set j (fromSlot + j) hj_sz
  let st1 : PMState := { st with curSrc := curSrc1, byArr := st.byArr.setIfInBounds j' src0.size, ops := ops1 }
  have hstep1_unfold :
      drainChain fromSlot src0.size src0.size j st =
        drainChain fromSlot src0.size (f2 + 1) j' st1 := by
    have hdc : drainChain fromSlot src0.size (f2 + 2) j st =
        drainChain fromSlot src0.size (f2 + 1) j' st1 := by
      simp only [drainChain, hj_sz, ↓reduceDIte, hsrcj,
        beq_eq_false_iff_ne.mpr (by omega : fromSlot + j' ≠ fromSlot + j),
        Bool.false_eq_true, ↓reduceIte]
      have hin : fromSlot ≤ fromSlot + j' ∧ fromSlot + j' < fromSlot + src0.size := by omega
      simp only [hin, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl
    exact (congrArg (fun fuel => drainChain fromSlot src0.size fuel j st) hf2).trans hdc
  rw [hstep1_unfold]
  have hfc1 : fixedCount fromSlot curSrc1 = fixedCount fromSlot st.curSrc + 1 :=
    fixedCount_set_fix hj_sz hnej
  have hj'_sz1 : j' < st1.curSrc.size := by simp [st1, curSrc1, hj'_sz]
  have hnej'_1 : st1.curSrc[j']'hj'_sz1 ≠ fromSlot + j' := by
    simp [st1, curSrc1, getElem_set_ne' (hjj'), hnej']
  have hfc_mono : ∀ (fuel : Nat) (x : Nat) (s0 : PMState),
      fixedCount fromSlot s0.curSrc ≤ fixedCount fromSlot (drainChain fromSlot src0.size fuel x s0).curSrc := by
    intro fuel
    induction fuel with
    | zero => intro _ _; exact Nat.le_refl _
    | succ f ih =>
      intro x s0
      simp only [drainChain]
      split
      · rename_i hx
        split
        · exact Nat.le_refl _
        · rename_i hne
          have hne' : s0.curSrc[x]'hx ≠ fromSlot + x := by simpa [beq_iff_eq] using hne
          have hinc := fixedCount_set_fix hx hne'
          split
          · have hsub := ih (s0.curSrc[x]'hx - fromSlot)
              { curSrc := s0.curSrc.set x (fromSlot + x) hx,
                byArr := s0.byArr.setIfInBounds (s0.curSrc[x]'hx - fromSlot) src0.size,
                curTop := s0.curTop, ops := s0.ops.push (.mov (fromSlot + x) (s0.curSrc[x]'hx)) }
            dsimp only at hsub
            omega
          · dsimp only; omega
      · exact Nat.le_refl _
  simp only [drainChain, hj'_sz1, ↓reduceDIte, beq_eq_false_iff_ne.mpr hnej'_1, Bool.false_eq_true, ↓reduceIte]
  have hfc2 : fixedCount fromSlot (st1.curSrc.set j' (fromSlot + j') hj'_sz1) =
      fixedCount fromSlot st.curSrc + 2 := by
    rw [fixedCount_set_fix hj'_sz1 hnej'_1]
    change fixedCount fromSlot curSrc1 + 1 = fixedCount fromSlot st.curSrc + 2
    omega
  split
  · have hsub := hfc_mono f2 (st1.curSrc[j']'hj'_sz1 - fromSlot)
      { curSrc := st1.curSrc.set j' (fromSlot + j') hj'_sz1,
        byArr := st1.byArr.setIfInBounds (st1.curSrc[j']'hj'_sz1 - fromSlot) src0.size,
        curTop := st1.curTop, ops := st1.ops.push (.mov (fromSlot + j') (st1.curSrc[j']'hj'_sz1)) }
    dsimp only at hsub
    omega
  · exact Nat.le_of_eq hfc2.symm

/-! ## 5. Phase 1 & Phase 2 Proofs -/

private theorem phase1Aux_preserves {fromSlot top : Nat} {src0 : Array Nat} {σ0 : SlotEnv}
    {st0 : PMState} (hinv0 : PMInv fromSlot top src0 σ0 0 st0) :
    ∀ k (hk : k ≤ src0.size),
      let st := phase1Aux fromSlot src0.size k st0
      ∃ (hinv : PMInv fromSlot top src0 σ0 0 st),
        st.curTop = st0.curTop ∧
        (∀ m (hm : m < k),
          st.byArr[m]'(by rw [hinv.by_size]; omega) = src0.size →
          st.curSrc[m]'(by rw [hinv.src_size]; omega) = fromSlot + m)
  | 0, _ => ⟨hinv0, rfl, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨hinv1, htop1, hdone1⟩ := phase1Aux_preserves hinv0 k (by omega)
    generalize hst1 : phase1Aux fromSlot src0.size k st0 = st1 at hinv1 htop1 hdone1
    have hk_lt : k < src0.size := by omega
    have hk_by : k < st1.byArr.size := by rw [hinv1.by_size]; exact hk_lt
    by_cases hbyk : st1.byArr[k]'hk_by = src0.size
    · have hstep : phase1Aux fromSlot src0.size (k + 1) st0 = drainChain fromSlot src0.size src0.size k st1 := by
        simp only [phase1Aux, hst1, hk_by, ↓reduceDIte, beq_iff_eq.mpr hbyk, ↓reduceIte]
      dsimp only
      rw [hstep]
      have hfuel : src0.size - fixedCount fromSlot st1.curSrc ≤ src0.size := by omega
      obtain ⟨hinv2, htop2, _, hfix_mono2, hfix_k2, hby_rel2⟩ :=
        drainChain_preserves src0.size k st1 hinv1 hk_lt hbyk hfuel
      refine ⟨hinv2, htop2.trans htop1, fun m hm hbym2 => ?_⟩
      by_cases hmk : m = k
      · subst hmk; exact hfix_k2
      · have hm_lt_k : m < k := by omega
        have hm_lt_n : m < src0.size := by omega
        by_cases hbym1 : st1.byArr[m]'(by rw [hinv1.by_size]; exact hm_lt_n) = src0.size
        · exact hfix_mono2 m hm_lt_n (hdone1 m hm_lt_k hbym1)
        · have hlt1 : st1.byArr[m]'(by rw [hinv1.by_size]; exact hm_lt_n) < src0.size := by
            have := hinv1.by_le m (by rw [hinv1.by_size]; exact hm_lt_n); omega
          exact (hby_rel2 m hm_lt_n).2 hlt1 hbym2
    · have hstep : phase1Aux fromSlot src0.size (k + 1) st0 = st1 := by
        simp only [phase1Aux, hst1, hk_by, ↓reduceDIte, beq_eq_false_iff_ne.mpr hbyk, Bool.false_eq_true, ↓reduceIte]
      dsimp only
      rw [hstep]
      refine ⟨hinv1, htop1, fun m hm hbym => ?_⟩
      by_cases hmk : m = k
      · subst hmk; exact absurd hbym hbyk
      · exact hdone1 m (by omega) hbym

/-- Key structural consequence of Phase 1 (and preserved across Phase 2!):
if every unfixed index has `byArr[m] < n`, then by finite pigeonhole on the unfixed set:
1. Every fixed index has `byArr[k] = n` (no remaining unfixed index reads a fixed slot!).
2. Every unfixed index `y` has `curSrc[y] = fromSlot + x` for some unfixed `x ≠ y`! -/
private theorem pure_cycles_structure {fromSlot top : Nat} {src0 : Array Nat} {σ0 : SlotEnv}
    {st : PMState} (hinv : PMInv fromSlot top src0 σ0 0 st)
    (hunfixed_by : ∀ m (hm : m < src0.size),
      st.curSrc[m]'(by rw [hinv.src_size]; exact hm) ≠ fromSlot + m →
      st.byArr[m]'(by rw [hinv.by_size]; exact hm) < src0.size) :
    (∀ k (hk : k < src0.size),
      st.byArr[k]'(by rw [hinv.by_size]; exact hk) < src0.size →
      st.curSrc[k]'(by rw [hinv.src_size]; exact hk) ≠ fromSlot + k) ∧
    (∀ y (hy : y < src0.size),
      st.curSrc[y]'(by rw [hinv.src_size]; exact hy) ≠ fromSlot + y →
      ∃ x, ∃ (hx : x < src0.size),
        x ≠ y ∧
        st.curSrc[x]'(by rw [hinv.src_size]; exact hx) ≠ fromSlot + x ∧
        st.curSrc[y]'(by rw [hinv.src_size]; exact hy) = fromSlot + x) := by
  let P : Nat → Bool := fun m =>
    if hm : m < src0.size then
      st.curSrc[m]'(by rw [hinv.src_size]; exact hm) != fromSlot + m
    else false
  let f : Nat → Nat := fun m =>
    if hm : m < src0.size then st.byArr[m]'(by rw [hinv.by_size]; exact hm) else src0.size
  have hP_iff : ∀ m (hm : m < src0.size),
      P m = true ↔ st.curSrc[m]'(by rw [hinv.src_size]; exact hm) ≠ fromSlot + m := by
    intro m hm; simp [P, hm]
  have hmap : ∀ m < src0.size, P m = true → f m < src0.size ∧ P (f m) = true := by
    intro m hm hPm
    have hne := (hP_iff m hm).mp hPm
    have hlt := hunfixed_by m hm hne
    have hfm : f m = st.byArr[m]'(by rw [hinv.by_size]; exact hm) := by simp [f, hm]
    rw [hfm]
    refine ⟨hlt, ?_⟩
    obtain ⟨hbk, hsrc_bk, hne_bk⟩ := hinv.by_sound m (by rw [hinv.by_size]; exact hm) hlt
    rw [hP_iff _ hlt]
    intro heq
    have : fromSlot + m = fromSlot + st.byArr[m]'(by rw [hinv.by_size]; exact hm) := hsrc_bk.symm.trans heq
    omega
  have hinj : ∀ m1 m2, m1 < src0.size → m2 < src0.size →
      P m1 = true → P m2 = true → f m1 = f m2 → m1 = m2 := by
    intro m1 m2 hm1 hm2 hP1 hP2 hfeq
    have h1 : st.byArr[m1]'(by rw [hinv.by_size]; exact hm1) < src0.size :=
      hunfixed_by m1 hm1 ((hP_iff m1 hm1).mp hP1)
    have h2 : st.byArr[m2]'(by rw [hinv.by_size]; exact hm2) < src0.size :=
      hunfixed_by m2 hm2 ((hP_iff m2 hm2).mp hP2)
    have hbeq : st.byArr[m1]'(by rw [hinv.by_size]; exact hm1) =
        st.byArr[m2]'(by rw [hinv.by_size]; exact hm2) := by
      simpa [f, hm1, hm2] using hfeq
    obtain ⟨hbk1, hsrc1, _⟩ := hinv.by_sound m1 (by rw [hinv.by_size]; exact hm1) h1
    obtain ⟨hbk2, hsrc2, _⟩ := hinv.by_sound m2 (by rw [hinv.by_size]; exact hm2) h2
    have heq_src : st.curSrc[st.byArr[m1]'(by rw [hinv.by_size]; exact hm1)]'hbk1 =
        st.curSrc[st.byArr[m2]'(by rw [hinv.by_size]; exact hm2)]'hbk2 := by
      congr 1
    rw [hsrc1, hsrc2] at heq_src
    omega
  have hsurj := fin_inj_surj hmap hinj
  have hpart2 : ∀ y (hy : y < src0.size),
      st.curSrc[y]'(by rw [hinv.src_size]; exact hy) ≠ fromSlot + y →
      ∃ x, ∃ (hx : x < src0.size),
        x ≠ y ∧
        st.curSrc[x]'(by rw [hinv.src_size]; exact hx) ≠ fromSlot + x ∧
        st.curSrc[y]'(by rw [hinv.src_size]; exact hy) = fromSlot + x := by
    intro y hy hney
    obtain ⟨x, hx, hPx, hfx⟩ := hsurj y hy ((hP_iff y hy).mpr hney)
    have hnex := (hP_iff x hx).mp hPx
    have hbyx : st.byArr[x]'(by rw [hinv.by_size]; exact hx) = y := by simpa [f, hx] using hfx
    obtain ⟨hbk, hsrc_bk, hne_bk⟩ := hinv.by_sound x (by rw [hinv.by_size]; exact hx) (by omega)
    refine ⟨x, hx, ?_, hnex, ?_⟩
    · intro hxy; subst hxy; exact hne_bk hbyx
    · have : st.curSrc[y]'(by rw [hinv.src_size]; exact hy) =
          st.curSrc[st.byArr[x]'(by rw [hinv.by_size]; exact hx)]'hbk := by congr 1; exact hbyx.symm
      rw [this, hsrc_bk]
  refine ⟨?_, hpart2⟩
  intro k hk hbyk_lt hfixk
  obtain ⟨hbk, hsrc_bk, hne_bk⟩ := hinv.by_sound k (by rw [hinv.by_size]; exact hk) hbyk_lt
  let r := st.byArr[k]'(by rw [hinv.by_size]; exact hk)
  have hner : st.curSrc[r]'hbk ≠ fromSlot + r := by dsimp only [r]; omega
  obtain ⟨x, hx, _, hnex, hsrc_r⟩ := hpart2 r hbyk_lt hner
  have hkx : k = x := by dsimp only [r] at hsrc_r; omega
  subst hkx
  exact hnex hfixk

private theorem phase2Aux_preserves {fromSlot top : Nat} {src0 : Array Nat} {σ0 : SlotEnv}
    {st1 : PMState} (hinv1 : PMInv fromSlot top src0 σ0 0 st1)
    (hunfixed1 : ∀ m (hm : m < src0.size),
      st1.curSrc[m]'(by rw [hinv1.src_size]; exact hm) ≠ fromSlot + m →
      st1.byArr[m]'(by rw [hinv1.by_size]; exact hm) < src0.size) :
    ∀ k (hk : k ≤ src0.size),
      let st := phase2Aux fromSlot src0.size k st1
      ∃ (hinv : PMInv fromSlot top src0 σ0 0 st),
        (∀ m (hm : m < src0.size),
          st.curSrc[m]'(by rw [hinv.src_size]; exact hm) ≠ fromSlot + m →
          st.byArr[m]'(by rw [hinv.by_size]; exact hm) < src0.size) ∧
        (∀ m (hm : m < k),
          st.curSrc[m]'(by rw [hinv.src_size]; omega) = fromSlot + m)
  | 0, _ => ⟨hinv1, hunfixed1, fun _ hm => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨hinv_a, hunfixed_a, hdone_a⟩ := phase2Aux_preserves hinv1 hunfixed1 k (by omega)
    generalize hstA : phase2Aux fromSlot src0.size k st1 = stA at hinv_a hunfixed_a hdone_a
    have hk_lt : k < src0.size := by omega
    have hk_by : k < stA.byArr.size := by rw [hinv_a.by_size]; exact hk_lt
    let r := stA.byArr[k]'hk_by
    by_cases hr : r < src0.size
    · obtain ⟨hby_implies_unfixed, hunfixed_has_succ⟩ := pure_cycles_structure hinv_a hunfixed_a
      have hnek : stA.curSrc[k]'(by rw [hinv_a.src_size]; exact hk_lt) ≠ fromSlot + k :=
        hby_implies_unfixed k hk_lt hr
      obtain ⟨k', hk'_lt, hk'k, hnek', hsrck⟩ := hunfixed_has_succ k hk_lt hnek
      obtain ⟨hr_sz, hsrc_r, hr_ne_k⟩ := hinv_a.by_sound k hk_by hr
      let tmp := stA.curTop
      let opsMid := stA.ops.push (.mov tmp (fromSlot + k))
      have hset_r : stA.curSrc.setIfInBounds r tmp = stA.curSrc.set r tmp hr_sz := by
        dsimp only [r, tmp]
        simp [Array.setIfInBounds, hr_sz]
      let curSrcMid := stA.curSrc.set r tmp hr_sz
      let byMid := stA.byArr.set k src0.size hk_by
      let stMid : PMState := { curSrc := curSrcMid, byArr := byMid, curTop := tmp + 1, ops := opsMid }
      have hner : stA.curSrc[r]'hr_sz ≠ fromSlot + r := by dsimp only [r]; omega
      have htmp_ne_r : tmp ≠ fromSlot + r := by
        dsimp only [tmp, r]; have := hinv_a.top_ge; have := hinv_a.curTop_ge; omega
      have hfc_mid : fixedCount fromSlot curSrcMid = fixedCount fromSlot stA.curSrc :=
        fixedCount_set_nonfix hr_sz hner htmp_ne_r
      have hinvMid : PMInv fromSlot top src0 σ0 2 stMid :=
        { src_size := by simp [stMid, curSrcMid, hinv_a.src_size]
          by_size := by simp [stMid, byMid, hinv_a.by_size]
          top_ge := hinv_a.top_ge
          curTop_ge := by have := hinv_a.curTop_ge; dsimp [stMid, tmp]; omega
          src_lt := fun m hm => by
            by_cases hmr : m = r
            · subst hmr; simp [stMid, curSrcMid, tmp]
            · simp only [stMid, curSrcMid, getElem_set_ne' (Ne.symm hmr)]
              have := hinv_a.src_lt m (by simpa [stMid, curSrcMid] using hm)
              dsimp [stMid, tmp]; omega
          distinct := fun a b ha hb hab hna hnb hlo hhi => by
            have ha0 : a < stA.curSrc.size := by simpa [stMid, curSrcMid] using ha
            have hb0 : b < stA.curSrc.size := by simpa [stMid, curSrcMid] using hb
            have har : a ≠ r := by
              intro heq; subst heq
              simp only [stMid, curSrcMid, Array.getElem_set_self, Array.size_set] at hhi
              have := hinv_a.top_ge; have := hinv_a.curTop_ge; rw [hinv_a.src_size] at hhi; dsimp only [tmp] at hhi; omega
            by_cases hbr : b = r
            · subst hbr
              simp only [stMid, curSrcMid, Array.getElem_set_self]
              simp only [stMid, curSrcMid, getElem_set_ne' (Ne.symm har), Array.size_set] at hhi ⊢
              have := hinv_a.top_ge; have := hinv_a.curTop_ge; have := hinv_a.src_size; dsimp only [tmp]; omega
            · simp only [stMid, curSrcMid, getElem_set_ne' (Ne.symm har), Array.size_set] at hna hlo hhi ⊢
              simp only [stMid, curSrcMid, getElem_set_ne' (Ne.symm hbr)] at hnb ⊢
              exact hinv_a.distinct a b ha0 hb0 hab hna hnb hlo hhi
          fixed_of_init := fun m hm hsrcm => by
            have hmr : m ≠ r := by
              intro heq; subst heq
              have := hinv_a.fixed_of_init r hr hsrcm
              exact hner this
            simp [stMid, curSrcMid, getElem_set_ne' (Ne.symm hmr), hinv_a.fixed_of_init m hm hsrcm]
          by_le := fun m hm => by
            by_cases hmk : m = k
            · subst hmk; simp [stMid, byMid]
            · simp only [stMid, byMid, getElem_set_ne' (Ne.symm hmk)]
              exact hinv_a.by_le m (by simpa [stMid, byMid] using hm)
          by_sound := fun m hm hlt => by
            by_cases hmk : m = k
            · subst hmk; simp [stMid, byMid] at hlt
            · have hm0 : m < stA.byArr.size := by simpa [stMid, byMid] using hm
              simp only [stMid, byMid, getElem_set_ne' (Ne.symm hmk)] at hlt ⊢
              obtain ⟨hbm, hsrc_bm, hne_bm⟩ := hinv_a.by_sound m hm0 hlt
              have hbm_ne_r : stA.byArr[m]'hm0 ≠ r := by
                intro heq
                have hsm : stA.curSrc[r]'hr_sz = fromSlot + m := by simpa [heq] using hsrc_bm
                have : fromSlot + k = fromSlot + m := hsrc_r.symm.trans hsm
                omega
              exact ⟨by simpa [stMid, curSrcMid] using hbm,
                by simp [stMid, curSrcMid, getElem_set_ne' (Ne.symm hbm_ne_r), hsrc_bm], hne_bm⟩
          by_complete := fun j m hj hm hsrc_j hjm => by
            have hj0 : j < stA.curSrc.size := by simpa [stMid, curSrcMid] using hj
            have hjr : j ≠ r := by
              intro heq; subst heq
              simp only [stMid, curSrcMid, Array.getElem_set_self] at hsrc_j
              have := hinv_a.top_ge; have := hinv_a.curTop_ge
              rw [Array.size_set, hinv_a.by_size] at hm; dsimp only [tmp] at hsrc_j; omega
            simp only [stMid, curSrcMid, getElem_set_ne' (Ne.symm hjr)] at hsrc_j
            have hmk : m ≠ k := by
              intro heq
              have hbr := hinv_a.by_complete j k hj0 hk_by (heq ▸ hsrc_j) (heq ▸ hjm)
              exact hjr hbr.symm
            simp only [stMid, byMid, getElem_set_ne' (Ne.symm hmk)]
            exact hinv_a.by_complete j m hj0 (by simpa [stMid, byMid] using hm) hsrc_j hjm
          val_eq := fun m hm => by
            have hm0 : m < stA.curSrc.size := by simpa [stMid, curSrcMid] using hm
            rw [execMoves_push]
            by_cases hmr : m = r
            · subst hmr
              simp only [stMid, curSrcMid, Array.getElem_set_self, execMovOp_mov_self]
              rw [← hsrc_r]
              exact hinv_a.val_eq r hr_sz
            · simp only [stMid, curSrcMid, getElem_set_ne' (Ne.symm hmr)]
              have hne_tmp : stA.curSrc[m]'hm0 ≠ tmp := by have := hinv_a.src_lt m hm0; dsimp only [tmp]; omega
              rw [execMovOp_mov_ne tmp (fromSlot + k) _ hne_tmp]
              exact hinv_a.val_eq m hm0
          frame := fun x hx => by
            rw [execMoves_push]
            have hne_tmp : x ≠ tmp := by
              have := hinv_a.top_ge; have := hinv_a.curTop_ge; dsimp only [stMid, tmp] at hx ⊢; omega
            rw [execMovOp_mov_ne tmp (fromSlot + k) _ hne_tmp]
            apply hinv_a.frame x
            dsimp only [stMid, tmp] at hx
            rcases hx with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by omega))
          ops_le := by
            change (stA.ops.push (.mov tmp (fromSlot + k))).size ≤ fixedCount fromSlot curSrcMid + (tmp + 1 - top)
            rw [Array.size_push, hfc_mid]
            have := hinv_a.ops_le; have := hinv_a.curTop_ge; dsimp only [tmp]; omega
          temps_le := by
            change 2 * (tmp + 1 - top) ≤ fixedCount fromSlot curSrcMid + 2
            rw [hfc_mid]
            have := hinv_a.temps_le; have := hinv_a.curTop_ge; dsimp only [tmp]; omega
          defined := fun hpop => by
            apply (hinv_a.defined hpop).push_mov
            rw [← hsrc_r, hinv_a.val_eq r hr_sz]
            apply hpop r hr
            intro hsrcr
            exact hner (hinv_a.fixed_of_init r hr hsrcr) }
      have hbyMid_k : stMid.byArr[k]'(by rw [hinvMid.by_size]; exact hk_lt) = src0.size := by
        simp [stMid, byMid]
      have hsrck_mid : stMid.curSrc[k]'(by rw [hinvMid.src_size]; exact hk_lt) = fromSlot + k' := by
        change curSrcMid[k]'(by rw [hinvMid.src_size]; exact hk_lt) = fromSlot + k'
        rw [getElem_set_ne' hr_ne_k]
        exact hsrck
      have hnek'_mid : stMid.curSrc[k']'(by rw [hinvMid.src_size]; exact hk'_lt) ≠ fromSlot + k' := by
        change curSrcMid[k']'(by rw [hinvMid.src_size]; exact hk'_lt) ≠ fromSlot + k'
        by_cases hk'r : k' = r
        · subst hk'r; simp only [curSrcMid, Array.getElem_set_self]
          have := hinv_a.top_ge; have := hinv_a.curTop_ge; dsimp only [tmp]; omega
        · rw [getElem_set_ne' (Ne.symm hk'r)]; exact hnek'
      have hfc_plus2 := drainChain_fixes_at_least_two hinvMid hk_lt hk'_lt (Ne.symm hk'k)
        hbyMid_k hsrck_mid hnek'_mid
      obtain ⟨hinv2_s, htop2, _, hfix_mono2, hfix_k2, hby_rel2⟩ :=
        drainChain_preserves src0.size k stMid hinvMid hk_lt hbyMid_k (by omega)
      let st2 := drainChain fromSlot src0.size src0.size k stMid
      have htemps2 : 2 * (st2.curTop - top) ≤ fixedCount fromSlot st2.curSrc + 0 := by
        have h1 := hinv_a.temps_le
        have h2 := hinv_a.curTop_ge
        have htop2' : st2.curTop = stA.curTop + 1 := htop2
        have hfc2' : fixedCount fromSlot stA.curSrc + 2 ≤ fixedCount fromSlot st2.curSrc := by
          simpa [st2, stMid, hfc_mid] using hfc_plus2
        omega
      have hinv2 : PMInv fromSlot top src0 σ0 0 st2 :=
        { src_size := hinv2_s.src_size
          by_size := hinv2_s.by_size
          top_ge := hinv2_s.top_ge
          curTop_ge := hinv2_s.curTop_ge
          src_lt := hinv2_s.src_lt
          distinct := hinv2_s.distinct
          fixed_of_init := hinv2_s.fixed_of_init
          by_le := hinv2_s.by_le
          by_sound := hinv2_s.by_sound
          by_complete := hinv2_s.by_complete
          val_eq := hinv2_s.val_eq
          frame := hinv2_s.frame
          ops_le := hinv2_s.ops_le
          temps_le := htemps2
          defined := hinv2_s.defined }
      have hgoal_eq :
          phase2Aux fromSlot src0.size (k + 1) st1 = st2 := by
        simp only [phase2Aux, hstA, hk_by, ↓reduceDIte]
        have hr' : stA.byArr[k]'hk_by < src0.size := hr
        simp only [hr', ↓reduceIte]
        simp only [st2, stMid, curSrcMid, byMid, opsMid, tmp, r, hset_r]
      dsimp only
      rw [hgoal_eq]
      refine ⟨hinv2, ?_, ?_⟩
      · intro m hm hnem2
        have hle2 := hinv2.by_le m (by rw [hinv2.by_size]; exact hm)
        by_cases hlt2 : st2.byArr[m]'(by rw [hinv2.by_size]; exact hm) < src0.size
        · exact hlt2
        · exfalso
          have hbym2 : st2.byArr[m]'(by rw [hinv2.by_size]; exact hm) = src0.size := by omega
          by_cases hmk : m = k
          · subst hmk; exact hnem2 hfix_k2
          · have hbym_mid : stMid.byArr[m]'(by rw [hinvMid.by_size]; exact hm) =
                stA.byArr[m]'(by rw [hinv_a.by_size]; exact hm) := by
              change byMid[m]'(by rw [hinvMid.by_size]; exact hm) = _
              rw [getElem_set_ne' (Ne.symm hmk)]
            by_cases hby_lt : stMid.byArr[m]'(by rw [hinvMid.by_size]; exact hm) < src0.size
            · exact hnem2 ((hby_rel2 m hm).2 hby_lt hbym2)
            · have hfix_a : stA.curSrc[m]'(by rw [hinv_a.src_size]; exact hm) = fromSlot + m := by
                by_cases hf : stA.curSrc[m]'(by rw [hinv_a.src_size]; exact hm) = fromSlot + m
                · exact hf
                · exfalso; have := hunfixed_a m hm hf; omega
              have hmr : m ≠ r := by intro heq; subst heq; exact hner hfix_a
              have hfix_mid : stMid.curSrc[m]'(by rw [hinvMid.src_size]; exact hm) = fromSlot + m := by
                change curSrcMid[m]'(by rw [hinvMid.src_size]; exact hm) = fromSlot + m
                rw [getElem_set_ne' (Ne.symm hmr)]; exact hfix_a
              exact hnem2 (hfix_mono2 m hm hfix_mid)
      · intro m hm
        by_cases hmk : m = k
        · subst hmk; exact hfix_k2
        · have hm_lt_k : m < k := by omega
          have hm_lt_n : m < src0.size := by omega
          have hfix_a := hdone_a m hm_lt_k
          have hmr : m ≠ r := by intro heq; subst heq; exact hner hfix_a
          apply hfix_mono2 m hm_lt_n
          change curSrcMid[m]'(by rw [hinvMid.src_size]; exact hm_lt_n) = fromSlot + m
          rw [getElem_set_ne' (Ne.symm hmr)]; exact hfix_a
    · have hgoal_eq :
          phase2Aux fromSlot src0.size (k + 1) st1 =
            drainChain fromSlot src0.size src0.size k stA := by
        simp only [phase2Aux, hstA, hk_by, ↓reduceDIte]
        have hnr : ¬ (stA.byArr[k]'hk_by < src0.size) := hr
        simp only [hnr, ↓reduceIte]
      dsimp only
      rw [hgoal_eq]
      have hbyk_eq : stA.byArr[k]'hk_by = src0.size := by
        have := hinv_a.by_le k hk_by; dsimp only [r] at hr; omega
      obtain ⟨hinv2, _, _, hfix_mono2, hfix_k2, hby_rel2⟩ :=
        drainChain_preserves src0.size k stA hinv_a hk_lt hbyk_eq (by omega)
      refine ⟨hinv2, ?_, ?_⟩
      · intro m hm hnem2
        have hle2 := hinv2.by_le m (by rw [hinv2.by_size]; exact hm)
        by_cases hlt2 : (drainChain fromSlot src0.size src0.size k stA).byArr[m]'(by rw [hinv2.by_size]; exact hm) < src0.size
        · exact hlt2
        · exfalso
          have hbym2 : (drainChain fromSlot src0.size src0.size k stA).byArr[m]'(by rw [hinv2.by_size]; exact hm) = src0.size := by omega
          by_cases hby_lt : stA.byArr[m]'(by rw [hinv_a.by_size]; exact hm) < src0.size
          · exact hnem2 ((hby_rel2 m hm).2 hby_lt hbym2)
          · have hfix_a : stA.curSrc[m]'(by rw [hinv_a.src_size]; exact hm) = fromSlot + m := by
              by_cases hf : stA.curSrc[m]'(by rw [hinv_a.src_size]; exact hm) = fromSlot + m
              · exact hf
              · exfalso; have := hunfixed_a m hm hf; omega
            exact hnem2 (hfix_mono2 m hm hfix_a)
      · intro m hm
        by_cases hmk : m = k
        · subst hmk; exact hfix_k2
        · exact hfix_mono2 m (by omega) (hdone_a m (by omega))

/-! ## 6. Top-Level Theorems (`execMoves_spec_nonFixed`, `execMoves_spec`, `evalIrSteps_execMoves`) -/

/-- Complete specification of `emitParallelMoves` under the relaxed `NonFixedDistinctInDest`
hypothesis (allowing dummy fixed self-moves `src[i] = fromSlot + i` as in D6 unboxed spine calls). -/
theorem execMoves_spec_nonFixed (fromSlot top : Nat) (src : Array Nat) (σ : SlotEnv)
    (htop : fromSlot + src.size ≤ top)
    (hsrc : ∀ j (hj : j < src.size), src[j] < top)
    (hdist : NonFixedDistinctInDest fromSlot src) :
    let (ops, newTop) := emitParallelMoves fromSlot top src
    let σ' := execMoves ops σ
    -- (a) Exact simultaneous assignment
    (∀ i (hi : i < src.size), σ' (fromSlot + i) = σ src[i]) ∧
    -- (b) Exact frame preservation outside `[fromSlot, fromSlot + n) ∪ [top, newTop)`
    (∀ s, (s < fromSlot ∨ (fromSlot + src.size ≤ s ∧ s < top) ∨ newTop ≤ s) → σ' s = σ s) ∧
    -- (c) Tight linear op-count and temp-slot bounds
    top ≤ newTop ∧
    newTop ≤ top + src.size / 2 ∧
    ops.size ≤ (3 * src.size) / 2 ∧
    ops.size ≤ 2 * src.size ∧
    -- (d) Every emitted op is an `IrOp.mov` reading a populated slot
    ((∀ j (hj : j < src.size), src[j] ≠ fromSlot + j → (σ src[j]).isSome = true) →
      MovesDefined ops σ) := by
  dsimp only [emitParallelMoves]
  have hinv0 := pmInv_init (σ0 := σ) htop hsrc hdist
  obtain ⟨hinv1, _, hdone1⟩ := phase1Aux_preserves hinv0 src.size (Nat.le_refl _)
  have hunfixed1 : ∀ m (hm : m < src.size),
      (phase1Aux fromSlot src.size src.size
        { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] }).curSrc[m]'(by rw [hinv1.src_size]; exact hm)
        ≠ fromSlot + m →
      (phase1Aux fromSlot src.size src.size
        { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] }).byArr[m]'(by rw [hinv1.by_size]; exact hm)
        < src.size := by
    intro m hm hne
    have hle := hinv1.by_le m (by rw [hinv1.by_size]; exact hm)
    by_cases hlt : (phase1Aux fromSlot src.size src.size
        { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] }).byArr[m]'(by rw [hinv1.by_size]; exact hm)
        < src.size
    · exact hlt
    · exfalso; exact hne (hdone1 m hm (by omega))
  obtain ⟨hinv2, _, hdone2⟩ := phase2Aux_preserves hinv1 hunfixed1 src.size (Nat.le_refl _)
  have hfc_le := fixedCount_le fromSlot
    (phase2Aux fromSlot src.size src.size
      (phase1Aux fromSlot src.size src.size
        { curSrc := src, byArr := initBy fromSlot src, curTop := top, ops := #[] })).curSrc
  rw [hinv2.src_size] at hfc_le
  have htemps := hinv2.temps_le
  have hops := hinv2.ops_le
  have hcur := hinv2.curTop_ge
  refine ⟨?_, hinv2.frame, hcur, by omega, by omega, by omega, hinv2.defined⟩
  intro i hi
  have hfix := hdone2 i hi
  have hval := hinv2.val_eq i (by rw [hinv2.src_size]; exact hi)
  rw [hfix] at hval
  exact hval

/-- Main parallel-move soundness theorem (`execMoves_spec`):
under `SrcDistinctInDest`, `emitParallelMoves` achieves exact simultaneous assignment, preserves
every slot outside `[fromSlot, newTop)` (and even `[fromSlot + n, top)`), and emits at most
`(3 * src.size) / 2 ≤ 2 * src.size` moves using at most `src.size / 2` temp slots. -/
theorem execMoves_spec (fromSlot top : Nat) (src : Array Nat) (σ : SlotEnv)
    (htop : fromSlot + src.size ≤ top)
    (hsrc : ∀ j (hj : j < src.size), src[j] < top)
    (hdist : SrcDistinctInDest fromSlot src) :
    let (ops, newTop) := emitParallelMoves fromSlot top src
    let σ' := execMoves ops σ
    (∀ i (hi : i < src.size), σ' (fromSlot + i) = σ src[i]) ∧
    (∀ s, (s < fromSlot ∨ newTop ≤ s) → σ' s = σ s) ∧
    (ops.size ≤ (3 * src.size) / 2 ∧ ops.size ≤ 2 * src.size) ∧
    newTop ≤ top + src.size / 2 := by
  obtain ⟨hassign, hframe, _, htop_le, hops1, hops2, _⟩ :=
    execMoves_spec_nonFixed fromSlot top src σ htop hsrc (NonFixedDistinctInDest.of_srcDistinct hdist)
  exact ⟨hassign, fun s hs => hframe s (by rcases hs with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)),
    ⟨hops1, hops2⟩, htop_le⟩

/-! ## 7. Bridge to IR Operational Semantics (`evalIrSteps_execMoves`) -/

private theorem execMoves_extract_succ (ops : Array IrOp) (σ : SlotEnv) {i : Nat} (hi : i < ops.size) :
    execMoves (ops.extract 0 (i + 1)) σ = execMovOp ops[i] (execMoves (ops.extract 0 i) σ) := by
  have heq : ops.extract 0 (i + 1) = (ops.extract 0 i).push ops[i] := by
    apply Array.ext
    · simp
    · intro j h1 h2
      rw [Array.getElem_extract]
      by_cases hji : j < i
      · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_extract]
      · have hjeq : j = i := by simp at h1; omega
        subst hjeq
        simp only [Nat.zero_add]
        have hpe : ((ops.extract 0 j).push ops[j])[j]'(by simp; omega) = ops[j] := by
          simp
        exact hpe.symm
  rw [heq, execMoves_push]

/-- Executing an array of defined `IrOp.mov`s spliced into `f.ops` at `pc0` runs straight-line in
`ops.size` steps, updating `σ ↦ execMoves ops σ` and leaving `EvalState` untouched! -/
theorem evalIrSteps_execMoves {cfg : FarConfig} {file : IrFile} {funIdx pc0 : Nat} {f : IrFun}
    (hf : file.funs[funIdx]? = some f)
    {ops : Array IrOp} {σ0 : SlotEnv} (est : EvalState)
    (hslice : ∀ i (hi : i < ops.size), f.ops[pc0 + i]? = some ops[i])
    (hdef : MovesDefined ops σ0) :
    IrReachesPc cfg file funIdx pc0 (pc0 + ops.size) σ0 est ops.size
      (.inl (execMoves ops σ0, est)) := by
  have haux : ∀ k (hk : k ≤ ops.size),
      IrReachesPc cfg file funIdx pc0 (pc0 + k) σ0 est k
        (.inl (execMoves (ops.extract 0 k) σ0, est)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : ops.extract 0 0 = #[] := by apply Array.ext <;> simp
      simpa [he] using IrReachesPc.refl cfg file funIdx pc0 σ0 est
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      obtain ⟨dst, src, hop_eq, hpop⟩ := hdef m (by omega)
      cases hval : execMoves (ops.extract 0 m) σ0 src with
      | none => simp [hval] at hpop
      | some pv =>
        have hstep : IrReachesPc cfg file funIdx (pc0 + m) (pc0 + (m + 1))
            (execMoves (ops.extract 0 m) σ0) est 1
            (.inl ((execMoves (ops.extract 0 m) σ0).set dst pv, est)) := by
          apply IrReachesPc.of_step
          intro extraFrames
          have hop_m := hslice m (by omega)
          rw [hop_eq] at hop_m
          simp [stepIr, hf, hop_m, hval, Nat.add_assoc]
        have hEqEnv : (execMoves (ops.extract 0 m) σ0).set dst pv =
            execMoves (ops.extract 0 (m + 1)) σ0 := by
          rw [execMoves_extract_succ ops σ0 (by omega), hop_eq]
          funext s
          by_cases hsd : s = dst
          · subst hsd; simp [SlotEnv.set, execMovOp, hval]
          · simp [SlotEnv.set, execMovOp, hsd]
        rw [hEqEnv] at hstep
        exact h1.trans hstep
  have hfull : ops.extract 0 ops.size = ops := by
    apply Array.ext
    · simp
    · intro j h1 h2; simp
  simpa [hfull] using haux ops.size (Nat.le_refl _)

end Kindliad.Machine
