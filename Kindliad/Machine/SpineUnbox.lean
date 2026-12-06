import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.Check
import Kindliad.NanoBend.Eval
import Kindliad.NanoBend.Proofs
import Kindliad.Machine.Ir

/-!
# D6 Rightmost-Spine Unboxing (`rightSpineDepth` & `unboxedCall_bumpCells_sound`)

Mechanizes AST size measures (`expAstSize`, `fnAstSize`, `defAstSize`, `defsAstSize`), D6
rightmost-spine depth (`rightSpineDepth`), spine slot layout (`boxedEntryOps`, `spineInitTodo`,
`splitRightSpineExp`, `packRightSpine`), dead-slot irrelevance (`evalIrSteps_deadSet_irrel`), and
unboxed spine call soundness (`unboxedCall_bumpCells_sound`).
-/

namespace Kindliad.Machine

open Kindliad.NanoBend

/-! ## 1. AST Sizes and D6 Rightmost-Spine Depth (`rightSpineDepth`) -/

/-- Exact AST node count of an expression. -/
def expAstSize : Exp → Nat
  | .var _ | .one | .num _ | .const _ => 1
  | .inj _ e => 1 + expAstSize e
  | .tup a b => 1 + expAstSize a + expAstSize b
  | .opr _ a b => 1 + expAstSize a + expAstSize b
  | .call _ e => 1 + expAstSize e

/-- Exact AST node count of a `Fn` tree. -/
def fnAstSize : Fn → Nat
  | .body e => 1 + expAstSize e
  | .lam _ b | .uni b | .get b => 1 + fnAstSize b
  | .mat l r =>
    1 + (match l with | some fl => fnAstSize fl | none => 0)
      + (match r with | some fr => fnAstSize fr | none => 0)

@[simp] theorem fnAstSize_body (e : Exp) : fnAstSize (.body e) = 1 + expAstSize e := rfl
@[simp] theorem fnAstSize_lam (u : Use) (b : Fn) : fnAstSize (.lam u b) = 1 + fnAstSize b := rfl
@[simp] theorem fnAstSize_uni (b : Fn) : fnAstSize (.uni b) = 1 + fnAstSize b := rfl
@[simp] theorem fnAstSize_get (b : Fn) : fnAstSize (.get b) = 1 + fnAstSize b := rfl
@[simp] theorem fnAstSize_mat (l r : Option Fn) :
    fnAstSize (.mat l r) = 1 + (match l with | some fl => fnAstSize fl | none => 0) +
      (match r with | some fr => fnAstSize fr | none => 0) := by
  cases l <;> cases r <;> rfl

def defAstSize (d : Def) : Nat := fnAstSize d.tree

def defsAstSize (defs : Array Def) : Nat :=
  defs.foldl (fun acc d => acc + defAstSize d) 0

theorem expAstSize_pos (e : Exp) : 1 ≤ expAstSize e := by
  cases e <;> simp [expAstSize] <;> omega

theorem fnAstSize_pos (fn : Fn) : 1 ≤ fnAstSize fn := by
  cases fn <;> (unfold fnAstSize; omega)

/-- Cap on D6 rightmost-spine unboxing depth (`2^16 < 2^18 = FarConfig.default.window`). -/
def maxSpineDepth : Nat := 2 ^ 16

mutual

/-- Rightmost-spine depth starting when the top of `todo` is the current spine node of type `T`
(isomorphic to `check.rs:compute_head_shape_with_mode(..., SpecMode::Kindliad)`). -/
def spineDepthFromSpine (tbl : TyTable) (T : Ty) : Fn → Nat
  | .get body =>
    match shapeForm tbl T with
    | some (.and A B) => 1 + spineDepthAfterLeft tbl A B body
    | _ => 0
  | _ => 0

/-- Rightmost-spine depth after opening a spine pair into `[leftTy (whole), rightTy (spine)]`:
only `Lam`, `Uni`, and total `⊤ | ⊤` `Mat` (0 cell reads, 0 `.noArm`) may consume `leftTy` before
the next spine `Get`. -/
def spineDepthAfterLeft (tbl : TyTable) (leftTy rightTy : Ty) : Fn → Nat
  | .lam _ body => spineDepthFromSpine tbl rightTy body
  | .uni body => spineDepthFromSpine tbl rightTy body
  | .mat (some fl) (some fr) =>
    match shapeForm tbl leftTy with
    | some (.sum A B) =>
      if shapeForm tbl A == some .top && shapeForm tbl B == some .top then
        Nat.min (spineDepthAfterLeft tbl A rightTy fl) (spineDepthAfterLeft tbl B rightTy fr)
      else 0
    | _ => 0
  | _ => 0

end

/-- D6 rightmost-spine unboxing depth of definition `d` (0 for constants; capped at `maxSpineDepth`). -/
def rightSpineDepth (tbl : TyTable) (d : Def) : Nat :=
  match d.arg with
  | some A => Nat.min (spineDepthFromSpine tbl A d.tree) maxSpineDepth
  | none => 0

theorem rightSpineDepth_le_max (tbl : TyTable) (d : Def) :
    rightSpineDepth tbl d ≤ maxSpineDepth := by
  unfold rightSpineDepth
  cases d.arg with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.min_le_right _ _

theorem rightSpineDepth_lt_defaultWindow (tbl : TyTable) (d : Def) :
    rightSpineDepth tbl d < FarConfig.default.window := by
  have h := rightSpineDepth_le_max tbl d
  have h2 : maxSpineDepth < FarConfig.default.window := by decide
  omega

mutual

private theorem spineDepthFromSpine_le_fnAstSize (tbl : TyTable) (T : Ty) (fn : Fn) :
    spineDepthFromSpine tbl T fn ≤ fnAstSize fn := by
  cases fn with
  | get body =>
    simp only [spineDepthFromSpine, fnAstSize]
    cases hsf : shapeForm tbl T with
    | none => exact Nat.zero_le _
    | some u =>
      cases u with
      | and A B =>
        have ih := spineDepthAfterLeft_le_fnAstSize tbl A B body
        dsimp only
        omega
      | top | u64 | bot | ref _ | sum _ _ => exact Nat.zero_le _
  | body _ | lam _ _ | uni _ | mat _ _ => exact Nat.zero_le _

private theorem spineDepthAfterLeft_le_fnAstSize (tbl : TyTable) (L R : Ty) (fn : Fn) :
    spineDepthAfterLeft tbl L R fn ≤ fnAstSize fn := by
  cases fn with
  | lam _ body =>
    simp only [spineDepthAfterLeft, fnAstSize]
    have ih := spineDepthFromSpine_le_fnAstSize tbl R body
    omega
  | uni body =>
    simp only [spineDepthAfterLeft, fnAstSize]
    have ih := spineDepthFromSpine_le_fnAstSize tbl R body
    omega
  | mat l r =>
    cases l with
    | none => exact Nat.zero_le _
    | some fl =>
      cases r with
      | none => exact Nat.zero_le _
      | some fr =>
        simp only [spineDepthAfterLeft, fnAstSize]
        cases hsf : shapeForm tbl L with
        | none => exact Nat.zero_le _
        | some u =>
          cases u with
          | sum A B =>
            dsimp only
            split
            · have ihl := spineDepthAfterLeft_le_fnAstSize tbl A R fl
              exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            · exact Nat.zero_le _
          | top | u64 | bot | ref _ | and _ _ => exact Nat.zero_le _
  | body _ | get _ => exact Nat.zero_le _

end

theorem rightSpineDepth_le_defAstSize (tbl : TyTable) (d : Def) :
    rightSpineDepth tbl d ≤ defAstSize d := by
  unfold rightSpineDepth defAstSize
  cases d.arg with
  | none => exact Nat.zero_le _
  | some A => exact Nat.le_trans (Nat.min_le_left _ _) (spineDepthFromSpine_le_fnAstSize tbl A d.tree)

/-! ## 2. D6 Spine Slot Layout, Packing, and `unboxedCall_bumpCells_sound` -/

/-- Slot index holding the `i`-th leaf (`0 ≤ i ≤ k`) of an unboxed `k`-pair spine:
leaves `0 .. k - 1` live at `2, 4, ..., 2k` and the final leaf `k` lives at `2k + 1`. -/
def spineLeafSlot (k i : Nat) : Nat :=
  if i < k then 2 * i + 2 else 2 * k + 1

/-- Initial `todo` stack at `unboxedOpIdx = k`: `0 :: 2 :: 0 :: 4 :: ... :: 0 :: 2k :: [2k + 1]`. -/
def spineInitTodoFrom (j k : Nat) : List Slot :=
  if j < k then 0 :: (2 * j + 2) :: spineInitTodoFrom (j + 1) k
  else [2 * k + 1]
termination_by k - j

def spineInitTodo (k : Nat) : List Slot :=
  spineInitTodoFrom 0 k

/-- The `k` eager `IrOp.get` instructions at `boxed_entry` (`pc = 0 .. k - 1`). -/
def boxedEntryOps (k : Nat) : Array IrOp :=
  Array.ofFn (n := k) fun j => IrOp.get (2 * j.val + 1) (2 * j.val + 2) (2 * j.val + 3)

@[simp] theorem boxedEntryOps_size (k : Nat) : (boxedEntryOps k).size = k := by
  simp [boxedEntryOps]

theorem boxedEntryOps_getElem (k j : Nat) (hj : j < k) :
    (boxedEntryOps k)[j]'(by simp [hj]) = IrOp.get (2 * j + 1) (2 * j + 2) (2 * j + 3) := by
  simp [boxedEntryOps]

/-- Split an argument expression into `k + 1` spine leaves iff it literally builds `k` nested
right-leaning `Exp.tup`s: `(e_0, (e_1, ... (e_{k-1}, e_k)))`. -/
def splitRightSpineExp : Nat → Exp → Option (List Exp)
  | 0, e => some [e]
  | k + 1, .tup a b =>
    match splitRightSpineExp k b with
    | some rest => some (a :: rest)
    | none => none
  | _ + 1, _ => none

theorem splitRightSpineExp_length : ∀ (k : Nat) (e : Exp) (es : List Exp),
    splitRightSpineExp k e = some es → es.length = k + 1
  | 0, _, es, h => by simp [splitRightSpineExp] at h; subst h; rfl
  | k + 1, .tup a b, es, h => by
    simp only [splitRightSpineExp] at h
    cases hs : splitRightSpineExp k b with
    | none => simp [hs] at h
    | some rest =>
      simp only [hs, Option.some.injEq] at h
      subst h
      have ih := splitRightSpineExp_length k b rest hs
      simp [ih]
  | _ + 1, .var _, _, h | _ + 1, .one, _, h | _ + 1, .num _, _, h | _ + 1, .const _, _, h
  | _ + 1, .inj _ _, _, h | _ + 1, .opr _ _ _, _, h | _ + 1, .call _ _, _, h => by
    simp [splitRightSpineExp] at h

/-- Pack `k + 1` spine leaf values into a right-leaning pair spine using `allocTup` innermost-first
(exact birth order of `evalExpAux ... .leftToRight` on `(e_0, (e_1, ... (e_{k-1}, e_k)))`!). -/
def packRightSpine : List State.PVal → EvalState → State.PVal × EvalState
  | [], st => (.one, st)
  | [v], st => (v, st)
  | v :: w :: rest, st =>
    let (r, st1) := packRightSpine (w :: rest) st
    allocTup v r st1

/-- Exact birth state after `packRightSpine`: `cellsBorn` advances by `leaves.length - 1` and all
other `EvalState` fields remain untouched. -/
theorem packRightSpine_state : ∀ (leaves : List State.PVal) (st : EvalState),
    leaves ≠ [] →
    (packRightSpine leaves st).2 = { st with cellsBorn := st.cellsBorn + (leaves.length - 1) }
  | [], _, h => absurd rfl h
  | [_], st, _ => by simp [packRightSpine]
  | v :: w :: rest, st, _ => by
    have ih := packRightSpine_state (w :: rest) st (List.cons_ne_nil _ _)
    simp only [packRightSpine]
    rw [ih]
    simp only [allocTup, List.length_cons]
    congr 1

/-- Build the `SlotEnv` containing the `k + 1` leaves at `spineLeafSlot k 0 .. spineLeafSlot k k`. -/
def unboxedSpineSlots (k : Nat) (leaves : List State.PVal) : SlotEnv :=
  fun s =>
    if s % 2 == 0 ∧ 2 ≤ s ∧ s ≤ 2 * k then
      leaves[(s - 2) / 2]?
    else if s == 2 * k + 1 then
      leaves[k]?
    else none

theorem unboxedSpineSlots_leaf (k i : Nat) (leaves : List State.PVal) (hi : i ≤ k) :
    unboxedSpineSlots k leaves (spineLeafSlot k i) = leaves[i]? := by
  unfold unboxedSpineSlots spineLeafSlot
  by_cases hlt : i < k
  · simp only [hlt, ↓reduceIte]
    have hc' : ((2 * i + 2) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    simp only [hc', true_and]
    have h2 : 2 ≤ 2 * i + 2 ∧ 2 * i + 2 ≤ 2 * k := by omega
    simp only [h2, and_self, ↓reduceIte]
    have hdiv : (2 * i + 2 - 2) / 2 = i := by omega
    rw [hdiv]
  · simp only [hlt, ↓reduceIte]
    have heq : i = k := by omega
    subst heq
    have hmod : ((2 * i + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hmod, Bool.false_eq_true, false_and, ↓reduceIte, beq_self_eq_true]

/-- Syntactic read-slot predicate on a single `IrOp` (used for both dead spine slots and `CmpBranch`!). -/
def opReadsSlot (op : IrOp) (s : Slot) : Bool :=
  match op with
  | .label _ | .one _ _ | .lit _ _ | .pay _ | .bumpCells _ | .retOne _ _ | .halt _ _ _ => false
  | .matBranch slot _ _ | .matPeel slot _ | .matOpenU64 slot | .get slot _ _
  | .inj slot _ _ | .mov _ slot | .ret slot _ => slot == s
  | .cmpBranchRR _ lhs rhs _ _ | .tup lhs rhs _ | .oprRR _ _ lhs rhs => lhs == s || rhs == s
  | .cmpBranchRI _ lhs _ _ _ | .oprRI _ _ lhs _ => lhs == s
  | .cmpBranchIR _ _ rhs _ _ | .oprIR _ _ _ rhs => rhs == s
  | .call _ up arity _ => decide (up + 1 ≤ s ∧ s ≤ up + arity)
  | .tailCall _ _ arity => decide (1 ≤ s ∧ s ≤ arity)

/-- All branch targets inside `f.ops` jump strictly forward (`lblPc > pc`). -/
def ForwardOnlyFun (f : IrFun) : Prop :=
  ∀ pc op, f.ops[pc]? = some op →
    match op with
    | IrOp.matBranch _ _ lbl
    | IrOp.cmpBranchRR _ _ _ _ lbl
    | IrOp.cmpBranchRI _ _ _ _ lbl
    | IrOp.cmpBranchIR _ _ _ _ lbl =>
      ∃ lblPc, f.labelPc? lbl = some lblPc ∧ pc < lblPc ∧ lblPc < f.ops.size
    | _ => True

def ForwardOnlyFile (file : IrFile) : Prop :=
  ∀ (fi : Nat) (f : IrFun), file.funs[fi]? = some f → ForwardOnlyFun f

/-- Slot `s` is syntactically unread by every instruction at `pc ≥ startPc` in `ops`. -/
def slotDeadFrom (ops : Array IrOp) (startPc : Nat) (s : Slot) : Bool :=
  (List.range (ops.size - startPc)).all fun d =>
    match ops[startPc + d]? with
    | some op => !opReadsSlot op s
    | none => true

theorem slotDeadFrom_iff (ops : Array IrOp) (startPc : Nat) (s : Slot) :
    slotDeadFrom ops startPc s = true ↔
      ∀ pc op, startPc ≤ pc → ops[pc]? = some op → opReadsSlot op s = false := by
  unfold slotDeadFrom
  rw [List.all_eq_true]
  constructor
  · intro h pc op hge hop
    have hlt : pc < ops.size := (Array.getElem?_eq_some_iff.mp hop).1
    have hd : pc - startPc ∈ List.range (ops.size - startPc) := List.mem_range.mpr (by omega)
    have hm := h (pc - startPc) hd
    have hadd : startPc + (pc - startPc) = pc := by omega
    rw [hadd, hop] at hm
    simpa using hm
  · intro h d hd
    have hdlt := List.mem_range.mp hd
    cases hop : ops[startPc + d]? with
    | none => rfl
    | some op => simp [h (startPc + d) op (by omega) hop]

/-- A predicate `Dead : Slot → Prop` of slots unread by every instruction at `pc ≥ startPc` in `f.ops`. -/
def DeadSetFrom (f : IrFun) (startPc : Nat) (Dead : Slot → Prop) : Prop :=
  ∀ pc op s, startPc ≤ pc → f.ops[pc]? = some op → Dead s → opReadsSlot op s = false

/-- Slot agreement outside `Dead`. -/
def SlotsAgreeOff (Dead : Slot → Prop) (σ1 σ2 : SlotEnv) : Prop :=
  ∀ s, ¬ Dead s → σ1 s = σ2 s

/-- Frame-stack agreement: frames in `targetFun` at `pc ≥ startPc` may differ on `Dead`; all other
frames have identical `SlotEnv`. -/
def FrameRel (targetFun startPc : Nat) (Dead : Slot → Prop) : List IrFrame → List IrFrame → Prop
  | [], [] => True
  | fr1 :: rs1, fr2 :: rs2 =>
    fr1.funIdx = fr2.funIdx ∧
    fr1.pc = fr2.pc ∧
    fr1.retSlot = fr2.retSlot ∧
    fr1.savedDepth = fr2.savedDepth ∧
    (if fr1.funIdx == targetFun ∧ startPc ≤ fr1.pc then
      SlotsAgreeOff Dead fr1.slots fr2.slots
     else fr1.slots = fr2.slots) ∧
    FrameRel targetFun startPc Dead rs1 rs2
  | _, _ => False

theorem FrameRel.refl (targetFun startPc : Nat) (Dead : Slot → Prop) :
    ∀ fs, FrameRel targetFun startPc Dead fs fs
  | [] => trivial
  | fr :: rest => by
    refine ⟨rfl, rfl, rfl, rfl, ?_, FrameRel.refl targetFun startPc Dead rest⟩
    split
    · intro _ _; rfl
    · rfl

theorem slotsAgreeOff_set {Dead : Slot → Prop} {σ1 σ2 : SlotEnv}
    (h : SlotsAgreeOff Dead σ1 σ2) (dst : Slot) (v : State.PVal) :
    SlotsAgreeOff Dead (σ1.set dst v) (σ2.set dst v) := by
  intro s hs
  by_cases hsd : s = dst
  · subst hsd; simp
  · simp [SlotEnv.set_ne, hsd, h s hs]

theorem slotsAgreeOff_refl_ite {P : Prop} [Decidable P] {Dead : Slot → Prop} (σ : SlotEnv) :
    if P then SlotsAgreeOff Dead σ σ else σ = σ := by
  split
  · exact fun _ _ => rfl
  · rfl

theorem slotsAgreeOff_sliceArgs {Dead : Slot → Prop} {σ1 σ2 : SlotEnv}
    (h : SlotsAgreeOff Dead σ1 σ2) {up arity : Nat}
    (hdead : ∀ s, Dead s → ¬ (up + 1 ≤ s ∧ s ≤ up + arity)) :
    σ1.sliceArgs up arity = σ2.sliceArgs up arity := by
  funext (k : Nat)
  by_cases hk : 1 ≤ k ∧ k ≤ arity
  · simp only [SlotEnv.sliceArgs_in σ1 hk.1 hk.2, SlotEnv.sliceArgs_in σ2 hk.1 hk.2]
    apply h (up + k)
    intro hd
    exact hdead (up + k) hd ⟨Nat.add_le_add_left hk.1 up, Nat.add_le_add_left hk.2 up⟩
  · simp [SlotEnv.sliceArgs_out σ1 hk, SlotEnv.sliceArgs_out σ2 hk]

/-- General dead-slot irrelevance for `evalIrSteps`: in any `ForwardOnlyFun` function `targetFun`,
if `Dead` slots are never read at `pc ≥ startPc`, modifying `Dead` slots at `pc ≥ startPc` produces
the **exact** same `(RawOutcome, EvalState)` (and related final frames) at EVERY `fuel`! -/
theorem evalIrSteps_deadSet_irrel {cfg : FarConfig} {file : IrFile}
    {targetFun startPc : Nat} {ft : IrFun} {Dead : Slot → Prop}
    (hft : file.funs[targetFun]? = some ft)
    (hfwd : ForwardOnlyFun ft)
    (hdead : DeadSetFrom ft startPc Dead) :
    ∀ (fuel funIdx pc : Nat) (σ1 σ2 : SlotEnv) (est : EvalState) (fs1 fs2 : List IrFrame),
      (if funIdx == targetFun ∧ startPc ≤ pc then SlotsAgreeOff Dead σ1 σ2 else σ1 = σ2) →
      FrameRel targetFun startPc Dead fs1 fs2 →
      let r1 := evalIrSteps cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1)
      let r2 := evalIrSteps cfg file fuel funIdx pc σ2 (IrState.ofEvalState est fs2)
      r1.1 = r2.1 ∧ r1.2.toEvalState = r2.2.toEvalState ∧ FrameRel targetFun startPc Dead r1.2.frames r2.2.frames
  | 0, _, _, _, _, est, fs1, fs2, _, hfs => ⟨rfl, rfl, hfs⟩
  | fuel + 1, funIdx, pc, σ1, σ2, est, fs1, fs2, hσ, hfs => by
    -- Helper for returnVal when both produce the same pv and est'
    have hret : ∀ pv est',
        let r1 := match returnVal pv (IrState.ofEvalState est' fs1) with
          | .cont fi' pc' σ' st' => evalIrSteps cfg file fuel fi' pc' σ' st'
          | .halt out st' => (out, st')
        let r2 := match returnVal pv (IrState.ofEvalState est' fs2) with
          | .cont fi' pc' σ' st' => evalIrSteps cfg file fuel fi' pc' σ' st'
          | .halt out st' => (out, st')
        r1.1 = r2.1 ∧ r1.2.toEvalState = r2.2.toEvalState ∧ FrameRel targetFun startPc Dead r1.2.frames r2.2.frames := by
      intro pv est'
      cases fs1 with
      | nil =>
        cases fs2 with
        | nil => exact ⟨rfl, rfl, trivial⟩
        | cons _ _ => exact False.elim hfs
      | cons fr1 rs1 =>
        cases fs2 with
        | nil => exact False.elim hfs
        | cons fr2 rs2 =>
          obtain ⟨hfi, hpc, hrs, hsd, hsl, hrest⟩ := hfs
          simp only [returnVal, IrState.ofEvalState, hfi, hpc, hrs, hsd]
          have hσ_ret : if fr2.funIdx == targetFun ∧ startPc ≤ fr2.pc
              then SlotsAgreeOff Dead (fr1.slots.set fr2.retSlot pv) (fr2.slots.set fr2.retSlot pv)
              else fr1.slots.set fr2.retSlot pv = fr2.slots.set fr2.retSlot pv := by
            by_cases hc : fr2.funIdx == targetFun ∧ startPc ≤ fr2.pc
            · have hc1 : fr1.funIdx == targetFun ∧ startPc ≤ fr1.pc := by rw [hfi, hpc]; exact hc
              simp only [hc]
              simp only [hc1] at hsl
              exact slotsAgreeOff_set hsl fr2.retSlot pv
            · have hc1 : ¬ (fr1.funIdx == targetFun ∧ startPc ≤ fr1.pc) := by rw [hfi, hpc]; exact hc
              simp only [hc, ↓reduceIte]
              simp only [hc1, ↓reduceIte] at hsl
              rw [hsl]
          exact evalIrSteps_deadSet_irrel hft hfwd hdead fuel fr2.funIdx fr2.pc
            (fr1.slots.set fr2.retSlot pv) (fr2.slots.set fr2.retSlot pv)
            { est' with stackDepth := fr2.savedDepth } rs1 rs2 hσ_ret hrest
    -- Split whether we are inside `(targetFun, pc ≥ startPc)` or outside!
    by_cases hin : funIdx == targetFun ∧ startPc ≤ pc
    · obtain ⟨hfi_eq, hpc_ge⟩ := hin
      have hfi : funIdx = targetFun := beq_iff_eq.mp hfi_eq
      subst hfi
      have hagree : SlotsAgreeOff Dead σ1 σ2 := by simpa [hpc_ge] using hσ
      simp only [evalIrSteps, stepIr, hft]
      cases hop : ft.ops[pc]? with
      | none => exact ⟨rfl, rfl, hfs⟩
      | some op =>
        have hread : ∀ s, Dead s → opReadsSlot op s = false :=
          fun s hs => hdead pc op s hpc_ge hop hs
        have hslotEq : ∀ s, opReadsSlot op s = true → σ1 s = σ2 s := fun s hr =>
          hagree s (fun hd => by have := hread s hd; simp [hr] at this)
        have hcont_next : ∀ σ1' σ2' est',
            SlotsAgreeOff Dead σ1' σ2' →
            let r1 := evalIrSteps cfg file fuel funIdx (pc + 1) σ1' (IrState.ofEvalState est' fs1)
            let r2 := evalIrSteps cfg file fuel funIdx (pc + 1) σ2' (IrState.ofEvalState est' fs2)
            r1.1 = r2.1 ∧ r1.2.toEvalState = r2.2.toEvalState ∧ FrameRel funIdx startPc Dead r1.2.frames r2.2.frames :=
          fun σ1' σ2' est' hag =>
            evalIrSteps_deadSet_irrel hft hfwd hdead fuel funIdx (pc + 1) σ1' σ2' est' fs1 fs2
              (by simp only [beq_self_eq_true, true_and, show startPc ≤ pc + 1 by omega, ↓reduceIte]; exact hag) hfs
        have hcont_lbl : ∀ lblPc,
            pc < lblPc →
            let r1 := evalIrSteps cfg file fuel funIdx lblPc σ1 (IrState.ofEvalState est fs1)
            let r2 := evalIrSteps cfg file fuel funIdx lblPc σ2 (IrState.ofEvalState est fs2)
            r1.1 = r2.1 ∧ r1.2.toEvalState = r2.2.toEvalState ∧ FrameRel funIdx startPc Dead r1.2.frames r2.2.frames := by
          intro lblPc hlt
          exact evalIrSteps_deadSet_irrel hft hfwd hdead fuel funIdx lblPc σ1 σ2 est fs1 fs2
            (by simp only [beq_self_eq_true, true_and, show startPc ≤ lblPc by omega, ↓reduceIte]; exact hagree) hfs
        cases op with
        | label _ => dsimp only; exact hcont_next σ1 σ2 est hagree
        | matBranch slot side lbl =>
          dsimp only
          have hs : σ1 slot = σ2 slot := hslotEq slot (by simp [opReadsSlot])
          rw [hs]
          cases σ2 slot with
          | some pv =>
            cases pv with
            | inj orig s inner =>
              dsimp only
              by_cases hb : s == side
              · simp only [hb, ↓reduceIte]
                obtain ⟨lblPc, hlbl, hlt, _⟩ := hfwd pc _ hop
                simp only [hlbl]
                exact hcont_lbl lblPc hlt
              · simp only [hb]; exact hcont_next σ1 σ2 est hagree
            | one | num _ | tup _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | cmpBranchRR cmp lhs rhs branchOnTrue lbl =>
          dsimp only
          have h1 : σ1 lhs = σ2 lhs := hslotEq lhs (by simp [opReadsSlot])
          have h2 : σ1 rhs = σ2 rhs := hslotEq rhs (by simp [opReadsSlot])
          rw [h1, h2]
          cases σ2 lhs with
          | some pv1 =>
            cases pv1 with
            | num x =>
              cases σ2 rhs with
              | some pv2 =>
                cases pv2 with
                | num y =>
                  dsimp only
                  cases evalCmpBool? cmp x y with
                  | none => exact ⟨rfl, rfl, hfs⟩
                  | some b =>
                    dsimp only
                    by_cases hb : b == branchOnTrue
                    · simp only [hb, ↓reduceIte]
                      obtain ⟨lblPc, hlbl, hlt, _⟩ := hfwd pc _ hop
                      simp only [hlbl]
                      exact hcont_lbl lblPc hlt
                    · simp only [hb]; exact hcont_next σ1 σ2 est hagree
                | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
              | none => exact ⟨rfl, rfl, hfs⟩
            | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | cmpBranchRI cmp lhs imm branchOnTrue lbl =>
          dsimp only
          have h1 : σ1 lhs = σ2 lhs := hslotEq lhs (by simp [opReadsSlot])
          rw [h1]
          cases σ2 lhs with
          | some pv1 =>
            cases pv1 with
            | num x =>
              dsimp only
              cases evalCmpBool? cmp x imm with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some b =>
                dsimp only
                by_cases hb : b == branchOnTrue
                · simp only [hb, ↓reduceIte]
                  obtain ⟨lblPc, hlbl, hlt, _⟩ := hfwd pc _ hop
                  simp only [hlbl]
                  exact hcont_lbl lblPc hlt
                · simp only [hb]; exact hcont_next σ1 σ2 est hagree
            | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | cmpBranchIR cmp imm rhs branchOnTrue lbl =>
          dsimp only
          have h2 : σ1 rhs = σ2 rhs := hslotEq rhs (by simp [opReadsSlot])
          rw [h2]
          cases σ2 rhs with
          | some pv2 =>
            cases pv2 with
            | num y =>
              dsimp only
              cases evalCmpBool? cmp imm y with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some b =>
                dsimp only
                by_cases hb : b == branchOnTrue
                · simp only [hb, ↓reduceIte]
                  obtain ⟨lblPc, hlbl, hlt, _⟩ := hfwd pc _ hop
                  simp only [hlbl]
                  exact hcont_lbl lblPc hlt
                · simp only [hb]; exact hcont_next σ1 σ2 est hagree
            | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | matPeel slot checkBox =>
          dsimp only
          have hs : σ1 slot = σ2 slot := hslotEq slot (by simp [opReadsSlot])
          rw [hs]
          cases σ2 slot with
          | some pv =>
            cases pv with
            | inj orig _ inner =>
              dsimp only
              by_cases hcb : checkBox && injHasCell inner
              · simp only [hcb, ↓reduceIte, chargeCellReadIr, IrState.toEvalState_ofEvalState,
                  IrState.withEvalState]
                cases chargeCellRead cfg file.funs.size orig est with
                | none => exact ⟨rfl, rfl, hfs⟩
                | some est1 => exact hcont_next (σ1.set slot inner) (σ2.set slot inner) est1 (slotsAgreeOff_set hagree slot inner)
              · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                exact hcont_next (σ1.set slot inner) (σ2.set slot inner) est (slotsAgreeOff_set hagree slot inner)
            | one | num _ | tup _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | matOpenU64 slot =>
          dsimp only
          have hs : σ1 slot = σ2 slot := hslotEq slot (by simp [opReadsSlot])
          rw [hs]
          cases σ2 slot with
          | some pv =>
            cases pv with
            | inj orig _ inner =>
              cases inner with
              | num n =>
                simp only [chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
                cases chargeCellRead cfg file.funs.size orig est with
                | none => exact ⟨rfl, rfl, hfs⟩
                | some est1 => exact hcont_next (σ1.set slot (.num n)) (σ2.set slot (.num n)) est1 (slotsAgreeOff_set hagree slot (.num n))
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | one | num _ | tup _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | get src dstA dstB =>
          dsimp only
          have hs : σ1 src = σ2 src := hslotEq src (by simp [opReadsSlot])
          rw [hs]
          cases σ2 src with
          | some pv =>
            cases pv with
            | tup orig a b =>
              simp only [chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
              cases chargeCellRead cfg file.funs.size orig est with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some est1 =>
                exact hcont_next ((σ1.set dstA a).set dstB b) ((σ2.set dstA a).set dstB b) est1
                  (slotsAgreeOff_set (slotsAgreeOff_set hagree dstA a) dstB b)
            | one | num _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | one dst signs =>
          dsimp only
          simp only [allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
          rcases allocSignsEval signs .one est with ⟨pv, est1⟩
          exact hcont_next (σ1.set dst pv) (σ2.set dst pv) est1 (slotsAgreeOff_set hagree dst pv)
        | inj slot signs _ =>
          dsimp only
          have hs : σ1 slot = σ2 slot := hslotEq slot (by simp [opReadsSlot])
          rw [hs]
          cases σ2 slot with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some pv =>
            simp only [allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            rcases allocSignsEval signs pv est with ⟨pv', est1⟩
            exact hcont_next (σ1.set slot pv') (σ2.set slot pv') est1 (slotsAgreeOff_set hagree slot pv')
        | tup lhs rhs signs =>
          dsimp only
          have h1 : σ1 lhs = σ2 lhs := hslotEq lhs (by simp [opReadsSlot])
          have h2 : σ1 rhs = σ2 rhs := hslotEq rhs (by simp [opReadsSlot])
          rw [h1, h2]
          cases σ2 lhs with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some pva =>
            cases σ2 rhs with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some pvb =>
              simp only [allocTupIr, allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
              rcases allocTup pva pvb est with ⟨pvt, est1⟩
              rcases allocSignsEval signs pvt est1 with ⟨pv', est2⟩
              exact hcont_next (σ1.set lhs pv') (σ2.set lhs pv') est2 (slotsAgreeOff_set hagree lhs pv')
        | mov dst src =>
          dsimp only
          have hs : σ1 src = σ2 src := hslotEq src (by simp [opReadsSlot])
          rw [hs]
          cases σ2 src with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some pv => exact hcont_next (σ1.set dst pv) (σ2.set dst pv) est (slotsAgreeOff_set hagree dst pv)
        | lit dst val =>
          dsimp only
          exact hcont_next (σ1.set dst (.num val)) (σ2.set dst (.num val)) est (slotsAgreeOff_set hagree dst (.num val))
        | oprRR arith dst lhs rhs =>
          dsimp only
          have h1 : σ1 lhs = σ2 lhs := hslotEq lhs (by simp [opReadsSlot])
          have h2 : σ1 rhs = σ2 rhs := hslotEq rhs (by simp [opReadsSlot])
          rw [h1, h2]
          cases σ2 lhs with
          | some pv1 =>
            cases pv1 with
            | num x =>
              cases σ2 rhs with
              | some pv2 =>
                cases pv2 with
                | num y =>
                  exact hcont_next (σ1.set dst _) (σ2.set dst _) est (slotsAgreeOff_set hagree dst _)
                | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
              | none => exact ⟨rfl, rfl, hfs⟩
            | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | oprRI arith dst lhs imm =>
          dsimp only
          have h1 : σ1 lhs = σ2 lhs := hslotEq lhs (by simp [opReadsSlot])
          rw [h1]
          cases σ2 lhs with
          | some pv1 =>
            cases pv1 with
            | num x => exact hcont_next (σ1.set dst _) (σ2.set dst _) est (slotsAgreeOff_set hagree dst _)
            | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | oprIR arith dst imm rhs =>
          dsimp only
          have h2 : σ1 rhs = σ2 rhs := hslotEq rhs (by simp [opReadsSlot])
          rw [h2]
          cases σ2 rhs with
          | some pv2 =>
            cases pv2 with
            | num y => exact hcont_next (σ1.set dst _) (σ2.set dst _) est (slotsAgreeOff_set hagree dst _)
            | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
          | none => exact ⟨rfl, rfl, hfs⟩
        | pay work =>
          dsimp only
          simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
          cases chargeWork file.funs.size work est with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some est1 => exact hcont_next σ1 σ2 est1 hagree
        | bumpCells cells =>
          dsimp only
          exact hcont_next σ1 σ2 { est with cellsBorn := est.cellsBorn + cells } hagree
        | call target up arity retSlot =>
          dsimp only
          cases target with
          | book _ => exact ⟨rfl, rfl, hfs⟩
          | localFun calleeIdx unboxed =>
            dsimp only
            cases hcal : file.funs[calleeIdx]? with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some callee =>
              dsimp only
              have hslice : σ1.sliceArgs up arity = σ2.sliceArgs up arity :=
                slotsAgreeOff_sliceArgs hagree fun s hd => by
                  have := hread s hd; simpa [opReadsSlot] using this
              rw [hslice]
              let fr1 : IrFrame := ⟨funIdx, pc + 1, retSlot, est.stackDepth, σ1⟩
              let fr2 : IrFrame := ⟨funIdx, pc + 1, retSlot, est.stackDepth, σ2⟩
              have hfs' : FrameRel funIdx startPc Dead (fr1 :: fs1) (fr2 :: fs2) :=
                ⟨rfl, rfl, rfl, rfl,
                  by simp only [fr1, fr2, beq_self_eq_true, true_and, show startPc ≤ pc + 1 by omega, ↓reduceIte]; exact hagree,
                  hfs⟩
              let entryPc := if unboxed then callee.unboxedOpIdx else 0
              let estCall := { est with stackDepth := est.stackDepth + 1, peakStack := Nat.max est.peakStack (est.stackDepth + 1) }
              exact evalIrSteps_deadSet_irrel hft hfwd hdead fuel calleeIdx entryPc
                (σ2.sliceArgs up arity) (σ2.sliceArgs up arity) estCall (fr1 :: fs1) (fr2 :: fs2)
                (slotsAgreeOff_refl_ite _) hfs'
        | tailCall target work arity =>
          dsimp only
          simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
          cases chargeWork file.funs.size work est with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some est1 =>
            dsimp only
            cases target with
            | book _ => exact ⟨rfl, rfl, hfs⟩
            | localFun calleeIdx unboxed =>
              dsimp only
              cases hcal : file.funs[calleeIdx]? with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some callee =>
                dsimp only
                have hslice : σ1.sliceArgs 0 arity = σ2.sliceArgs 0 arity :=
                  slotsAgreeOff_sliceArgs hagree fun s hd => by
                    have := hread s hd; simpa [opReadsSlot] using this
                rw [hslice]
                let entryPc := if unboxed then callee.unboxedOpIdx else 0
                cases hco : callee.isConst
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact evalIrSteps_deadSet_irrel hft hfwd hdead fuel calleeIdx entryPc
                    (σ2.sliceArgs 0 arity) (σ2.sliceArgs 0 arity) est1 fs1 fs2
                    (slotsAgreeOff_refl_ite _) hfs
                · simp only [↓reduceIte]
                  dsimp only [IrState.ofEvalState]
                  by_cases hcf : est1.constFuel == 0
                  · simp only [hcf, ↓reduceIte]; exact ⟨trivial, rfl, hfs⟩
                  · simp only [hcf]
                    exact evalIrSteps_deadSet_irrel hft hfwd hdead fuel calleeIdx entryPc
                      (σ2.sliceArgs 0 arity) (σ2.sliceArgs 0 arity) { est1 with constFuel := est1.constFuel - 1 } fs1 fs2
                      (slotsAgreeOff_refl_ite _) hfs
        | ret slot work =>
          dsimp only
          simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
          cases chargeWork file.funs.size work est with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some est1 =>
            have hs : σ1 slot = σ2 slot := hslotEq slot (by simp [opReadsSlot])
            rw [hs]
            cases σ2 slot with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some pv => exact hret pv est1
        | retOne signs work =>
          dsimp only
          simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
          cases chargeWork file.funs.size work est with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some est1 =>
            simp only [allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            rcases allocSignsEval signs .one est1 with ⟨pv, est2⟩
            exact hret pv est2
        | halt _ _ work =>
          dsimp only
          simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
          cases chargeWork file.funs.size work est with
          | none => exact ⟨rfl, rfl, hfs⟩
          | some _ => exact ⟨rfl, rfl, hfs⟩
    · -- Outside `(targetFun, pc ≥ startPc)`: `σ1 = σ2`!
      have heqσ : σ1 = σ2 := by simp only [hin, ↓reduceIte] at hσ; exact hσ
      subst heqσ
      simp only [evalIrSteps, stepIr]
      cases hf : file.funs[funIdx]? with
      | none => exact ⟨rfl, rfl, hfs⟩
      | some f =>
        dsimp only
        cases hop : f.ops[pc]? with
        | none => exact ⟨rfl, rfl, hfs⟩
        | some op =>
          dsimp only
          have hstep_same : ∀ fi' pc' σ' est',
              let r1 := evalIrSteps cfg file fuel fi' pc' σ' (IrState.ofEvalState est' fs1)
              let r2 := evalIrSteps cfg file fuel fi' pc' σ' (IrState.ofEvalState est' fs2)
              r1.1 = r2.1 ∧ r1.2.toEvalState = r2.2.toEvalState ∧ FrameRel targetFun startPc Dead r1.2.frames r2.2.frames :=
            fun fi' pc' σ' est' =>
              evalIrSteps_deadSet_irrel hft hfwd hdead fuel fi' pc' σ' σ' est' fs1 fs2
                (slotsAgreeOff_refl_ite _) hfs
          cases op with
          | label _ => dsimp only; exact hstep_same funIdx (pc + 1) σ1 est
          | matBranch slot side lbl =>
            dsimp only
            cases σ1 slot with
            | some pv =>
              cases pv with
              | inj _ s _ =>
                dsimp only
                by_cases hb : s == side
                · simp only [hb, ↓reduceIte]
                  cases f.labelPc? lbl with
                  | none => exact ⟨rfl, rfl, hfs⟩
                  | some lp => exact hstep_same funIdx lp σ1 est
                · simp only [hb]; exact hstep_same funIdx (pc + 1) σ1 est
              | one | num _ | tup _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | cmpBranchRR cmp lhs rhs bT lbl =>
            dsimp only
            cases σ1 lhs with
            | some pv1 =>
              cases pv1 with
              | num x =>
                cases σ1 rhs with
                | some pv2 =>
                  cases pv2 with
                  | num y =>
                    dsimp only
                    cases evalCmpBool? cmp x y with
                    | none => exact ⟨rfl, rfl, hfs⟩
                    | some b =>
                      dsimp only
                      by_cases hb : b == bT
                      · simp only [hb, ↓reduceIte]
                        cases f.labelPc? lbl with
                        | none => exact ⟨rfl, rfl, hfs⟩
                        | some lp => exact hstep_same funIdx lp σ1 est
                      · simp only [hb]; exact hstep_same funIdx (pc + 1) σ1 est
                  | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
                | none => exact ⟨rfl, rfl, hfs⟩
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | cmpBranchRI cmp lhs imm bT lbl =>
            dsimp only
            cases σ1 lhs with
            | some pv1 =>
              cases pv1 with
              | num x =>
                dsimp only
                cases evalCmpBool? cmp x imm with
                | none => exact ⟨rfl, rfl, hfs⟩
                | some b =>
                  dsimp only
                  by_cases hb : b == bT
                  · simp only [hb, ↓reduceIte]
                    cases f.labelPc? lbl with
                    | none => exact ⟨rfl, rfl, hfs⟩
                    | some lp => exact hstep_same funIdx lp σ1 est
                  · simp only [hb]; exact hstep_same funIdx (pc + 1) σ1 est
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | cmpBranchIR cmp imm rhs bT lbl =>
            dsimp only
            cases σ1 rhs with
            | some pv2 =>
              cases pv2 with
              | num y =>
                dsimp only
                cases evalCmpBool? cmp imm y with
                | none => exact ⟨rfl, rfl, hfs⟩
                | some b =>
                  dsimp only
                  by_cases hb : b == bT
                  · simp only [hb, ↓reduceIte]
                    cases f.labelPc? lbl with
                    | none => exact ⟨rfl, rfl, hfs⟩
                    | some lp => exact hstep_same funIdx lp σ1 est
                  · simp only [hb]; exact hstep_same funIdx (pc + 1) σ1 est
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | matPeel slot cb =>
            dsimp only
            cases σ1 slot with
            | some pv =>
              cases pv with
              | inj orig _ inner =>
                by_cases hcb : cb && injHasCell inner
                · simp only [hcb, ↓reduceIte, chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
                  cases chargeCellRead cfg file.funs.size orig est with
                  | none => exact ⟨rfl, rfl, hfs⟩
                  | some est1 => exact hstep_same funIdx (pc + 1) (σ1.set slot inner) est1
                · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                  exact hstep_same funIdx (pc + 1) (σ1.set slot inner) est
              | one | num _ | tup _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | matOpenU64 slot =>
            dsimp only
            cases σ1 slot with
            | some pv =>
              cases pv with
              | inj orig _ inner =>
                cases inner with
                | num n =>
                  simp only [chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
                  cases chargeCellRead cfg file.funs.size orig est with
                  | none => exact ⟨rfl, rfl, hfs⟩
                  | some est1 => exact hstep_same funIdx (pc + 1) (σ1.set slot (.num n)) est1
                | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
              | one | num _ | tup _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | get src dstA dstB =>
            dsimp only
            cases σ1 src with
            | some pv =>
              cases pv with
              | tup orig a b =>
                simp only [chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
                cases chargeCellRead cfg file.funs.size orig est with
                | none => exact ⟨rfl, rfl, hfs⟩
                | some est1 => exact hstep_same funIdx (pc + 1) ((σ1.set dstA a).set dstB b) est1
              | one | num _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | one dst signs =>
            dsimp only
            simp only [allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            rcases allocSignsEval signs .one est with ⟨pv, est1⟩
            exact hstep_same funIdx (pc + 1) (σ1.set dst pv) est1
          | inj slot signs _ =>
            dsimp only
            cases σ1 slot with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some pv =>
              simp only [allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
              rcases allocSignsEval signs pv est with ⟨pv', est1⟩
              exact hstep_same funIdx (pc + 1) (σ1.set slot pv') est1
          | tup lhs rhs signs =>
            dsimp only
            cases σ1 lhs with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some pva =>
              cases σ1 rhs with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some pvb =>
                simp only [allocTupIr, allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
                rcases allocTup pva pvb est with ⟨pvt, est1⟩
                rcases allocSignsEval signs pvt est1 with ⟨pv', est2⟩
                exact hstep_same funIdx (pc + 1) (σ1.set lhs pv') est2
          | mov dst src =>
            dsimp only
            cases σ1 src with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some pv => exact hstep_same funIdx (pc + 1) (σ1.set dst pv) est
          | lit dst val => dsimp only; exact hstep_same funIdx (pc + 1) (σ1.set dst (.num val)) est
          | oprRR arith dst lhs rhs =>
            dsimp only
            cases σ1 lhs with
            | some pv1 =>
              cases pv1 with
              | num x =>
                cases σ1 rhs with
                | some pv2 =>
                  cases pv2 with
                  | num y => exact hstep_same funIdx (pc + 1) (σ1.set dst _) est
                  | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
                | none => exact ⟨rfl, rfl, hfs⟩
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | oprRI arith dst lhs imm =>
            dsimp only
            cases σ1 lhs with
            | some pv1 =>
              cases pv1 with
              | num x => exact hstep_same funIdx (pc + 1) (σ1.set dst _) est
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | oprIR arith dst imm rhs =>
            dsimp only
            cases σ1 rhs with
            | some pv2 =>
              cases pv2 with
              | num y => exact hstep_same funIdx (pc + 1) (σ1.set dst _) est
              | one | tup _ _ _ | inj _ _ _ => exact ⟨rfl, rfl, hfs⟩
            | none => exact ⟨rfl, rfl, hfs⟩
          | pay work =>
            dsimp only
            simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            cases chargeWork file.funs.size work est with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some est1 => exact hstep_same funIdx (pc + 1) σ1 est1
          | bumpCells cells => dsimp only; exact hstep_same funIdx (pc + 1) σ1 { est with cellsBorn := est.cellsBorn + cells }
          | call target up arity retSlot =>
            dsimp only
            cases target with
            | book _ => exact ⟨rfl, rfl, hfs⟩
            | localFun calleeIdx unboxed =>
              dsimp only
              cases hcal : file.funs[calleeIdx]? with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some callee =>
                dsimp only
                let fr : IrFrame := ⟨funIdx, pc + 1, retSlot, est.stackDepth, σ1⟩
                have hfs' : FrameRel targetFun startPc Dead (fr :: fs1) (fr :: fs2) :=
                  ⟨rfl, rfl, rfl, rfl, slotsAgreeOff_refl_ite _, hfs⟩
                let entryPc := if unboxed then callee.unboxedOpIdx else 0
                let estCall := { est with stackDepth := est.stackDepth + 1, peakStack := Nat.max est.peakStack (est.stackDepth + 1) }
                exact evalIrSteps_deadSet_irrel hft hfwd hdead fuel calleeIdx entryPc
                  (σ1.sliceArgs up arity) (σ1.sliceArgs up arity) estCall (fr :: fs1) (fr :: fs2)
                  (slotsAgreeOff_refl_ite _) hfs'
          | tailCall target work arity =>
            dsimp only
            simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            cases chargeWork file.funs.size work est with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some est1 =>
              dsimp only
              cases target with
              | book _ => exact ⟨rfl, rfl, hfs⟩
              | localFun calleeIdx unboxed =>
                dsimp only
                cases hcal : file.funs[calleeIdx]? with
                | none => exact ⟨rfl, rfl, hfs⟩
                | some callee =>
                  dsimp only
                  let entryPc := if unboxed then callee.unboxedOpIdx else 0
                  cases hco : callee.isConst
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hstep_same calleeIdx entryPc (σ1.sliceArgs 0 arity) est1
                  · simp only [↓reduceIte]
                    dsimp only [IrState.ofEvalState]
                    by_cases hcf : est1.constFuel == 0
                    · simp only [hcf, ↓reduceIte]; exact ⟨trivial, rfl, hfs⟩
                    · simp only [hcf]
                      exact hstep_same calleeIdx entryPc (σ1.sliceArgs 0 arity) { est1 with constFuel := est1.constFuel - 1 }
          | ret slot work =>
            dsimp only
            simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            cases chargeWork file.funs.size work est with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some est1 =>
              cases σ1 slot with
              | none => exact ⟨rfl, rfl, hfs⟩
              | some pv => exact hret pv est1
          | retOne signs work =>
            dsimp only
            simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            cases chargeWork file.funs.size work est with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some est1 =>
              simp only [allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState]
              rcases allocSignsEval signs .one est1 with ⟨pv, est2⟩
              exact hret pv est2
          | halt _ _ work =>
            dsimp only
            simp only [chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState]
            cases chargeWork file.funs.size work est with
            | none => exact ⟨rfl, rfl, hfs⟩
            | some _ => exact ⟨rfl, rfl, hfs⟩

/-- The `k` consumed spine-pair slots `{1, 3, ..., 2k - 1}` are dead at `pc ≥ k`. -/
def SpinePairSlot (k s : Nat) : Prop :=
  s % 2 = 1 ∧ s < 2 * k

/-- Executing the `k` eager `IrOp.get` instructions at `boxed_entry` on a freshly packed
`k`-pair spine (`k < cfg.window`) takes `k` steps, charges `0` work and `0` cold reads (leaving
`estRun` completely unchanged whenever `estRun.cellsBorn ≤ estBase.cellsBorn + k`), and populates
every leaf slot `spineLeafSlot k i` identically to `unboxedSpineSlots k leaves`! -/
private theorem boxedEntry_opens_fresh_spine {cfg : FarConfig} {file : IrFile}
    {calleeIdx k : Nat} {callee : IrFun}
    (hcal : file.funs[calleeIdx]? = some callee)
    (hgets : ∀ j, j < k → callee.ops[j]? = some (.get (2 * j + 1) (2 * j + 2) (2 * j + 3)))
    (hwin : k < cfg.window) :
    ∀ (m : Nat), m ≤ k → ∀ (leaves : List State.PVal), leaves.length = m + 1 →
      ∀ (estBase estRun : EvalState) (σ0 : SlotEnv),
      estRun.cellsBorn ≤ estBase.cellsBorn + k →
      σ0 (2 * (k - m) + 1) = some (packRightSpine leaves estBase).1 →
      ∃ σEnd,
        IrReachesPc cfg file calleeIdx (k - m) k σ0 estRun m (.inl (σEnd, estRun)) ∧
        (∀ s, s < 2 * (k - m) + 2 → ¬ SpinePairSlot k s → σEnd s = σ0 s) ∧
        (∀ i, i < m → σEnd (2 * ((k - m) + i) + 2) = leaves[i]?) ∧
        σEnd (2 * k + 1) = leaves[m]? ∧
        (∀ s, 2 * k + 2 ≤ s → σEnd s = σ0 s) := by
  intro m
  induction m with
  | zero =>
    intro hm leaves hlen estBase estRun σ0 _ hpack
    cases leaves with
    | nil => simp at hlen
    | cons v rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [Nat.sub_zero] at hpack ⊢
        refine ⟨σ0, IrReachesPc.refl cfg file calleeIdx k σ0 estRun,
          fun _ _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
          by simpa [packRightSpine] using hpack, fun _ _ => rfl⟩
  | succ m' ih =>
    intro hm leaves hlen estBase estRun σ0 hborn hpack
    cases leaves with
    | nil => simp at hlen
    | cons v tail =>
      cases tail with
      | nil => simp at hlen
      | cons w rest =>
        let j0 := k - (m' + 1)
        have hj0_lt : j0 < k := by dsimp only [j0]; omega
        have hj0_succ : j0 + 1 = k - m' := by dsimp only [j0]; omega
        have htail_len : (w :: rest).length = m' + 1 := by
          simp only [List.length_cons] at hlen ⊢; omega
        have hpack_sub := packRightSpine_state (w :: rest) estBase (List.cons_ne_nil _ _)
        rcases hpSub : packRightSpine (w :: rest) estBase with ⟨rVal, estSub⟩
        rw [hpSub] at hpack_sub
        dsimp only at hpack_sub
        have hsub_born : estSub.cellsBorn = estBase.cellsBorn + m' := by
          rw [hpack_sub]; simp [htail_len]
        have hpack_val : (packRightSpine (v :: w :: rest) estBase).1 =
            .tup (.fresh estSub.cellsBorn) v rVal := by
          simp [packRightSpine, hpSub, allocTup]
        rw [hpack_val] at hpack
        have hcell_fast : chargeCellRead cfg file.funs.size (.fresh estSub.cellsBorn) estRun = some estRun := by
          simp only [chargeCellRead, readFreshCell]
          have hgt : estSub.cellsBorn + cfg.window > estRun.cellsBorn := by omega
          simp [hgt]
        let σ1 := (σ0.set (2 * j0 + 2) v).set (2 * j0 + 3) rVal
        have hstep0 : IrReachesPc cfg file calleeIdx j0 (j0 + 1) σ0 estRun 1 (.inl (σ1, estRun)) := by
          apply IrReachesPc.of_step
          intro extraFrames
          have hop := hgets j0 hj0_lt
          simp [stepIr, hcal, hop, j0, hpack, chargeCellReadIr, hcell_fast, σ1, IrState.withEvalState]
          rfl
        have hσ1_next : σ1 (2 * (k - m') + 1) = some (packRightSpine (w :: rest) estBase).1 := by
          have heq_slot : 2 * (k - m') + 1 = 2 * j0 + 3 := by omega
          rw [heq_slot, hpSub]
          simp [σ1]
        obtain ⟨σEnd, hreach_rest, hlow_rest, hmid_rest, hlast_rest, hhi_rest⟩ :=
          ih (by omega) (w :: rest) htail_len estBase estRun σ1 hborn hσ1_next
        have hreach_all : IrReachesPc cfg file calleeIdx j0 k σ0 estRun (m' + 1) (.inl (σEnd, estRun)) := by
          have h1 : IrReachesPc cfg file calleeIdx j0 (k - m') σ0 estRun 1 (.inl (σ1, estRun)) := by
            simpa [hj0_succ] using hstep0
          have hcomb := h1.trans hreach_rest
          simpa [Nat.add_comm] using hcomb
        refine ⟨σEnd, hreach_all, ?_, ?_, hlast_rest, ?_⟩
        · intro s hslt hnotsp
          have hs_lt_next : s < 2 * (k - m') + 2 := by omega
          rw [hlow_rest s hs_lt_next hnotsp]
          simp only [σ1, SlotEnv.set_ne _ _ (by omega : s ≠ 2 * j0 + 3),
            SlotEnv.set_ne _ _ (by omega : s ≠ 2 * j0 + 2)]
        · intro i hi
          cases i with
          | zero =>
            have hs_lt_next : 2 * (j0 + 0) + 2 < 2 * (k - m') + 2 := by omega
            have hnotsp : ¬ SpinePairSlot k (2 * (j0 + 0) + 2) := by
              intro ⟨hmod, _⟩; omega
            rw [hlow_rest _ hs_lt_next hnotsp]
            simp only [Nat.add_zero, σ1, SlotEnv.set_ne _ _ (by omega : 2 * j0 + 2 ≠ 2 * j0 + 3),
              SlotEnv.set_self]
            rfl
          | succ i' =>
            have heq_slot : 2 * (j0 + (i' + 1)) + 2 = 2 * ((k - m') + i') + 2 := by omega
            rw [heq_slot]
            exact hmid_rest i' (by omega)
        · intro s hsge
          rw [hhi_rest s hsge]
          simp only [σ1, SlotEnv.set_ne _ _ (by omega : s ≠ 2 * j0 + 3),
            SlotEnv.set_ne _ _ (by omega : s ≠ 2 * j0 + 2)]

/-- **Core Soundness Theorem 1 (`unboxedCall_bumpCells_sound`):**
For any D6 spine depth `k < cfg.window`, evaluating `k + 1` spine leaf arguments (yielding `leaves`
and `est1`), paying `k` pair births (`chargeWork D k est1 = some est2`), executing
`IrOp.bumpCells k`, and entering `unboxedOpIdx = k` with `leaves` in slots `spineLeafSlot k 0..k`
produces the **exact** same `RawOutcome`, 4-way `StepOutcome`, `PVal`, `workLeft`, `coldLeft`,
`cellsBorn`, and `hotFifo` as allocating `k` real pairs via `packRightSpine` (`allocTup`) and
entering `boxed_entry` (`pc = 0`)! -/
theorem unboxedCall_bumpCells_sound
    {cfg : FarConfig} {file : IrFile} {calleeIdx k : Nat} {callee : IrFun}
    (hcal : file.funs[calleeIdx]? = some callee)
    (hunboxed : callee.unboxedOpIdx = k)
    (hgets : ∀ j, j < k → callee.ops[j]? = some (.get (2 * j + 1) (2 * j + 2) (2 * j + 3)))
    (hfwd : ForwardOnlyFun callee)
    (hdead : DeadSetFrom callee k (SpinePairSlot k))
    (hwin : k < cfg.window)
    (leaves : List State.PVal) (hlen : leaves.length = k + 1)
    (est : EvalState) (σUnboxed : SlotEnv)
    (hleaves : ∀ i, i ≤ k → σUnboxed (spineLeafSlot k i) = leaves[i]?)
    (hout : ∀ s, 2 * k + 2 ≤ s → σUnboxed s = none)
    (hzero : σUnboxed 0 = none)
    (fuel : Nat) (frames : List IrFrame) :
    let (packedVal, estPacked) := packRightSpine leaves est
    let estBumped := { est with cellsBorn := est.cellsBorn + k }
    let rBoxed := evalIrSteps cfg file (fuel + k) calleeIdx 0
                    (SlotEnv.empty.set 1 packedVal) (IrState.ofEvalState estPacked frames)
    let rUnboxed := evalIrSteps cfg file fuel calleeIdx callee.unboxedOpIdx
                    σUnboxed (IrState.ofEvalState estBumped frames)
    rBoxed.1 = rUnboxed.1 ∧
    rBoxed.2.toEvalState = rUnboxed.2.toEvalState ∧
    rBoxed.1.toStepOutcome rBoxed.2.toEvalState = rUnboxed.1.toStepOutcome rUnboxed.2.toEvalState ∧
    rBoxed.2.workLeft = rUnboxed.2.workLeft ∧
    rBoxed.2.coldLeft = rUnboxed.2.coldLeft ∧
    rBoxed.2.cellsBorn = rUnboxed.2.cellsBorn ∧
    rBoxed.2.hotFifo = rUnboxed.2.hotFifo := by
  have hne : leaves ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hst_eq : (packRightSpine leaves est).2 = { est with cellsBorn := est.cellsBorn + k } := by
    have hs := packRightSpine_state leaves est hne
    rw [hlen] at hs
    simpa using hs
  rcases hpack : packRightSpine leaves est with ⟨packedVal, estPacked⟩
  rw [hpack] at hst_eq
  dsimp only at hst_eq
  subst hst_eq
  dsimp only
  have hσ0 : (SlotEnv.empty.set 1 packedVal) (2 * (k - k) + 1) = some (packRightSpine leaves est).1 := by
    rw [Nat.sub_self, hpack]; simp
  obtain ⟨σEnd, hreach, hlow, hmid, hlast, hhi⟩ :=
    boxedEntry_opens_fresh_spine hcal hgets hwin k (Nat.le_refl k) leaves hlen
      est { est with cellsBorn := est.cellsBorn + k } (SlotEnv.empty.set 1 packedVal)
      (Nat.le_refl _) hσ0
  have hreach_k := hreach (fuel + k) frames (by omega)
  simp only [Nat.sub_self, Nat.add_sub_cancel] at hreach_k
  rw [hreach_k, hunboxed]
  have hag : SlotsAgreeOff (SpinePairSlot k) σEnd σUnboxed := by
    intro (s : Nat) hnotsp
    by_cases hs0 : s = 0
    · subst hs0
      rw [hlow 0 (by omega) hnotsp, hzero]
      simp
    · by_cases hbig : 2 * k + 2 ≤ s
      · rw [hhi s hbig, hout s hbig]
        have hsne1 : s ≠ 1 := by omega
        rw [SlotEnv.set_ne _ _ hsne1]; rfl
      · by_cases hs_last : s = 2 * k + 1
        · subst hs_last
          rw [hlast]
          have hlk := hleaves k (Nat.le_refl k)
          simp only [spineLeafSlot, Nat.lt_irrefl, ↓reduceIte] at hlk
          exact hlk.symm
        · -- `1 ≤ s ≤ 2k` and `¬ SpinePairSlot k s`, so `s` must be even (`s = 2*i + 2` for `i < k`)!
          have heven : s % 2 = 0 := by
            by_cases hm : s % 2 = 0
            · exact hm
            · exfalso; exact hnotsp ⟨by omega, by omega⟩
          let i := (s - 2) / 2
          have hi_lt : i < k := by dsimp only [i]; omega
          have hs_eq : s = 2 * ((k - k) + i) + 2 := by dsimp only [i]; omega
          have hmi := hmid i hi_lt
          rw [← hs_eq] at hmi
          have hli := hleaves i (by omega)
          have hleaf_eq : spineLeafSlot k i = s := by
            simp only [spineLeafSlot, hi_lt, ↓reduceIte]; dsimp only [i]; omega
          rw [hleaf_eq] at hli
          exact hmi.trans hli.symm
  have hres := evalIrSteps_deadSet_irrel (cfg := cfg) hcal hfwd hdead fuel calleeIdx k σEnd σUnboxed
    { est with cellsBorn := est.cellsBorn + k } frames frames
    (by simp [hag]) (FrameRel.refl calleeIdx k (SpinePairSlot k) frames)
  obtain ⟨h1, h2, _⟩ := hres
  refine ⟨h1, h2, by rw [h1, h2], ?_, ?_, ?_, ?_⟩
  · exact congrArg EvalState.workLeft h2
  · exact congrArg EvalState.coldLeft h2
  · exact congrArg EvalState.cellsBorn h2
  · exact congrArg EvalState.hotFifo h2


end Kindliad.Machine
