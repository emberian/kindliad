import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.Eval
import Kindliad.State.Value

/-!
# Provenance-Level 1-Pass Slot-Machine IR (`Kindliad.Machine.Ir`)

Mechanizes the 1-pass slot-machine IR shared by the `aarch64` and `x86_64` template JIT backends
(`rust/crates/kindliad-jit/src/lower.rs`), together with its total fuel-indexed operational
semantics (`stepIr`, `evalIrSteps`, `evalIrFar`, `evalIr`) directly over provenance-annotated
`State.PVal` values and `NanoBend.FarState` working-set accounting.

## Key Design Points
- **Zero `partial def`, zero `WellFounded.fix`**: `evalIrSteps` is structurally recursive on fuel,
  with monotonicity (`evalIrSteps_fuel_mono`) and explicit frame-parametric reachability predicates
  (`IrReachesPc`, `IrReachesReturn`) for compositional compiler simulation proofs.
- **Exact `FarState` / `EvalState` reuse**: `IrState` projects bijectively onto `NanoBend.EvalState`,
  reusing `chargeWork`, `chargeCellRead`, `allocTup`, and `allocInj` definitionally so work, kept
  cell reads, and birth-order `Far` pricing are locked 1-to-1 with `NanoBend.Eval`.
-/

namespace Kindliad.Machine

open Kindliad.NanoBend

/-! ## 1. Slot-Machine IR Syntax -/

/-- Slot index inside a function's activation frame (1-indexed for live argument/local slots). -/
abbrev Slot := Nat

/-- Function-local forward branch label identifier. -/
abbrev LabelId := Nat

/-- Call / tail-call target inside a compilation unit. -/
inductive IrTarget where
  | localFun (funIdx : Nat) (unboxed : Bool)
  | book (bookId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Linear 1-pass slot-machine IR instruction (`lower.rs:IrOp`). -/
inductive IrOp where
  /-- Forward branch target label. -/
  | label (lbl : LabelId)
  /-- Branch to `elseLbl` iff the injection side of `slot` equals `branchOnSide`. -/
  | matBranch (slot : Slot) (branchOnSide : Bool) (elseLbl : LabelId)
  /-- Fused comparison + branch (`lhs op rhs == branchOnTrue`). -/
  | cmpBranchRR (op : Op) (lhs rhs : Slot) (branchOnTrue : Bool) (targetLbl : LabelId)
  /-- Fused comparison + branch with right immediate (`lhs op imm == branchOnTrue`). -/
  | cmpBranchRI (op : Op) (lhs : Slot) (imm : UInt64) (branchOnTrue : Bool) (targetLbl : LabelId)
  /-- Fused comparison + branch with left immediate (`imm op rhs == branchOnTrue`). -/
  | cmpBranchIR (op : Op) (imm : UInt64) (rhs : Slot) (branchOnTrue : Bool) (targetLbl : LabelId)
  /-- Peel 1 sign off `slot`; if `checkBox && injHasCell inner`, charge cell read on `orig`. -/
  | matPeel (slot : Slot) (checkBox : Bool)
  /-- Unbox a sign-wrapped `U64` in `slot`, charging its cell read. -/
  | matOpenU64 (slot : Slot)
  /-- Open pair in `src` (charging its cell read) into `dstA` and `dstB`. -/
  | get (src dstA dstB : Slot)
  /-- Write sign-wrapped `$` into `dst` (`signs` listed outermost-first, length ≤ 16). -/
  | one (dst : Slot) (signs : List Bool)
  /-- Wrap `slot` under `signs` (outermost-first, `1 ≤ signs.length ≤ 16`); `isU64` marks U64 base. -/
  | inj (slot : Slot) (signs : List Bool) (isU64 : Bool)
  /-- Allocate pair `(lhs, rhs)` wrapped under `signs` (outermost-first, length ≤ 16), storing into `lhs`. -/
  | tup (lhs rhs : Slot) (signs : List Bool)
  /-- Move/copy slot `src` into `dst`. -/
  | mov (dst src : Slot)
  /-- Load 64-bit literal `val` into `dst`. -/
  | lit (dst : Slot) (val : UInt64)
  /-- Binary U64 op `dst := lhs op rhs`. -/
  | oprRR (op : Op) (dst lhs rhs : Slot)
  /-- Binary U64 op `dst := lhs op imm`. -/
  | oprRI (op : Op) (dst lhs : Slot) (imm : UInt64)
  /-- Binary U64 op `dst := imm op rhs`. -/
  | oprIR (op : Op) (dst : Slot) (imm : UInt64) (rhs : Slot)
  /-- Charge `work` units of step work (or halt with `.outOfWork`). -/
  | pay (work : Nat)
  /-- Advance `cellsBorn` by `cells` virtual unboxed spine pairs. -/
  | bumpCells (cells : Nat)
  /-- Non-tail call: callee receives caller slots `up+1 .. up+arity` in `1 .. arity`; result to `retSlot`. -/
  | call (target : IrTarget) (up arity retSlot : Nat)
  /-- Tail call: pay `work`, pass caller slots `1 .. arity` into callee `1 .. arity`, jump to `target`. -/
  | tailCall (target : IrTarget) (work arity : Nat)
  /-- Pay `work` and return value in `slot`. -/
  | ret (slot : Slot) (work : Nat)
  /-- Pay `work` and return sign-wrapped `$`. -/
  | retOne (signs : List Bool) (work : Nat)
  /-- Pay `work` and halt with `.noArm`. -/
  | halt (funId : Nat) (side : Bool) (work : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Lowered IR for one NanoBend function or constant. -/
structure IrFun where
  funId          : Nat
  isConst        : Bool
  shapePairs     : Nat
  unboxedOpIdx   : Nat
  maxSlot        : Nat
  maxUnpaidCells : Nat
  ops            : Array IrOp
  deriving DecidableEq, Repr, Inhabited

/-- Lowered IR for an entire NanoBend file (indexed in 1-to-1 correspondence with `defs : Array Def`). -/
structure IrFile where
  funs : Array IrFun
  deriving DecidableEq, Repr, Inhabited

/-- Resolve label `lbl` to its first index in `f.ops`. -/
def IrFun.labelPc? (f : IrFun) (lbl : LabelId) : Option Nat :=
  f.ops.findIdx? fun
    | .label l => l == lbl
    | _ => false

/-! ## 2. Slot Maps, Call Frames, and IR Machine State -/

/-- Functional activation slot map `Slot → Option State.PVal`. -/
abbrev SlotEnv := Slot → Option State.PVal

def SlotEnv.empty : SlotEnv := fun _ => none

def SlotEnv.set (σ : SlotEnv) (s : Slot) (v : State.PVal) : SlotEnv :=
  fun k => if k == s then some v else σ k

/-- Copy caller argument slots `up + 1 .. up + arity` into fresh callee slots `1 .. arity`. -/
def SlotEnv.sliceArgs (σ : SlotEnv) (up arity : Nat) : SlotEnv :=
  fun k => if 1 ≤ k ∧ k ≤ arity then σ (up + k) else none

@[simp] theorem SlotEnv.empty_apply (k : Slot) : SlotEnv.empty k = none := rfl

@[simp] theorem SlotEnv.set_self (σ : SlotEnv) (s : Slot) (v : State.PVal) :
    (σ.set s v) s = some v := by
  simp [SlotEnv.set]

@[simp] theorem SlotEnv.set_ne (σ : SlotEnv) {s k : Slot} (v : State.PVal) (h : k ≠ s) :
    (σ.set s v) k = σ k := by
  simp [SlotEnv.set, beq_eq_false_iff_ne.mpr h]

theorem SlotEnv.set_set_same (σ : SlotEnv) (s : Slot) (v1 v2 : State.PVal) :
    (σ.set s v1).set s v2 = σ.set s v2 := by
  funext k; by_cases h : k = s <;> simp [SlotEnv.set, h]

theorem SlotEnv.set_comm (σ : SlotEnv) {s1 s2 : Slot} (h : s1 ≠ s2) (v1 v2 : State.PVal) :
    (σ.set s1 v1).set s2 v2 = (σ.set s2 v2).set s1 v1 := by
  funext k
  by_cases h1 : k = s1 <;> by_cases h2 : k = s2
  · exact absurd (h1.symm.trans h2) h
  · simp [SlotEnv.set, h1, h]
  · simp [SlotEnv.set, h2, Ne.symm h]
  · simp [SlotEnv.set, h1, h2]

@[simp] theorem SlotEnv.sliceArgs_in (σ : SlotEnv) {up arity k : Nat}
    (h1 : 1 ≤ k) (h2 : k ≤ arity) :
    σ.sliceArgs up arity k = σ (up + k) := by
  simp [SlotEnv.sliceArgs, h1, h2]

@[simp] theorem SlotEnv.sliceArgs_out (σ : SlotEnv) {up arity k : Nat}
    (h : ¬ (1 ≤ k ∧ k ≤ arity)) :
    σ.sliceArgs up arity k = none := by
  simp [SlotEnv.sliceArgs, h]

/-- Saved caller frame on the IR call stack. -/
structure IrFrame where
  funIdx     : Nat
  pc         : Nat
  retSlot    : Slot
  savedDepth : Nat
  slots      : SlotEnv

/-- Complete runtime state of the provenance-level IR machine. -/
structure IrState where
  workLeft    : Nat
  coldLeft    : Nat
  constFuel   : Nat
  cellsBorn   : Nat
  hotFifo     : List Nat
  coldCharges : Nat
  stackDepth  : Nat
  peakStack   : Nat
  frames      : List IrFrame

def IrState.toEvalState (st : IrState) : EvalState :=
  { workLeft := st.workLeft
    coldLeft := st.coldLeft
    constFuel := st.constFuel
    stackDepth := st.stackDepth
    peakStack := st.peakStack
    cellsBorn := st.cellsBorn
    hotFifo := st.hotFifo
    coldCharges := st.coldCharges }

def IrState.ofEvalState (est : EvalState) (frames : List IrFrame := []) : IrState :=
  { workLeft := est.workLeft
    coldLeft := est.coldLeft
    constFuel := est.constFuel
    cellsBorn := est.cellsBorn
    hotFifo := est.hotFifo
    coldCharges := est.coldCharges
    stackDepth := est.stackDepth
    peakStack := est.peakStack
    frames := frames }

def IrState.withEvalState (st : IrState) (est : EvalState) : IrState :=
  IrState.ofEvalState est st.frames

def IrState.toFarState (st : IrState) : FarState :=
  st.toEvalState.toFarState

def IrState.remWork (st : IrState) : Nat :=
  Nat.min st.workLeft st.coldLeft

def IrState.initFromFar (defsSize w : Nat) (far : FarState) : IrState :=
  IrState.ofEvalState (EvalState.initFromFar defsSize w far) []

def IrState.init (defsSize w : Nat) : IrState :=
  IrState.initFromFar defsSize w (FarState.init w)

@[simp] theorem IrState.toEvalState_ofEvalState (est : EvalState) (frames : List IrFrame) :
    (IrState.ofEvalState est frames).toEvalState = est := rfl

@[simp] theorem IrState.toEvalState_withEvalState (st : IrState) (est : EvalState) :
    (st.withEvalState est).toEvalState = est := rfl

@[simp] theorem IrState.frames_withEvalState (st : IrState) (est : EvalState) :
    (st.withEvalState est).frames = st.frames := rfl

@[simp] theorem IrState.withEvalState_toEvalState (st : IrState) :
    st.withEvalState st.toEvalState = st := by
  cases st; rfl

@[simp] theorem IrState.toEvalState_initFromFar (defsSize w : Nat) (far : FarState) :
    (IrState.initFromFar defsSize w far).toEvalState = EvalState.initFromFar defsSize w far := rfl

@[simp] theorem IrState.toFarState_ofEvalState (est : EvalState) (frames : List IrFrame) :
    (IrState.ofEvalState est frames).toFarState = est.toFarState := rfl

@[simp] theorem IrState.remWork_ofEvalState (est : EvalState) (frames : List IrFrame) :
    (IrState.ofEvalState est frames).remWork = est.remWork := rfl

/-! ## 3. Work, Cell-Read, Allocation, and Comparison Helpers -/

def chargeWorkIr (defsSize k : Nat) (st : IrState) : Option IrState :=
  match chargeWork defsSize k st.toEvalState with
  | none => none
  | some est' => some (st.withEvalState est')

def chargeCellReadIr (cfg : FarConfig) (defsSize : Nat) (orig : State.Origin)
    (st : IrState) : Option IrState :=
  match chargeCellRead cfg defsSize orig st.toEvalState with
  | none => none
  | some est' => some (st.withEvalState est')

def allocTupIr (a b : State.PVal) (st : IrState) : State.PVal × IrState :=
  let (pv, est') := allocTup a b st.toEvalState
  (pv, st.withEvalState est')

def allocInjIr (side : Bool) (a : State.PVal) (st : IrState) : State.PVal × IrState :=
  let (pv, est') := allocInj side a st.toEvalState
  (pv, st.withEvalState est')

/-- Apply `allocInj` innermost-to-outermost along `signs` (`signs` ordered outermost-first). -/
def allocSignsEval : List Bool → State.PVal → EvalState → State.PVal × EvalState
  | [], pv, st => (pv, st)
  | s :: rest, pv, st =>
    let (pv1, st1) := allocSignsEval rest pv st
    allocInj s pv1 st1

/-- IR-state wrapper for `allocSignsEval`. -/
def allocSigns (signs : List Bool) (pv : State.PVal) (st : IrState) : State.PVal × IrState :=
  let (pv', est') := allocSignsEval signs pv st.toEvalState
  (pv', st.withEvalState est')

/-- Boolean comparison evaluation for `CmpBranch{RR,RI,IR}`. -/
def evalCmpBool? (op : Op) (x y : UInt64) : Option Bool :=
  match op with
  | .eq => some (x == y)
  | .lt => some (x < y)
  | _ => none

theorem evalCmpBool?_of_isCmp {op : Op} (hcmp : op.isCmp = true) (x y : UInt64) :
    ∃ b, evalCmpBool? op x y = some b ∧ opValToPVal (op.apply x y) = .inj (.fresh 0) b .one := by
  cases op <;> simp [Op.isCmp] at hcmp
  · exact ⟨x == y, rfl, rfl⟩
  · exact ⟨x < y, rfl, rfl⟩

@[simp] theorem allocSignsEval_nil (pv : State.PVal) (st : EvalState) :
    allocSignsEval [] pv st = (pv, st) := rfl

@[simp] theorem allocSignsEval_cons (s : Bool) (rest : List Bool) (pv : State.PVal) (st : EvalState) :
    allocSignsEval (s :: rest) pv st =
      let (pv1, st1) := allocSignsEval rest pv st
      allocInj s pv1 st1 := rfl

theorem allocSignsEval_append (xs ys : List Bool) (pv : State.PVal) (st : EvalState) :
    allocSignsEval (xs ++ ys) pv st =
      let (pv1, st1) := allocSignsEval ys pv st
      allocSignsEval xs pv1 st1 := by
  induction xs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, allocSignsEval_cons, ih]

/-- Pure sign wrapping with `.fresh 0` origins (when no sign owns a cell). -/
def wrapFreshSigns : List Bool → State.PVal → State.PVal
  | [], pv => pv
  | s :: rest, pv => .inj (.fresh 0) s (wrapFreshSigns rest pv)

private theorem injSignInfo_wrapFreshSigns (signs : List Bool) (pv : State.PVal) :
    injSignInfo (wrapFreshSigns signs pv) =
      ((injSignInfo pv).1 + signs.length, (injSignInfo pv).2) := by
  induction signs with
  | nil => simp [wrapFreshSigns]
  | cons s rest ih =>
    simp only [wrapFreshSigns, injSignInfo, ih, List.length_cons]
    ext <;> dsimp only <;> omega

/-- Wrapping `.one` under `≤ 40` signs never allocates a cell (`SPEC.md` §5: `j > 40`). -/
theorem allocSignsEval_one_no_alloc (signs : List Bool) (hlen : signs.length ≤ 40) (st : EvalState) :
    allocSignsEval signs .one st = (wrapFreshSigns signs .one, st) := by
  induction signs with
  | nil => rfl
  | cons s rest ih =>
    have hrest : rest.length ≤ 40 := by simp at hlen; omega
    simp only [allocSignsEval_cons, ih hrest, wrapFreshSigns]
    unfold allocInj
    have hfalse : injHasCell (wrapFreshSigns rest .one) = false := by
      rw [← injHasCellFast_eq]
      unfold injHasCellFast
      rw [injSignInfo_wrapFreshSigns]
      simp only [injSignInfo, State.injOwnsCell]
      have hle : rest.length + 1 ≤ 40 := by simp at hlen; omega
      simp only [Nat.zero_add, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
    simp [hfalse]

/-- Wrapping `.tup` under `≤ 20` signs never allocates a sign cell (`SPEC.md` §5: `j > 20`). -/
theorem allocSignsEval_tup_no_alloc (signs : List Bool) (hlen : signs.length ≤ 20)
    (orig : State.Origin) (a b : State.PVal) (st : EvalState) :
    allocSignsEval signs (.tup orig a b) st = (wrapFreshSigns signs (.tup orig a b), st) := by
  induction signs with
  | nil => rfl
  | cons s rest ih =>
    have hrest : rest.length ≤ 20 := by simp at hlen; omega
    simp only [allocSignsEval_cons, ih hrest, wrapFreshSigns]
    unfold allocInj
    have hfalse : injHasCell (wrapFreshSigns rest (.tup orig a b)) = false := by
      rw [← injHasCellFast_eq]
      unfold injHasCellFast
      rw [injSignInfo_wrapFreshSigns]
      simp only [injSignInfo, State.injOwnsCell]
      have hle : rest.length + 1 ≤ 20 := by simp at hlen; omega
      simp only [Nat.zero_add, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; omega
    simp [hfalse]

/-- `allocSignsEval` only modifies `cellsBorn` and leaves every other `EvalState` field unchanged. -/
theorem allocSignsEval_state_fields (signs : List Bool) (pv : State.PVal) (st : EvalState) :
    let (_, st') := allocSignsEval signs pv st
    st'.workLeft = st.workLeft ∧
    st'.coldLeft = st.coldLeft ∧
    st'.constFuel = st.constFuel ∧
    st'.stackDepth = st.stackDepth ∧
    st'.peakStack = st.peakStack ∧
    st'.hotFifo = st.hotFifo ∧
    st'.coldCharges = st.coldCharges ∧
    st.cellsBorn ≤ st'.cellsBorn ∧
    st'.cellsBorn ≤ st.cellsBorn + signs.length := by
  induction signs with
  | nil => simp [allocSignsEval]
  | cons s rest ih =>
    simp only [allocSignsEval_cons]
    rcases h1 : allocSignsEval rest pv st with ⟨pv1, st1⟩
    simp only [h1] at ih
    unfold allocInj
    cases injHasCell pv1 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
              ih.2.2.2.2.2.2.1, by omega, by omega⟩

/-! ## 4. Small-Step & Fuel-Indexed IR Operational Semantics -/

/-- Result of executing a single IR instruction. -/
inductive IrStepResult where
  | cont (funIdx : Nat) (pc : Nat) (σ : SlotEnv) (st : IrState)
  | halt (out : RawOutcome) (st : IrState)

/-- Return `pv` from the current function (either halting at top level or resuming the caller frame). -/
def returnVal (pv : State.PVal) (st : IrState) : IrStepResult :=
  match st.frames with
  | [] => .halt (.val pv) st
  | caller :: rest =>
    .cont caller.funIdx caller.pc (caller.slots.set caller.retSlot pv)
      { st with stackDepth := caller.savedDepth, frames := rest }

/-- Execute one IR instruction at `(funIdx, pc)`. -/
def stepIr (cfg : FarConfig) (file : IrFile)
    (funIdx pc : Nat) (σ : SlotEnv) (st : IrState) : IrStepResult :=
  match file.funs[funIdx]? with
  | none => .halt .typeErr st
  | some f =>
    match f.ops[pc]? with
    | none => .halt .typeErr st
    | some op =>
      match op with
      | .label _ =>
        .cont funIdx (pc + 1) σ st
      | .matBranch slot branchOnSide elseLbl =>
        match σ slot with
        | some (.inj _ side _) =>
          if side == branchOnSide then
            match f.labelPc? elseLbl with
            | some lblPc => .cont funIdx lblPc σ st
            | none => .halt .typeErr st
          else
            .cont funIdx (pc + 1) σ st
        | _ => .halt .typeErr st
      | .cmpBranchRR cmp lhs rhs branchOnTrue targetLbl =>
        match σ lhs, σ rhs with
        | some (.num x), some (.num y) =>
          match evalCmpBool? cmp x y with
          | some b =>
            if b == branchOnTrue then
              match f.labelPc? targetLbl with
              | some lblPc => .cont funIdx lblPc σ st
              | none => .halt .typeErr st
            else
              .cont funIdx (pc + 1) σ st
          | none => .halt .typeErr st
        | _, _ => .halt .typeErr st
      | .cmpBranchRI cmp lhs imm branchOnTrue targetLbl =>
        match σ lhs with
        | some (.num x) =>
          match evalCmpBool? cmp x imm with
          | some b =>
            if b == branchOnTrue then
              match f.labelPc? targetLbl with
              | some lblPc => .cont funIdx lblPc σ st
              | none => .halt .typeErr st
            else
              .cont funIdx (pc + 1) σ st
          | none => .halt .typeErr st
        | _ => .halt .typeErr st
      | .cmpBranchIR cmp imm rhs branchOnTrue targetLbl =>
        match σ rhs with
        | some (.num y) =>
          match evalCmpBool? cmp imm y with
          | some b =>
            if b == branchOnTrue then
              match f.labelPc? targetLbl with
              | some lblPc => .cont funIdx lblPc σ st
              | none => .halt .typeErr st
            else
              .cont funIdx (pc + 1) σ st
          | none => .halt .typeErr st
        | _ => .halt .typeErr st
      | .matPeel slot checkBox =>
        match σ slot with
        | some (.inj orig _ inner) =>
          if checkBox && injHasCell inner then
            match chargeCellReadIr cfg file.funs.size orig st with
            | none => .halt .outOfWork st
            | some st1 => .cont funIdx (pc + 1) (σ.set slot inner) st1
          else
            .cont funIdx (pc + 1) (σ.set slot inner) st
        | _ => .halt .typeErr st
      | .matOpenU64 slot =>
        match σ slot with
        | some (.inj orig _ (.num n)) =>
          match chargeCellReadIr cfg file.funs.size orig st with
          | none => .halt .outOfWork st
          | some st1 => .cont funIdx (pc + 1) (σ.set slot (.num n)) st1
        | _ => .halt .typeErr st
      | .get src dstA dstB =>
        match σ src with
        | some (.tup orig a b) =>
          match chargeCellReadIr cfg file.funs.size orig st with
          | none => .halt .outOfWork st
          | some st1 => .cont funIdx (pc + 1) ((σ.set dstA a).set dstB b) st1
        | _ => .halt .typeErr st
      | .one dst signs =>
        let (pv, st1) := allocSigns signs .one st
        .cont funIdx (pc + 1) (σ.set dst pv) st1
      | .inj slot signs _ =>
        match σ slot with
        | some pv =>
          let (pv', st1) := allocSigns signs pv st
          .cont funIdx (pc + 1) (σ.set slot pv') st1
        | none => .halt .typeErr st
      | .tup lhs rhs signs =>
        match σ lhs, σ rhs with
        | some pva, some pvb =>
          let (pvt, st1) := allocTupIr pva pvb st
          let (pv', st2) := allocSigns signs pvt st1
          .cont funIdx (pc + 1) (σ.set lhs pv') st2
        | _, _ => .halt .typeErr st
      | .mov dst src =>
        match σ src with
        | some pv => .cont funIdx (pc + 1) (σ.set dst pv) st
        | none => .halt .typeErr st
      | .lit dst val =>
        .cont funIdx (pc + 1) (σ.set dst (.num val)) st
      | .oprRR arith dst lhs rhs =>
        match σ lhs, σ rhs with
        | some (.num x), some (.num y) =>
          .cont funIdx (pc + 1) (σ.set dst (opValToPVal (arith.apply x y))) st
        | _, _ => .halt .typeErr st
      | .oprRI arith dst lhs imm =>
        match σ lhs with
        | some (.num x) =>
          .cont funIdx (pc + 1) (σ.set dst (opValToPVal (arith.apply x imm))) st
        | _ => .halt .typeErr st
      | .oprIR arith dst imm rhs =>
        match σ rhs with
        | some (.num y) =>
          .cont funIdx (pc + 1) (σ.set dst (opValToPVal (arith.apply imm y))) st
        | _ => .halt .typeErr st
      | .pay work =>
        match chargeWorkIr file.funs.size work st with
        | none => .halt .outOfWork st
        | some st1 => .cont funIdx (pc + 1) σ st1
      | .bumpCells cells =>
        .cont funIdx (pc + 1) σ { st with cellsBorn := st.cellsBorn + cells }
      | .call target up arity retSlot =>
        match target with
        | .book _ => .halt .typeErr st
        | .localFun calleeIdx unboxed =>
          match file.funs[calleeIdx]? with
          | none => .halt .typeErr st
          | some callee =>
            let newDepth := st.stackDepth + 1
            let caller : IrFrame :=
              { funIdx := funIdx, pc := pc + 1, retSlot := retSlot,
                savedDepth := st.stackDepth, slots := σ }
            let stCall : IrState :=
              { st with
                stackDepth := newDepth
                peakStack := Nat.max st.peakStack newDepth
                frames := caller :: st.frames }
            let entryPc := if unboxed then callee.unboxedOpIdx else 0
            .cont calleeIdx entryPc (σ.sliceArgs up arity) stCall
      | .tailCall target work arity =>
        match chargeWorkIr file.funs.size work st with
        | none => .halt .outOfWork st
        | some st1 =>
          match target with
          | .book _ => .halt .typeErr st1
          | .localFun calleeIdx unboxed =>
            match file.funs[calleeIdx]? with
            | none => .halt .typeErr st1
            | some callee =>
              if callee.isConst then
                if st1.constFuel == 0 then .halt .typeErr st1
                else
                  let st2 := { st1 with constFuel := st1.constFuel - 1 }
                  let entryPc := if unboxed then callee.unboxedOpIdx else 0
                  .cont calleeIdx entryPc (σ.sliceArgs 0 arity) st2
              else
                let entryPc := if unboxed then callee.unboxedOpIdx else 0
                .cont calleeIdx entryPc (σ.sliceArgs 0 arity) st1
      | .ret slot work =>
        match chargeWorkIr file.funs.size work st with
        | none => .halt .outOfWork st
        | some st1 =>
          match σ slot with
          | some pv => returnVal pv st1
          | none => .halt .typeErr st1
      | .retOne signs work =>
        match chargeWorkIr file.funs.size work st with
        | none => .halt .outOfWork st
        | some st1 =>
          let (pv, st2) := allocSigns signs .one st1
          returnVal pv st2
      | .halt _ _ work =>
        match chargeWorkIr file.funs.size work st with
        | none => .halt .outOfWork st
        | some st1 => .halt .noArm st1

/-- Total fuel-indexed IR execution loop. -/
def evalIrSteps (cfg : FarConfig) (file : IrFile) :
    Nat → Nat → Nat → SlotEnv → IrState → RawOutcome × IrState
  | 0, _, _, _, st => (.fuelExhausted, st)
  | fuel + 1, funIdx, pc, σ, st =>
    match stepIr cfg file funIdx pc σ st with
    | .cont funIdx' pc' σ' st' => evalIrSteps cfg file fuel funIdx' pc' σ' st'
    | .halt out st' => (out, st')

/-- Generous closed-form fuel bound for executing a lowered `IrFile` with step-work budget `w`. -/
def irInitialFuel (file : IrFile) (w : Nat) : Nat :=
  let maxOps := file.funs.foldl (fun acc f => Nat.max acc f.ops.size) 0 + 2
  let d := file.funs.size
  maxOps * (2 * ((d + 2) * w + d) + 3)

/-- Complete execution report from `evalIrFar` / `evalIr`. -/
structure IrRunReport where
  rawOutcome : RawOutcome
  outcome    : StepOutcome
  pval       : Option State.PVal
  workLeft   : Nat
  far        : FarState
  peakStack  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Run entry function `fIdx` of `file` from an explicit `FarState` and step-work budget `w`. -/
def evalIrFar (cfg : FarConfig) (file : IrFile) (fIdx : Nat)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) : IrRunReport :=
  let st0 := IrState.initFromFar file.funs.size w far
  let fuel := irInitialFuel file w
  let (raw, stF) : RawOutcome × IrState :=
    match file.funs[fIdx]? with
    | none => (.typeErr, st0)
    | some f =>
      match f.isConst, arg? with
      | false, some pv => evalIrSteps cfg file fuel fIdx 0 (SlotEnv.empty.set 1 pv) st0
      | true, none => evalIrSteps cfg file fuel fIdx 0 SlotEnv.empty st0
      | _, _ => (.typeErr, st0)
  let (out, pv?) := raw.toStepOutcome stF.toEvalState
  { rawOutcome := raw
    outcome := out
    pval := pv?
    workLeft := stF.workLeft
    far := stF.toFarState
    peakStack := stF.peakStack }

/-- Run entry function `fIdx` under `FarConfig.default` from a fresh `FarState.init w`. -/
def evalIr (file : IrFile) (fIdx : Nat) (arg? : Option State.PVal) (w : Nat) : IrRunReport :=
  evalIrFar FarConfig.default file fIdx arg? w (FarState.init w)

/-! ## 5. Core Semantic Lemmas (`evalIrSteps_fuel_mono` & Compositional Reachability) -/

/-- Fuel monotonicity: once `evalIrSteps` halts without `.fuelExhausted`, any larger fuel yields
the identical outcome and final state. -/
theorem evalIrSteps_fuel_mono {cfg : FarConfig} {file : IrFile}
    {fuel1 fuel2 funIdx pc : Nat} {σ : SlotEnv} {st st' : IrState} {out : RawOutcome}
    (h1 : evalIrSteps cfg file fuel1 funIdx pc σ st = (out, st'))
    (hne : out ≠ .fuelExhausted) (hle : fuel1 ≤ fuel2) :
    evalIrSteps cfg file fuel2 funIdx pc σ st = (out, st') := by
  induction fuel1 generalizing fuel2 funIdx pc σ st with
  | zero =>
    simp only [evalIrSteps, Prod.mk.injEq] at h1
    exact absurd h1.1.symm hne
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [evalIrSteps] at h1 ⊢
      cases hs : stepIr cfg file funIdx pc σ st with
      | halt o s =>
        simp only [hs] at h1 ⊢
        exact h1
      | cont fi' pc' σ' st1 =>
        simp only [hs] at h1 ⊢
        exact ih h1 (by omega)

/-- Straight-line/call-safe IR reachability from `(funIdx, pcStart)` to `(funIdx, pcEnd)` (or early
halt `.noArm`/`.outOfWork`/`.typeErr`), universally quantified over caller stack `extraFrames`. -/
def IrReachesPc (cfg : FarConfig) (file : IrFile)
    (funIdx pcStart pcEnd : Nat) (σStart : SlotEnv) (estStart : EvalState)
    (k : Nat) (res : Sum (SlotEnv × EvalState) (RawOutcome × EvalState)) : Prop :=
  ∀ (fuel : Nat) (extraFrames : List IrFrame),
    k ≤ fuel →
    match res with
    | .inl (σEnd, estEnd) =>
      evalIrSteps cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart extraFrames) =
        evalIrSteps cfg file (fuel - k) funIdx pcEnd σEnd (IrState.ofEvalState estEnd extraFrames)
    | .inr (out, estEnd) =>
      ∃ fr', evalIrSteps cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart extraFrames) =
        (out, IrState.ofEvalState estEnd fr')

/-- Function-level IR reachability from `(funIdx, pcStart)` to function return (`.val pv`) or
halt (`.noArm`/`.outOfWork`), universally quantified over caller stack `extraFrames`. -/
def IrReachesReturn (cfg : FarConfig) (file : IrFile)
    (funIdx pcStart : Nat) (σStart : SlotEnv) (estStart : EvalState)
    (k : Nat) (out : RawOutcome) (estEnd : EvalState) : Prop :=
  ∀ (fuel : Nat) (extraFrames : List IrFrame),
    k ≤ fuel →
    match out with
    | .val pv =>
      match extraFrames with
      | [] =>
        evalIrSteps cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart []) =
          (.val pv, IrState.ofEvalState estEnd [])
      | caller :: rest =>
        evalIrSteps cfg file fuel funIdx pcStart σStart
            (IrState.ofEvalState estStart (caller :: rest)) =
          evalIrSteps cfg file (fuel - k) caller.funIdx caller.pc
            (caller.slots.set caller.retSlot pv)
            (IrState.ofEvalState { estEnd with stackDepth := caller.savedDepth } rest)
    | _ =>
      ∃ fr', evalIrSteps cfg file fuel funIdx pcStart σStart
          (IrState.ofEvalState estStart extraFrames) =
        (out, IrState.ofEvalState estEnd fr')

theorem IrReachesPc.refl (cfg : FarConfig) (file : IrFile)
    (funIdx pc : Nat) (σ : SlotEnv) (est : EvalState) :
    IrReachesPc cfg file funIdx pc pc σ est 0 (.inl (σ, est)) := by
  intro fuel extraFrames _
  simp

theorem IrReachesPc.of_step {cfg : FarConfig} {file : IrFile}
    {funIdx pc pc' : Nat} {σ σ' : SlotEnv} {est est' : EvalState}
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .cont funIdx pc' σ' (IrState.ofEvalState est' extraFrames)) :
    IrReachesPc cfg file funIdx pc pc' σ est 1 (.inl (σ', est')) := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [evalIrSteps, hstep extraFrames, Nat.add_sub_cancel]

theorem IrReachesPc.of_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc pcEnd : Nat} {σ : SlotEnv} {est est' : EvalState} {out : RawOutcome}
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .halt out (IrState.ofEvalState est' extraFrames)) :
    IrReachesPc cfg file funIdx pc pcEnd σ est 1 (.inr (out, est')) := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    exact ⟨extraFrames, by simp only [evalIrSteps, hstep extraFrames]⟩

theorem IrReachesPc.trans {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 pc2 : Nat} {σ0 σ1 : SlotEnv} {est0 est1 : EvalState}
    {k1 k2 : Nat} {res2 : Sum (SlotEnv × EvalState) (RawOutcome × EvalState)}
    (h1 : IrReachesPc cfg file funIdx pc0 pc1 σ0 est0 k1 (.inl (σ1, est1)))
    (h2 : IrReachesPc cfg file funIdx pc1 pc2 σ1 est1 k2 res2) :
    IrReachesPc cfg file funIdx pc0 pc2 σ0 est0 (k1 + k2) res2 := by
  intro fuel extraFrames hle
  have h1' := h1 fuel extraFrames (by omega)
  have h2' := h2 (fuel - k1) extraFrames (by omega)
  cases res2 with
  | inl p =>
    rcases p with ⟨σ2, est2⟩
    rw [h1', h2', Nat.sub_sub]
  | inr p =>
    rcases p with ⟨out, est2⟩
    rcases h2' with ⟨fr', h2'⟩
    exact ⟨fr', h1'.trans h2'⟩

theorem IrReachesPc.weaken_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 pc2 : Nat} {σ0 : SlotEnv} {est0 est1 : EvalState}
    {k1 : Nat} {out : RawOutcome}
    (h1 : IrReachesPc cfg file funIdx pc0 pc1 σ0 est0 k1 (.inr (out, est1))) :
    IrReachesPc cfg file funIdx pc0 pc2 σ0 est0 k1 (.inr (out, est1)) := by
  intro fuel extraFrames hle
  exact h1 fuel extraFrames hle

theorem IrReachesPc.transReturn {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 : Nat} {σ0 σ1 : SlotEnv} {est0 est1 est2 : EvalState}
    {k1 k2 : Nat} {out : RawOutcome}
    (h1 : IrReachesPc cfg file funIdx pc0 pc1 σ0 est0 k1 (.inl (σ1, est1)))
    (h2 : IrReachesReturn cfg file funIdx pc1 σ1 est1 k2 out est2) :
    IrReachesReturn cfg file funIdx pc0 σ0 est0 (k1 + k2) out est2 := by
  intro fuel extraFrames hle
  have h1' := h1 fuel extraFrames (by omega)
  have h2' := h2 (fuel - k1) extraFrames (by omega)
  dsimp only at h1' h2' ⊢
  cases out with
  | val pv =>
    cases extraFrames with
    | nil => exact h1'.trans h2'
    | cons caller rest =>
      dsimp only at h2' ⊢
      rw [h1', h2', Nat.sub_sub]
  | noArm | outOfWork | typeErr | fuelExhausted =>
    rcases h2' with ⟨fr', h2'⟩
    exact ⟨fr', h1'.trans h2'⟩

theorem IrReachesPc.toReturn_of_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 : Nat} {σ0 : SlotEnv} {est0 est1 : EvalState}
    {k1 : Nat} {out : RawOutcome} (hnotVal : ∀ pv, out ≠ .val pv)
    (h1 : IrReachesPc cfg file funIdx pc0 pc1 σ0 est0 k1 (.inr (out, est1))) :
    IrReachesReturn cfg file funIdx pc0 σ0 est0 k1 out est1 := by
  intro fuel extraFrames hle
  cases out with
  | val pv => exact absurd rfl (hnotVal pv)
  | noArm | outOfWork | typeErr | fuelExhausted =>
    exact h1 fuel extraFrames hle

theorem IrReachesReturn.of_step {cfg : FarConfig} {file : IrFile}
    {funIdx funIdx' pc pc' : Nat} {σ σ' : SlotEnv} {est est' estEnd : EvalState}
    {k : Nat} {out : RawOutcome}
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .cont funIdx' pc' σ' (IrState.ofEvalState est' extraFrames))
    (hnext : IrReachesReturn cfg file funIdx' pc' σ' est' k out estEnd) :
    IrReachesReturn cfg file funIdx pc σ est (k + 1) out estEnd := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    have hn := hnext f extraFrames (by omega)
    cases out with
    | val pv =>
      cases extraFrames with
      | nil => simpa [evalIrSteps, hstep []] using hn
      | cons caller rest =>
        simpa [evalIrSteps, hstep (caller :: rest), Nat.succ_sub_succ_eq_sub] using hn
    | noArm | outOfWork | typeErr | fuelExhausted =>
      simpa [evalIrSteps, hstep extraFrames] using hn

theorem IrReachesReturn.of_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc : Nat} {σ : SlotEnv} {est est' : EvalState} {out : RawOutcome}
    (hnotVal : ∀ pv, out ≠ .val pv)
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .halt out (IrState.ofEvalState est' extraFrames)) :
    IrReachesReturn cfg file funIdx pc σ est 1 out est' := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    cases out with
    | val pv => exact absurd rfl (hnotVal pv)
    | noArm | outOfWork | typeErr | fuelExhausted =>
      exact ⟨extraFrames, by simp only [evalIrSteps, hstep extraFrames]⟩

/-- Composing a non-tail `IrOp.call` at `pc` with a callee `IrReachesReturn` yields `IrReachesPc`
from `pc` to `pc + 1`! -/
theorem IrReachesPc.of_call {cfg : FarConfig} {file : IrFile}
    {funIdx pc calleeIdx up arity retSlot kCallee : Nat} {unboxed : Bool}
    {f callee : IrFun} {σ : SlotEnv} {est estEnd : EvalState} {out : RawOutcome}
    (hf : file.funs[funIdx]? = some f)
    (hop : f.ops[pc]? = some (.call (.localFun calleeIdx unboxed) up arity retSlot))
    (hcal : file.funs[calleeIdx]? = some callee)
    (hrun :
      let newDepth := est.stackDepth + 1
      let estCall := { est with stackDepth := newDepth, peakStack := Nat.max est.peakStack newDepth }
      let entryPc := if unboxed then callee.unboxedOpIdx else 0
      IrReachesReturn cfg file calleeIdx entryPc (σ.sliceArgs up arity) estCall kCallee out estEnd) :
    match out with
    | .val pv =>
      IrReachesPc cfg file funIdx pc (pc + 1) σ est (kCallee + 1)
        (.inl (σ.set retSlot pv, { estEnd with stackDepth := est.stackDepth }))
    | _ =>
      IrReachesPc cfg file funIdx pc (pc + 1) σ est (kCallee + 1) (.inr (out, estEnd)) := by
  cases out with
  | val pv =>
    intro fuel extraFrames hle
    cases fuel with
    | zero => omega
    | succ fFuel =>
      let caller : IrFrame :=
        { funIdx := funIdx, pc := pc + 1, retSlot := retSlot,
          savedDepth := est.stackDepth, slots := σ }
      have hstep :
          stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
            .cont calleeIdx (if unboxed then callee.unboxedOpIdx else 0) (σ.sliceArgs up arity)
              (IrState.ofEvalState
                { est with stackDepth := est.stackDepth + 1,
                           peakStack := Nat.max est.peakStack (est.stackDepth + 1) }
                (caller :: extraFrames)) := by
        simp [stepIr, hf, hop, hcal, IrState.ofEvalState, caller]
      have hcalRun := hrun fFuel (caller :: extraFrames) (by omega)
      simp only [evalIrSteps, hstep, Nat.succ_sub_succ_eq_sub]
      exact hcalRun
  | noArm | outOfWork | typeErr | fuelExhausted =>
    intro fuel extraFrames hle
    cases fuel with
    | zero => omega
    | succ fFuel =>
      let caller : IrFrame :=
        { funIdx := funIdx, pc := pc + 1, retSlot := retSlot,
          savedDepth := est.stackDepth, slots := σ }
      have hstep :
          stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
            .cont calleeIdx (if unboxed then callee.unboxedOpIdx else 0) (σ.sliceArgs up arity)
              (IrState.ofEvalState
                { est with stackDepth := est.stackDepth + 1,
                           peakStack := Nat.max est.peakStack (est.stackDepth + 1) }
                (caller :: extraFrames)) := by
        simp [stepIr, hf, hop, hcal, IrState.ofEvalState, caller]
      have hcalRun := hrun fFuel (caller :: extraFrames) (by omega)
      simp only [evalIrSteps, hstep]
      exact hcalRun

end Kindliad.Machine
