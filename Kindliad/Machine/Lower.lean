import Kindliad.Tactics
import Kindliad.Machine.ParallelMoves
import Kindliad.Machine.SpineUnbox
import Kindliad.Machine.Peephole

/-!
# Verified 1-Pass NanoBend Lowering (`lowerFile`, `lowerFile_ops_linear`, `evalIr_lowerFile_eq_evalDefFromFar`)

Mechanizes the 1-pass NanoBend-to-IR compiler (`lowerDef`, `lowerFile`), re-exporting
`Kindliad.Machine.SpineUnbox` (D6 rightmost-spine unboxing) and `Kindliad.Machine.Peephole`
(`CmpBranch` peephole fusion), and proves:
1. `lowerFile_forwardOnly` & `lowerFile_ops_linear` (`≤ 6 * defsAstSize defs`, Gap 26).
2. `evalIr_lowerFile_eq_evalDefFromFar` & `evalIr_lowerFile_eq_evalDefFromFar_default` (exact
   4-outcome, `PVal`, `workLeft`, `FarState`, and `peakStack` equivalence with `evalDefFromFar`).
-/

namespace Kindliad.Machine

open Kindliad.NanoBend

/-! ## 4. 1-Pass NanoBend Lowering with D6 Spine Unboxing & `CmpBranch` Fusion -/

/-- Total AST node count of an expression list. -/
def expListAstSize : List Exp → Nat
  | [] => 0
  | e :: rest => expAstSize e + expListAstSize rest

theorem splitRightSpineExp_astSize : ∀ (k : Nat) (arg : Exp) (leaves : List Exp),
    splitRightSpineExp k arg = some leaves →
    expAstSize arg = k + expListAstSize leaves
  | 0, arg, leaves, h => by
    simp only [splitRightSpineExp, Option.some.injEq] at h
    subst h; simp [expListAstSize]
  | k + 1, .tup a b, leaves, h => by
    simp only [splitRightSpineExp] at h
    cases hs : splitRightSpineExp k b with
    | none => simp [hs] at h
    | some rest =>
      simp only [hs, Option.some.injEq] at h
      subst h
      have ih := splitRightSpineExp_astSize k b rest hs
      simp only [expAstSize, expListAstSize]
      omega
  | _ + 1, .var _, _, h | _ + 1, .one, _, h | _ + 1, .num _, _, h | _ + 1, .const _, _, h
  | _ + 1, .inj _ _, _, h | _ + 1, .opr _ _ _, _, h | _ + 1, .call _ _, _, h => by
    simp [splitRightSpineExp] at h

/-- Active local variable metadata during 1-pass lowering (de Bruijn order, matching `env`).
`seenFirst` mirrors `EnvEntry.used` (exact `Eval.lean` work timing on `Use.many`), while
`remUses` governs slot ownership (copy via `Mov` when `remUses > 1`, steal when `remUses ≤ 1`). -/
structure LowerVar where
  use       : Use
  slot      : Slot
  remUses   : Nat
  seenFirst : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pure lowering state threaded through `lowerExp` and `lowerFn`. -/
structure LowerSt where
  ops       : Array IrOp
  nextLabel : LabelId
  top       : Slot
  vars      : List LowerVar
  deriving Repr, Inhabited

def LowerSt.emit (st : LowerSt) (op : IrOp) : LowerSt :=
  { st with ops := st.ops.push op }

def LowerSt.emitAll (st : LowerSt) (xs : Array IrOp) : LowerSt :=
  { st with ops := st.ops ++ xs }

@[simp] private theorem LowerSt.emit_ops_size (st : LowerSt) (op : IrOp) :
    (st.emit op).ops.size = st.ops.size + 1 := by simp [LowerSt.emit]
@[simp] private theorem LowerSt.emit_top (st : LowerSt) (op : IrOp) : (st.emit op).top = st.top := rfl
@[simp] private theorem LowerSt.emit_vars (st : LowerSt) (op : IrOp) : (st.emit op).vars = st.vars := rfl
@[simp] private theorem LowerSt.emit_nextLabel (st : LowerSt) (op : IrOp) :
    (st.emit op).nextLabel = st.nextLabel := rfl
@[simp] private theorem LowerSt.emitAll_ops_size (st : LowerSt) (xs : Array IrOp) :
    (st.emitAll xs).ops.size = st.ops.size + xs.size := by simp [LowerSt.emitAll]

/-- Populate `remUses` for every bound variable from syntactic `countVar` before lowering `Fn.body`. -/
def initVarUses (e : Exp) : Nat → List LowerVar → List LowerVar
  | _, [] => []
  | idx, v :: rest => { v with remUses := countVar idx e } :: initVarUses e (idx + 1) rest

/-- Build the `2k + 1`-element parallel-move source array for a D6 unboxed `k`-pair spine call:
even indices `2*j` (`j < k`) are fixed self-moves `fromSlot + 2*j` (dead spine-pair slots),
odd indices `2*j + 1` (`j < k`) move `leafSlots[j]`, and index `2*k` moves `leafSlots[k]`. -/
def buildUnboxedSrc (fromSlot k : Nat) (leafSlots : Array Slot) : Array Slot :=
  Array.ofFn (n := 2 * k + 1) fun idx =>
    if idx.val < 2 * k then
      if idx.val % 2 == 0 then fromSlot + idx.val
      else leafSlots.getD (idx.val / 2) 0
    else
      leafSlots.getD k 0

@[simp] theorem buildUnboxedSrc_size (fromSlot k : Nat) (leafSlots : Array Slot) :
    (buildUnboxedSrc fromSlot k leafSlots).size = 2 * k + 1 := by
  simp [buildUnboxedSrc]

theorem buildUnboxedSrc_even {fromSlot k j : Nat} {leafSlots : Array Slot} (hj : j < k) :
    (buildUnboxedSrc fromSlot k leafSlots)[2 * j]'(by simp; omega) = fromSlot + 2 * j := by
  have hlt : 2 * j < 2 * k := by omega
  simp [buildUnboxedSrc, hlt]

theorem buildUnboxedSrc_odd {fromSlot k j : Nat} {leafSlots : Array Slot}
    (hj : j < k) (hlen : leafSlots.size = k + 1) :
    (buildUnboxedSrc fromSlot k leafSlots)[2 * j + 1]'(by simp; omega) = leafSlots[j]'(by omega) := by
  have hlt : 2 * j + 1 < 2 * k := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [buildUnboxedSrc, hlt, hdiv, Array.getD, show j < leafSlots.size by omega]

theorem buildUnboxedSrc_last {fromSlot k : Nat} {leafSlots : Array Slot}
    (hlen : leafSlots.size = k + 1) :
    (buildUnboxedSrc fromSlot k leafSlots)[2 * k]'(by simp) = leafSlots[k]'(by omega) := by
  simp [buildUnboxedSrc, Array.getD, show k < leafSlots.size by omega]

mutual

/-- 1-pass lowering of an `Exp` in exact `.leftToRight` post-subexpression work order, with D6
rightmost-spine unboxing (`IrOp.bumpCells k`) on matching calls. -/
def lowerExp (tbl : TyTable) (defs : Array Def) (isTail : Bool) (e : Exp) (st : LowerSt) :
    Slot × LowerSt :=
  match e with
  | .var i =>
    match st.vars[i]? with
    | none => (0, st)
    | some v =>
      let st1 := if v.use == .many && v.seenFirst then st.emit (.pay 1) else st
      let v' := { v with seenFirst := true, remUses := v.remUses - 1 }
      let st2 := { st1 with vars := st1.vars.set i v' }
      if v.remUses > 1 then
        let dst := st2.top
        (dst, { st2.emit (.mov dst v.slot) with top := dst + 1 })
      else
        (v.slot, st2)
  | .one =>
    let dst := st.top
    (dst, { st.emit (.one dst []) with top := dst + 1 })
  | .num n =>
    let dst := st.top
    (dst, { (st.emit (.pay 1)).emit (.lit dst n) with top := dst + 1 })
  | .inj side sub =>
    let (sSub, st1) := lowerExp tbl defs false sub st
    (sSub, (st1.emit (.pay 1)).emit (.inj sSub [side] false))
  | .tup a b =>
    let (sa, st1) := lowerExp tbl defs false a st
    let (sb, st2) := lowerExp tbl defs false b st1
    (sa, (st2.emit (.pay 1)).emit (.tup sa sb []))
  | .opr op a b =>
    match a, b with
    | a, .num imm =>
      let (sa, st1) := lowerExp tbl defs false a st
      let dst := st1.top
      (dst, { ((st1.emit (.pay 1)).emit (.pay 1)).emit (.oprRI op dst sa imm) with top := dst + 1 })
    | .num imm, b =>
      let st0 := st.emit (.pay 1)
      let (sb, st1) := lowerExp tbl defs false b st0
      let dst := st1.top
      (dst, { (st1.emit (.pay 1)).emit (.oprIR op dst imm sb) with top := dst + 1 })
    | a, b =>
      let (sa, st1) := lowerExp tbl defs false a st
      let (sb, st2) := lowerExp tbl defs false b st1
      let dst := st2.top
      (dst, { (st2.emit (.pay 1)).emit (.oprRR op dst sa sb) with top := dst + 1 })
  | .const c =>
    if isTail then
      (0, st.emit (.tailCall (.localFun c false) 0 0))
    else
      let up := st.top
      let retSlot := up
      (retSlot, { (st.emit (.pay 1)).emit (.call (.localFun c false) up 0 retSlot) with top := retSlot + 1 })
  | .call f arg =>
    let k := match defs[f]? with | some df => rightSpineDepth tbl df | none => 0
    if _hk : k > 0 then
      match hsp : splitRightSpineExp k arg with
      | some leaves =>
        have _hsz : expListAstSize leaves < expAstSize arg := by
          have := splitRightSpineExp_astSize k arg leaves hsp; omega
        let (leafSlots, st1) := lowerExpList tbl defs leaves st
        let up := if isTail then 0 else st1.top
        let fromSlot := up + 1
        let arity := 2 * k + 1
        let top1 := Nat.max st1.top (fromSlot + arity)
        let src := buildUnboxedSrc fromSlot k leafSlots
        let (movOps, newTop) := emitParallelMoves fromSlot top1 src
        let st2 := ((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)
        if isTail then
          (0, { st2.emit (.tailCall (.localFun f true) 0 arity) with top := newTop })
        else
          let retSlot := newTop
          (retSlot, { (st2.emit (.pay 1)).emit (.call (.localFun f true) up arity retSlot) with top := retSlot + 1 })
      | none =>
        let (sArg, st1) := lowerExp tbl defs false arg st
        let up := if isTail then 0 else st1.top
        let fromSlot := up + 1
        let top1 := Nat.max st1.top (fromSlot + 1)
        let (movOps, newTop) := emitParallelMoves fromSlot top1 #[sArg]
        let st2 := st1.emitAll movOps
        if isTail then
          (0, { st2.emit (.tailCall (.localFun f false) 0 1) with top := newTop })
        else
          let retSlot := newTop
          (retSlot, { (st2.emit (.pay 1)).emit (.call (.localFun f false) up 1 retSlot) with top := retSlot + 1 })
    else
      let (sArg, st1) := lowerExp tbl defs false arg st
      let up := if isTail then 0 else st1.top
      let fromSlot := up + 1
      let top1 := Nat.max st1.top (fromSlot + 1)
      let (movOps, newTop) := emitParallelMoves fromSlot top1 #[sArg]
      let st2 := st1.emitAll movOps
      if isTail then
        (0, { st2.emit (.tailCall (.localFun f false) 0 1) with top := newTop })
      else
        let retSlot := newTop
        (retSlot, { (st2.emit (.pay 1)).emit (.call (.localFun f false) up 1 retSlot) with top := retSlot + 1 })
termination_by 2 * expAstSize e
decreasing_by
  all_goals simp only [expAstSize] at *; omega

/-- Lower a list of spine leaf expressions left-to-right, collecting their owned result slots. -/
def lowerExpList (tbl : TyTable) (defs : Array Def) (es : List Exp) (st : LowerSt) :
    Array Slot × LowerSt :=
  match es with
  | [] => (#[], st)
  | e :: rest =>
    let (s, st1) := lowerExp tbl defs false e st
    let (ss, st2) := lowerExpList tbl defs rest st1
    (#[s] ++ ss, st2)
termination_by 2 * expListAstSize es + 1
decreasing_by
  all_goals
    have _ := expAstSize_pos e
    simp only [expListAstSize] at *
    omega

end

/-- Helper emitting the arm peel instruction (`MatOpenU64` / `MatPeel`) for a `Fn.mat` branch. -/
def emitMatArmPeel (tbl : TyTable) (slot : Slot) (armTy : Ty) (armFn : Fn) (st : LowerSt) : LowerSt :=
  if startsWithErase armFn then
    st.emit (.matPeel slot false)
  else
    match shapeForm tbl armTy with
    | some .u64 => st.emit (.matOpenU64 slot)
    | some .top => st.emit (.matPeel slot false)
    | _ => st.emit (.matPeel slot true)

/-- 1-pass lowering of a `Fn` tree against `todo` slots (with `0` sentinels for eagerly opened D6
spine pairs) and `todoTys`. -/
def lowerFn (tbl : TyTable) (defs : Array Def) (funId : Nat)
    (todo : List Slot) (todoTys : List Ty) (fn : Fn) (st : LowerSt) : LowerSt :=
  match fn with
  | .body e =>
    let st0 := { st with vars := initVarUses e 0 st.vars }
    match e with
    | .call _ _ | .const _ => (lowerExp tbl defs true e st0).2
    | .one => st0.emit (.retOne [] 0)
    | _ =>
      let (sRes, st1) := lowerExp tbl defs false e st0
      st1.emit (.ret sRes 0)
  | .lam use body =>
    match todo, todoTys with
    | s :: restSlots, _ :: restTys =>
      let st1 := { st.emit (.pay 1) with
        vars := { use := use, slot := s, remUses := 0, seenFirst := false } :: st.vars }
      lowerFn tbl defs funId restSlots restTys body st1
    | _, _ => st
  | .uni body =>
    match todo, todoTys with
    | _ :: restSlots, _ :: restTys =>
      lowerFn tbl defs funId restSlots restTys body (st.emit (.pay 1))
    | _, _ => st
  | .get body =>
    match todo, todoTys with
    | s :: restSlots, T :: restTys =>
      let (tyA, tyB) := match shapeForm tbl T with | some (.and A B) => (A, B) | _ => (.top, .top)
      let st1 := st.emit (.pay 1)
      if s == 0 then
        lowerFn tbl defs funId restSlots (tyA :: tyB :: restTys) body st1
      else
        let dstA := st1.top
        let dstB := dstA + 1
        let st2 := { st1.emit (.get s dstA dstB) with top := dstB + 1 }
        lowerFn tbl defs funId (dstA :: dstB :: restSlots) (tyA :: tyB :: restTys) body st2
    | _, _ => st
  | .mat l r =>
    match todo, todoTys with
    | s :: restSlots, T :: restTys =>
      let (tyA, tyB) := match shapeForm tbl T with | some (.sum A B) => (A, B) | _ => (.top, .top)
      let elseLbl := st.nextLabel
      let stBranch := { (st.emit (.pay 1)).emit (.matBranch s true elseLbl) with nextLabel := elseLbl + 1 }
      let stAfterL :=
        match l with
        | none => stBranch.emit (.halt funId false 0)
        | some fl =>
          lowerFn tbl defs funId (s :: restSlots) (tyA :: restTys) fl (emitMatArmPeel tbl s tyA fl stBranch)
      let stAtR : LowerSt :=
        { ops := stAfterL.ops.push (.label elseLbl)
          nextLabel := stAfterL.nextLabel
          top := Nat.max stAfterL.top stBranch.top
          vars := stBranch.vars }
      match r with
      | none => stAtR.emit (.halt funId true 0)
      | some fr =>
        lowerFn tbl defs funId (s :: restSlots) (tyB :: restTys) fr (emitMatArmPeel tbl s tyB fr stAtR)
    | _, _ => st
termination_by fnAstSize fn
decreasing_by
  all_goals
    simp only [fnAstSize_lam, fnAstSize_uni, fnAstSize_get, fnAstSize_mat]
    omega

/-- Core 1-pass lowering of a single `Def` (before the modular `CmpBranch` peephole fusion pass). -/
def lowerDefCore (tbl : TyTable) (defs : Array Def) (funId : Nat) (d : Def) : IrFun :=
  match d.arg with
  | some A =>
    let k := rightSpineDepth tbl d
    let st0 : LowerSt := { ops := boxedEntryOps k, nextLabel := 0, top := 2 * k + 2, vars := [] }
    let stF := lowerFn tbl defs funId (spineInitTodo k) [A] d.tree st0
    { funId := funId
      isConst := false
      shapePairs := k
      unboxedOpIdx := k
      maxSlot := stF.top
      maxUnpaidCells := 0
      ops := stF.ops }
  | none =>
    let st0 : LowerSt := { ops := #[], nextLabel := 0, top := 1, vars := [] }
    let stF := lowerFn tbl defs funId [] [] d.tree st0
    { funId := funId
      isConst := true
      shapePairs := 0
      unboxedOpIdx := 0
      maxSlot := stF.top
      maxUnpaidCells := 0
      ops := stF.ops }

/-- Core 1-pass lowering of an entire `Array Def` (before `CmpBranch` peephole fusion). -/
def lowerFileCore (tbl : TyTable) (defs : Array Def) : IrFile :=
  { funs := Array.ofFn (n := defs.size) fun i => lowerDefCore tbl defs i.val defs[i.val] }

/-- Full 1-pass NanoBend lowering of a single `Def` (D6 unboxing + `CmpBranch` fusion). -/
def lowerDef (tbl : TyTable) (defs : Array Def) (funId : Nat) (d : Def) : IrFun :=
  tryFuseCmpBranch (lowerDefCore tbl defs funId d)

/-- Full 1-pass NanoBend lowering of an entire file (D6 unboxing + `CmpBranch` fusion). -/
def lowerFile (tbl : TyTable) (defs : Array Def) : IrFile :=
  fuseCmpBranchFile (lowerFileCore tbl defs)

/-! ## 5. Structural Invariants, `ForwardOnlyFile`, and `lowerFile_ops_linear` (Gap 26) -/

/-- Append-only prefix relation on instruction arrays. -/
def OpsExtends (xs ys : Array IrOp) : Prop :=
  xs.size ≤ ys.size ∧ ∀ i, i < xs.size → ys[i]? = xs[i]?

theorem OpsExtends.refl (xs : Array IrOp) : OpsExtends xs xs :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem OpsExtends.trans {xs ys zs : Array IrOp} (h1 : OpsExtends xs ys) (h2 : OpsExtends ys zs) :
    OpsExtends xs zs :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

theorem OpsExtends.push (xs : Array IrOp) (op : IrOp) : OpsExtends xs (xs.push op) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hi,
      Array.getElem_push_lt hi]

theorem OpsExtends.append (xs extra : Array IrOp) : OpsExtends xs (xs ++ extra) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hi,
      Array.getElem_append_left hi]

theorem OpsExtends.getElem?_eq_some {xs ys : Array IrOp} (h : OpsExtends xs ys) {i : Nat} {op : IrOp}
    (hi : xs[i]? = some op) : ys[i]? = some op := by
  have hlt : i < xs.size := (Array.getElem?_eq_some_iff.mp hi).1
  rw [h.2 i hlt, hi]

theorem OpsExtends.findIdx?_some {xs ys : Array IrOp} (h : OpsExtends xs ys)
    {p : IrOp → Bool} {i : Nat} (hf : xs.findIdx? p = some i) :
    ys.findIdx? p = some i := by
  obtain ⟨hi, htrue, hmin⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
  rw [Array.findIdx?_eq_some_iff_getElem]
  have hi' : i < ys.size := Nat.lt_of_lt_of_le hi h.1
  have hget : ∀ j (hj : j < xs.size), ys[j]'(Nat.lt_of_lt_of_le hj h.1) = xs[j]'hj := by
    intro j hj
    have heq := h.2 j hj
    rw [Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj h.1), Array.getElem?_eq_getElem hj] at heq
    injection heq
  refine ⟨hi', by rw [hget i hi]; exact htrue, fun j hj => ?_⟩
  rw [hget j (Nat.lt_trans hj hi)]
  exact hmin j hj

/-- Predicate stating an `IrOp` is neither a label nor a branch instruction. -/
def isStraightOp : IrOp → Bool
  | .label _ | .matBranch _ _ _
  | .cmpBranchRR _ _ _ _ _ | .cmpBranchRI _ _ _ _ _ | .cmpBranchIR _ _ _ _ _ => false
  | _ => true

/-- Every `.label l` in `ops` satisfies `l < nextLabel`. -/
def LabelsBelow (ops : Array IrOp) (nextLabel : LabelId) : Prop :=
  ∀ (pc : Nat) (l : LabelId), ops[pc]? = some (IrOp.label l) → l < nextLabel

/-- Every branch emitted at indices `≥ startSize` in `ops` targets a unique strictly-forward label. -/
def NewBranchesForward (startSize : Nat) (ops : Array IrOp) : Prop :=
  ∀ pc op, startSize ≤ pc → ops[pc]? = some op →
    match op with
    | IrOp.matBranch _ _ lbl
    | IrOp.cmpBranchRR _ _ _ _ lbl
    | IrOp.cmpBranchRI _ _ _ _ lbl
    | IrOp.cmpBranchIR _ _ _ _ lbl =>
      ∃ lblPc, (ops.findIdx? fun | .label l => l == lbl | _ => false) = some lblPc ∧
        pc < lblPc ∧ lblPc < ops.size
    | _ => True

/-- No label or branch instruction is introduced at indices `≥ oldOps.size`. -/
def StraightExt (oldOps newOps : Array IrOp) : Prop :=
  ∀ pc op, oldOps.size ≤ pc → newOps[pc]? = some op → isStraightOp op = true

private theorem straightExt_refl (ops : Array IrOp) : StraightExt ops ops := by
  intro pc _ hge hpc
  have := (Array.getElem?_eq_some_iff.mp hpc).1; omega

private theorem straightExt_trans {a b c : Array IrOp}
    (hbc : OpsExtends b c) (hab : StraightExt a b) (hbc_s : StraightExt b c) :
    StraightExt a c := by
  intro pc op hge hpc
  by_cases hlt : pc < b.size
  · rw [hbc.2 pc hlt] at hpc; exact hab pc op hge hpc
  · exact hbc_s pc op (by omega) hpc

private theorem straightExt_push (ops : Array IrOp) {op : IrOp}
    (hstr : isStraightOp op = true) : StraightExt ops (ops.push op) := by
  intro pc op' hge hpc
  have hlt : pc < (ops.push op).size := (Array.getElem?_eq_some_iff.mp hpc).1
  have heq : pc = ops.size := by simp at hlt; omega
  subst heq
  rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq] at hpc
  injection hpc with hpc; rw [← hpc]; exact hstr

private theorem straightExt_append (ops extra : Array IrOp)
    (hstr : ∀ i (hi : i < extra.size), isStraightOp extra[i] = true) :
    StraightExt ops (ops ++ extra) := by
  intro pc op' hge hpc
  have hlt : pc < (ops ++ extra).size := (Array.getElem?_eq_some_iff.mp hpc).1
  rw [Array.getElem?_eq_getElem hlt, Array.getElem_append_right (by omega)] at hpc
  injection hpc with hpc; rw [← hpc]
  exact hstr (pc - ops.size) (by simp at hlt; omega)

private theorem labelsBelow_of_straightExt {a b : Array IrOp} {nl : LabelId}
    (hab : OpsExtends a b) (hstr : StraightExt a b) (hlb : LabelsBelow a nl) :
    LabelsBelow b nl := by
  intro pc l hpc
  by_cases hlt : pc < a.size
  · rw [hab.2 pc hlt] at hpc; exact hlb pc l hpc
  · have := hstr pc (.label l) (by omega) hpc; simp [isStraightOp] at this

private theorem newBranchesForward_of_straightExt {a b : Array IrOp}
    (hstr : StraightExt a b) : NewBranchesForward a.size b := by
  intro pc op hge hpc
  have hs := hstr pc op hge hpc
  cases op <;> simp [isStraightOp] at hs ⊢

private theorem newBranchesForward_extend {s : Nat} {a b : Array IrOp}
    (hab : OpsExtends a b) (h1 : NewBranchesForward s a) (h2 : NewBranchesForward a.size b) :
    NewBranchesForward s b := by
  intro pc op hge hpc
  by_cases hlt : pc < a.size
  · rw [hab.2 pc hlt] at hpc
    have hbr := h1 pc op hge hpc
    cases op <;> try trivial
    all_goals
      obtain ⟨lp, hlp, hgt, hlplt⟩ := hbr
      exact ⟨lp, hab.findIdx?_some hlp, hgt, Nat.lt_of_lt_of_le hlplt hab.1⟩
  · exact h2 pc op (by omega) hpc

private theorem labelsBelow_mono {ops : Array IrOp} {nl1 nl2 : LabelId}
    (h : LabelsBelow ops nl1) (hle : nl1 ≤ nl2) : LabelsBelow ops nl2 :=
  fun pc l hpc => Nat.lt_of_lt_of_le (h pc l hpc) hle

/-- Slot invariant on `LowerSt.vars`: every live variable (`remUses > 0`) holds a slot `< top`,
and distinct live variables with nonzero slots hold distinct slots. -/
def VarsSlotInv (top : Slot) (vars : List LowerVar) : Prop :=
  (∀ i (hi : i < vars.length), vars[i].remUses > 0 → vars[i].slot < top) ∧
  (∀ i j (hi : i < vars.length) (hj : j < vars.length),
    i ≠ j → vars[i].remUses > 0 → vars[j].remUses > 0 → vars[i].slot ≠ 0 → vars[i].slot ≠ vars[j].slot)

private theorem varsSlotInv_mono {top top' : Slot} {vars : List LowerVar}
    (h : VarsSlotInv top vars) (hle : top ≤ top') : VarsSlotInv top' vars :=
  ⟨fun i hi hr => Nat.lt_of_lt_of_le (h.1 i hi hr) hle, h.2⟩

/-- Ownership predicate for a returned expression slot `s`: `< top`, and if nonzero, disjoint from
every remaining variable with `remUses > 0`. -/
def SlotOwned (top : Slot) (vars : List LowerVar) (s : Slot) : Prop :=
  s < top ∧ (s ≠ 0 → ∀ i (hi : i < vars.length), vars[i].remUses > 0 → vars[i].slot ≠ s)

private theorem slotOwned_top {top : Slot} {vars : List LowerVar} (hv : VarsSlotInv top vars) :
    SlotOwned (top + 1) vars top :=
  ⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv.1 j hj hr)⟩

private theorem slotOwned_mono {top top' : Slot} {vars vars' : List LowerVar} {s : Slot}
    (h : SlotOwned top vars s) (htop : top ≤ top')
    (hlen : vars'.length = vars.length)
    (hslot : ∀ i (hi : i < vars.length), (vars'[i]'(by omega)).slot = vars[i].slot)
    (hrem : ∀ i (hi : i < vars.length), (vars'[i]'(by omega)).remUses ≤ vars[i].remUses) :
    SlotOwned top' vars' s := by
  refine ⟨Nat.lt_of_lt_of_le h.1 htop, fun hs0 i hi hr => ?_⟩
  have hi0 : i < vars.length := by omega
  rw [hslot i hi0]
  exact h.2 hs0 i hi0 (Nat.lt_of_lt_of_le hr (hrem i hi0))

/-- Syntactic occurrence count of variable `idx` across a list of expressions. -/
def countVarList (idx : Nat) : List Exp → Nat
  | [] => 0
  | e :: rest => countVar idx e + countVarList idx rest

theorem splitRightSpineExp_countVar : ∀ (k : Nat) (arg : Exp) (leaves : List Exp) (idx : Nat),
    splitRightSpineExp k arg = some leaves →
    countVarList idx leaves = countVar idx arg
  | 0, arg, leaves, idx, h => by
    simp only [splitRightSpineExp, Option.some.injEq] at h
    subst h; simp [countVarList]
  | k + 1, .tup a b, leaves, idx, h => by
    simp only [splitRightSpineExp] at h
    cases hs : splitRightSpineExp k b with
    | none => simp [hs] at h
    | some rest =>
      simp only [hs, Option.some.injEq] at h
      subst h
      have ih := splitRightSpineExp_countVar k b rest idx hs
      simp only [countVarList, countVar, ih]
  | _ + 1, .var _, _, _, h | _ + 1, .one, _, _, h | _ + 1, .num _, _, _, h | _ + 1, .const _, _, _, h
  | _ + 1, .inj _ _, _, _, h | _ + 1, .opr _ _ _, _, _, h | _ + 1, .call _ _, _, _, h => by
    simp [splitRightSpineExp] at h

/-- Exact `remUses` update invariant across `lowerExp` / `lowerExpList`. -/
def VarsStepBy (dec : Nat → Nat) (vars vars' : List LowerVar) : Prop :=
  ∃ hlen : vars'.length = vars.length,
  ∀ i (hi : i < vars.length),
    (vars'[i]'(hlen ▸ hi)).use = vars[i].use ∧
    (vars'[i]'(hlen ▸ hi)).slot = vars[i].slot ∧
    (vars'[i]'(hlen ▸ hi)).remUses = vars[i].remUses - dec i

private theorem varsStepBy_zero (vars : List LowerVar) : VarsStepBy (fun _ => 0) vars vars :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, (Nat.sub_zero _).symm⟩⟩

private theorem varsStepBy_trans {d1 d2 : Nat → Nat} {v1 v2 v3 : List LowerVar}
    (h1 : VarsStepBy d1 v1 v2) (h2 : VarsStepBy d2 v2 v3) :
    VarsStepBy (fun i => d1 i + d2 i) v1 v3 := by
  refine ⟨h2.1.trans h1.1, fun i hi => ?_⟩
  have hi2 : i < v2.length := h1.1 ▸ hi
  obtain ⟨hu1, hs1, hr1⟩ := h1.2 i hi
  obtain ⟨hu2, hs2, hr2⟩ := h2.2 i hi2
  exact ⟨hu2.trans hu1, hs2.trans hs1, by rw [hr2, hr1, Nat.sub_sub]⟩

private theorem varsStepBy_eq {d1 d2 : Nat → Nat} {v1 v2 : List LowerVar}
    (heq : ∀ i, d1 i = d2 i) (h : VarsStepBy d1 v1 v2) : VarsStepBy d2 v1 v2 :=
  ⟨h.1, fun i hi => by rw [← heq i]; exact h.2 i hi⟩

private theorem varsSlotInv_of_step {top top' : Slot} {dec : Nat → Nat} {v1 v2 : List LowerVar}
    (hv : VarsSlotInv top v1) (htop : top ≤ top') (hstep : VarsStepBy dec v1 v2) :
    VarsSlotInv top' v2 := by
  refine ⟨fun i hi hr => ?_, fun i j hi hj hne hr1 hr2 hnz => ?_⟩
  · have hi0 : i < v1.length := by rw [hstep.1] at hi; exact hi
    obtain ⟨_, hs, hrem⟩ := hstep.2 i hi0
    rw [hs]
    exact Nat.lt_of_lt_of_le (hv.1 i hi0 (by omega)) htop
  · have hi0 : i < v1.length := by rw [hstep.1] at hi; exact hi
    have hj0 : j < v1.length := by rw [hstep.1] at hj; exact hj
    obtain ⟨_, hsi, hri⟩ := hstep.2 i hi0
    obtain ⟨_, hsj, hrj⟩ := hstep.2 j hj0
    rw [hsi] at hnz ⊢; rw [hsj]
    exact hv.2 i j hi0 hj0 hne (by omega) (by omega) hnz

private theorem slotOwned_of_step {top top' : Slot} {dec : Nat → Nat} {v1 v2 : List LowerVar} {s : Slot}
    (h : SlotOwned top v1 s) (htop : top ≤ top') (hstep : VarsStepBy dec v1 v2) :
    SlotOwned top' v2 s :=
  slotOwned_mono h htop hstep.1 (fun i hi => (hstep.2 i hi).2.1)
    (fun i hi => by have := (hstep.2 i hi).2.2; omega)

private theorem emitParallelMoves_all_straight (fromSlot top : Nat) (src : Array Nat)
    (htop : fromSlot + src.size ≤ top)
    (hsrc : ∀ j (hj : j < src.size), src[j] < top)
    (hdist : NonFixedDistinctInDest fromSlot src) :
    let (ops, newTop) := emitParallelMoves fromSlot top src
    top ≤ newTop ∧ ops.size ≤ (3 * src.size) / 2 ∧
    ∀ i (hi : i < ops.size), isStraightOp ops[i] = true := by
  have hspec := execMoves_spec_nonFixed fromSlot top src (fun _ => some .one) htop hsrc hdist
  obtain ⟨_, _, htop_le, _, hops_le, _, hdef⟩ := hspec
  have hmd := hdef (fun _ _ _ => rfl)
  refine ⟨htop_le, hops_le, fun i hi => ?_⟩
  obtain ⟨dst, s, heq, _⟩ := hmd i hi
  rw [heq]; rfl

private theorem buildUnboxedSrc_nonFixedDistinct {fromSlot k : Nat} {leafSlots : Array Slot}
    (hfrom : 1 ≤ fromSlot) (hlen : leafSlots.size = k + 1)
    (hpair : ∀ a b (ha : a < k + 1) (hb : b < k + 1), a ≠ b →
      leafSlots[a]'(by omega) ≠ 0 → leafSlots[a]'(by omega) ≠ leafSlots[b]'(by omega)) :
    NonFixedDistinctInDest fromSlot (buildUnboxedSrc fromSlot k leafSlots) := by
  intro i j hi hj hij hni hnj hlo hhi
  simp only [buildUnboxedSrc_size] at hi hj hhi
  have hleaf : ∀ idx (hidx : idx < 2 * k + 1),
      (buildUnboxedSrc fromSlot k leafSlots)[idx]'(by simp; exact hidx) ≠ fromSlot + idx →
      ∃ li, ∃ hli : li < k + 1,
        (idx = 2 * li + 1 ∧ li < k ∨ idx = 2 * k ∧ li = k) ∧
        (buildUnboxedSrc fromSlot k leafSlots)[idx]'(by simp; exact hidx) = leafSlots[li]'(hlen ▸ hli) := by
    intro idx hidx hnf
    by_cases hlt : idx < 2 * k
    · by_cases hev : idx % 2 = 0
      · exfalso
        have heq_idx : idx = 2 * (idx / 2) := by omega
        have hdiv : idx / 2 < k := by omega
        have hev_eq := buildUnboxedSrc_even (fromSlot := fromSlot) (k := k) (leafSlots := leafSlots) hdiv
        simp only [← heq_idx] at hev_eq
        exact hnf hev_eq
      · refine ⟨idx / 2, by omega, Or.inl ⟨by omega, by omega⟩, ?_⟩
        have heq_idx : idx = 2 * (idx / 2) + 1 := by omega
        have hodd := buildUnboxedSrc_odd (fromSlot := fromSlot) (k := k) (leafSlots := leafSlots) (j := idx / 2) (by omega) hlen
        simp only [← heq_idx] at hodd
        exact hodd
    · have hidx_eq : idx = 2 * k := by omega
      subst hidx_eq
      exact ⟨k, by omega, Or.inr ⟨rfl, rfl⟩, buildUnboxedSrc_last hlen⟩
  obtain ⟨li, hli, hcase_i, hval_i⟩ := hleaf i hi hni
  obtain ⟨lj, hlj, hcase_j, hval_j⟩ := hleaf j hj hnj
  rw [hval_i] at hlo ⊢
  rw [hval_j]
  have hli_ne_lj : li ≠ lj := by
    intro heq; subst heq
    rcases hcase_i with ⟨hi1, hlt1⟩ | ⟨hi2, rfl⟩ <;>
    rcases hcase_j with ⟨hj1, hlt2⟩ | ⟨hj2, heq2⟩ <;> omega
  exact hpair li lj hli hlj hli_ne_lj
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hfrom hlo)))

private theorem buildUnboxedSrc_lt {fromSlot k top1 : Nat} {leafSlots : Array Slot}
    (htop : fromSlot + (2 * k + 1) ≤ top1) (hlen : leafSlots.size = k + 1)
    (hleaves : ∀ li (hli : li < k + 1), leafSlots[li]'(by omega) < top1) :
    ∀ j (hj : j < (buildUnboxedSrc fromSlot k leafSlots).size),
      (buildUnboxedSrc fromSlot k leafSlots)[j]'hj < top1 := by
  intro j hj
  simp only [buildUnboxedSrc_size] at hj
  by_cases hlt : j < 2 * k
  · by_cases hev : j % 2 = 0
    · have heq : j = 2 * (j / 2) := by omega
      have h1 := buildUnboxedSrc_even (fromSlot := fromSlot) (k := k) (leafSlots := leafSlots) (j := j / 2) (by omega)
      simp only [← heq] at h1
      rw [h1]; change fromSlot + j < top1; omega
    · have heq : j = 2 * (j / 2) + 1 := by omega
      have h1 := buildUnboxedSrc_odd (fromSlot := fromSlot) (k := k) (leafSlots := leafSlots) (j := j / 2) (by omega) hlen
      simp only [← heq] at h1
      rw [h1]; exact hleaves (j / 2) (by omega)
  · have heq : j = 2 * k := by omega
    subst heq
    rw [buildUnboxedSrc_last hlen]
    exact hleaves k (by omega)

private theorem boxedCall_struct_helper {st1 : LowerSt} {f : Nat} {isTail : Bool} {sArg : Slot}
    (hv1 : VarsSlotInv st1.top st1.vars)
    (hsArg_lt : sArg < st1.top) :
    let up := if isTail then 0 else st1.top
    let fromSlot := up + 1
    let top1 := Nat.max st1.top (fromSlot + 1)
    let (movOps, newTop) := emitParallelMoves fromSlot top1 #[sArg]
    let st2 := st1.emitAll movOps
    let res : Slot × LowerSt :=
      if isTail then (0, { st2.emit (.tailCall (.localFun f false) 0 1) with top := newTop })
      else let retSlot := newTop
           (retSlot, { (st2.emit (.pay 1)).emit (.call (.localFun f false) up 1 retSlot) with top := retSlot + 1 })
    OpsExtends st1.ops res.2.ops ∧
    StraightExt st1.ops res.2.ops ∧
    res.2.nextLabel = st1.nextLabel ∧
    st1.top ≤ res.2.top ∧
    VarsSlotInv res.2.top res.2.vars ∧
    res.2.vars = st1.vars ∧
    (isTail = false → SlotOwned res.2.top res.2.vars res.1 ∧ st1.top ≤ res.1) ∧
    res.2.ops.size ≤ st1.ops.size + 3 := by
  dsimp only
  let up := if isTail then 0 else st1.top
  let fromSlot := up + 1
  let top1 := Nat.max st1.top (fromSlot + 1)
  have htop_le : fromSlot + (#[sArg] : Array Nat).size ≤ top1 := by
    simpa using Nat.le_max_right st1.top (fromSlot + 1)
  have hsrc_lt : ∀ j (hj : j < (#[sArg] : Array Nat).size), (#[sArg] : Array Nat)[j]'hj < top1 := by
    intro j hj; simp at hj; subst hj
    exact Nat.lt_of_lt_of_le hsArg_lt (Nat.le_max_left _ _)
  have hdist : NonFixedDistinctInDest fromSlot #[sArg] := by
    intro a b ha hb hab; simp at ha hb; omega
  have hpm := emitParallelMoves_all_straight fromSlot top1 #[sArg] htop_le hsrc_lt hdist
  rcases hpm_eq : emitParallelMoves fromSlot top1 #[sArg] with ⟨movOps, newTop⟩
  rw [hpm_eq] at hpm
  obtain ⟨hnt_ge, hmov_sz, hmov_str⟩ := hpm
  have hmov_le1 : movOps.size ≤ 1 := by simp at hmov_sz; omega
  have hext2 : OpsExtends st1.ops (st1.emitAll movOps).ops := OpsExtends.append _ _
  have hstr2 : StraightExt st1.ops (st1.emitAll movOps).ops := straightExt_append _ _ hmov_str
  have htop1_ge : st1.top ≤ top1 := Nat.le_max_left _ _
  cases isTail
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hextF : OpsExtends st1.ops (((st1.emitAll movOps).emit (.pay 1)).emit (.call (.localFun f false) up 1 newTop)).ops :=
      (hext2.trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _)
    have hstrF : StraightExt st1.ops (((st1.emitAll movOps).emit (.pay 1)).emit (.call (.localFun f false) up 1 newTop)).ops :=
      straightExt_trans (OpsExtends.push _ _)
        (straightExt_trans (OpsExtends.push _ _) hstr2 (straightExt_push _ rfl))
        (straightExt_push _ rfl)
    refine ⟨hextF, hstrF, rfl, Nat.le_trans (Nat.le_trans htop1_ge hnt_ge) (Nat.le_succ _),
      varsSlotInv_mono hv1 (Nat.le_trans (Nat.le_trans htop1_ge hnt_ge) (Nat.le_succ _)), rfl,
      fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hv1.1 j hj hr) (Nat.le_trans htop1_ge hnt_ge))⟩,
        Nat.le_trans htop1_ge hnt_ge⟩,
      by simp [LowerSt.emit, LowerSt.emitAll]; omega⟩
  · simp only [↓reduceIte]
    have hextF : OpsExtends st1.ops ((st1.emitAll movOps).emit (.tailCall (.localFun f false) 0 1)).ops :=
      hext2.trans (OpsExtends.push _ _)
    have hstrF : StraightExt st1.ops ((st1.emitAll movOps).emit (.tailCall (.localFun f false) 0 1)).ops :=
      straightExt_trans (OpsExtends.push _ _) hstr2 (straightExt_push _ rfl)
    refine ⟨hextF, hstrF, rfl, Nat.le_trans htop1_ge hnt_ge,
      varsSlotInv_mono hv1 (Nat.le_trans htop1_ge hnt_ge), rfl,
      (fun h => nomatch h), by simp [LowerSt.emit, LowerSt.emitAll]; omega⟩

mutual

/-- Comprehensive structural + linear op-count theorem for `lowerExp`:
holds UNCONDITIONALLY for any `st` with `remUses ≥ countVar` (ZERO `checkDefs` needed!). -/
private theorem lowerExp_struct (tbl : TyTable) (defs : Array Def) (isTail : Bool) (e : Exp) (st : LowerSt)
    (htop0 : 1 ≤ st.top)
    (hv : VarsSlotInv st.top st.vars)
    (hcnt : ∀ i (hi : i < st.vars.length), countVar i e ≤ st.vars[i].remUses) :
    let (sRes, st') := lowerExp tbl defs isTail e st
    OpsExtends st.ops st'.ops ∧
    StraightExt st.ops st'.ops ∧
    st'.nextLabel = st.nextLabel ∧
    st.top ≤ st'.top ∧
    VarsSlotInv st'.top st'.vars ∧
    VarsStepBy (fun i => countVar i e) st.vars st'.vars ∧
    (isTail = false → SlotOwned st'.top st'.vars sRes ∧
      (sRes = 0 ∨ st.top ≤ sRes ∨ ∃ i, ∃ hi : i < st.vars.length, st.vars[i].remUses > 0 ∧ st.vars[i].slot = sRes)) ∧
    st'.ops.size ≤ st.ops.size + 4 * expAstSize e := by
  match e with
  | .var i =>
    rw [lowerExp]
    cases hvi : st.vars[i]? with
    | none =>
      have hi_ge : st.vars.length ≤ i := List.getElem?_eq_none_iff.mp hvi
      have hstep : VarsStepBy (fun j => countVar j (.var i)) st.vars st.vars := by
        refine ⟨rfl, fun j hj => ⟨rfl, rfl, ?_⟩⟩
        have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [countVar, hne]
      refine ⟨OpsExtends.refl _, straightExt_refl _, rfl, Nat.le_refl _, hv, hstep,
        fun _ => ⟨⟨Nat.lt_of_lt_of_le (Nat.zero_lt_one) htop0, fun h0 => absurd rfl h0⟩, Or.inl rfl⟩,
        by simp [expAstSize]⟩
    | some v =>
      obtain ⟨hi, hveq⟩ := List.getElem?_eq_some_iff.mp hvi
      have hpos : v.remUses ≥ 1 := by
        have hc := hcnt i hi
        simp only [countVar, beq_self_eq_true, ↓reduceIte, hveq] at hc
        exact hc
      let v' : LowerVar := { v with seenFirst := true, remUses := v.remUses - 1 }
      let vars2 := st.vars.set i v'
      have hstep_vars : VarsStepBy (fun j => countVar j (.var i)) st.vars vars2 := by
        refine ⟨by simp [vars2], fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp [vars2, v', hveq, countVar]
        · have hbeq : (i == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hji)
          simp [vars2, List.getElem_set_ne (Ne.symm hji), countVar, hbeq]
      have hv2 : VarsSlotInv st.top vars2 := varsSlotInv_of_step hv (Nat.le_refl _) hstep_vars
      have hvar_finish : ∀ (st1 : LowerSt),
          OpsExtends st.ops st1.ops → StraightExt st.ops st1.ops →
          st1.ops.size ≤ st.ops.size + 1 → st1.top = st.top →
          st1.nextLabel = st.nextLabel → st1.vars = st.vars →
          let st2 : LowerSt := { st1 with vars := st1.vars.set i v' }
          let res : Slot × LowerSt :=
            if v.remUses > 1 then (st2.top, { st2.emit (.mov st2.top v.slot) with top := st2.top + 1 })
            else (v.slot, st2)
          OpsExtends st.ops res.2.ops ∧ StraightExt st.ops res.2.ops ∧
          res.2.nextLabel = st.nextLabel ∧ st.top ≤ res.2.top ∧
          VarsSlotInv res.2.top res.2.vars ∧ VarsStepBy (fun j => countVar j (.var i)) st.vars res.2.vars ∧
          (isTail = false → SlotOwned res.2.top res.2.vars res.1 ∧
            (res.1 = 0 ∨ st.top ≤ res.1 ∨ ∃ j, ∃ hj : j < st.vars.length, st.vars[j].remUses > 0 ∧ st.vars[j].slot = res.1)) ∧
          res.2.ops.size ≤ st.ops.size + 4 * expAstSize (.var i) := by
        intro st1 hst1_ext hst1_str hst1_sz hst1_top hst1_nl hst1_vars
        dsimp only
        by_cases hgt1 : v.remUses > 1
        · simp only [hgt1, ↓reduceIte, LowerSt.emit]
          have hext := hst1_ext.trans (OpsExtends.push st1.ops (.mov st1.top v.slot))
          have hstr := straightExt_trans (OpsExtends.push _ _) hst1_str (straightExt_push st1.ops (op := .mov st1.top v.slot) rfl)
          refine ⟨hext, hstr, hst1_nl, by rw [hst1_top]; exact Nat.le_succ _,
            varsSlotInv_mono (by rw [hst1_vars]; exact hv2) (by rw [hst1_top]; exact Nat.le_succ _),
            by rw [hst1_vars]; exact hstep_vars,
            fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => ?_⟩, Or.inr (Or.inl (by rw [hst1_top]; exact Nat.le_refl _))⟩,
            by simp [expAstSize]; omega⟩
          have hj0 : j < st.vars.length := by rw [hst1_vars] at hj; simp at hj; exact hj
          have hlt := hv2.1 j (by simp [vars2]; exact hj0) (by simpa [hst1_vars] using hr)
          have hslot_eq : ((st1.vars.set i v')[j]'hj).slot = (vars2[j]'(by simp [vars2]; exact hj0)).slot := by
            simp [hst1_vars, vars2]
          rw [hslot_eq, hst1_top]; exact Nat.ne_of_lt hlt
        · simp only [hgt1, ↓reduceIte]
          have hvslot := hv.1 i hi (by rw [hveq]; omega)
          rw [hveq] at hvslot
          refine ⟨hst1_ext, hst1_str, hst1_nl, by rw [hst1_top]; exact Nat.le_refl _,
            by rw [hst1_top, hst1_vars]; exact hv2, by rw [hst1_vars]; exact hstep_vars,
            fun _ => ⟨⟨by rw [hst1_top]; exact hvslot, fun hv0 j hj hr => ?_⟩,
              Or.inr (Or.inr ⟨i, hi, by rw [hveq]; omega, hveq ▸ rfl⟩)⟩,
            by simp [expAstSize]; omega⟩
          have hj0 : j < st.vars.length := by rw [hst1_vars] at hj; simp at hj; exact hj
          by_cases hji : j = i
          · subst hji
            have hr0 : ((st1.vars.set j v')[j]'hj).remUses = v.remUses - 1 := by simp [v']
            rw [hr0] at hr; omega
          · have hjs : ((st1.vars.set i v')[j]'hj).slot = st.vars[j].slot := by
              simp [hst1_vars, List.getElem_set_ne (Ne.symm hji)]
            have hjr : ((st1.vars.set i v')[j]'hj).remUses = st.vars[j].remUses := by
              simp [hst1_vars, List.getElem_set_ne (Ne.symm hji)]
            rw [hjs]; rw [hjr] at hr
            have := hv.2 i j hi hj0 (Ne.symm hji) (by rw [hveq]; omega) hr (by rw [hveq]; exact hv0)
            rw [hveq] at this; exact Ne.symm this
      exact hvar_finish (if v.use == .many && v.seenFirst then st.emit (.pay 1) else st)
        (by split; exact OpsExtends.push _ _; exact OpsExtends.refl _)
        (by split; exact straightExt_push _ rfl; exact straightExt_refl _)
        (by split <;> simp [LowerSt.emit])
        (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
  | .one =>
    rw [lowerExp]
    dsimp only [LowerSt.emit]
    refine ⟨OpsExtends.push _ _, straightExt_push _ rfl, rfl, Nat.le_succ _,
      varsSlotInv_mono hv (Nat.le_succ _),
      varsStepBy_eq (fun _ => rfl) (varsStepBy_zero _),
      fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv.1 j hj hr)⟩, Or.inr (Or.inl (Nat.le_refl _))⟩,
      by simp [expAstSize]⟩
  | .num n =>
    rw [lowerExp]
    dsimp only [LowerSt.emit]
    refine ⟨(OpsExtends.push _ _).trans (OpsExtends.push _ _),
      straightExt_trans (OpsExtends.push _ _) (straightExt_push _ rfl) (straightExt_push _ rfl),
      rfl, Nat.le_succ _,
      varsSlotInv_mono hv (Nat.le_succ _), varsStepBy_eq (fun _ => rfl) (varsStepBy_zero _),
      fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv.1 j hj hr)⟩, Or.inr (Or.inl (Nat.le_refl _))⟩,
      by simp [expAstSize]⟩
  | .inj side sub =>
    rw [lowerExp]
    have hsub := lowerExp_struct tbl defs false sub st htop0 hv (fun i hi => by simpa [countVar] using hcnt i hi)
    rcases heq : lowerExp tbl defs false sub st with ⟨sSub, st1⟩
    rw [heq] at hsub
    dsimp only
    obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, hown1, hsz1⟩ := hsub
    obtain ⟨hown, hloc⟩ := hown1 rfl
    refine ⟨(hext1.trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _),
      straightExt_trans (OpsExtends.push _ _)
        (straightExt_trans (OpsExtends.push _ _) hstr1 (straightExt_push _ rfl))
        (straightExt_push _ rfl),
      hnl1, htop1, hv1, varsStepBy_eq (fun _ => rfl) hstep1, fun _ => ⟨hown, hloc⟩,
      by simp [LowerSt.emit, expAstSize]; omega⟩
  | .tup a b =>
    rw [lowerExp]
    have hcntA : ∀ i (hi : i < st.vars.length), countVar i a ≤ st.vars[i].remUses := fun i hi => by
      have := hcnt i hi; simp only [countVar] at this; omega
    have ha := lowerExp_struct tbl defs false a st htop0 hv hcntA
    rcases heqa : lowerExp tbl defs false a st with ⟨sa, st1⟩
    rw [heqa] at ha
    dsimp only
    obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, hown1, hsz1⟩ := ha
    obtain ⟨howna, hloca⟩ := hown1 rfl
    have hcntB : ∀ i (hi : i < st1.vars.length), countVar i b ≤ st1.vars[i].remUses := fun i hi => by
      have hi0 : i < st.vars.length := by rw [hstep1.1] at hi; exact hi
      have hc := hcnt i hi0; simp only [countVar] at hc
      have hr := (hstep1.2 i hi0).2.2; dsimp only at hr; omega
    have hb := lowerExp_struct tbl defs false b st1 (Nat.le_trans htop0 htop1) hv1 hcntB
    rcases heqb : lowerExp tbl defs false b st1 with ⟨sb, st2⟩
    rw [heqb] at hb
    dsimp only
    obtain ⟨hext2, hstr2, hnl2, htop2, hv2, hstep2, _, hsz2⟩ := hb
    have hstr12 := straightExt_trans hext2 hstr1 hstr2
    refine ⟨((hext1.trans hext2).trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _),
      straightExt_trans (OpsExtends.push _ _)
        (straightExt_trans (OpsExtends.push _ _) hstr12 (straightExt_push _ rfl))
        (straightExt_push _ rfl),
      hnl2.trans hnl1, Nat.le_trans htop1 htop2,
      hv2, varsStepBy_eq (fun _ => rfl) (varsStepBy_trans hstep1 hstep2),
      fun _ => ⟨slotOwned_of_step howna htop2 hstep2, hloca⟩,
      by simp [LowerSt.emit, expAstSize]; omega⟩
  | .opr op a b =>
    by_cases hbnum : ∃ imm, b = .num imm
    · rcases hbnum with ⟨imm, rfl⟩
      rw [lowerExp]; dsimp only
      have hcntA : ∀ i (hi : i < st.vars.length), countVar i a ≤ st.vars[i].remUses := fun i hi => by
        have := hcnt i hi; simp only [countVar] at this; omega
      have ha := lowerExp_struct tbl defs false a st htop0 hv hcntA
      rcases heqa : lowerExp tbl defs false a st with ⟨sa, st1⟩
      rw [heqa] at ha
      dsimp only
      obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, _, hsz1⟩ := ha
      refine ⟨((hext1.trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _),
        straightExt_trans (OpsExtends.push _ _)
          (straightExt_trans (OpsExtends.push _ _)
            (straightExt_trans (OpsExtends.push _ _) hstr1 (straightExt_push _ rfl))
            (straightExt_push _ rfl))
          (straightExt_push _ rfl),
        hnl1, Nat.le_trans htop1 (Nat.le_succ _),
        varsSlotInv_mono hv1 (Nat.le_succ _), varsStepBy_eq (fun i => by simp [countVar]) hstep1,
        fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv1.1 j hj hr)⟩, Or.inr (Or.inl htop1)⟩,
        by simp [LowerSt.emit, expAstSize]; omega⟩
    · by_cases hanum : ∃ imm, a = .num imm
      · rcases hanum with ⟨imm, rfl⟩
        have hbn : ∀ imm', b ≠ .num imm' := fun imm' h => hbnum ⟨imm', h⟩
        have hred : lowerExp tbl defs isTail (.opr op (.num imm) b) st =
            let st0 := st.emit (.pay 1)
            let (sb, st1) := lowerExp tbl defs false b st0
            let dst := st1.top
            (dst, { (st1.emit (.pay 1)).emit (.oprIR op dst imm sb) with top := dst + 1 }) := by
          generalize h : lowerExp tbl defs false b (st.emit (.pay 1)) = rhs
          rw [lowerExp]
          · exact fun imm' h' => hbn imm' h'
          all_goals rw [h]
        rw [hred]; dsimp only
        let st0 := st.emit (.pay 1)
        have hst0_sz : st0.ops.size = st.ops.size + 1 := by simp [st0, LowerSt.emit]
        have hcntB : ∀ i (hi : i < st0.vars.length), countVar i b ≤ st0.vars[i].remUses := fun i hi => by
          have := hcnt i hi; simp only [countVar] at this; dsimp only [st0, LowerSt.emit]; omega
        have hb := lowerExp_struct tbl defs false b st0 htop0 hv hcntB
        rcases heqb : lowerExp tbl defs false b st0 with ⟨sb, st1⟩
        rw [heqb] at hb
        dsimp only
        obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, _, hsz1⟩ := hb
        have hstr01 := straightExt_trans hext1 (straightExt_push _ rfl) hstr1
        refine ⟨(((OpsExtends.push _ _).trans hext1).trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _),
          straightExt_trans (OpsExtends.push _ _)
            (straightExt_trans (OpsExtends.push _ _) hstr01 (straightExt_push _ rfl))
            (straightExt_push _ rfl),
          hnl1, Nat.le_trans htop1 (Nat.le_succ _),
          varsSlotInv_mono hv1 (Nat.le_succ _), varsStepBy_eq (fun i => by simp [countVar]) hstep1,
          fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv1.1 j hj hr)⟩, Or.inr (Or.inl htop1)⟩,
          by simp only [LowerSt.emit, Array.size_push, expAstSize]; omega⟩
      · have hbn : ∀ imm', b ≠ .num imm' := fun imm' h => hbnum ⟨imm', h⟩
        have han : ∀ imm', a ≠ .num imm' := fun imm' h => hanum ⟨imm', h⟩
        have hred : lowerExp tbl defs isTail (.opr op a b) st =
            let (sa, st1) := lowerExp tbl defs false a st
            let (sb, st2) := lowerExp tbl defs false b st1
            let dst := st2.top
            (dst, { (st2.emit (.pay 1)).emit (.oprRR op dst sa sb) with top := dst + 1 }) := by
          generalize ha_eq : lowerExp tbl defs false a st = rA
          rw [lowerExp]
          · rw [ha_eq]
          · exact fun imm' h' => han imm' h'
          · exact fun imm' h' => hbn imm' h'
        rw [hred]; dsimp only
        have hcntA : ∀ i (hi : i < st.vars.length), countVar i a ≤ st.vars[i].remUses := fun i hi => by
          have := hcnt i hi; simp only [countVar] at this; omega
        have ha := lowerExp_struct tbl defs false a st htop0 hv hcntA
        rcases heqa : lowerExp tbl defs false a st with ⟨sa, st1⟩
        rw [heqa] at ha
        dsimp only
        obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, _, hsz1⟩ := ha
        have hcntB : ∀ i (hi : i < st1.vars.length), countVar i b ≤ st1.vars[i].remUses := fun i hi => by
          have hi0 : i < st.vars.length := by rw [hstep1.1] at hi; exact hi
          have hc := hcnt i hi0; simp only [countVar] at hc
          have hr := (hstep1.2 i hi0).2.2; dsimp only at hr; omega
        have hb := lowerExp_struct tbl defs false b st1 (Nat.le_trans htop0 htop1) hv1 hcntB
        rcases heqb : lowerExp tbl defs false b st1 with ⟨sb, st2⟩
        rw [heqb] at hb
        dsimp only
        obtain ⟨hext2, hstr2, hnl2, htop2, hv2, hstep2, _, hsz2⟩ := hb
        have hstr12 := straightExt_trans hext2 hstr1 hstr2
        refine ⟨((hext1.trans hext2).trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _),
          straightExt_trans (OpsExtends.push _ _)
            (straightExt_trans (OpsExtends.push _ _) hstr12 (straightExt_push _ rfl))
            (straightExt_push _ rfl),
          hnl2.trans hnl1, Nat.le_trans (Nat.le_trans htop1 htop2) (Nat.le_succ _),
          varsSlotInv_mono hv2 (Nat.le_succ _),
          varsStepBy_eq (fun _ => rfl) (varsStepBy_trans hstep1 hstep2),
          fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv2.1 j hj hr)⟩,
            Or.inr (Or.inl (Nat.le_trans htop1 htop2))⟩,
          by simp [LowerSt.emit, expAstSize]; omega⟩
  | .const c =>
    cases isTail
    · rw [show lowerExp tbl defs false (.const c) st =
          (st.top, { (st.emit (.pay 1)).emit (.call (.localFun c false) st.top 0 st.top) with top := st.top + 1 })
          by rw [lowerExp]; rfl]
      dsimp only [LowerSt.emit]
      refine ⟨(OpsExtends.push _ _).trans (OpsExtends.push _ _),
        straightExt_trans (OpsExtends.push _ _) (straightExt_push _ rfl) (straightExt_push _ rfl),
        rfl, Nat.le_succ _,
        varsSlotInv_mono hv (Nat.le_succ _), varsStepBy_eq (fun _ => rfl) (varsStepBy_zero _),
        fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (hv.1 j hj hr)⟩, Or.inr (Or.inl (Nat.le_refl _))⟩,
        by simp [expAstSize]⟩
    · rw [show lowerExp tbl defs true (.const c) st = (0, st.emit (.tailCall (.localFun c false) 0 0))
          by rw [lowerExp]; rfl]
      dsimp only [LowerSt.emit]
      refine ⟨OpsExtends.push _ _, straightExt_push _ rfl, rfl, Nat.le_refl _,
        hv, varsStepBy_eq (fun _ => rfl) (varsStepBy_zero _),
        (fun h => nomatch h), by simp [expAstSize]⟩
  | .call f arg =>
    rw [lowerExp]
    dsimp only
    generalize hk_def : (match defs[f]? with | some df => rightSpineDepth tbl df | none => 0) = k
    have hcntArg : ∀ i (hi : i < st.vars.length), countVar i arg ≤ st.vars[i].remUses := fun i hi => by
      simpa [countVar] using hcnt i hi
    by_cases hk : k > 0
    · simp only [hk, ↓reduceDIte]
      cases hsp : splitRightSpineExp k arg with
      | none =>
        have harg := lowerExp_struct tbl defs false arg st htop0 hv hcntArg
        rcases heqa : lowerExp tbl defs false arg st with ⟨sArg, st1⟩
        rw [heqa] at harg
        dsimp only
        obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, hown1, hsz1⟩ := harg
        have hB := boxedCall_struct_helper (f := f) (isTail := isTail) hv1 (hown1 rfl).1.1
        dsimp only at hB
        obtain ⟨hextB, hstrB, hnlB, htopB, hvB, hvarsB, hownB, hszB⟩ := hB
        refine ⟨hext1.trans hextB, straightExt_trans hextB hstr1 hstrB, hnlB.trans hnl1,
          Nat.le_trans htop1 htopB, hvB,
          by rw [hvarsB]; exact varsStepBy_eq (fun _ => rfl) hstep1,
          fun hnt => let ⟨ho, hl⟩ := hownB hnt; ⟨ho, Or.inr (Or.inl (Nat.le_trans htop1 hl))⟩,
          by simp only [expAstSize]; omega⟩
      | some leaves =>
        have hlen_l : leaves.length = k + 1 := splitRightSpineExp_length k arg leaves hsp
        have hast_l : expAstSize arg = k + expListAstSize leaves := splitRightSpineExp_astSize k arg leaves hsp
        have hcnt_l : ∀ i (hi : i < st.vars.length), countVarList i leaves ≤ st.vars[i].remUses := fun i hi => by
          rw [splitRightSpineExp_countVar k arg leaves i hsp]; exact hcntArg i hi
        have hl := lowerExpList_struct tbl defs leaves st htop0 hv hcnt_l
        rcases heql : lowerExpList tbl defs leaves st with ⟨leafSlots, st1⟩
        simp only [heql] at hl ⊢
        obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, hlsz, hlown, hlpair, hsz1⟩ := hl
        have hlsz' : leafSlots.size = k + 1 := by omega
        let up := if isTail then 0 else st1.top
        let fromSlot := up + 1
        let arity := 2 * k + 1
        let top1 := Nat.max st1.top (fromSlot + arity)
        let src := buildUnboxedSrc fromSlot k leafSlots
        have htop_le : fromSlot + src.size ≤ top1 := by
          simpa [src, arity] using Nat.le_max_right st1.top (fromSlot + (2 * k + 1))
        have hsrc_lt : ∀ j (hj : j < src.size), src[j]'hj < top1 :=
          buildUnboxedSrc_lt (Nat.le_max_right st1.top (fromSlot + (2 * k + 1))) hlsz' fun li hli =>
            Nat.lt_of_lt_of_le (hlown li (by omega)).1.1 (Nat.le_max_left _ _)
        have hdist : NonFixedDistinctInDest fromSlot src :=
          buildUnboxedSrc_nonFixedDistinct (Nat.le_add_left 1 up) hlsz' fun a b ha hb hab hne0 =>
            hlpair a b (by omega) (by omega) hab hne0
        have hpm := emitParallelMoves_all_straight fromSlot top1 src htop_le hsrc_lt hdist
        rcases hpm_eq : emitParallelMoves fromSlot top1 src with ⟨movOps, newTop⟩
        simp only [hpm_eq] at hpm ⊢
        obtain ⟨hnt_ge, hmov_sz, hmov_str⟩ := hpm
        have hmov_bound : movOps.size ≤ 3 * k + 1 := by
          simp only [src, buildUnboxedSrc_size] at hmov_sz; omega
        have htop1_ge : st1.top ≤ top1 := Nat.le_max_left _ _
        have hst1_le_nt : st1.top ≤ newTop := Nat.le_trans htop1_ge hnt_ge
        have hext2 : OpsExtends st1.ops (((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)).ops :=
          ((OpsExtends.append _ _).trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _)
        have hstr2 : StraightExt st1.ops (((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)).ops :=
          straightExt_trans (OpsExtends.push _ _)
            (straightExt_trans (OpsExtends.push _ _) (straightExt_append _ _ hmov_str) (straightExt_push _ rfl))
            (straightExt_push _ rfl)
        have hstep_call : VarsStepBy (fun i => countVar i (.call f arg)) st.vars st1.vars :=
          varsStepBy_eq (fun i => splitRightSpineExp_countVar k arg leaves i hsp) hstep1
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hextPost : OpsExtends st1.ops (((((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)).emit (.pay 1)).emit (.call (.localFun f true) up arity newTop)).ops :=
            (hext2.trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _)
          have hstrPost : StraightExt st1.ops (((((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)).emit (.pay 1)).emit (.call (.localFun f true) up arity newTop)).ops :=
            straightExt_trans (OpsExtends.push _ _)
              (straightExt_trans (OpsExtends.push _ _) hstr2 (straightExt_push _ rfl))
              (straightExt_push _ rfl)
          refine ⟨hext1.trans hextPost, straightExt_trans hextPost hstr1 hstrPost,
            hnl1, Nat.le_trans (Nat.le_trans htop1 hst1_le_nt) (Nat.le_succ _),
            varsSlotInv_mono hv1 (Nat.le_trans hst1_le_nt (Nat.le_succ _)), hstep_call,
            fun _ => ⟨⟨Nat.lt_succ_self _, fun _ j hj hr => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hv1.1 j hj hr) hst1_le_nt)⟩,
              Or.inr (Or.inl (Nat.le_trans htop1 hst1_le_nt))⟩,
            by simp only [LowerSt.emit, LowerSt.emitAll, Array.size_push, Array.size_append, expAstSize]; omega⟩
        · simp only [↓reduceIte]
          have hextPost : OpsExtends st1.ops ((((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)).emit (.tailCall (.localFun f true) 0 arity)).ops :=
            hext2.trans (OpsExtends.push _ _)
          have hstrPost : StraightExt st1.ops ((((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)).emit (.tailCall (.localFun f true) 0 arity)).ops :=
            straightExt_trans (OpsExtends.push _ _) hstr2 (straightExt_push _ rfl)
          refine ⟨hext1.trans hextPost, straightExt_trans hextPost hstr1 hstrPost,
            hnl1, Nat.le_trans htop1 hst1_le_nt,
            varsSlotInv_mono hv1 hst1_le_nt, hstep_call,
            (fun h => nomatch h),
            by simp only [LowerSt.emit, LowerSt.emitAll, Array.size_push, Array.size_append, expAstSize]; omega⟩
    · simp only [hk, ↓reduceDIte]
      have harg := lowerExp_struct tbl defs false arg st htop0 hv hcntArg
      rcases heqa : lowerExp tbl defs false arg st with ⟨sArg, st1⟩
      rw [heqa] at harg
      dsimp only
      obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, hown1, hsz1⟩ := harg
      have hB := boxedCall_struct_helper (f := f) (isTail := isTail) hv1 (hown1 rfl).1.1
      dsimp only at hB
      obtain ⟨hextB, hstrB, hnlB, htopB, hvB, hvarsB, hownB, hszB⟩ := hB
      refine ⟨hext1.trans hextB, straightExt_trans hextB hstr1 hstrB, hnlB.trans hnl1,
        Nat.le_trans htop1 htopB, hvB,
        by rw [hvarsB]; exact varsStepBy_eq (fun _ => rfl) hstep1,
        fun hnt => let ⟨ho, hl⟩ := hownB hnt; ⟨ho, Or.inr (Or.inl (Nat.le_trans htop1 hl))⟩,
        by simp only [expAstSize]; omega⟩
termination_by 2 * expAstSize e
decreasing_by
  all_goals
    try (have _ := splitRightSpineExp_astSize k arg leaves hsp)
    try simp only [expAstSize] at *
    omega

/-- Comprehensive structural + linear op-count theorem for `lowerExpList`. -/
private theorem lowerExpList_struct (tbl : TyTable) (defs : Array Def) (es : List Exp) (st : LowerSt)
    (htop0 : 1 ≤ st.top)
    (hv : VarsSlotInv st.top st.vars)
    (hcnt : ∀ i (hi : i < st.vars.length), countVarList i es ≤ st.vars[i].remUses) :
    let (ss, st') := lowerExpList tbl defs es st
    OpsExtends st.ops st'.ops ∧
    StraightExt st.ops st'.ops ∧
    st'.nextLabel = st.nextLabel ∧
    st.top ≤ st'.top ∧
    VarsSlotInv st'.top st'.vars ∧
    VarsStepBy (fun i => countVarList i es) st.vars st'.vars ∧
    ss.size = es.length ∧
    (∀ i (hi : i < ss.size), SlotOwned st'.top st'.vars ss[i] ∧
      (ss[i] = 0 ∨ st.top ≤ ss[i] ∨ ∃ j, ∃ hj : j < st.vars.length, st.vars[j].remUses > 0 ∧ st.vars[j].slot = ss[i])) ∧
    (∀ i j (hi : i < ss.size) (hj : j < ss.size), i ≠ j → ss[i] ≠ 0 → ss[i] ≠ ss[j]) ∧
    st'.ops.size ≤ st.ops.size + 4 * expListAstSize es := by
  match es with
  | [] =>
    rw [lowerExpList]
    refine ⟨OpsExtends.refl _, straightExt_refl _, rfl, Nat.le_refl _, hv,
      varsStepBy_eq (fun _ => rfl) (varsStepBy_zero _),
      rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ hi => absurd hi (Nat.not_lt_zero _),
      by simp [expListAstSize]⟩
  | e :: rest =>
    rw [lowerExpList]
    have hcntE : ∀ i (hi : i < st.vars.length), countVar i e ≤ st.vars[i].remUses := fun i hi => by
      have := hcnt i hi; simp only [countVarList] at this; omega
    have he := lowerExp_struct tbl defs false e st htop0 hv hcntE
    rcases heqe : lowerExp tbl defs false e st with ⟨s, st1⟩
    rw [heqe] at he
    dsimp only
    obtain ⟨hext1, hstr1, hnl1, htop1, hv1, hstep1, hown1, hsz1⟩ := he
    obtain ⟨howns, hlocs⟩ := hown1 rfl
    have hcntR : ∀ i (hi : i < st1.vars.length), countVarList i rest ≤ st1.vars[i].remUses := fun i hi => by
      have hi0 : i < st.vars.length := by rw [hstep1.1] at hi; exact hi
      have hc := hcnt i hi0; simp only [countVarList] at hc
      have hr := (hstep1.2 i hi0).2.2; dsimp only at hr; omega
    have hr := lowerExpList_struct tbl defs rest st1 (Nat.le_trans htop0 htop1) hv1 hcntR
    rcases heqr : lowerExpList tbl defs rest st1 with ⟨ss, st2⟩
    rw [heqr] at hr
    dsimp only
    obtain ⟨hext2, hstr2, hnl2, htop2, hv2, hstep2, hssz, hss_own, hss_pair, hsz2⟩ := hr
    have hcomb_sz : (#[s] ++ ss).size = (e :: rest).length := by simp [hssz]; omega
    have hs_ne_rest : ∀ m (hm : m < ss.size), s ≠ 0 → s ≠ ss[m] := by
      intro m hm hs0 heq
      rcases (hss_own m hm).2 with h0 | hge | ⟨j, hj, hjr, hjs⟩
      · exact hs0 (heq.trans h0)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le howns.1 hge) heq
      · exact howns.2 hs0 j hj hjr (hjs.trans heq.symm)
    refine ⟨hext1.trans hext2, straightExt_trans hext2 hstr1 hstr2, hnl2.trans hnl1,
      Nat.le_trans htop1 htop2, hv2,
      varsStepBy_eq (fun _ => rfl) (varsStepBy_trans hstep1 hstep2),
      hcomb_sz, ?_, ?_, by simp only [expListAstSize]; omega⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Array.getElem_append_left (by simp : 0 < (#[s] : Array Slot).size)]
        exact ⟨slotOwned_of_step howns htop2 hstep2, hlocs⟩
      | succ i' =>
        have hi' : i' < ss.size := by simp at hi; omega
        have hget : (#[s] ++ ss)[i' + 1]'hi = ss[i']'hi' := by
          rw [Array.getElem_append_right (by simp)]
          simp
        rw [hget]
        refine ⟨(hss_own i' hi').1, ?_⟩
        rcases (hss_own i' hi').2 with h0 | hge | ⟨j, hj, hjr, hjs⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Nat.le_trans htop1 hge))
        · have hj0 : j < st.vars.length := by rw [hstep1.1] at hj; exact hj
          obtain ⟨_, hslot_eq, hrem_eq⟩ := hstep1.2 j hj0
          exact Or.inr (Or.inr ⟨j, hj0, by omega, hslot_eq ▸ hjs⟩)
    · intro i j hi hj hij hne0
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl hij
        | succ j' =>
          have hj' : j' < ss.size := by simp at hj; omega
          have hgi : (#[s] ++ ss)[0]'hi = s := by simp
          have hgj : (#[s] ++ ss)[j' + 1]'hj = ss[j']'hj' := by
            rw [Array.getElem_append_right (by simp)]; simp
          rw [hgi] at hne0 ⊢; rw [hgj]
          exact hs_ne_rest j' hj' hne0
      | succ i' =>
        cases j with
        | zero =>
          have hi' : i' < ss.size := by simp at hi; omega
          have hgi : (#[s] ++ ss)[i' + 1]'hi = ss[i']'hi' := by
            rw [Array.getElem_append_right (by simp)]; simp
          have hgj : (#[s] ++ ss)[0]'hj = s := by simp
          rw [hgi] at hne0 ⊢; rw [hgj]
          intro heq
          have hs0 : s ≠ 0 := by rw [← heq]; exact hne0
          exact hs_ne_rest i' hi' hs0 heq.symm
        | succ j' =>
          have hi' : i' < ss.size := by simp at hi; omega
          have hj' : j' < ss.size := by simp at hj; omega
          have hgi : (#[s] ++ ss)[i' + 1]'hi = ss[i']'hi' := by
            rw [Array.getElem_append_right (by simp)]; simp
          have hgj : (#[s] ++ ss)[j' + 1]'hj = ss[j']'hj' := by
            rw [Array.getElem_append_right (by simp)]; simp
          rw [hgi] at hne0 ⊢; rw [hgj]
          exact hss_pair i' j' hi' hj' (by omega) hne0
termination_by 2 * expListAstSize es + 1
decreasing_by
  all_goals
    have _ := expAstSize_pos e
    simp only [expListAstSize] at *
    omega

end

/-- Combined `todo` + `vars` slot invariant for `lowerFn`: every slot in `todo` or `vars` is
`< top`, and all nonzero slots across `todo` and `vars` are pairwise distinct! -/
def FnSlotInv (top : Slot) (todo : List Slot) (vars : List LowerVar) : Prop :=
  (∀ i (hi : i < todo.length), todo[i] < top) ∧
  (∀ i j (hi : i < todo.length) (hj : j < todo.length), i ≠ j → todo[i] ≠ 0 → todo[i] ≠ todo[j]) ∧
  (∀ i (hi : i < vars.length), vars[i].slot < top) ∧
  (∀ i j (hi : i < vars.length) (hj : j < vars.length), i ≠ j → vars[i].slot ≠ 0 → vars[i].slot ≠ vars[j].slot) ∧
  (∀ i j (hi : i < todo.length) (hj : j < vars.length), todo[i] ≠ 0 → todo[i] ≠ vars[j].slot)

private theorem fnSlotInv_mono {top top' : Slot} {todo : List Slot} {vars : List LowerVar}
    (h : FnSlotInv top todo vars) (hle : top ≤ top') : FnSlotInv top' todo vars :=
  ⟨fun i hi => Nat.lt_of_lt_of_le (h.1 i hi) hle,
   h.2.1,
   fun i hi => Nat.lt_of_lt_of_le (h.2.2.1 i hi) hle,
   h.2.2.2.1, h.2.2.2.2⟩

private theorem fnSlotInv_tail {top : Slot} {s : Slot} {restSlots : List Slot} {vars : List LowerVar}
    (hfs : FnSlotInv top (s :: restSlots) vars) : FnSlotInv top restSlots vars :=
  ⟨fun i hi => hfs.1 (i + 1) (Nat.succ_lt_succ hi),
   fun i j hi hj hne h0 => hfs.2.1 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) h0,
   hfs.2.2.1, hfs.2.2.2.1, fun i j hi hj h0 => hfs.2.2.2.2 (i + 1) j (Nat.succ_lt_succ hi) hj h0⟩

private theorem fnSlotInv_lam {top : Slot} {s : Slot} {use : Use} {restSlots : List Slot} {vars : List LowerVar}
    (hfs : FnSlotInv top (s :: restSlots) vars) :
    FnSlotInv top restSlots ({ use := use, slot := s, remUses := 0, seenFirst := false } :: vars) := by
  refine ⟨fun i hi => hfs.1 (i + 1) (Nat.succ_lt_succ hi),
    fun i j hi hj hne h0 => hfs.2.1 (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) h0,
    fun i hi => ?_, fun i j hi hj hne h0 => ?_, fun i j hi hj h0 => ?_⟩
  · cases i with
    | zero => exact hfs.1 0 (Nat.zero_lt_succ _)
    | succ i' => exact hfs.2.2.1 i' (Nat.lt_of_succ_lt_succ hi)
  · cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => exact hfs.2.2.2.2 0 j' (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt_succ hj) h0
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        have hs0 : s ≠ 0 := by simp only [List.getElem_cons_zero] at heq; rw [← heq]; exact h0
        exact hfs.2.2.2.2 0 i' (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt_succ hi) hs0 heq.symm
      | succ j' =>
        exact hfs.2.2.2.1 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) h0
  · cases j with
    | zero => exact hfs.2.1 (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.zero_lt_succ _) (by omega) h0
    | succ j' => exact hfs.2.2.2.2 (i + 1) j' (Nat.succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) h0

private theorem fnSlotInv_get {top : Slot} {s : Slot} {restSlots : List Slot} {vars : List LowerVar}
    (hfs : FnSlotInv top (s :: restSlots) vars) :
    FnSlotInv (top + 2) (top :: (top + 1) :: restSlots) vars := by
  refine ⟨fun i hi => ?_, fun i j hi hj hne h0 => ?_,
    fun i hi => Nat.lt_of_lt_of_le (hfs.2.2.1 i hi) (Nat.le_add_right _ 2),
    hfs.2.2.2.1, fun i j hi hj h0 => ?_⟩
  · cases i with
    | zero => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)
    | succ i' =>
      cases i' with
      | zero => exact Nat.lt_succ_self _
      | succ i'' => exact Nat.lt_of_lt_of_le (hfs.1 (i'' + 1) (Nat.lt_of_succ_lt_succ hi)) (Nat.le_add_right _ 2)
  · cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        cases j' with
        | zero => exact Nat.ne_of_lt (Nat.lt_succ_self _)
        | succ j'' => exact Nat.ne_of_gt (hfs.1 (j'' + 1) (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases i' with
      | zero =>
        cases j with
        | zero => exact Nat.ne_of_gt (Nat.lt_succ_self _)
        | succ j' =>
          cases j' with
          | zero => exact absurd rfl hne
          | succ j'' => exact Nat.ne_of_gt (Nat.lt_trans (hfs.1 (j'' + 1) (Nat.lt_of_succ_lt_succ hj)) (Nat.lt_succ_self _))
      | succ i'' =>
        cases j with
        | zero => exact Nat.ne_of_lt (hfs.1 (i'' + 1) (Nat.lt_of_succ_lt_succ hi))
        | succ j' =>
          cases j' with
          | zero => exact Nat.ne_of_lt (Nat.lt_trans (hfs.1 (i'' + 1) (Nat.lt_of_succ_lt_succ hi)) (Nat.lt_succ_self _))
          | succ j'' => exact hfs.2.1 (i'' + 1) (j'' + 1) (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega) h0
  · cases i with
    | zero => exact Nat.ne_of_gt (hfs.2.2.1 j hj)
    | succ i' =>
      cases i' with
      | zero => exact Nat.ne_of_gt (Nat.lt_trans (hfs.2.2.1 j hj) (Nat.lt_succ_self _))
      | succ i'' => exact hfs.2.2.2.2 (i'' + 1) j (Nat.lt_of_succ_lt_succ hi) hj h0

private theorem labelsBelow_boxedEntryOps (k : Nat) : LabelsBelow (boxedEntryOps k) 0 := by
  intro pc l hpc
  have hlt : pc < k := by have := (Array.getElem?_eq_some_iff.mp hpc).1; simpa using this
  have hget := boxedEntryOps_getElem k pc hlt
  simp only [Array.getElem?_eq_getElem (by rw [boxedEntryOps_size]; exact hlt), hget] at hpc
  nomatch hpc

private theorem initVarUses_length (e : Exp) : ∀ base vars, (initVarUses e base vars).length = vars.length
  | _, [] => rfl
  | base, _ :: rest => by simp [initVarUses, initVarUses_length e (base + 1) rest]

private theorem initVarUses_getElem (e : Exp) :
    ∀ base (vars : List LowerVar) i (hi : i < vars.length),
      (initVarUses e base vars)[i]'(by rw [initVarUses_length]; exact hi) =
        { vars[i] with remUses := countVar (base + i) e }
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | base, v :: rest, 0, _ => by simp [initVarUses]
  | base, v :: rest, i + 1, hi => by
    simp only [initVarUses, List.getElem_cons_succ]
    have ih := initVarUses_getElem e (base + 1) rest i (by simp at hi; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

private theorem emitMatArmPeel_struct (tbl : TyTable) (slot : Slot) (armTy : Ty) (armFn : Fn) (st : LowerSt) :
    let st' := emitMatArmPeel tbl slot armTy armFn st
    OpsExtends st.ops st'.ops ∧
    StraightExt st.ops st'.ops ∧
    st'.nextLabel = st.nextLabel ∧
    st'.top = st.top ∧
    st'.vars = st.vars ∧
    st'.ops.size = st.ops.size + 1 := by
  unfold emitMatArmPeel
  split
  · exact ⟨OpsExtends.push _ _, straightExt_push _ rfl, rfl, rfl, rfl, by simp [LowerSt.emit]⟩
  · cases shapeForm tbl armTy with
    | none =>
      exact ⟨OpsExtends.push _ _, straightExt_push _ rfl, rfl, rfl, rfl, by simp [LowerSt.emit]⟩
    | some u =>
      cases u <;>
        exact ⟨OpsExtends.push _ _, straightExt_push _ rfl, rfl, rfl, rfl, by simp [LowerSt.emit]⟩

/-- Strong structural + forward-only + linear op-count theorem for `lowerFn`:
holds UNCONDITIONALLY for all `fn`, proving every newly emitted branch resolves strictly forward,
every newly emitted `.label l` lies in `[st.nextLabel, st'.nextLabel)`, and `ops.size` grows by
at most `5 * fnAstSize fn`! -/
private theorem lowerFn_struct (tbl : TyTable) (defs : Array Def) (funId : Nat)
    (fn : Fn) (todo : List Slot) (todoTys : List Ty) (st : LowerSt)
    (htop0 : 1 ≤ st.top)
    (hlb : LabelsBelow st.ops st.nextLabel)
    (hfs : FnSlotInv st.top todo st.vars) :
    let st' := lowerFn tbl defs funId todo todoTys fn st
    OpsExtends st.ops st'.ops ∧
    st.nextLabel ≤ st'.nextLabel ∧
    st.top ≤ st'.top ∧
    LabelsBelow st'.ops st'.nextLabel ∧
    NewBranchesForward st.ops.size st'.ops ∧
    (∀ pc l, st.ops.size ≤ pc → st'.ops[pc]? = some (.label l) → st.nextLabel ≤ l) ∧
    st'.ops.size ≤ st.ops.size + 5 * fnAstSize fn := by
  match fn with
  | .body e =>
    let st0 : LowerSt := { st with vars := initVarUses e 0 st.vars }
    have hv0 : VarsSlotInv st0.top st0.vars := by
      refine ⟨fun i hi _ => ?_, fun i j hi hj hne _ _ hnz => ?_⟩
      · have hi0 : i < st.vars.length := by simp [st0, initVarUses_length] at hi; exact hi
        dsimp only [st0] at hi ⊢; rw [initVarUses_getElem e 0 st.vars i hi0]
        exact hfs.2.2.1 i hi0
      · have hi0 : i < st.vars.length := by simp [st0, initVarUses_length] at hi; exact hi
        have hj0 : j < st.vars.length := by simp [st0, initVarUses_length] at hj; exact hj
        dsimp only [st0] at hi hj hnz ⊢
        rw [initVarUses_getElem e 0 st.vars i hi0] at hnz ⊢
        rw [initVarUses_getElem e 0 st.vars j hj0]
        exact hfs.2.2.2.1 i j hi0 hj0 hne hnz
    have hcnt0 : ∀ i (hi : i < st0.vars.length), countVar i e ≤ st0.vars[i].remUses := by
      intro i hi
      have hi0 : i < st.vars.length := by simp [st0, initVarUses_length] at hi; exact hi
      dsimp only [st0] at hi ⊢
      rw [initVarUses_getElem e 0 st.vars i hi0]; simp
    have hstraight_done : ∀ (stF : LowerSt),
        OpsExtends st.ops stF.ops → StraightExt st.ops stF.ops →
        stF.nextLabel = st.nextLabel → st.top ≤ stF.top →
        stF.ops.size ≤ st.ops.size + 5 * fnAstSize (.body e) →
        OpsExtends st.ops stF.ops ∧ st.nextLabel ≤ stF.nextLabel ∧ st.top ≤ stF.top ∧
        LabelsBelow stF.ops stF.nextLabel ∧ NewBranchesForward st.ops.size stF.ops ∧
        (∀ pc l, st.ops.size ≤ pc → stF.ops[pc]? = some (.label l) → st.nextLabel ≤ l) ∧
        stF.ops.size ≤ st.ops.size + 5 * fnAstSize (.body e) := by
      intro stF hext hstr hnl htop hsz
      refine ⟨hext, by rw [hnl]; exact Nat.le_refl _, htop, by rw [hnl]; exact labelsBelow_of_straightExt hext hstr hlb,
        newBranchesForward_of_straightExt hstr, fun pc l hge hl => by
          have := hstr pc (.label l) hge hl; simp [isStraightOp] at this, hsz⟩
    have hexp_any : ∀ isTail,
        let st1 := (lowerExp tbl defs isTail e st0).2
        OpsExtends st.ops st1.ops ∧ StraightExt st.ops st1.ops ∧
        st1.nextLabel = st.nextLabel ∧ st.top ≤ st1.top ∧
        st1.ops.size ≤ st.ops.size + 4 * expAstSize e := by
      intro isTail
      have hs := lowerExp_struct tbl defs isTail e st0 htop0 hv0 hcnt0
      rcases heq : lowerExp tbl defs isTail e st0 with ⟨sRes, st1⟩
      rw [heq] at hs
      exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.2⟩
    cases e with
    | call f arg =>
      rw [lowerFn]; dsimp only
      obtain ⟨hext, hstr, hnl, htop, hsz⟩ := hexp_any true
      exact hstraight_done _ hext hstr hnl htop (by dsimp only [st0] at hsz; simp only [fnAstSize_body]; omega)
    | const c =>
      rw [lowerFn]; dsimp only
      obtain ⟨hext, hstr, hnl, htop, hsz⟩ := hexp_any true
      exact hstraight_done _ hext hstr hnl htop (by dsimp only [st0] at hsz; simp only [fnAstSize_body]; omega)
    | one =>
      rw [lowerFn]; dsimp only
      exact hstraight_done _ (OpsExtends.push _ _) (straightExt_push _ rfl) rfl (Nat.le_refl _)
        (by simp [LowerSt.emit, fnAstSize_body, expAstSize])
    | var _ | num _ | inj _ _ | tup _ _ | opr _ _ _ =>
      rw [lowerFn]
      · dsimp only
        obtain ⟨hext, hstr, hnl, htop, hsz⟩ := hexp_any false
        exact hstraight_done _ (hext.trans (OpsExtends.push _ _))
          (straightExt_trans (OpsExtends.push _ _) hstr (straightExt_push _ rfl))
          hnl htop (by dsimp only [st0] at hsz; simp only [LowerSt.emit, Array.size_push, fnAstSize_body]; omega)
      all_goals simp
  | .lam use body =>
    cases todo with
    | nil =>
      rw [lowerFn]
      · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
          newBranchesForward_of_straightExt (straightExt_refl _),
          fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_lam]⟩
      · simp
    | cons s restSlots =>
      cases todoTys with
      | nil =>
        rw [lowerFn]
        · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
            newBranchesForward_of_straightExt (straightExt_refl _),
            fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_lam]⟩
        · simp
      | cons _ restTys =>
        rw [lowerFn]; dsimp only
        let st1 : LowerSt := { st.emit (.pay 1) with
          vars := { use := use, slot := s, remUses := 0, seenFirst := false } :: st.vars }
        have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_lam hfs
        have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
          labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
        obtain ⟨hext, hnl, htop, hlb', hbr', hlbl, hsz⟩ :=
          lowerFn_struct tbl defs funId body restSlots restTys st1 htop0 hlb1 hfs1
        refine ⟨(OpsExtends.push _ _).trans hext, hnl, htop, hlb',
          newBranchesForward_extend hext (newBranchesForward_of_straightExt (straightExt_push _ rfl)) hbr',
          ?_, by simp only [st1, LowerSt.emit, Array.size_push, fnAstSize] at hsz ⊢; omega⟩
        intro pc l hge hl
        by_cases hlt : pc < st1.ops.size
        · rw [hext.2 pc hlt] at hl
          have := straightExt_push st.ops (op := .pay 1) rfl pc (.label l) hge hl
          simp [isStraightOp] at this
        · exact hlbl pc l (by omega) hl
  | .uni body =>
    cases todo with
    | nil =>
      rw [lowerFn]
      · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
          newBranchesForward_of_straightExt (straightExt_refl _),
          fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_uni]⟩
      · simp
    | cons _ restSlots =>
      cases todoTys with
      | nil =>
        rw [lowerFn]
        · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
            newBranchesForward_of_straightExt (straightExt_refl _),
            fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_uni]⟩
        · simp
      | cons _ restTys =>
        rw [lowerFn]; dsimp only
        let st1 := st.emit (.pay 1)
        have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_tail hfs
        have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
          labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
        obtain ⟨hext, hnl, htop, hlb', hbr', hlbl, hsz⟩ :=
          lowerFn_struct tbl defs funId body restSlots restTys st1 htop0 hlb1 hfs1
        refine ⟨(OpsExtends.push _ _).trans hext, hnl, htop, hlb',
          newBranchesForward_extend hext (newBranchesForward_of_straightExt (straightExt_push _ rfl)) hbr',
          ?_, by simp only [st1, LowerSt.emit, Array.size_push, fnAstSize] at hsz ⊢; omega⟩
        intro pc l hge hl
        by_cases hlt : pc < st1.ops.size
        · rw [hext.2 pc hlt] at hl
          have := straightExt_push st.ops (op := .pay 1) rfl pc (.label l) hge hl
          simp [isStraightOp] at this
        · exact hlbl pc l (by omega) hl
  | .get body =>
    cases todo with
    | nil =>
      rw [lowerFn]
      · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
          newBranchesForward_of_straightExt (straightExt_refl _),
          fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_get]⟩
      · simp
    | cons s restSlots =>
      cases todoTys with
      | nil =>
        rw [lowerFn]
        · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
            newBranchesForward_of_straightExt (straightExt_refl _),
            fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_get]⟩
        · simp
      | cons T restTys =>
        rw [lowerFn]; dsimp only
        let tyPair := match shapeForm tbl T with | some (.and A B) => (A, B) | _ => (.top, .top)
        let st1 := st.emit (.pay 1)
        by_cases hs0 : s == 0
        · simp only [hs0, ↓reduceIte]
          have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_tail hfs
          have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
            labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
          obtain ⟨hext, hnl, htop, hlb', hbr', hlbl, hsz⟩ :=
            lowerFn_struct tbl defs funId body restSlots (tyPair.1 :: tyPair.2 :: restTys) st1 htop0 hlb1 hfs1
          refine ⟨(OpsExtends.push _ _).trans hext, hnl, htop, hlb',
            newBranchesForward_extend hext (newBranchesForward_of_straightExt (straightExt_push _ rfl)) hbr',
            ?_, by dsimp only [tyPair] at hsz; simp only [st1, LowerSt.emit, Array.size_push, fnAstSize_get] at hsz ⊢; omega⟩
          intro pc l hge hl
          by_cases hlt : pc < st1.ops.size
          · rw [hext.2 pc hlt] at hl
            have := straightExt_push st.ops (op := .pay 1) rfl pc (.label l) hge hl
            simp [isStraightOp] at this
          · exact hlbl pc l (by omega) hl
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
          let st2 : LowerSt := { st1.emit (.get s st1.top (st1.top + 1)) with top := st1.top + 1 + 1 }
          have hfs2 : FnSlotInv st2.top (st1.top :: (st1.top + 1) :: restSlots) st2.vars := fnSlotInv_get hfs
          have hext02 : OpsExtends st.ops st2.ops := (OpsExtends.push _ _).trans (OpsExtends.push _ _)
          have hstr02 : StraightExt st.ops st2.ops :=
            straightExt_trans (OpsExtends.push _ _) (straightExt_push _ rfl) (straightExt_push _ rfl)
          have hlb2 : LabelsBelow st2.ops st2.nextLabel := labelsBelow_of_straightExt hext02 hstr02 hlb
          obtain ⟨hext, hnl, htop, hlb', hbr', hlbl, hsz⟩ :=
            lowerFn_struct tbl defs funId body (st1.top :: (st1.top + 1) :: restSlots) (tyPair.1 :: tyPair.2 :: restTys) st2
              (Nat.le_trans htop0 (Nat.le_add_right _ 2)) hlb2 hfs2
          refine ⟨hext02.trans hext, hnl, Nat.le_trans (Nat.le_add_right _ 2) htop, hlb',
            newBranchesForward_extend hext (newBranchesForward_of_straightExt hstr02) hbr', ?_,
            by dsimp only [tyPair] at hsz; simp only [st2, st1, LowerSt.emit, Array.size_push, fnAstSize_get] at hsz ⊢; omega⟩
          intro pc l hge hl
          by_cases hlt : pc < st2.ops.size
          · dsimp only [tyPair] at hext
            rw [hext.2 pc hlt] at hl
            have := hstr02 pc (.label l) hge hl; simp [isStraightOp] at this
          · exact hlbl pc l (by omega) hl
  | .mat lOpt rOpt =>
    cases todo with
    | nil =>
      rw [lowerFn]
      · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
          newBranchesForward_of_straightExt (straightExt_refl _),
          fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_mat]⟩
      · simp
    | cons s restSlots =>
      cases todoTys with
      | nil =>
        rw [lowerFn]
        · exact ⟨OpsExtends.refl _, Nat.le_refl _, Nat.le_refl _, hlb,
            newBranchesForward_of_straightExt (straightExt_refl _),
            fun pc l hge hl => by have := (Array.getElem?_eq_some_iff.mp hl).1; omega, by simp [fnAstSize_mat]⟩
        · simp
      | cons T restTys =>
        rw [lowerFn]; dsimp only
        let tyPair := match shapeForm tbl T with | some (.sum A B) => (A, B) | _ => (.top, .top)
        let elseLbl := st.nextLabel
        let stPay := st.emit (.pay 1)
        let stBranch : LowerSt := { stPay.emit (.matBranch s true elseLbl) with nextLabel := elseLbl + 1 }
        have hstBranch_sz : stBranch.ops.size = st.ops.size + 2 := by simp [stBranch, stPay, LowerSt.emit]
        have hext0B : OpsExtends st.ops stBranch.ops := (OpsExtends.push _ _).trans (OpsExtends.push _ _)
        have hstB_0 : stBranch.ops[st.ops.size]? = some (.pay 1) := by
          have := OpsExtends.push stPay.ops (.matBranch s true elseLbl)
          rw [show stBranch.ops = stPay.ops.push (.matBranch s true elseLbl) from rfl]
          rw [this.2 st.ops.size (by simp [stPay, LowerSt.emit])]
          simp [stPay, LowerSt.emit]
        have hstB_1 : stBranch.ops[st.ops.size + 1]? = some (.matBranch s true elseLbl) := by
          have hszp : st.ops.size + 1 = stPay.ops.size := by simp [stPay, LowerSt.emit]
          rw [hszp, show stBranch.ops = stPay.ops.push (.matBranch s true elseLbl) from rfl]
          rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]
        have hlbB : LabelsBelow stBranch.ops stBranch.nextLabel := by
          intro pc l hpc
          by_cases hlt : pc < st.ops.size
          · rw [hext0B.2 pc hlt] at hpc
            exact Nat.lt_succ_of_lt (hlb pc l hpc)
          · have hlt2 : pc < stBranch.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
            by_cases heq1 : pc = st.ops.size
            · subst heq1; rw [hstB_0] at hpc; nomatch hpc
            · have heq2 : pc = st.ops.size + 1 := by omega
              subst heq2; rw [hstB_1] at hpc; nomatch hpc
        have hnoLbl0B : ∀ pc l, st.ops.size ≤ pc → stBranch.ops[pc]? = some (.label l) → False := by
          intro pc l hge hpc
          have hlt2 : pc < stBranch.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
          by_cases heq1 : pc = st.ops.size
          · subst heq1; rw [hstB_0] at hpc; nomatch hpc
          · have heq2 : pc = st.ops.size + 1 := by omega
            subst heq2; rw [hstB_1] at hpc; nomatch hpc
        -- Lower left arm
        let stAfterL :=
          match lOpt with
          | none => stBranch.emit (.halt funId false 0)
          | some fl =>
            lowerFn tbl defs funId (s :: restSlots) (tyPair.1 :: restTys) fl
              (emitMatArmPeel tbl s tyPair.1 fl stBranch)
        have hL : OpsExtends stBranch.ops stAfterL.ops ∧
            stBranch.nextLabel ≤ stAfterL.nextLabel ∧
            stBranch.top ≤ stAfterL.top ∧
            LabelsBelow stAfterL.ops stAfterL.nextLabel ∧
            NewBranchesForward stBranch.ops.size stAfterL.ops ∧
            (∀ pc l, stBranch.ops.size ≤ pc → stAfterL.ops[pc]? = some (.label l) → stBranch.nextLabel ≤ l) ∧
            stAfterL.ops.size ≤ stBranch.ops.size + 1 + 5 * (match lOpt with | some fl => fnAstSize fl | none => 0) := by
          cases lOpt with
          | none =>
            exact ⟨OpsExtends.push _ _, Nat.le_refl _, Nat.le_refl _,
              labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlbB,
              newBranchesForward_of_straightExt (straightExt_push _ rfl),
              fun pc l hge hl => by have := straightExt_push stBranch.ops (op := .halt funId false 0) rfl pc (.label l) hge hl; simp [isStraightOp] at this,
              by simp [stAfterL, LowerSt.emit]⟩
          | some fl =>
            dsimp only [stAfterL]
            obtain ⟨hextP, hstrP, hnlP, htopP, hvarsP, hszP⟩ :=
              emitMatArmPeel_struct tbl s tyPair.1 fl stBranch
            let stP := emitMatArmPeel tbl s tyPair.1 fl stBranch
            have hlbP : LabelsBelow stP.ops stP.nextLabel := by
              rw [hnlP]; exact labelsBelow_of_straightExt hextP hstrP hlbB
            have hfsP : FnSlotInv stP.top (s :: restSlots) stP.vars := by
              rw [htopP, hvarsP]; exact hfs
            obtain ⟨hextL, hnlL, htopL, hlbL, hbrL, hlblL, hszL⟩ :=
              lowerFn_struct tbl defs funId fl (s :: restSlots) (tyPair.1 :: restTys) stP (by rw [htopP]; exact htop0) hlbP hfsP
            refine ⟨hextP.trans hextL, by rw [← hnlP]; exact hnlL, by rw [← htopP]; exact htopL, hlbL,
              newBranchesForward_extend hextL (newBranchesForward_of_straightExt hstrP) hbrL,
              ?_, by dsimp only [stP] at hszL; omega⟩
            intro pc l hge hl
            by_cases hlt : pc < stP.ops.size
            · rw [hextL.2 pc hlt] at hl
              have := hstrP pc (.label l) hge hl; simp [isStraightOp] at this
            · rw [← hnlP]; exact hlblL pc l (by omega) hl
        obtain ⟨hextBL, hnlBL, htopBL, hlbL, hbrL, hlblL, hszL⟩ := hL
        -- Push `.label elseLbl` at `stAtR`:
        let stAtR : LowerSt :=
          { ops := stAfterL.ops.push (.label elseLbl)
            nextLabel := stAfterL.nextLabel
            top := Nat.max stAfterL.top stBranch.top
            vars := stBranch.vars }
        have hfind_else : (stAtR.ops.findIdx? fun | .label l => l == elseLbl | _ => false) = some stAfterL.ops.size := by
          rw [Array.findIdx?_eq_some_iff_getElem]
          refine ⟨by simp [stAtR], by simp [stAtR], fun j hj => ?_⟩
          have hj_lt : j < stAfterL.ops.size := hj
          have hget : stAtR.ops[j]'(by simp [stAtR]; omega) = stAfterL.ops[j]'hj_lt := by
            simp only [stAtR]; exact Array.getElem_push_lt hj_lt
          rw [hget]
          cases hopt : stAfterL.ops[j]'hj_lt with
          | label l =>
            have hget_opt : stAfterL.ops[j]? = some (.label l) := by
              rw [Array.getElem?_eq_getElem hj_lt, hopt]
            have hlne : l ≠ elseLbl := by
              by_cases h1 : j < st.ops.size
              · rw [(hext0B.trans hextBL).2 j h1] at hget_opt
                exact Nat.ne_of_lt (hlb j l hget_opt)
              · by_cases h2 : j < stBranch.ops.size
                · rw [hextBL.2 j h2] at hget_opt
                  exact False.elim (hnoLbl0B j l (by omega) hget_opt)
                · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hlblL j l (by omega) hget_opt))
            simp [beq_eq_false_iff_ne.mpr hlne]
          | _ => simp
        have hextL_R : OpsExtends stAfterL.ops stAtR.ops := OpsExtends.push _ _
        have hlbR0 : LabelsBelow stAtR.ops stAtR.nextLabel := by
          intro pc l hpc
          by_cases hlt : pc < stAfterL.ops.size
          · rw [hextL_R.2 pc hlt] at hpc; exact hlbL pc l hpc
          · have hsz : pc < stAtR.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
            have heq : pc = stAfterL.ops.size := by simp [stAtR] at hsz; omega
            subst heq
            simp only [stAtR] at hpc
            rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq] at hpc
            injection hpc with hpc; injection hpc with hpc; subst hpc
            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnlBL
        have hbr0_R0 : NewBranchesForward st.ops.size stAtR.ops := by
          intro pc op hge hpc
          by_cases hltB : pc < stBranch.ops.size
          · rw [(hextBL.trans hextL_R).2 pc hltB] at hpc
            by_cases heq1 : pc = st.ops.size
            · subst heq1; rw [hstB_0] at hpc; injection hpc with hpc; subst hpc; trivial
            · have heq2 : pc = st.ops.size + 1 := by omega
              subst heq2; rw [hstB_1] at hpc; injection hpc with hpc; subst hpc
              have := hextBL.1
              exact ⟨stAfterL.ops.size, hfind_else, by omega, by simp [stAtR]⟩
          · by_cases hltL : pc < stAfterL.ops.size
            · rw [hextL_R.2 pc hltL] at hpc
              have hbr := hbrL pc op (by omega) hpc
              cases op <;> try trivial
              all_goals
                obtain ⟨lp, hlp, hgt, hlplt⟩ := hbr
                exact ⟨lp, hextL_R.findIdx?_some hlp, hgt, Nat.lt_of_lt_of_le hlplt hextL_R.1⟩
            · have hsz : pc < stAtR.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
              have heq : pc = stAfterL.ops.size := by simp [stAtR] at hsz; omega
              subst heq
              simp only [stAtR] at hpc
              rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq] at hpc
              injection hpc with hpc; subst hpc; trivial
        -- Lower right arm
        have hfsR0 : FnSlotInv stAtR.top (s :: restSlots) stAtR.vars :=
          fnSlotInv_mono hfs (Nat.le_max_right _ _)
        have htopR0 : 1 ≤ stAtR.top := Nat.le_trans htop0 (Nat.le_max_right _ _)
        let stAfterR :=
          match rOpt with
          | none => stAtR.emit (.halt funId true 0)
          | some fr =>
            lowerFn tbl defs funId (s :: restSlots) (tyPair.2 :: restTys) fr
              (emitMatArmPeel tbl s tyPair.2 fr stAtR)
        have hR : OpsExtends stAtR.ops stAfterR.ops ∧
            stAtR.nextLabel ≤ stAfterR.nextLabel ∧
            stAtR.top ≤ stAfterR.top ∧
            LabelsBelow stAfterR.ops stAfterR.nextLabel ∧
            NewBranchesForward stAtR.ops.size stAfterR.ops ∧
            (∀ pc l, stAtR.ops.size ≤ pc → stAfterR.ops[pc]? = some (.label l) → stAtR.nextLabel ≤ l) ∧
            stAfterR.ops.size ≤ stAtR.ops.size + 1 + 5 * (match rOpt with | some fr => fnAstSize fr | none => 0) := by
          cases rOpt with
          | none =>
            exact ⟨OpsExtends.push _ _, Nat.le_refl _, Nat.le_refl _,
              labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlbR0,
              newBranchesForward_of_straightExt (straightExt_push _ rfl),
              fun pc l hge hl => by have := straightExt_push stAtR.ops (op := .halt funId true 0) rfl pc (.label l) hge hl; simp [isStraightOp] at this,
              by simp [stAfterR, LowerSt.emit]⟩
          | some fr =>
            dsimp only [stAfterR]
            obtain ⟨hextP, hstrP, hnlP, htopP, hvarsP, hszP⟩ :=
              emitMatArmPeel_struct tbl s tyPair.2 fr stAtR
            let stP := emitMatArmPeel tbl s tyPair.2 fr stAtR
            have hlbP : LabelsBelow stP.ops stP.nextLabel := by
              rw [hnlP]; exact labelsBelow_of_straightExt hextP hstrP hlbR0
            have hfsP : FnSlotInv stP.top (s :: restSlots) stP.vars := by
              rw [htopP, hvarsP]; exact hfsR0
            obtain ⟨hextR, hnlR, htopR, hlbR, hbrR, hlblR, hszR⟩ :=
              lowerFn_struct tbl defs funId fr (s :: restSlots) (tyPair.2 :: restTys) stP (by rw [htopP]; exact htopR0) hlbP hfsP
            refine ⟨hextP.trans hextR, by rw [← hnlP]; exact hnlR, by rw [← htopP]; exact htopR, hlbR,
              newBranchesForward_extend hextR (newBranchesForward_of_straightExt hstrP) hbrR,
              ?_, by dsimp only [stP] at hszR; omega⟩
            intro pc l hge hl
            by_cases hlt : pc < stP.ops.size
            · rw [hextR.2 pc hlt] at hl
              have := hstrP pc (.label l) hge hl; simp [isStraightOp] at this
            · rw [← hnlP]; exact hlblR pc l (by omega) hl
        obtain ⟨hextRR, hnlRR, htopRR, hlbR, hbrR, hlblR, hszR⟩ := hR
        have hextAll : OpsExtends st.ops stAfterR.ops := ((hext0B.trans hextBL).trans hextL_R).trans hextRR
        refine ⟨hextAll, Nat.le_trans (Nat.le_succ _) (Nat.le_trans hnlBL hnlRR),
          Nat.le_trans (Nat.le_max_right stAfterL.top stBranch.top) htopRR,
          hlbR, newBranchesForward_extend hextRR hbr0_R0 hbrR, ?_,
          by change stAfterR.ops.size ≤ _; simp only [stAtR, Array.size_push] at hszR; simp only [fnAstSize_mat]; cases lOpt <;> cases rOpt <;> (simp only [] at hszL hszR ⊢; omega)⟩
        intro pc l hge hl
        by_cases h1 : pc < stBranch.ops.size
        · rw [(hextBL.trans (hextL_R.trans hextRR)).2 pc h1] at hl
          exact False.elim (hnoLbl0B pc l hge hl)
        · by_cases h2 : pc < stAfterL.ops.size
          · rw [(hextL_R.trans hextRR).2 pc h2] at hl
            exact Nat.le_trans (Nat.le_succ _) (hlblL pc l (by omega) hl)
          · by_cases h3 : pc < stAtR.ops.size
            · rw [hextRR.2 pc h3] at hl
              have heq : pc = stAfterL.ops.size := by simp [stAtR] at h3; omega
              subst heq
              simp only [stAtR] at hl
              rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq] at hl
              injection hl with hl; injection hl with hl; subst hl; exact Nat.le_refl _
            · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans hnlBL (hlblR pc l (by omega) hl))
termination_by fnAstSize fn
decreasing_by
  all_goals
    simp only [fnAstSize_lam, fnAstSize_uni, fnAstSize_get, fnAstSize_mat]
    omega

private theorem spineInitTodoFrom_inv (k : Nat) :
    ∀ j, j ≤ k →
      (∀ i (hi : i < (spineInitTodoFrom j k).length), (spineInitTodoFrom j k)[i] = 0 ∨
        (2 * j + 1 ≤ (spineInitTodoFrom j k)[i] ∧ (spineInitTodoFrom j k)[i] < 2 * k + 2)) ∧
      (∀ a b (ha : a < (spineInitTodoFrom j k).length) (hb : b < (spineInitTodoFrom j k).length),
        a ≠ b → (spineInitTodoFrom j k)[a] ≠ 0 → (spineInitTodoFrom j k)[a] ≠ (spineInitTodoFrom j k)[b]) := by
  intro j
  induction hdiff : k - j generalizing j with
  | zero =>
    intro hle
    have heq : j = k := by omega
    subst heq
    rw [spineInitTodoFrom]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    refine ⟨fun i hi => ?_, fun a b ha hb hab _ => by simp at ha hb; omega⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; right; simp only [List.getElem_cons_zero]
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | succ d ih =>
    intro hle
    have hlt : j < k := by omega
    rw [spineInitTodoFrom]
    simp only [hlt, ↓reduceIte]
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega) (by omega)
    refine ⟨fun i hi => ?_, fun a b ha hb hab hnz => ?_⟩
    · cases i with
      | zero => left; rfl
      | succ i' =>
        cases i' with
        | zero => right; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; exact ⟨by change 2 * j + 1 ≤ 2 * j + 2; omega, by change 2 * j + 2 < 2 * k + 2; omega⟩
        | succ i'' =>
          have hi'' : i'' < (spineInitTodoFrom (j + 1) k).length := by simp at hi; omega
          simp only [List.getElem_cons_succ]
          rcases h1 i'' hi'' with h0 | ⟨hlo, hhi⟩
          · left; exact h0
          · right; exact ⟨Nat.le_trans (by omega : 2 * j + 1 ≤ 2 * (j + 1) + 1) hlo, hhi⟩
    · cases a with
      | zero => exact absurd rfl hnz
      | succ a' =>
        cases a' with
        | zero =>
          cases b with
          | zero => simp
          | succ b' =>
            cases b' with
            | zero => exact absurd rfl hab
            | succ b'' =>
              have hb'' : b'' < (spineInitTodoFrom (j + 1) k).length := by simp at hb; omega
              simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              rcases h1 b'' hb'' with h0 | ⟨hlo, _⟩
              · rw [h0]; exact Nat.succ_ne_zero _
              · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by omega : 2 * j + 2 < 2 * (j + 1) + 1) hlo)
        | succ a'' =>
          have ha'' : a'' < (spineInitTodoFrom (j + 1) k).length := by simp at ha; omega
          cases b with
          | zero => exact hnz
          | succ b' =>
            cases b' with
            | zero =>
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnz ⊢
              rcases h1 a'' ha'' with h0 | ⟨hlo, _⟩
              · exact absurd h0 hnz
              · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by omega : 2 * j + 2 < 2 * (j + 1) + 1) hlo)
            | succ b'' =>
              have hb'' : b'' < (spineInitTodoFrom (j + 1) k).length := by simp at hb; omega
              exact h2 a'' b'' ha'' hb'' (by omega) hnz

private theorem spineInitTodo_fnSlotInv (k : Nat) : FnSlotInv (2 * k + 2) (spineInitTodo k) [] := by
  obtain ⟨h1, h2⟩ := spineInitTodoFrom_inv k 0 (Nat.zero_le _)
  refine ⟨fun i hi => ?_, h2, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  rcases h1 i hi with h0 | ⟨_, hhi⟩
  · unfold spineInitTodo; rw [h0]; exact Nat.zero_lt_succ _
  · exact hhi

/-- Structural summary of `lowerDefCore`: boxed entry ops, `ForwardOnlyFun`, and linear size bound! -/
theorem lowerDefCore_struct (tbl : TyTable) (defs : Array Def) (funId : Nat) (d : Def) :
    let f := lowerDefCore tbl defs funId d
    ForwardOnlyFun f ∧
    f.ops.size ≤ 6 * defAstSize d ∧
    (∀ j, j < f.unboxedOpIdx → f.ops[j]? = some (.get (2 * j + 1) (2 * j + 2) (2 * j + 3))) := by
  unfold lowerDefCore
  cases harg : d.arg with
  | none =>
    dsimp only
    let st0 : LowerSt := { ops := #[], nextLabel := 0, top := 1, vars := [] }
    have hlb0 : LabelsBelow st0.ops st0.nextLabel := fun pc _ h => by simp [st0] at h
    have hfs0 : FnSlotInv st0.top [] st0.vars :=
      ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
       fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
       fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    obtain ⟨_, _, _, _, hbr, _, hsz⟩ := lowerFn_struct tbl defs funId d.tree [] [] st0 (Nat.le_refl _) hlb0 hfs0
    refine ⟨fun pc op hop => hbr pc op (Nat.zero_le _) hop,
      by simp only [st0, Array.size_empty, Nat.zero_add, defAstSize] at hsz ⊢; omega,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | some A =>
    dsimp only
    let k := rightSpineDepth tbl d
    let st0 : LowerSt := { ops := boxedEntryOps k, nextLabel := 0, top := 2 * k + 2, vars := [] }
    have hlb0 : LabelsBelow st0.ops st0.nextLabel := labelsBelow_boxedEntryOps k
    obtain ⟨hext, _, _, _, hbr, _, hsz⟩ :=
      lowerFn_struct tbl defs funId d.tree (spineInitTodo k) [A] st0
        (by change 1 ≤ 2 * k + 2; omega) hlb0 (spineInitTodo_fnSlotInv k)
    have hk_le : k ≤ defAstSize d := rightSpineDepth_le_defAstSize tbl d
    refine ⟨?_, ?_, ?_⟩
    · intro pc op hop
      by_cases hlt : pc < k
      · rw [hext.2 pc (by simp [st0, hlt])] at hop
        have hget := boxedEntryOps_getElem k pc hlt
        dsimp only [st0] at hop
        rw [Array.getElem?_eq_getElem (by rw [boxedEntryOps_size]; exact hlt), hget] at hop
        injection hop with hop; subst hop; trivial
      · exact hbr pc op (by simp [st0]; omega) hop
    · have hsz' : (lowerFn tbl defs funId (spineInitTodo k) [A] d.tree st0).ops.size ≤ k + 5 * fnAstSize d.tree := by
        simpa [st0, boxedEntryOps_size] using hsz
      change (lowerFn tbl defs funId (spineInitTodo k) [A] d.tree st0).ops.size ≤ 6 * defAstSize d
      simp only [defAstSize] at hk_le ⊢
      omega
    · intro j hj
      change j < k at hj
      rw [hext.2 j (by simp [st0, hj])]
      dsimp only [st0]
      rw [Array.getElem?_eq_getElem (by rw [boxedEntryOps_size]; exact hj), boxedEntryOps_getElem k j hj]

theorem lowerFileCore_forwardOnly (tbl : TyTable) (defs : Array Def) :
    ForwardOnlyFile (lowerFileCore tbl defs) := by
  intro fi f hf
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  simp only [lowerFileCore, Array.size_ofFn] at hlt ⊢
  simp only [Array.getElem_ofFn]
  exact (lowerDefCore_struct tbl defs fi defs[fi]).1

theorem lowerFile_forwardOnly (tbl : TyTable) (defs : Array Def) :
    ForwardOnlyFile (lowerFile tbl defs) :=
  (fuseCmpBranchFile_refines (cfg := FarConfig.default) (lowerFileCore_forwardOnly tbl defs)).1

/-- Helper: folding `f` bounded by `c * g` over matching lists preserves the linear bound. -/
private theorem foldl_add_le_mul {α β : Type} (f : α → Nat) (g : β → Nat) (c : Nat) :
    ∀ (xs : List α) (ys : List β) (acc1 acc2 : Nat) (hlen : xs.length = ys.length),
      (∀ i (hi : i < xs.length), f xs[i] ≤ c * g (ys[i]'(hlen ▸ hi))) →
      acc1 ≤ c * acc2 →
      xs.foldl (fun a x => a + f x) acc1 ≤ c * ys.foldl (fun a y => a + g y) acc2
  | [], [], acc1, acc2, _, _, hacc => hacc
  | x :: xs, y :: ys, acc1, acc2, hlen, hpt, hacc => by
    have h0 := hpt 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    apply foldl_add_le_mul f g c xs ys (acc1 + f x) (acc2 + g y) (by simp at hlen; omega)
    · intro i hi
      exact hpt (i + 1) (by simp; omega)
    · rw [Nat.mul_add]; omega

/-- **Core Code-Size Theorem (Gap 26 at IR layer — `lowerFile_ops_linear`):**
Total emitted IR instructions across every function in `lowerFile tbl defs` (with both D6 spine
unboxing and `CmpBranch` fusion enabled) is strictly linear (`≤ 6 * defsAstSize defs`) in the
total AST size! -/
theorem lowerFile_ops_linear (tbl : TyTable) (defs : Array Def) :
    ((lowerFile tbl defs).funs.foldl (fun acc f => acc + f.ops.size) 0) ≤ 6 * defsAstSize defs := by
  unfold lowerFile fuseCmpBranchFile lowerFileCore defsAstSize
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  refine foldl_add_le_mul (fun f : IrFun => f.ops.size) defAstSize 6 _ _ 0 0 (by simp) ?_ (by simp)
  intro i hi
  simp only [Array.length_toList, Array.size_map, Array.size_ofFn] at hi
  simp only [Array.getElem_toList, Array.getElem_map, Array.getElem_ofFn]
  exact Nat.le_trans (tryFuseCmpBranch_size_le _) (lowerDefCore_struct tbl defs i defs[i]).2.1

/-! ## 6. Full Compiler Soundness (`evalIr_lowerFile_eq_evalDefFromFar`) -/

/-! ### 6A. Transition-Counted Execution Reachability, Potential, and Spine-Read Algebra -/

/-- `IrReachesPc` augmented with exact `irTransCount` composition so top-level simulation directly
yields both exact `evalIrSteps` equality and the exact cross-function transition count for
`forwardOnly_terminates_within_trans`. -/
def IrExecPc (cfg : FarConfig) (file : IrFile)
    (funIdx pcStart pcEnd : Nat) (σStart : SlotEnv) (estStart : EvalState)
    (k trans : Nat) (res : Sum (SlotEnv × EvalState) (RawOutcome × EvalState)) : Prop :=
  ∀ (fuel : Nat) (extraFrames : List IrFrame),
    k ≤ fuel →
    match res with
    | .inl (σEnd, estEnd) =>
      evalIrSteps cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart extraFrames) =
        evalIrSteps cfg file (fuel - k) funIdx pcEnd σEnd (IrState.ofEvalState estEnd extraFrames) ∧
      irTransCount cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart extraFrames) =
        trans + irTransCount cfg file (fuel - k) funIdx pcEnd σEnd (IrState.ofEvalState estEnd extraFrames)
    | .inr (out, estEnd) =>
      ∃ fr',
        evalIrSteps cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart extraFrames) =
          (out, IrState.ofEvalState estEnd fr') ∧
        irTransCount cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart extraFrames) = trans

/-- Function-level reachability with exact `irTransCount`: when returning `.val pv` to a nonempty
caller stack `caller :: rest`, the `.ret`/`.retOne` itself contributes `+1` cross-function
transition (and `0` when halting at top-level `[]`). -/
def IrExecRet (cfg : FarConfig) (file : IrFile)
    (funIdx pcStart : Nat) (σStart : SlotEnv) (estStart : EvalState)
    (k trans : Nat) (out : RawOutcome) (estEnd : EvalState) : Prop :=
  ∀ (fuel : Nat) (extraFrames : List IrFrame),
    k ≤ fuel →
    match out with
    | .val pv =>
      match extraFrames with
      | [] =>
        evalIrSteps cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart []) =
          (.val pv, IrState.ofEvalState estEnd []) ∧
        irTransCount cfg file fuel funIdx pcStart σStart (IrState.ofEvalState estStart []) = trans
      | caller :: rest =>
        evalIrSteps cfg file fuel funIdx pcStart σStart
            (IrState.ofEvalState estStart (caller :: rest)) =
          evalIrSteps cfg file (fuel - k) caller.funIdx caller.pc
            (caller.slots.set caller.retSlot pv)
            (IrState.ofEvalState { estEnd with stackDepth := caller.savedDepth } rest) ∧
        irTransCount cfg file fuel funIdx pcStart σStart
            (IrState.ofEvalState estStart (caller :: rest)) =
          (trans + 1) + irTransCount cfg file (fuel - k) caller.funIdx caller.pc
            (caller.slots.set caller.retSlot pv)
            (IrState.ofEvalState { estEnd with stackDepth := caller.savedDepth } rest)
    | _ =>
      ∃ fr',
        evalIrSteps cfg file fuel funIdx pcStart σStart
            (IrState.ofEvalState estStart extraFrames) =
          (out, IrState.ofEvalState estEnd fr') ∧
        irTransCount cfg file fuel funIdx pcStart σStart
            (IrState.ofEvalState estStart extraFrames) = trans

/-- Cross-function indicator of an instruction at `(funIdx, pc)` matching `irTransCount`. -/
def opTransCost (file : IrFile) (funIdx pc : Nat) : Nat :=
  match file.funs[funIdx]? with
  | some f =>
    match f.ops[pc]? with
    | some (.call ..) | some (.tailCall ..) | some (.ret ..) | some (.retOne ..) => 1
    | _ => 0
  | none => 0

private theorem IrExecPc.refl (cfg : FarConfig) (file : IrFile)
    (funIdx pc : Nat) (σ : SlotEnv) (est : EvalState) :
    IrExecPc cfg file funIdx pc pc σ est 0 0 (.inl (σ, est)) := by
  intro fuel extraFrames _; simp

private theorem IrExecPc.of_step {cfg : FarConfig} {file : IrFile}
    {funIdx pc pc' : Nat} {σ σ' : SlotEnv} {est est' : EvalState}
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .cont funIdx pc' σ' (IrState.ofEvalState est' extraFrames))
    (hcost : opTransCost file funIdx pc = 0) :
    IrExecPc cfg file funIdx pc pc' σ est 1 0 (.inl (σ', est')) := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    cases hf : file.funs[funIdx]? with
    | none => simp [evalIrSteps, irTransCount, hstep extraFrames, hf]
    | some fn =>
      cases hop : fn.ops[pc]? with
      | none => simp [evalIrSteps, irTransCount, hstep extraFrames, hf, hop]
      | some op =>
        simp only [opTransCost, hf, hop] at hcost
        cases op <;> simp_all [evalIrSteps, irTransCount, hstep extraFrames]

private theorem IrExecPc.of_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc pcEnd : Nat} {σ : SlotEnv} {est est' : EvalState} {out : RawOutcome}
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .halt out (IrState.ofEvalState est' extraFrames)) :
    IrExecPc cfg file funIdx pc pcEnd σ est 1 0 (.inr (out, est')) := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    exact ⟨extraFrames, by simp [evalIrSteps, irTransCount, hstep extraFrames]⟩

private theorem IrExecPc.trans {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 pc2 : Nat} {σ0 σ1 : SlotEnv} {est0 est1 : EvalState}
    {k1 t1 k2 t2 : Nat} {res2 : Sum (SlotEnv × EvalState) (RawOutcome × EvalState)}
    (h1 : IrExecPc cfg file funIdx pc0 pc1 σ0 est0 k1 t1 (.inl (σ1, est1)))
    (h2 : IrExecPc cfg file funIdx pc1 pc2 σ1 est1 k2 t2 res2) :
    IrExecPc cfg file funIdx pc0 pc2 σ0 est0 (k1 + k2) (t1 + t2) res2 := by
  intro fuel extraFrames hle
  obtain ⟨h1e, h1t⟩ := h1 fuel extraFrames (by omega)
  have h2' := h2 (fuel - k1) extraFrames (by omega)
  cases res2 with
  | inl p =>
    rcases p with ⟨σ2, est2⟩
    obtain ⟨h2e, h2t⟩ := h2'
    exact ⟨by rw [h1e, h2e, Nat.sub_sub], by rw [h1t, h2t, Nat.sub_sub, Nat.add_assoc]⟩
  | inr p =>
    rcases p with ⟨out, est2⟩
    obtain ⟨fr', h2e, h2t⟩ := h2'
    exact ⟨fr', h1e.trans h2e, by rw [h1t, h2t]⟩

private theorem IrExecPc.weaken_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 pc2 : Nat} {σ0 : SlotEnv} {est0 est1 : EvalState}
    {k1 t1 : Nat} {out : RawOutcome}
    (h1 : IrExecPc cfg file funIdx pc0 pc1 σ0 est0 k1 t1 (.inr (out, est1))) :
    IrExecPc cfg file funIdx pc0 pc2 σ0 est0 k1 t1 (.inr (out, est1)) :=
  fun fuel extraFrames hle => h1 fuel extraFrames hle

private theorem IrExecPc.transReturn {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 : Nat} {σ0 σ1 : SlotEnv} {est0 est1 est2 : EvalState}
    {k1 t1 k2 t2 : Nat} {out : RawOutcome}
    (h1 : IrExecPc cfg file funIdx pc0 pc1 σ0 est0 k1 t1 (.inl (σ1, est1)))
    (h2 : IrExecRet cfg file funIdx pc1 σ1 est1 k2 t2 out est2) :
    IrExecRet cfg file funIdx pc0 σ0 est0 (k1 + k2) (t1 + t2) out est2 := by
  intro fuel extraFrames hle
  obtain ⟨h1e, h1t⟩ := h1 fuel extraFrames (by omega)
  have h2' := h2 (fuel - k1) extraFrames (by omega)
  cases out with
  | val pv =>
    cases extraFrames with
    | nil =>
      obtain ⟨h2e, h2t⟩ := h2'
      exact ⟨h1e.trans h2e, by rw [h1t, h2t]⟩
    | cons caller rest =>
      obtain ⟨h2e, h2t⟩ := h2'
      exact ⟨by rw [h1e, h2e, Nat.sub_sub], by rw [h1t, h2t, Nat.sub_sub]; omega⟩
  | noArm | outOfWork | typeErr | fuelExhausted =>
    obtain ⟨fr', h2e, h2t⟩ := h2'
    exact ⟨fr', h1e.trans h2e, by rw [h1t, h2t]⟩

private theorem IrExecPc.toReturn_of_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc0 pc1 : Nat} {σ0 : SlotEnv} {est0 est1 : EvalState}
    {k1 t1 : Nat} {out : RawOutcome} (hnotVal : ∀ pv, out ≠ .val pv)
    (h1 : IrExecPc cfg file funIdx pc0 pc1 σ0 est0 k1 t1 (.inr (out, est1))) :
    IrExecRet cfg file funIdx pc0 σ0 est0 k1 t1 out est1 := by
  intro fuel extraFrames hle
  cases out with
  | val pv => exact absurd rfl (hnotVal pv)
  | noArm | outOfWork | typeErr | fuelExhausted => exact h1 fuel extraFrames hle

private theorem IrExecRet.of_step {cfg : FarConfig} {file : IrFile}
    {funIdx funIdx' pc pc' : Nat} {σ σ' : SlotEnv} {est est' estEnd : EvalState}
    {k t c : Nat} {out : RawOutcome}
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .cont funIdx' pc' σ' (IrState.ofEvalState est' extraFrames))
    (hcost : opTransCost file funIdx pc = c)
    (hnext : IrExecRet cfg file funIdx' pc' σ' est' k t out estEnd) :
    IrExecRet cfg file funIdx pc σ est (k + 1) (c + t) out estEnd := by
  subst hcost
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    have hir_step : ∀ fr,
        irTransCount cfg file (f + 1) funIdx pc σ (IrState.ofEvalState est fr) =
          opTransCost file funIdx pc +
            irTransCount cfg file f funIdx' pc' σ' (IrState.ofEvalState est' fr) := by
      intro fr
      cases hf : file.funs[funIdx]? with
      | none => simp [irTransCount, opTransCost, hstep fr, hf]
      | some fn =>
        cases hop : fn.ops[pc]? with
        | none => simp [irTransCount, opTransCost, hstep fr, hf, hop]
        | some op =>
          cases op <;> simp [irTransCount, opTransCost, hstep fr, hf, hop]
    have hn := hnext f extraFrames (by omega)
    cases out with
    | val pv =>
      cases extraFrames with
      | nil =>
        obtain ⟨hne, hnt⟩ := hn
        exact ⟨by simp only [evalIrSteps, hstep []]; exact hne, by rw [hir_step [], hnt]⟩
      | cons caller rest =>
        obtain ⟨hne, hnt⟩ := hn
        refine ⟨by simp only [evalIrSteps, hstep (caller :: rest), Nat.succ_sub_succ_eq_sub]; exact hne, ?_⟩
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [hir_step (caller :: rest), hnt]
        omega
    | noArm | outOfWork | typeErr | fuelExhausted =>
      obtain ⟨fr', hne, hnt⟩ := hn
      exact ⟨fr', by simp only [evalIrSteps, hstep extraFrames]; exact hne, by rw [hir_step extraFrames, hnt]⟩

private theorem IrExecRet.of_halt {cfg : FarConfig} {file : IrFile}
    {funIdx pc : Nat} {σ : SlotEnv} {est est' : EvalState} {out : RawOutcome}
    (hnotVal : ∀ pv, out ≠ .val pv)
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx pc σ (IrState.ofEvalState est extraFrames) =
        .halt out (IrState.ofEvalState est' extraFrames)) :
    IrExecRet cfg file funIdx pc σ est 1 0 out est' := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ f =>
    cases out with
    | val pv => exact absurd rfl (hnotVal pv)
    | noArm | outOfWork | typeErr | fuelExhausted =>
      exact ⟨extraFrames, by simp [evalIrSteps, irTransCount, hstep extraFrames]⟩

private theorem IrExecRet.of_ret {cfg : FarConfig} {file : IrFile}
    {funIdx pc : Nat} {f : IrFun} {slot : Slot} {σ : SlotEnv} {est : EvalState} {pv : State.PVal}
    (hf : file.funs[funIdx]? = some f)
    (hop : f.ops[pc]? = some (.ret slot 0))
    (hval : σ slot = some pv) :
    IrExecRet cfg file funIdx pc σ est 1 0 (.val pv) est := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ fr =>
    have hcw0 : chargeWorkIr file.funs.size 0 (IrState.ofEvalState est extraFrames) =
        some (IrState.ofEvalState est extraFrames) := by
      cases est; unfold chargeWorkIr chargeWork IrState.toEvalState IrState.withEvalState IrState.ofEvalState; simp
    cases extraFrames with
    | nil =>
      simp only [evalIrSteps, irTransCount, stepIr, hf, hop, hval, hcw0, returnVal]
      exact ⟨rfl, rfl⟩
    | cons caller rest =>
      simp only [evalIrSteps, irTransCount, stepIr, hf, hop, hval, hcw0, returnVal,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_add]
      exact ⟨rfl, rfl⟩

private theorem IrExecRet.of_retOne {cfg : FarConfig} {file : IrFile}
    {funIdx pc : Nat} {f : IrFun} {σ : SlotEnv} {est : EvalState}
    (hf : file.funs[funIdx]? = some f)
    (hop : f.ops[pc]? = some (.retOne [] 0)) :
    IrExecRet cfg file funIdx pc σ est 1 0 (.val .one) est := by
  intro fuel extraFrames hle
  cases fuel with
  | zero => omega
  | succ fr =>
    have hcw0 : chargeWorkIr file.funs.size 0 (IrState.ofEvalState est extraFrames) =
        some (IrState.ofEvalState est extraFrames) := by
      cases est; unfold chargeWorkIr chargeWork IrState.toEvalState IrState.withEvalState IrState.ofEvalState; simp
    cases extraFrames with
    | nil =>
      simp only [evalIrSteps, irTransCount, stepIr, hf, hop, hcw0, allocSigns, returnVal]
      exact ⟨rfl, rfl⟩
    | cons caller rest =>
      simp only [evalIrSteps, irTransCount, stepIr, hf, hop, hcw0, allocSigns, returnVal,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_add]
      exact ⟨rfl, rfl⟩

private theorem IrExecPc.of_call {cfg : FarConfig} {file : IrFile}
    {funIdx pc calleeIdx up arity retSlot kCallee tCallee : Nat} {unboxed : Bool}
    {f callee : IrFun} {σ : SlotEnv} {est estEnd : EvalState} {out : RawOutcome}
    (hf : file.funs[funIdx]? = some f)
    (hop : f.ops[pc]? = some (.call (.localFun calleeIdx unboxed) up arity retSlot))
    (hcal : file.funs[calleeIdx]? = some callee)
    (hrun :
      let newDepth := est.stackDepth + 1
      let estCall := { est with stackDepth := newDepth, peakStack := Nat.max est.peakStack newDepth }
      let entryPc := if unboxed then callee.unboxedOpIdx else 0
      IrExecRet cfg file calleeIdx entryPc (σ.sliceArgs up arity) estCall kCallee tCallee out estEnd) :
    match out with
    | .val pv =>
      IrExecPc cfg file funIdx pc (pc + 1) σ est (kCallee + 1) (tCallee + 2)
        (.inl (σ.set retSlot pv, { estEnd with stackDepth := est.stackDepth }))
    | _ =>
      IrExecPc cfg file funIdx pc (pc + 1) σ est (kCallee + 1) (tCallee + 1) (.inr (out, estEnd)) := by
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
      obtain ⟨hce, hct⟩ := hrun fFuel (caller :: extraFrames) (by omega)
      refine ⟨by simp only [evalIrSteps, hstep, Nat.succ_sub_succ_eq_sub]; exact hce, ?_⟩
      simp only [irTransCount, hstep, hf, hop, Nat.succ_sub_succ_eq_sub]
      rw [hct]; dsimp only [caller]; omega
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
      obtain ⟨fr', hce, hct⟩ := hrun fFuel (caller :: extraFrames) (by omega)
      refine ⟨fr', by simp only [evalIrSteps, hstep]; exact hce, ?_⟩
      simp only [irTransCount, hstep, hf, hop]
      rw [hct]; omega

private theorem IrExecPc.of_execMoves {cfg : FarConfig} {file : IrFile} {funIdx pc0 : Nat} {f : IrFun}
    (hf : file.funs[funIdx]? = some f)
    {ops : Array IrOp} {σ0 : SlotEnv} (est : EvalState)
    (hslice : ∀ i (hi : i < ops.size), f.ops[pc0 + i]? = some ops[i])
    (hdef : MovesDefined ops σ0) :
    IrExecPc cfg file funIdx pc0 (pc0 + ops.size) σ0 est ops.size 0
      (.inl (execMoves ops σ0, est)) := by
  have haux : ∀ k (hk : k ≤ ops.size),
      IrExecPc cfg file funIdx pc0 (pc0 + k) σ0 est k 0
        (.inl (execMoves (ops.extract 0 k) σ0, est)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have he : ops.extract 0 0 = #[] := by apply Array.ext <;> simp
      simpa [he] using IrExecPc.refl cfg file funIdx pc0 σ0 est
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      obtain ⟨dst, src, hop_eq, hpop⟩ := hdef m (by omega)
      cases hval : execMoves (ops.extract 0 m) σ0 src with
      | none => simp [hval] at hpop
      | some pv =>
        have hop_m : f.ops[pc0 + m]? = some (.mov dst src) := by
          have := hslice m (by omega); rw [hop_eq] at this; exact this
        have hstep : IrExecPc cfg file funIdx (pc0 + m) (pc0 + (m + 1))
            (execMoves (ops.extract 0 m) σ0) est 1 0
            (.inl ((execMoves (ops.extract 0 m) σ0).set dst pv, est)) := by
          apply IrExecPc.of_step
          · intro extraFrames; simp [stepIr, hf, hop_m, hval, Nat.add_assoc]
          · simp [opTransCost, hf, hop_m]
        have hEqEnv : (execMoves (ops.extract 0 m) σ0).set dst pv =
            execMoves (ops.extract 0 (m + 1)) σ0 := by
          have hex : ops.extract 0 (m + 1) = (ops.extract 0 m).push ops[m] := by
            apply Array.ext
            · simp
            · intro j h1 h2
              rw [Array.getElem_extract]
              by_cases hji : j < m
              · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_extract]
              · have hjeq : j = m := by simp at h1; omega
                subst hjeq
                simp only [Nat.zero_add]
                have hpe : ((ops.extract 0 j).push ops[j])[j]'(by simp; omega) = ops[j] := by simp
                exact hpe.symm
          rw [hex, execMoves_push, hop_eq]
          funext s
          by_cases hsd : s = dst
          · subst hsd; simp [SlotEnv.set, execMovOp, hval]
          · simp [SlotEnv.set, execMovOp, hsd]
        rw [hEqEnv] at hstep
        simpa using h1.trans hstep
  have hfull : ops.extract 0 ops.size = ops := by
    apply Array.ext
    · simp
    · intro j h1 h2; simp
  simpa [hfull] using haux ops.size (Nat.le_refl _)

/-- Transition-count potential function bounding `irTransCount` from `EvalState`. -/
def transPot (D : Nat) (st : EvalState) : Nat :=
  2 * ((D + 2) * st.workLeft + st.constFuel)

private theorem transPot_chargeWork {D w : Nat} {st st' : EvalState}
    (hw : 0 < w) (hcw : chargeWork D w st = some st') :
    st'.constFuel ≤ D ∧ transPot D st' + 4 ≤ transPot D st := by
  unfold chargeWork at hcw
  split at hcw
  · injection hcw with hcw; subst hcw
    simp only [transPot]
    have hmul : (D + 2) * (st.workLeft - w) + (D + 2) * w = (D + 2) * st.workLeft := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hwge : D + 2 ≤ (D + 2) * w := Nat.le_mul_of_pos_right _ hw
    exact ⟨Nat.le_refl _, by omega⟩
  · nomatch hcw

private theorem transPot_chargeCellRead {cfg : FarConfig} {D : Nat} {orig : State.Origin}
    {st st' : EvalState} (hcf : st.constFuel ≤ D) (hcr : chargeCellRead cfg D orig st = some st') :
    st'.constFuel ≤ D ∧ transPot D st' ≤ transPot D st := by
  cases orig with
  | kept =>
    simp only [chargeCellRead, chargeWork] at hcr
    split at hcr
    · injection hcr with hcr; subst hcr
      by_cases hk : cfg.keptReadWork > 0
      · simp only [hk, ↓reduceIte, transPot]
        have hmul : (D + 2) * (st.workLeft - cfg.keptReadWork) + (D + 2) * cfg.keptReadWork = (D + 2) * st.workLeft := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hwge : D + 2 ≤ (D + 2) * cfg.keptReadWork := Nat.le_mul_of_pos_right _ hk
        exact ⟨Nat.le_refl _, by omega⟩
      · have hk0 : cfg.keptReadWork = 0 := by omega
        simp only [hk0, Nat.sub_zero, Nat.lt_irrefl, ↓reduceIte, transPot]
        exact ⟨hcf, Nat.le_refl _⟩
    · nomatch hcr
  | fresh cid =>
    simp only [chargeCellRead, readFreshCell] at hcr
    by_cases h1 : cid + cfg.window > st.cellsBorn
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hcr; subst hcr; exact ⟨hcf, Nat.le_refl _⟩
    · simp only [h1, ↓reduceIte] at hcr
      by_cases h2 : st.hotFifo.contains (if cfg.pageCells == 0 then cid else cid / cfg.pageCells)
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hcr; subst hcr; exact ⟨hcf, Nat.le_refl _⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcr
        by_cases h3 : cfg.coldWork ≤ st.coldLeft
        · simp only [h3, ↓reduceIte, Option.some.injEq] at hcr; subst hcr; exact ⟨hcf, Nat.le_refl _⟩
        · simp [h3] at hcr

/-- Sequentially apply a list of spine-pair cell reads (`origs`) to `EvalState`. -/
def applySpineReads (cfg : FarConfig) (defsSize : Nat) : List State.Origin → EvalState → Option EvalState
  | [], st => some st
  | orig :: rest, st =>
    match chargeCellRead cfg defsSize orig st with
    | none => none
    | some st' => applySpineReads cfg defsSize rest st'

private theorem chargeWork_chargeCellRead_comm (cfg : FarConfig) (D w : Nat) (hw : 0 < w)
    (orig : State.Origin) (st : EvalState) :
    (chargeWork D w st >>= chargeCellRead cfg D orig) =
      (chargeCellRead cfg D orig st >>= chargeWork D w) := by
  cases orig with
  | kept =>
    by_cases h1 : w ≤ st.workLeft
    · by_cases h2 : cfg.keptReadWork ≤ st.workLeft - w
      · have h3 : cfg.keptReadWork ≤ st.workLeft := by omega
        have h4 : w ≤ st.workLeft - cfg.keptReadWork := by omega
        have hsub : st.workLeft - w - cfg.keptReadWork = st.workLeft - cfg.keptReadWork - w := by omega
        by_cases hk : cfg.keptReadWork > 0 <;>
          simp [chargeCellRead, chargeWork, h1, h2, h3, h4, hw, hk, hsub]
      · by_cases h3 : cfg.keptReadWork ≤ st.workLeft
        · have h4 : ¬ (w ≤ st.workLeft - cfg.keptReadWork) := by omega
          simp [chargeCellRead, chargeWork, h1, h2, h3, h4]
        · simp [chargeCellRead, chargeWork, h1, h2, h3]
    · by_cases h3 : cfg.keptReadWork ≤ st.workLeft
      · have h4 : ¬ (w ≤ st.workLeft - cfg.keptReadWork) := by omega
        simp [chargeCellRead, chargeWork, h1, h3, h4]
      · simp [chargeCellRead, chargeWork, h1, h3]
  | fresh cid =>
    by_cases h1 : w ≤ st.workLeft
    · by_cases h2 : cid + cfg.window > st.cellsBorn
      · simp [chargeCellRead, chargeWork, readFreshCell, h1, h2, hw]
      · by_cases h3 : (if cfg.pageCells = 0 then cid else cid / cfg.pageCells) ∈ st.hotFifo
        · simp [chargeCellRead, chargeWork, readFreshCell, h1, h2, h3, hw]
        · by_cases h4 : cfg.coldWork ≤ st.coldLeft <;>
            simp [chargeCellRead, chargeWork, readFreshCell, h1, h2, h3, h4, hw]
    · by_cases h2 : cid + cfg.window > st.cellsBorn
      · simp [chargeCellRead, chargeWork, readFreshCell, h1, h2]
      · by_cases h3 : (if cfg.pageCells = 0 then cid else cid / cfg.pageCells) ∈ st.hotFifo
        · simp [chargeCellRead, chargeWork, readFreshCell, h1, h2, h3]
        · by_cases h4 : cfg.coldWork ≤ st.coldLeft <;>
            simp [chargeCellRead, chargeWork, readFreshCell, h1, h2, h3, h4]

private theorem chargeWork_applySpineReads_comm (cfg : FarConfig) (D w : Nat) (hw : 0 < w) :
    ∀ (origs : List State.Origin) (st : EvalState),
      (chargeWork D w st >>= applySpineReads cfg D origs) =
        (applySpineReads cfg D origs st >>= chargeWork D w)
  | [], st => by cases hcw : chargeWork D w st <;> simp [hcw, applySpineReads]
  | orig :: rest, st => by
    have h1 := chargeWork_chargeCellRead_comm cfg D w hw orig st
    have ih := chargeWork_applySpineReads_comm cfg D w hw rest
    have hstep : ∀ (x : Option EvalState),
        (x >>= fun s => match chargeCellRead cfg D orig s with | none => none | some s' => applySpineReads cfg D rest s') =
          ((x >>= chargeCellRead cfg D orig) >>= applySpineReads cfg D rest) := by
      intro x
      cases x with
      | none => rfl
      | some s =>
        simp only [Bind.bind, Option.bind]
        cases chargeCellRead cfg D orig s <;> rfl
    change (chargeWork D w st >>= fun s => match chargeCellRead cfg D orig s with | none => none | some s' => applySpineReads cfg D rest s') =
      ((match chargeCellRead cfg D orig st with | none => none | some s' => applySpineReads cfg D rest s') >>= chargeWork D w)
    rw [hstep, h1]
    cases hcr : chargeCellRead cfg D orig st with
    | none => rfl
    | some st1 => exact ih st1

private theorem applySpineReads_cellsBorn (cfg : FarConfig) (D : Nat) :
    ∀ (origs : List State.Origin) (st st' : EvalState),
      applySpineReads cfg D origs st = some st' →
      st'.cellsBorn = st.cellsBorn ∧ st'.stackDepth = st.stackDepth ∧ st'.peakStack = st.peakStack ∧
      (st.constFuel ≤ D → st'.constFuel ≤ D ∧ transPot D st' ≤ transPot D st)
  | [], st, st', h => by
    injection h with h; subst h; exact ⟨rfl, rfl, rfl, fun hcf => ⟨hcf, Nat.le_refl _⟩⟩
  | orig :: rest, st, st', h => by
    dsimp only [applySpineReads] at h
    cases hcr : chargeCellRead cfg D orig st with
    | none => simp [hcr] at h
    | some st1 =>
      simp only [hcr] at h
      have h1 : st1.cellsBorn = st.cellsBorn ∧ st1.stackDepth = st.stackDepth ∧ st1.peakStack = st.peakStack := by
        cases orig with
        | kept =>
          simp only [chargeCellRead, chargeWork] at hcr; split at hcr
          · injection hcr with hcr; subst hcr; exact ⟨rfl, rfl, rfl⟩
          · nomatch hcr
        | fresh cid =>
          simp only [chargeCellRead, readFreshCell] at hcr
          by_cases h1' : cid + cfg.window > st.cellsBorn
          · simp only [h1', ↓reduceIte, Option.some.injEq] at hcr; subst hcr; exact ⟨rfl, rfl, rfl⟩
          · simp only [h1', ↓reduceIte] at hcr
            by_cases h2' : st.hotFifo.contains (if cfg.pageCells == 0 then cid else cid / cfg.pageCells)
            · simp only [h2', ↓reduceIte, Option.some.injEq] at hcr; subst hcr; exact ⟨rfl, rfl, rfl⟩
            · simp only [h2', Bool.false_eq_true, ↓reduceIte] at hcr
              by_cases h3' : cfg.coldWork ≤ st.coldLeft
              · simp only [h3', ↓reduceIte, Option.some.injEq] at hcr; subst hcr; exact ⟨rfl, rfl, rfl⟩
              · simp [h3'] at hcr
      obtain ⟨hcb, hsd, hpk, htp⟩ := applySpineReads_cellsBorn cfg D rest st1 st' h
      refine ⟨hcb.trans h1.1, hsd.trans h1.2.1, hpk.trans h1.2.2, fun hcf => ?_⟩
      obtain ⟨hcf1, htp1⟩ := transPot_chargeCellRead hcf hcr
      obtain ⟨hcf2, htp2⟩ := htp hcf1
      exact ⟨hcf2, Nat.le_trans htp2 htp1⟩

private theorem applySpineReads_fresh_within_window (cfg : FarConfig) (D : Nat) :
    ∀ (origs : List State.Origin) (st : EvalState),
      (∀ o ∈ origs, ∃ cid, o = .fresh cid ∧ st.cellsBorn < cid + cfg.window) →
      applySpineReads cfg D origs st = some st
  | [], _, _ => rfl
  | orig :: rest, st, hall => by
    obtain ⟨cid, rfl, hlt⟩ := hall orig (List.mem_cons_self ..)
    have hcr : chargeCellRead cfg D (.fresh cid) st = some st := by
      simp [chargeCellRead, readFreshCell, hlt]
    simp only [applySpineReads, hcr]
    exact applySpineReads_fresh_within_window cfg D rest st (fun o ho => hall o (List.mem_cons_of_mem _ ho))

/-- Unpack a `k`-pair right-leaning tuple spine into its `k + 1` leaves and `k` outer-to-inner
pair origins. -/
def spineUnpack : Nat → State.PVal → Option (List State.PVal × List State.Origin)
  | 0, pv => some ([pv], [])
  | k + 1, .tup orig a b =>
    match spineUnpack k b with
    | some (rest, origs) => some (a :: rest, orig :: origs)
    | none => none
  | _ + 1, _ => none

private theorem spineUnpack_lengths : ∀ (k : Nat) (pv : State.PVal) (leaves : List State.PVal) (origs : List State.Origin),
    spineUnpack k pv = some (leaves, origs) →
    leaves.length = k + 1 ∧ origs.length = k
  | 0, pv, leaves, origs, h => by
    simp only [spineUnpack, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | k + 1, .tup orig a b, leaves, origs, h => by
    simp only [spineUnpack] at h
    cases hs : spineUnpack k b with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨rest, os⟩
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hl, ho⟩ := spineUnpack_lengths k b rest os hs
      exact ⟨by simp [hl], by simp [ho]⟩
  | _ + 1, .one, _, _, h | _ + 1, .num _, _, _, h | _ + 1, .inj _ _ _, _, _, h => by
    simp [spineUnpack] at h

private theorem spineUnpack_packRightSpine :
    ∀ (k : Nat) (leaves : List State.PVal) (est : EvalState),
      leaves.length = k + 1 →
      ∃ origs,
        spineUnpack k (packRightSpine leaves est).1 = some (leaves, origs) ∧
        (∀ o ∈ origs, ∃ cid, o = .fresh cid ∧ est.cellsBorn ≤ cid ∧ cid < est.cellsBorn + k)
  | 0, [v], est, _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | k + 1, a :: b :: rest, est, hlen => by
    have hlen' : (b :: rest).length = k + 1 := by simp only [List.length_cons] at hlen ⊢; omega
    obtain ⟨origs, hsp, hbound⟩ := spineUnpack_packRightSpine k (b :: rest) est hlen'
    have hst := packRightSpine_state (b :: rest) est (List.cons_ne_nil _ _)
    simp only [packRightSpine]
    rw [show (packRightSpine (b :: rest) est).2 = { est with cellsBorn := est.cellsBorn + k } by
      simpa [hlen'] using hst]
    simp only [allocTup, spineUnpack, hsp]
    refine ⟨.fresh (est.cellsBorn + k) :: origs, rfl, fun o ho => ?_⟩
    rcases List.mem_cons.mp ho with rfl | hmem
    · exact ⟨est.cellsBorn + k, rfl, by omega, by omega⟩
    · obtain ⟨cid, rfl, hlo, hhi⟩ := hbound o hmem
      exact ⟨cid, rfl, hlo, by omega⟩
  | 0, [], _, h => by simp at h
  | 0, _ :: _ :: _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | _ + 1, [_], _, h => by simp at h

/-- Executing `boxedEntryOps k` (`pc = 0 .. k`) on `σ 1 = some pv` (where `spineUnpack k pv =
some (leaves, origs)`) either halts `.outOfWork` with `0` transitions and `cellsBorn = est.cellsBorn`
iff `applySpineReads cfg D origs est = none`, or reaches `pc = k` with `0` transitions, state
`estK` (`applySpineReads cfg D origs est = some estK`), and `σK (spineLeafSlot k i) = some leaves[i]`. -/
private theorem boxedEntry_exec {cfg : FarConfig} {file : IrFile} {funIdx k : Nat} {f : IrFun}
    (hf : file.funs[funIdx]? = some f)
    (hgets : ∀ j, j < k → f.ops[j]? = some (.get (2 * j + 1) (2 * j + 2) (2 * j + 3)))
    {pv : State.PVal} {leaves : List State.PVal} {origs : List State.Origin} {est : EvalState}
    (hsp : spineUnpack k pv = some (leaves, origs)) :
    match applySpineReads cfg file.funs.size origs est with
    | none =>
      ∃ steps estH,
        IrExecPc cfg file funIdx 0 k (SlotEnv.empty.set 1 pv) est steps 0 (.inr (.outOfWork, estH)) ∧
        estH.cellsBorn = est.cellsBorn
    | some estK =>
      ∃ σK,
        IrExecPc cfg file funIdx 0 k (SlotEnv.empty.set 1 pv) est k 0 (.inl (σK, estK)) ∧
        ∀ i (hi : i ≤ k), σK (spineLeafSlot k i) = some (leaves[i]'(by
          have := (spineUnpack_lengths k pv leaves origs hsp).1; omega)) := by
  have haux : ∀ (d j : Nat) (hd : d = k - j) (hj : j ≤ k) (curPv : State.PVal)
      (remLeaves : List State.PVal) (remOrigs : List State.Origin)
      (σ : SlotEnv) (estJ : EvalState)
      (hspJ : spineUnpack d curPv = some (remLeaves, remOrigs)),
      σ (2 * j + 1) = some curPv →
      match applySpineReads cfg file.funs.size remOrigs estJ with
      | none =>
        ∃ steps estH,
          IrExecPc cfg file funIdx j k σ estJ steps 0 (.inr (.outOfWork, estH)) ∧
          estH.cellsBorn = estJ.cellsBorn
      | some estK =>
        ∃ σK,
          IrExecPc cfg file funIdx j k σ estJ d 0 (.inl (σK, estK)) ∧
          (∀ s, s < 2 * j + 2 → σK s = σ s) ∧
          (∀ i (hi : i ≤ d), σK (spineLeafSlot k (j + i)) = some (remLeaves[i]'(by
            have := (spineUnpack_lengths d curPv remLeaves remOrigs hspJ).1; omega))) := by
    intro d
    induction d with
    | zero =>
      intro j hd hj curPv remLeaves remOrigs σ estJ hspJ hcur
      have hjk : j = k := by omega
      subst hjk
      simp only [spineUnpack, Option.some.injEq, Prod.mk.injEq] at hspJ
      obtain ⟨rfl, rfl⟩ := hspJ
      simp only [applySpineReads]
      refine ⟨σ, IrExecPc.refl cfg file funIdx j σ estJ, fun _ _ => rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [spineLeafSlot] using hcur
    | succ d ih =>
      intro j hd hj curPv remLeaves remOrigs σ estJ hspJ hcur
      have hjlt : j < k := by omega
      cases curPv with
      | one | num _ | inj _ _ _ => simp [spineUnpack] at hspJ
      | tup orig a b =>
        simp only [spineUnpack] at hspJ
        cases hspB : spineUnpack d b with
        | none => simp [hspB] at hspJ
        | some p =>
          rcases p with ⟨restL, restO⟩
          simp only [hspB, Option.some.injEq, Prod.mk.injEq] at hspJ
          obtain ⟨rfl, rfl⟩ := hspJ
          have hop_j := hgets j hjlt
          simp only [applySpineReads]
          cases hcr : chargeCellRead cfg file.funs.size orig estJ with
          | none =>
            refine ⟨1, estJ, ?_, rfl⟩
            apply IrExecPc.of_halt
            intro extraFrames
            simp [stepIr, hf, hop_j, hcur, chargeCellReadIr, IrState.toEvalState_ofEvalState, hcr]
          | some est1 =>
            have hcb1 : est1.cellsBorn = estJ.cellsBorn := by
              have := applySpineReads_cellsBorn cfg file.funs.size [orig] estJ est1 (by simp [applySpineReads, hcr])
              exact this.1
            have hstep1 : IrExecPc cfg file funIdx j (j + 1) σ estJ 1 0
                (.inl ((σ.set (2 * j + 2) a).set (2 * j + 3) b, est1)) := by
              apply IrExecPc.of_step
              · intro extraFrames
                simp only [stepIr, hf, hop_j, hcur, chargeCellReadIr, IrState.toEvalState_ofEvalState,
                  IrState.withEvalState, hcr]
                rfl
              · simp [opTransCost, hf, hop_j]
            have hcur1 : ((σ.set (2 * j + 2) a).set (2 * j + 3) b) (2 * (j + 1) + 1) = some b := by
              rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, SlotEnv.set_self]
            have hrec := ih (j + 1) (by omega) (by omega) b restL restO
              ((σ.set (2 * j + 2) a).set (2 * j + 3) b) est1 hspB hcur1
            dsimp only
            cases hap : applySpineReads cfg file.funs.size restO est1 with
            | none =>
              simp only [hap] at hrec ⊢
              obtain ⟨steps, estH, hexec, hcbH⟩ := hrec
              exact ⟨1 + steps, estH, by simpa using hstep1.trans hexec, hcbH.trans hcb1⟩
            | some estK =>
              simp only [hap] at hrec ⊢
              obtain ⟨σK, hexec, hframe, hleavesK⟩ := hrec
              refine ⟨σK, ?_, fun s hs => ?_, fun i hi => ?_⟩
              · have hsum : 1 + d = d + 1 := by omega
                simpa [hsum] using hstep1.trans hexec
              · rw [hframe s (by omega),
                  SlotEnv.set_ne _ _ (Nat.ne_of_lt (by omega : s < 2 * j + 3)),
                  SlotEnv.set_ne _ _ (Nat.ne_of_lt (by omega : s < 2 * j + 2))]
              · cases i with
                | zero =>
                  have hslot : spineLeafSlot k (j + 0) = 2 * j + 2 := by
                    simp [spineLeafSlot, hjlt]
                  rw [hslot, hframe (2 * j + 2) (by omega),
                    SlotEnv.set_ne _ _ (Nat.ne_of_lt (by omega : 2 * j + 2 < 2 * j + 3)),
                    SlotEnv.set_self]
                  rfl
                | succ i' =>
                  have h := hleavesK i' (by omega)
                  simpa [Nat.add_assoc, Nat.add_comm 1 i'] using h
  have h0 := haux k 0 (by omega) (Nat.zero_le _) pv leaves origs (SlotEnv.empty.set 1 pv) est
    hsp (by simp [SlotEnv.set_self])
  cases hap : applySpineReads cfg file.funs.size origs est with
  | none => simp only [hap] at h0; exact h0
  | some estK =>
    simp only [hap] at h0
    obtain ⟨σK, hex, _, hlf⟩ := h0
    exact ⟨σK, by simpa using hex, fun i hi => by simpa using hlf i (by omega)⟩

/-- Left-to-right sequential leaf evaluator mirroring `evalExpAux` on a right-leaning tuple spine
with zero fuel slack (`k + 1` leaves at fuel `f` consume `f - 1`, `f - 2`, ..., `f - k`). -/
def evalExpListAux (cfg : FarConfig) (defs : Array Def) :
    Nat → List EnvEntry → List Exp → EvalState → RawOutcome × List State.PVal × List EnvEntry × EvalState
  | _, env, [], st => (.val .one, [], env, st)
  | f, env, [e], st =>
    let (r, env1, st1) := evalExpAux cfg .leftToRight defs f env false e st
    match r with
    | .val v => (.val v, [v], env1, st1)
    | other => (other, [], env1, st1)
  | 0, env, _ :: _ :: _, st => (.fuelExhausted, [], env, st)
  | f + 1, env, e :: e2 :: rest, st =>
    let (r, env1, st1) := evalExpAux cfg .leftToRight defs f env false e st
    match r with
    | .val v =>
      let (r2, vs, env2, st2) := evalExpListAux cfg defs f env1 (e2 :: rest) st1
      match r2 with
      | .val v2 => (.val v2, v :: vs, env2, st2)
      | other => (other, [], env2, st2)
    | other => (other, [], env1, st1)

private theorem chargeWork_packRightSpine_comm (D w : Nat) (leaves : List State.PVal) (st : EvalState)
    (hne : leaves ≠ []) :
    match chargeWork D w st with
    | none => chargeWork D w (packRightSpine leaves st).2 = none
    | some st' =>
      chargeWork D w (packRightSpine leaves st).2 = some (packRightSpine leaves st').2 ∧
      (packRightSpine leaves st).1 = (packRightSpine leaves st').1 := by
  have hpack_val : ∀ (ls : List State.PVal) (s1 s2 : EvalState),
      s1.cellsBorn = s2.cellsBorn → (packRightSpine ls s1).1 = (packRightSpine ls s2).1 := by
    intro ls
    induction ls with
    | nil => intro _ _ _; rfl
    | cons a tl ih =>
      cases tl with
      | nil => intro _ _ _; rfl
      | cons b rest =>
        intro s1 s2 hcb
        have hs1 := packRightSpine_state (b :: rest) s1 (List.cons_ne_nil _ _)
        have hs2 := packRightSpine_state (b :: rest) s2 (List.cons_ne_nil _ _)
        simp only [packRightSpine, allocTup]
        rw [hs1, hs2, ih s1 s2 hcb]
        simp [hcb]
  rw [packRightSpine_state leaves st hne]
  unfold chargeWork
  by_cases hw : w ≤ st.workLeft
  · simp only [hw, ↓reduceIte]
    rw [packRightSpine_state leaves _ hne]
    exact ⟨rfl, hpack_val leaves st _ rfl⟩
  · simp [hw]

/-- Exact equivalence between `evalExpAux` on a `k`-pair right-leaning tuple spine (`splitRightSpineExp k arg = some leaves`)
and `evalExpListAux` followed by `k` pair births (`chargeWork D k` + `packRightSpine`). -/
private theorem evalExpAux_splitRightSpine (cfg : FarConfig) (defs : Array Def) :
    ∀ (k f : Nat) (arg : Exp) (leaves : List Exp) (env : List EnvEntry) (st : EvalState),
      splitRightSpineExp k arg = some leaves →
      let resA := evalExpAux cfg .leftToRight defs f env false arg st
      let resL := evalExpListAux cfg defs f env leaves st
      match resL.1 with
      | .val _ =>
        resL.2.1.length = k + 1 ∧
        match chargeWork defs.size k resL.2.2.2 with
        | some stPaid =>
          resA = (.val (packRightSpine resL.2.1 stPaid).1, resL.2.2.1, (packRightSpine resL.2.1 stPaid).2)
        | none =>
          resA.1 = .outOfWork ∧ resL.2.2.2.cellsBorn ≤ resA.2.2.cellsBorn
      | other =>
        resA = (other, resL.2.2.1, resL.2.2.2)
  | 0, f, arg, leaves, env, st, hsp => by
    simp only [splitRightSpineExp, Option.some.injEq] at hsp
    subst hsp
    simp only [evalExpListAux]
    rcases hr : evalExpAux cfg .leftToRight defs f env false arg st with ⟨r, env1, st1⟩
    cases r with
    | val v => simp [chargeWork, packRightSpine]
    | noArm | outOfWork | typeErr | fuelExhausted => rfl
  | k + 1, 0, .tup a b, leaves, env, st, hsp => by
    simp only [splitRightSpineExp] at hsp
    cases hs : splitRightSpineExp k b with
    | none => simp [hs] at hsp
    | some rest =>
      simp only [hs, Option.some.injEq] at hsp
      subst hsp
      have hlen := splitRightSpineExp_length k b rest hs
      cases rest with
      | nil => simp at hlen
      | cons e2 rs => rfl
  | k + 1, f + 1, .tup a b, leaves, env, st, hsp => by
    simp only [splitRightSpineExp] at hsp
    cases hs : splitRightSpineExp k b with
    | none => simp [hs] at hsp
    | some rest =>
      simp only [hs, Option.some.injEq] at hsp
      subst hsp
      have hlen := splitRightSpineExp_length k b rest hs
      cases hrest : rest with
      | nil => simp [hrest] at hlen
      | cons e2 rs =>
        subst hrest
        dsimp only [evalExpAux, evalExpListAux]
        rcases ha : evalExpAux cfg .leftToRight defs f env false a st with ⟨ra, env1, st1⟩
        cases ra with
        | noArm | outOfWork | typeErr | fuelExhausted => rfl
        | val va =>
          have ih := evalExpAux_splitRightSpine cfg defs k f b (e2 :: rs) env1 st1 hs
          rcases hl : evalExpListAux cfg defs f env1 (e2 :: rs) st1 with ⟨rl, vs, env2, st2⟩
          simp only [hl] at ih ⊢
          cases rl with
          | noArm | outOfWork | typeErr | fuelExhausted =>
            rw [ih]
          | val vr =>
            obtain ⟨hvslen, hpaid⟩ := ih
            refine ⟨by simp [hvslen], ?_⟩
            have hvs_ne : vs ≠ [] := by intro h; simp [h] at hvslen
            cases hcwK : chargeWork defs.size k st2 with
            | none =>
              simp only [hcwK] at hpaid
              have hcwK1 : chargeWork defs.size (k + 1) st2 = none := by
                unfold chargeWork at hcwK ⊢
                by_cases hle : k ≤ st2.workLeft
                · simp [hle] at hcwK
                · have hle1 : ¬ (k + 1 ≤ st2.workLeft) := by omega
                  simp [hle1]
              simp only [hcwK1]
              rcases hb : evalExpAux cfg .leftToRight defs f env1 false b st1 with ⟨rb, envB, stB⟩
              rw [hb] at hpaid
              obtain ⟨hrb, hcb⟩ := hpaid
              subst hrb
              exact ⟨rfl, hcb⟩
            | some stPaid =>
              simp only [hcwK] at hpaid
              rw [hpaid]
              have hcomm := chargeWork_packRightSpine_comm defs.size 1 vs stPaid hvs_ne
              cases hcw1 : chargeWork defs.size 1 stPaid with
              | none =>
                simp only [hcw1] at hcomm
                rw [hcomm]
                have hcwK1 : chargeWork defs.size (k + 1) st2 = none := by
                  unfold chargeWork at hcwK hcw1 ⊢
                  by_cases hle : k ≤ st2.workLeft
                  · simp only [hle, ↓reduceIte, Option.some.injEq] at hcwK
                    subst hcwK
                    dsimp only at hcw1
                    by_cases hle1 : 1 ≤ st2.workLeft - k
                    · simp [hle1] at hcw1
                    · have hleK1 : ¬ (k + 1 ≤ st2.workLeft) := by omega
                      simp [hleK1]
                  · simp [hle] at hcwK
                rw [hcwK1]
                refine ⟨rfl, ?_⟩
                rw [packRightSpine_state vs stPaid hvs_ne]
                have hcb_p : stPaid.cellsBorn = st2.cellsBorn := by
                  unfold chargeWork at hcwK; split at hcwK
                  · injection hcwK with hcwK; subst hcwK; rfl
                  · nomatch hcwK
                dsimp only; omega
              | some stPaid1 =>
                simp only [hcw1] at hcomm
                obtain ⟨hcomm_eq, hval_eq⟩ := hcomm
                have hcwK1 : chargeWork defs.size (k + 1) st2 = some stPaid1 := by
                  unfold chargeWork at hcwK hcw1 ⊢
                  by_cases hle : k ≤ st2.workLeft
                  · simp only [hle, ↓reduceIte, Option.some.injEq] at hcwK
                    subst hcwK
                    dsimp only at hcw1
                    by_cases hle1 : 1 ≤ st2.workLeft - k
                    · simp only [hle1, Nat.zero_lt_one, ↓reduceIte, Option.some.injEq] at hcw1
                      subst hcw1
                      have hleK1 : k + 1 ≤ st2.workLeft := by omega
                      simp only [hleK1, Nat.succ_pos, ↓reduceIte]
                      rfl
                    · simp [hle1] at hcw1
                  · simp [hle] at hcwK
                rw [hcwK1, hcomm_eq]
                cases hvs_eq : vs with
                | nil => exact absurd hvs_eq hvs_ne
                | cons vb vrest =>
                  simp only [packRightSpine]
                  rw [← hvs_eq, hval_eq]
  | _ + 1, _, .var _, _, _, _, h | _ + 1, _, .one, _, _, _, h | _ + 1, _, .num _, _, _, _, h
  | _ + 1, _, .const _, _, _, _, h | _ + 1, _, .inj _ _, _, _, _, h | _ + 1, _, .opr _ _ _, _, _, _, h
  | _ + 1, _, .call _ _, _, _, _, h => by simp [splitRightSpineExp] at h

/-! ### 6B. `ValOk` Eliminators, `TodoSpineMatch`, `spinePrefix_outOfWork`, and Frame Invariants -/

private theorem valOk_elim_top {tbl : TyTable} {pv : State.PVal} {T : Ty}
    (hs : shapeForm tbl T = some .top) (hv : ValOk tbl pv T) : pv = .one := by
  cases pv with
  | one => rfl
  | num _ => simp [ValOk, HasTy, State.PVal.toVal, hs] at hv
  | tup _ _ _ => obtain ⟨_, _, h1, _⟩ := hv.1; simp [hs] at h1
  | inj _ side _ => cases side <;> (obtain ⟨_, _, h1, _⟩ := hv.1; simp [hs] at h1)

private theorem valOk_elim_u64 {tbl : TyTable} {pv : State.PVal} {T : Ty}
    (hs : shapeForm tbl T = some .u64) (hv : ValOk tbl pv T) : ∃ n, pv = .num n := by
  cases pv with
  | num n => exact ⟨n, rfl⟩
  | one => simp [ValOk, HasTy, State.PVal.toVal, hs] at hv
  | tup _ _ _ => obtain ⟨_, _, h1, _⟩ := hv.1; simp [hs] at h1
  | inj _ side _ => cases side <;> (obtain ⟨_, _, h1, _⟩ := hv.1; simp [hs] at h1)

private theorem valOk_elim_and {tbl : TyTable} {pv : State.PVal} {T A B : Ty}
    (hs : shapeForm tbl T = some (.and A B)) (hv : ValOk tbl pv T) :
    ∃ orig a b, pv = .tup orig a b ∧ ValOk tbl a A ∧ ValOk tbl b B := by
  cases pv with
  | tup orig a b =>
    obtain ⟨A', B', h1, ha, hb⟩ := hv.1
    rw [hs] at h1; injection h1 with h1; injection h1 with hA hB; subst hA; subst hB
    have hkc : State.PVal.KeptClosed a ∧ State.PVal.KeptClosed b := by
      cases orig with
      | kept => exact ⟨hv.2.1.keptClosed, hv.2.2.keptClosed⟩
      | fresh _ => exact hv.2
    exact ⟨orig, a, b, rfl, ⟨ha, hkc.1⟩, ⟨hb, hkc.2⟩⟩
  | one => simp [ValOk, HasTy, State.PVal.toVal, hs] at hv
  | num _ => simp [ValOk, HasTy, State.PVal.toVal, hs] at hv
  | inj _ side _ => cases side <;> (obtain ⟨_, _, h1, _⟩ := hv.1; simp [hs] at h1)

private theorem valOk_elim_sum {tbl : TyTable} {pv : State.PVal} {T A B : Ty}
    (hs : shapeForm tbl T = some (.sum A B)) (hv : ValOk tbl pv T) :
    ∃ orig side inner, pv = .inj orig side inner ∧ ValOk tbl inner (if side then B else A) := by
  cases pv with
  | inj orig side inner =>
    have hkc : State.PVal.KeptClosed inner := by
      cases orig with
      | kept => exact hv.2.keptClosed
      | fresh _ => exact hv.2
    cases side with
    | false =>
      obtain ⟨A', B', h1, ha⟩ := hv.1
      rw [hs] at h1; injection h1 with h1; injection h1 with hA hB; subst hA; subst hB
      exact ⟨orig, false, inner, rfl, ⟨ha, hkc⟩⟩
    | true =>
      obtain ⟨A', B', h1, hb⟩ := hv.1
      rw [hs] at h1; injection h1 with h1; injection h1 with hA hB; subst hA; subst hB
      exact ⟨orig, true, inner, rfl, ⟨hb, hkc⟩⟩
  | one => simp [ValOk, HasTy, State.PVal.toVal, hs] at hv
  | num _ => simp [ValOk, HasTy, State.PVal.toVal, hs] at hv
  | tup _ _ _ => obtain ⟨_, _, h1, _⟩ := hv.1; simp [hs] at h1

private theorem spineDepthAfterLeft_exists_fromSpine (tbl : TyTable) :
    ∀ (fn : Fn) (L R : Ty), 1 ≤ spineDepthAfterLeft tbl L R fn →
      ∃ fn', spineDepthAfterLeft tbl L R fn ≤ spineDepthFromSpine tbl R fn'
  | .lam _ body, _, _, _ => ⟨body, Nat.le_refl _⟩
  | .uni body, _, _, _ => ⟨body, Nat.le_refl _⟩
  | .mat (some fl) (some fr), L, R, h => by
    simp only [spineDepthAfterLeft] at h ⊢
    cases hs : shapeForm tbl L with
    | none => simp [hs] at h
    | some u =>
      cases u with
      | sum A B =>
        simp only [hs] at h ⊢
        by_cases htop : shapeForm tbl A == some .top && shapeForm tbl B == some .top
        · simp only [htop, ↓reduceIte] at h ⊢
          have hfl : 1 ≤ spineDepthAfterLeft tbl A R fl := Nat.le_trans h (Nat.min_le_left _ _)
          obtain ⟨fn', hfn'⟩ := spineDepthAfterLeft_exists_fromSpine tbl fl A R hfl
          exact ⟨fn', Nat.le_trans (Nat.min_le_left _ _) hfn'⟩
        · simp [htop] at h
      | top | u64 | bot | ref _ | and _ _ => simp [hs] at h
  | .body _, _, _, h | .get _, _, _, h | .mat none _, _, _, h | .mat (some _) none, _, _, h => by
    simp [spineDepthAfterLeft] at h

/-- Any well-typed value at type `T` of a function with `m ≤ spineDepthFromSpine tbl T fn`
unpacks cleanly via `spineUnpack m`. -/
private theorem spineUnpack_of_depth (tbl : TyTable) :
    ∀ (m : Nat) (T : Ty) (fn : Fn) (pv : State.PVal),
      m ≤ spineDepthFromSpine tbl T fn → ValOk tbl pv T →
      ∃ leaves origs, spineUnpack m pv = some (leaves, origs)
  | 0, _, _, pv, _, _ => ⟨[pv], [], rfl⟩
  | m + 1, T, fn, pv, hle, hv => by
    cases fn with
    | get body =>
      simp only [spineDepthFromSpine] at hle
      cases hs : shapeForm tbl T with
      | none => simp [hs] at hle
      | some u =>
        cases u with
        | and A B =>
          simp only [hs] at hle
          obtain ⟨orig, a, b, rfl, _, hvb⟩ := valOk_elim_and hs hv
          cases m with
          | zero => exact ⟨[a, b], [orig], rfl⟩
          | succ m' =>
            have h1 : 1 ≤ spineDepthAfterLeft tbl A B body := by omega
            obtain ⟨fn', hfn'⟩ := spineDepthAfterLeft_exists_fromSpine tbl body A B h1
            obtain ⟨rest, os, hsp⟩ := spineUnpack_of_depth tbl (m' + 1) B fn' b (by omega) hvb
            exact ⟨a :: rest, orig :: os, by simp [spineUnpack, hsp]⟩
        | top | u64 | bot | ref _ | sum _ _ => simp [hs] at hle
    | body _ | lam _ _ | uni _ | mat _ _ => simp [spineDepthFromSpine] at hle

/-- If `origs ≠ []` are pending right-spine cell reads that fail (`applySpineReads = none`),
then evaluating the spine prefix of `fn` in `evalFnAux` necessarily returns `.outOfWork` (never
completing the spine prefix), provided it does not exhaust fuel! -/
private theorem spinePrefix_outOfWork_of_reads_none (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (fn : Fn) (f cb : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
    (todoVals : List State.PVal) (todoTys : List Ty) (retTy : Ty)
    (origs : List State.Origin) (st : EvalState)
    (hne : origs ≠ [])
    (hchk : checkFn tbl defs cb ctx todoTys retTy fn = true)
    (hap : applySpineReads cfg defs.size origs st = none)
    (hnf : (evalFnAux cfg .leftToRight defs f env todoVals fn st).1 ≠ .fuelExhausted)
    (hcase :
      (∃ T curSpine leaves,
        todoVals = [curSpine] ∧ todoTys = [T] ∧ ValOk tbl curSpine T ∧
        origs.length ≤ spineDepthFromSpine tbl T fn ∧
        spineUnpack origs.length curSpine = some (leaves, origs)) ∨
      (∃ L R leftVal curSpine leaves,
        todoVals = [leftVal, curSpine] ∧ todoTys = [L, R] ∧
        ValOk tbl leftVal L ∧ ValOk tbl curSpine R ∧
        origs.length ≤ spineDepthAfterLeft tbl L R fn ∧
        spineUnpack origs.length curSpine = some (leaves, origs))) :
    (evalFnAux cfg .leftToRight defs f env todoVals fn st).1 = .outOfWork := by
  have hpos : 1 ≤ origs.length := by
    cases origs with | nil => exact absurd rfl hne | cons _ _ => simp
  cases f with
  | zero => exact absurd rfl hnf
  | succ f' =>
    rcases hcase with ⟨T, curSpine, leaves, rfl, rfl, hvS, hdep, hsp⟩ | ⟨L, R, leftVal, curSpine, leaves, rfl, rfl, hvL, hvS, hdep, hsp⟩
    · match fn with
      | .body _ | .lam _ _ | .uni _ | .mat _ _ =>
        simp only [spineDepthFromSpine] at hdep; omega
      | .get body =>
        simp only [spineDepthFromSpine] at hdep
        cases hs : shapeForm tbl T with
        | none => simp only [hs] at hdep; omega
        | some u =>
          cases u with
          | top | u64 | bot | ref _ | sum _ _ => simp only [hs] at hdep; omega
          | and A B =>
            simp only [hs] at hdep
            simp only [checkFn, hs] at hchk
            obtain ⟨orig, a, b, rfl, hva, hvb⟩ := valOk_elim_and hs hvS
            cases origs with
            | nil => exact absurd rfl hne
            | cons o restO =>
              simp only [List.length_cons, spineUnpack] at hsp
              cases hspB : spineUnpack restO.length b with
              | none => simp [hspB] at hsp
              | some p =>
                rcases p with ⟨restL, restO'⟩
                simp only [hspB, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hsp
                obtain ⟨_, ho, hro⟩ := hsp
                subst ho; subst hro
                simp only [evalFnAux] at hnf ⊢
                cases hcw : chargeWork defs.size 1 st with
                | none => rfl
                | some st1 =>
                  rw [hcw] at hnf; dsimp only at hnf ⊢
                  have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one (orig :: restO') st
                  rw [hcw, hap] at hcomm
                  simp only [Bind.bind, Option.bind, applySpineReads] at hcomm
                  cases hcr : chargeCellRead cfg defs.size orig st1 with
                  | none => rfl
                  | some st2 =>
                    rw [hcr] at hcomm hnf; dsimp only at hcomm hnf ⊢
                    cases restO' with
                    | nil => simp [applySpineReads] at hcomm
                    | cons o2 rs2 =>
                      exact spinePrefix_outOfWork_of_reads_none tbl cfg defs body f' cb ctx env [a, b] [A, B] retTy
                        (o2 :: rs2) st2 (List.cons_ne_nil _ _) hchk hcomm hnf
                        (Or.inr ⟨A, B, a, b, restL, rfl, rfl, hva, hvb, by simp only [List.length_cons] at hdep ⊢; omega, hspB⟩)
    · match fn with
      | .body _ | .get _ =>
        simp only [spineDepthAfterLeft] at hdep; omega
      | .lam use body =>
        simp only [spineDepthAfterLeft] at hdep
        simp only [checkFn] at hchk
        simp only [evalFnAux] at hnf ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => rfl
        | some st1 =>
          rw [hcw] at hnf; dsimp only at hnf ⊢
          have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one origs st
          rw [hcw, hap] at hcomm
          simp only [Bind.bind, Option.bind] at hcomm
          exact spinePrefix_outOfWork_of_reads_none tbl cfg defs body f' cb ((L, use) :: ctx)
            ({ val := leftVal, use := use, used := false } :: env) [curSpine] [R] retTy origs st1
            hne hchk hcomm hnf (Or.inl ⟨R, curSpine, leaves, rfl, rfl, hvS, hdep, hsp⟩)
      | .uni body =>
        simp only [spineDepthAfterLeft] at hdep
        simp only [checkFn, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨hLtop, hchkB⟩ := hchk
        have hleftOne : leftVal = .one := valOk_elim_top hLtop hvL
        subst hleftOne
        simp only [evalFnAux] at hnf ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => rfl
        | some st1 =>
          rw [hcw] at hnf; dsimp only at hnf ⊢
          have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one origs st
          rw [hcw, hap] at hcomm
          simp only [Bind.bind, Option.bind] at hcomm
          exact spinePrefix_outOfWork_of_reads_none tbl cfg defs body f' cb ctx env [curSpine] [R] retTy origs st1
            hne hchkB hcomm hnf (Or.inl ⟨R, curSpine, leaves, rfl, rfl, hvS, hdep, hsp⟩)
      | .mat l r =>
        match l, r with
        | none, _ => simp only [spineDepthAfterLeft] at hdep; omega
        | some _, none => simp only [spineDepthAfterLeft] at hdep; omega
        | some fl, some fr =>
          simp only [spineDepthAfterLeft] at hdep
          cases hs : shapeForm tbl L with
          | none => simp only [hs] at hdep; omega
          | some u =>
            cases u with
            | top | u64 | bot | ref _ | and _ _ => simp only [hs] at hdep; omega
            | sum A B =>
              simp only [hs] at hdep
              simp only [checkFn, hs, Bool.and_eq_true] at hchk
              obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
              by_cases htop : shapeForm tbl A == some .top && shapeForm tbl B == some .top
              · simp only [htop, ↓reduceIte] at hdep
                simp only [Bool.and_eq_true, beq_iff_eq] at htop
                obtain ⟨origI, side, inner, rfl, hvIn⟩ := valOk_elim_sum hs hvL
                have hinnerOne : inner = .one := by
                  cases side
                  · exact valOk_elim_top htop.1 hvIn
                  · exact valOk_elim_top htop.2 hvIn
                subst hinnerOne
                have hnoCell : injHasCell .one = false := rfl
                simp only [evalFnAux] at hnf ⊢
                cases hcw : chargeWork defs.size 1 st with
                | none => rfl
                | some st1 =>
                  rw [hcw] at hnf; dsimp only at hnf ⊢
                  have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one origs st
                  rw [hcw, hap] at hcomm
                  simp only [Bind.bind, Option.bind] at hcomm
                  cases side
                  · simp only [Bool.false_eq_true, ↓reduceIte, hnoCell, Bool.not_false, Bool.or_true] at hnf ⊢
                    exact spinePrefix_outOfWork_of_reads_none tbl cfg defs fl f' cb ctx env [.one, curSpine] [A, R] retTy origs st1
                      hne hchkL hcomm hnf
                      (Or.inr ⟨A, R, .one, curSpine, leaves, rfl, rfl, hvIn, hvS, Nat.le_trans hdep (Nat.min_le_left _ _), hsp⟩)
                  · simp only [↓reduceIte, hnoCell, Bool.not_false, Bool.or_true] at hnf ⊢
                    exact spinePrefix_outOfWork_of_reads_none tbl cfg defs fr f' cb ctx env [.one, curSpine] [B, R] retTy origs st1
                      hne hchkR hcomm hnf
                      (Or.inr ⟨B, R, .one, curSpine, leaves, rfl, rfl, hvIn, hvS, Nat.le_trans hdep (Nat.min_le_right _ _), hsp⟩)
              · simp only [htop, Bool.false_eq_true, ↓reduceIte] at hdep; omega
termination_by f
decreasing_by all_goals omega

/-- All variables in `vars` occupy nonzero slots (`1 ≤ slot`). -/
def VarsNonzero (vars : List LowerVar) : Prop :=
  ∀ i (hi : i < vars.length), vars[i].slot ≠ 0

/-- Runtime correspondence between lowered variable descriptors `vars`, NanoBend `env`, and IR `σ`. -/
def EnvSlotMatch (vars : List LowerVar) (env : List EnvEntry) (σ : SlotEnv) : Prop :=
  ∃ hlen : vars.length = env.length,
  ∀ i (hi : i < vars.length),
    vars[i].use = (env[i]'(hlen ▸ hi)).use ∧
    vars[i].seenFirst = (env[i]'(hlen ▸ hi)).used ∧
    (vars[i].remUses > 0 → σ vars[i].slot = some (env[i]'(hlen ▸ hi)).val)

/-- Non-tail expression frame preservation: every slot `< st0.top` not held by a currently-live
variable (`remUses > 0`) is left completely untouched. -/
def ExpFramePreserved (st0 : LowerSt) (σ0 σ1 : SlotEnv) : Prop :=
  ∀ s : Slot, s < st0.top →
    (∀ i (hi : i < st0.vars.length), st0.vars[i].remUses > 0 → st0.vars[i].slot ≠ s) →
    σ1 s = σ0 s

private theorem expFramePreserved_refl (st0 : LowerSt) (σ : SlotEnv) :
    ExpFramePreserved st0 σ σ := fun _ _ _ => rfl

private theorem expFramePreserved_trans {st0 st1 : LowerSt} {dec : Nat → Nat} {σ0 σ1 σ2 : SlotEnv}
    (htop : st0.top ≤ st1.top)
    (hstep : VarsStepBy dec st0.vars st1.vars)
    (h1 : ExpFramePreserved st0 σ0 σ1)
    (h2 : ExpFramePreserved st1 σ1 σ2) :
    ExpFramePreserved st0 σ0 σ2 := by
  intro s hs hdisj
  have hs1 : s < st1.top := Nat.lt_of_lt_of_le hs htop
  have hdisj1 : ∀ i (hi : i < st1.vars.length), st1.vars[i].remUses > 0 → st1.vars[i].slot ≠ s := by
    intro i hi hr
    have hi0 : i < st0.vars.length := hstep.1 ▸ hi
    obtain ⟨_, hslot, hrem⟩ := hstep.2 i hi0
    rw [hslot]
    exact hdisj i hi0 (by omega)
  exact (h2 s hs1 hdisj1).trans (h1 s hs hdisj)

private theorem expFramePreserved_set_fresh {st0 : LowerSt} {σ0 σ1 : SlotEnv} {dst : Slot} {pv : State.PVal}
    (h1 : ExpFramePreserved st0 σ0 σ1) (hge : st0.top ≤ dst) :
    ExpFramePreserved st0 σ0 (σ1.set dst pv) := by
  intro s hs hdisj
  rw [SlotEnv.set_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hs hge))]
  exact h1 s hs hdisj

private theorem expFramePreserved_set_owned_loc {st0 : LowerSt} {σ0 σ1 : SlotEnv} {dst : Slot} {pv : State.PVal}
    (h1 : ExpFramePreserved st0 σ0 σ1)
    (hdst_ne0 : dst ≠ 0)
    (hloc : dst = 0 ∨ st0.top ≤ dst ∨ ∃ i, ∃ hi : i < st0.vars.length, st0.vars[i].remUses > 0 ∧ st0.vars[i].slot = dst) :
    ExpFramePreserved st0 σ0 (σ1.set dst pv) := by
  intro s hs hdisj
  have hne : s ≠ dst := by
    rcases hloc with h0 | hge | ⟨i, hi, hr, hslot⟩
    · exact absurd h0 hdst_ne0
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hs hge)
    · exact Ne.symm (hslot ▸ hdisj i hi hr)
  rw [SlotEnv.set_ne _ _ hne]
  exact h1 s hs hdisj

private theorem envSlotMatch_set_owned {top : Slot} {vars : List LowerVar} {env : List EnvEntry}
    {σ : SlotEnv} {dst : Slot} {pv : State.PVal}
    (hm : EnvSlotMatch vars env σ) (hown : SlotOwned top vars dst) (hdst_ne0 : dst ≠ 0) :
    EnvSlotMatch vars env (σ.set dst pv) := by
  refine ⟨hm.1, fun i hi => ?_⟩
  obtain ⟨hu, hs, hval⟩ := hm.2 i hi
  refine ⟨hu, hs, fun hr => ?_⟩
  rw [SlotEnv.set_ne _ _ (hown.2 hdst_ne0 i hi hr)]
  exact hval hr

private theorem envSlotMatch_set_fresh {top : Slot} {vars : List LowerVar} {env : List EnvEntry}
    {σ : SlotEnv} {dst : Slot} {pv : State.PVal}
    (htop0 : 1 ≤ top) (hle : top ≤ dst) (hv : VarsSlotInv top vars) (hm : EnvSlotMatch vars env σ) :
    EnvSlotMatch vars env (σ.set dst pv) :=
  envSlotMatch_set_owned hm (slotOwned_top (varsSlotInv_mono hv hle))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans htop0 hle)))

@[simp] private theorem envSlotMatch_set {vars : List LowerVar} {env : List EnvEntry} {σ : SlotEnv}
    {i : Nat} {v' : LowerVar} {e' : EnvEntry}
    (hi_v : i < vars.length) (hm : EnvSlotMatch vars env σ)
    (huse : v'.use = e'.use) (hseen : v'.seenFirst = e'.used)
    (hval : v'.remUses > 0 → σ v'.slot = some e'.val) :
    EnvSlotMatch (vars.set i v') (env.set i e') σ := by
  refine ⟨by simp [hm.1], fun j hj => ?_⟩
  have hj0 : j < vars.length := by simpa using hj
  by_cases hji : j = i
  · subst hji
    simp only [List.getElem_set_self]
    exact ⟨huse, hseen, hval⟩
  · simp only [List.getElem_set_ne (Ne.symm hji)]
    exact hm.2 j hj0

@[simp] private theorem envSlotMatch_set_var {vars : List LowerVar} {env : List EnvEntry} {σ : SlotEnv}
    {i : Nat} {v' : LowerVar}
    (hi_v : i < vars.length) (hm : EnvSlotMatch vars env σ)
    (huse : v'.use = (env[i]'(hm.1 ▸ hi_v)).use)
    (hseen : v'.seenFirst = (env[i]'(hm.1 ▸ hi_v)).used)
    (hval : v'.remUses > 0 → σ v'.slot = some (env[i]'(hm.1 ▸ hi_v)).val) :
    EnvSlotMatch (vars.set i v') env σ := by
  refine ⟨by simp [hm.1], fun j hj => ?_⟩
  have hj0 : j < vars.length := by simpa using hj
  by_cases hji : j = i
  · subst hji; simp only [List.getElem_set_self]; exact ⟨huse, hseen, hval⟩
  · simp only [List.getElem_set_ne (Ne.symm hji)]; exact hm.2 j hj0

/-- Unified runtime todo-list correspondence covering both plain (non-spine, `origs = []`)
execution and active D6 right-spine prefix execution (`origs ≠ []`, either before or after a spine `Get`). -/
inductive TodoSpineMatch (tbl : TyTable) :
    List Slot → List Ty → List State.PVal → List State.Origin → Fn → SlotEnv → Prop where
  | plain {slots : List Slot} {tys : List Ty} {vals : List State.PVal} {fn : Fn} {σ : SlotEnv}
      (hlen1 : slots.length = vals.length) (hlen2 : vals.length = tys.length)
      (hslots : ∀ i (hi : i < slots.length),
        slots[i] ≠ 0 ∧ σ slots[i] = some (vals[i]'(hlen1 ▸ hi)) ∧
        ValOk tbl (vals[i]'(hlen1 ▸ hi)) (tys[i]'((hlen1.trans hlen2) ▸ hi))) :
      TodoSpineMatch tbl slots tys vals [] fn σ
  | fromSpine {j k : Nat} {T : Ty} {curSpine : State.PVal} {leaves : List State.PVal}
      {origs : List State.Origin} {fn : Fn} {σ : SlotEnv}
      (hlt : j < k) (hlenO : origs.length = k - j)
      (hvS : ValOk tbl curSpine T)
      (hdep : origs.length ≤ spineDepthFromSpine tbl T fn)
      (hsp : spineUnpack origs.length curSpine = some (leaves, origs))
      (hleaves : ∀ i (hi : i ≤ origs.length),
        σ (spineLeafSlot k (j + i)) = some (leaves[i]'(by
          have := (spineUnpack_lengths origs.length curSpine leaves origs hsp).1; omega))) :
      TodoSpineMatch tbl (spineInitTodoFrom j k) [T] [curSpine] origs fn σ
  | afterLeft {sL : Slot} {j k : Nat} {L R : Ty} {leftVal curSpine : State.PVal}
      {leaves : List State.PVal} {origs : List State.Origin} {fn : Fn} {σ : SlotEnv}
      (hsL_ne0 : sL ≠ 0) (hsL_lt : sL < 2 * j + 1)
      (hlt : j < k) (hlenO : origs.length = k - j)
      (hvL : ValOk tbl leftVal L) (hvS : ValOk tbl curSpine R)
      (hσL : σ sL = some leftVal)
      (hdep : origs.length ≤ spineDepthAfterLeft tbl L R fn)
      (hsp : spineUnpack origs.length curSpine = some (leaves, origs))
      (hleaves : ∀ i (hi : i ≤ origs.length),
        σ (spineLeafSlot k (j + i)) = some (leaves[i]'(by
          have := (spineUnpack_lengths origs.length curSpine leaves origs hsp).1; omega))) :
      TodoSpineMatch tbl (sL :: spineInitTodoFrom j k) [L, R] [leftVal, curSpine] origs fn σ

/-! ### 6C-1. Simulation Helpers (Typing, Parallel-Move Call Setup, Peel, Mat Labels) -/

@[simp] private theorem lowerFileCore_size (tbl : TyTable) (defs : Array Def) :
    (lowerFileCore tbl defs).funs.size = defs.size := by
  simp [lowerFileCore]

private theorem lowerFileCore_getElem? (tbl : TyTable) (defs : Array Def) {f : Nat} {df : Def}
    (hf : defs[f]? = some df) :
    (lowerFileCore tbl defs).funs[f]? = some (lowerDefCore tbl defs f df) := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  simp only [lowerFileCore]
  rw [Array.getElem?_eq_getElem (by simp [hlt]), Array.getElem_ofFn]

private theorem evalExpAux_isTail_irrel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    (fuel : Nat) (env : List EnvEntry) (e : Exp) (st : EvalState)
    (hnc : ∀ f a, e ≠ .call f a) (hnk : ∀ c, e ≠ .const c) :
    evalExpAux cfg order defs fuel env true e st = evalExpAux cfg order defs fuel env false e st := by
  cases fuel with
  | zero => rfl
  | succ f =>
    cases e with
    | call f0 a0 => exact absurd rfl (hnc f0 a0)
    | const c0 => exact absurd rfl (hnk c0)
    | var _ | one | num _ | inj _ _ | tup _ _ | opr _ _ _ => rfl

private theorem valOk_of_tyEq_local {tbl : TyTable} {pv : State.PVal} {T1 T2 : Ty}
    (heq : tyEq tbl T1 T2 = true) (hv : ValOk tbl pv T1) : ValOk tbl pv T2 :=
  ⟨hasTy_of_tyEq tbl heq hv.1, hv.2⟩

private theorem checkExp_call_inv_local {tbl : TyTable} {defs : Array Def} {cb : Nat}
    {ctx : List (Ty × Use)} {f : Nat} {arg : Exp} {expected : Ty}
    (hdefs : checkDefs tbl defs = true) (hchk : checkExp tbl defs cb ctx (.call f arg) expected = true) :
    ∃ df argTy, defs[f]? = some df ∧ df ∈ defs.toList ∧ df.arg = some argTy ∧
      tyEq tbl df.ret expected = true ∧
      checkExp tbl defs cb ctx arg argTy = true ∧
      checkFn tbl defs defs.size [] [argTy] df.ret df.tree = true := by
  simp only [checkExp] at hchk
  cases hdf : defs[f]? with
  | none => simp [hdf] at hchk
  | some df =>
    simp only [hdf] at hchk
    cases hargTy : df.arg with
    | none => simp [hargTy] at hchk
    | some argTy =>
      simp only [hargTy, Bool.and_eq_true] at hchk
      obtain ⟨hf_lt, hdf_eq⟩ := Array.getElem?_eq_some_iff.mp hdf
      have hd : checkDefAt tbl defs f df = true := hdf_eq ▸ (checkDefs_iff tbl defs).mp hdefs f hf_lt
      exact ⟨df, argTy, rfl, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdf), hargTy,
        hchk.1, hchk.2, by simpa [checkDefAt, hargTy] using hd⟩

private theorem checkExp_const_inv_local {tbl : TyTable} {defs : Array Def} {cb : Nat}
    {ctx : List (Ty × Use)} {c : Nat} {expected : Ty}
    (hdefs : checkDefs tbl defs = true) (hchk : checkExp tbl defs cb ctx (.const c) expected = true) :
    ∃ dc ec, c < cb ∧ defs[c]? = some dc ∧ dc.arg = none ∧ dc.tree = .body ec ∧
      tyEq tbl dc.ret expected = true ∧ checkExp tbl defs c [] ec dc.ret = true := by
  simp only [checkExp, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hc_lt_cb, hchk_dc⟩ := hchk
  cases hdc : defs[c]? with
  | none => simp [hdc] at hchk_dc
  | some dc =>
    rcases dc with ⟨arg, ret, tree⟩
    simp only [hdc] at hchk_dc
    obtain ⟨hc_lt, hdc_eq⟩ := Array.getElem?_eq_some_iff.mp hdc
    have hdc_def := hdc_eq ▸ (checkDefs_iff tbl defs).mp hdefs c hc_lt
    cases arg with
    | some _ => simp at hchk_dc
    | none =>
      simp only [checkDefAt] at hdc_def
      cases tree with
      | body ec =>
        exact ⟨{ arg := none, ret := ret, tree := .body ec }, ec, hc_lt_cb, rfl, rfl, rfl, hchk_dc, hdc_def⟩
      | _ => simp at hdc_def

/-- Split a well-typed right-leaning spine argument into well-typed leaf expressions whose packed
`ValOk` values pack back into a `ValOk` value at type `T`. -/
private theorem checkRightSpineSplit (tbl : TyTable) (defs : Array Def) (cb : Nat) (ctx : List (Ty × Use)) :
    ∀ (k : Nat) (arg : Exp) (leaves : List Exp) (T : Ty),
      splitRightSpineExp k arg = some leaves →
      checkExp tbl defs cb ctx arg T = true →
      ∃ leafTys : List Ty,
        ∃ hlen : leafTys.length = leaves.length,
          (∀ i (hi : i < leaves.length), checkExp tbl defs cb ctx leaves[i] (leafTys[i]'(hlen ▸ hi)) = true) ∧
          (∀ (vals : List State.PVal) (st : EvalState) (hvlen : vals.length = leafTys.length),
            (∀ i (hi : i < vals.length), ValOk tbl vals[i] (leafTys[i]'(hvlen ▸ hi))) →
            ValOk tbl (packRightSpine vals st).1 T)
  | 0, arg, leaves, T, hsp, hchk => by
    simp only [splitRightSpineExp, Option.some.injEq] at hsp
    subst hsp
    refine ⟨[T], rfl, fun i hi => ?_, fun vals st hvlen hvals => ?_⟩
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact hchk
    · cases vals with
      | nil => simp at hvlen
      | cons v rest =>
        cases rest with
        | nil => exact hvals 0 (by simp)
        | cons _ _ => simp at hvlen
  | k + 1, .tup a b, leaves, T, hsp, hchk => by
    simp only [splitRightSpineExp] at hsp
    cases hsb : splitRightSpineExp k b with
    | none => simp [hsb] at hsp
    | some rest =>
      simp only [hsb, Option.some.injEq] at hsp
      subst hsp
      simp only [checkExp] at hchk
      cases hs : shapeForm tbl T with
      | none => simp [hs] at hchk
      | some u =>
        cases u with
        | top | u64 | bot | ref _ | sum _ _ => simp [hs] at hchk
        | and A B =>
          simp only [hs, Bool.and_eq_true] at hchk
          obtain ⟨hchkA, hchkB⟩ := hchk
          obtain ⟨restTys, hlenR, hchkR, hpackR⟩ := checkRightSpineSplit tbl defs cb ctx k b rest B hsb hchkB
          have hrest_len : rest.length = k + 1 := splitRightSpineExp_length k b rest hsb
          refine ⟨A :: restTys, by simp [hlenR], fun i hi => ?_, fun vals st hvlen hvals => ?_⟩
          · cases i with
            | zero => exact hchkA
            | succ i' => exact hchkR i' (by simp at hi; omega)
          · cases vals with
            | nil => simp at hvlen
            | cons va vrest =>
              have hvrest_len : vrest.length = restTys.length := by simp at hvlen; omega
              cases hvrest : vrest with
              | nil => simp [hvrest] at hvrest_len; omega
              | cons vb vs =>
                subst hvrest
                have hva : ValOk tbl va A := hvals 0 (by simp)
                have hvb : ValOk tbl (packRightSpine (vb :: vs) st).1 B :=
                  hpackR (vb :: vs) st hvrest_len fun j hj => hvals (j + 1) (by simp at hj ⊢; omega)
                simp only [packRightSpine, allocTup]
                exact ⟨⟨A, B, hs, hva.1, hvb.1⟩, ⟨hva.2, hvb.2⟩⟩
  | _ + 1, .var _, _, _, hsp, _ | _ + 1, .one, _, _, hsp, _ | _ + 1, .num _, _, _, hsp, _
  | _ + 1, .const _, _, _, hsp, _ | _ + 1, .inj _ _, _, _, hsp, _ | _ + 1, .opr _ _ _, _, _, hsp, _
  | _ + 1, .call _ _, _, _, hsp, _ => by simp [splitRightSpineExp] at hsp

/-- Expression-list environment typing matching `countVarList`. -/
private structure EnvExpOkList (tbl : TyTable) (ctx : List (Ty × Use)) (env : List EnvEntry) (es : List Exp) : Prop where
  len_eq : env.length = ctx.length
  entry_ok : ∀ i (hi : i < env.length),
    let ct := ctx[i]'(by omega)
    (env[i]'hi).use = ct.2 ∧ ValOk tbl (env[i]'hi).val ct.1 ∧
      (ct.2 = .never → countVarList i es = 0) ∧
      (ct.2 = .once → countVarList i es ≤ (if (env[i]'hi).used then 0 else 1))

private theorem envExpOk_of_fresh_local (tbl : TyTable) {ctx : List (Ty × Use)} {env : List EnvEntry} {e : Exp}
    (hf : EnvFreshOk tbl ctx env) (hlin : checkLinear ctx e = true) : EnvExpOk tbl ctx env e := by
  have hiff := (checkLinear_iff ctx e).mp hlin
  refine ⟨hf.1, fun i hi => ?_⟩
  have hfi := hf.2 i hi; have hli := hiff i (by have := hf.1; omega)
  refine ⟨hfi.1, hfi.2.2, fun hnev => by rw [hnev] at hli; simpa [Use.allows] using hli, fun honce => ?_⟩
  rw [honce] at hli; have hc1 : countVar i e = 1 := by simpa [Use.allows] using hli
  rw [hfi.2.1, hc1]; decide

private theorem envExpOk_split_local {tbl : TyTable} {ctx : List (Ty × Use)} {env : List EnvEntry}
    {e1 e2 e : Exp}
    (h12 : ∀ i, countVar i e1 + countVar i e2 = countVar i e) (hok : EnvExpOk tbl ctx env e) :
    EnvExpOk tbl ctx env e1 ∧ (∀ {env1}, EnvPreserved env env1 e1 → EnvExpOk tbl ctx env1 e2) := by
  refine ⟨⟨hok.1, fun i hi => ?_⟩, fun hp => ⟨hp.1.trans hok.1, fun i _ => ?_⟩⟩
  · obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi; have := h12 i
    exact ⟨hu, hv, fun hn => by have := hnev hn; omega, fun ho => by have := honce ho; omega⟩
  · have hi : i < env.length := by have := hp.1; omega
    obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi; obtain ⟨hval_eq, huse_eq, hunused⟩ := hp.2 i hi
    have := h12 i
    refine ⟨huse_eq.trans hu, hval_eq ▸ hv, fun hn => by have := hnev hn; omega, fun ho => ?_⟩
    have hob := honce ho; by_cases hc2 : countVar i e2 = 0
    · omega
    · have hc1_0 : countVar i e1 = 0 := by
        cases h_u : (env[i]'hi).used <;> simp only [h_u, Bool.false_eq_true, ↓reduceIte] at hob <;> omega
      rw [hunused hc1_0]; omega

private theorem envExpOkList_of_split {tbl : TyTable} {ctx : List (Ty × Use)} {env : List EnvEntry}
    {k : Nat} {arg : Exp} {leaves : List Exp}
    (hsp : splitRightSpineExp k arg = some leaves) (hok : EnvExpOk tbl ctx env arg) :
    EnvExpOkList tbl ctx env leaves := by
  refine ⟨hok.1, fun i hi => ?_⟩
  obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi
  have hcv := splitRightSpineExp_countVar k arg leaves i hsp
  exact ⟨hu, hv, fun hn => by rw [hcv]; exact hnev hn, fun ho => by rw [hcv]; exact honce ho⟩

private theorem envExpOkList_cons_split {tbl : TyTable} {ctx : List (Ty × Use)} {env : List EnvEntry}
    {e : Exp} {rest : List Exp} (hok : EnvExpOkList tbl ctx env (e :: rest)) :
    EnvExpOk tbl ctx env e ∧ (∀ {env1}, EnvPreserved env env1 e → EnvExpOkList tbl ctx env1 rest) := by
  refine ⟨⟨hok.1, fun i hi => ?_⟩, fun hp => ⟨hp.1.trans hok.1, fun i _ => ?_⟩⟩
  · obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi
    exact ⟨hu, hv, fun hn => by have := hnev hn; simp only [countVarList] at this; omega,
      fun ho => by have := honce ho; simp only [countVarList] at this; omega⟩
  · have hi : i < env.length := by have := hp.1; omega
    obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi
    obtain ⟨hval_eq, huse_eq, hunused⟩ := hp.2 i hi
    refine ⟨huse_eq.trans hu, hval_eq ▸ hv,
      fun hn => by have := hnev hn; simp only [countVarList] at this; omega, fun ho => ?_⟩
    have hob := honce ho; simp only [countVarList] at hob
    by_cases hc2 : countVarList i rest = 0
    · omega
    · have hc1_0 : countVar i e = 0 := by
        cases h_u : (env[i]'hi).used <;> simp only [h_u, Bool.false_eq_true, ↓reduceIte] at hob <;> omega
      rw [hunused hc1_0]; omega

private theorem envExpOk_of_singleton {tbl : TyTable} {ctx : List (Ty × Use)} {env : List EnvEntry} {e : Exp}
    (hok : EnvExpOkList tbl ctx env [e]) : EnvExpOk tbl ctx env e :=
  (envExpOkList_cons_split hok).1

/-- Function-level runtime correspondence between `lowerFn`'s `vars`, NanoBend `env`, and IR `σ`
(all variables start fresh with `seenFirst = false`, `used = false`, nonzero slot, and populated `σ`). -/
private def FnEnvSlotMatch (vars : List LowerVar) (env : List EnvEntry) (σ : SlotEnv) : Prop :=
  ∃ hlen : vars.length = env.length,
  ∀ i (hi : i < vars.length),
    vars[i].slot ≠ 0 ∧
    vars[i].use = (env[i]'(hlen ▸ hi)).use ∧
    vars[i].seenFirst = false ∧
    (env[i]'(hlen ▸ hi)).used = false ∧
    σ vars[i].slot = some (env[i]'(hlen ▸ hi)).val

private theorem fnEnvSlotMatch_nil (σ : SlotEnv) : FnEnvSlotMatch [] [] σ :=
  ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem fnEnvSlotMatch_cons {vars : List LowerVar} {env : List EnvEntry} {σ : SlotEnv}
    {s : Slot} {use : Use} {pv : State.PVal}
    (hm : FnEnvSlotMatch vars env σ) (hs_ne0 : s ≠ 0) (hσ : σ s = some pv) :
    FnEnvSlotMatch ({ use := use, slot := s, remUses := 0, seenFirst := false } :: vars)
      ({ val := pv, use := use, used := false } :: env) σ := by
  refine ⟨by simp [hm.1], fun i hi => ?_⟩
  cases i with
  | zero => exact ⟨hs_ne0, rfl, rfl, rfl, hσ⟩
  | succ i' => exact hm.2 i' (by simp at hi; omega)

private theorem fnEnvSlotMatch_set_disjoint {vars : List LowerVar} {env : List EnvEntry} {σ : SlotEnv}
    {dst : Slot} {pv : State.PVal}
    (hm : FnEnvSlotMatch vars env σ) (hdisj : ∀ i (hi : i < vars.length), dst ≠ vars[i].slot) :
    FnEnvSlotMatch vars env (σ.set dst pv) := by
  refine ⟨hm.1, fun i hi => ?_⟩
  obtain ⟨h0, hu, hsf, hused, hval⟩ := hm.2 i hi
  exact ⟨h0, hu, hsf, hused, by rw [SlotEnv.set_ne _ _ (Ne.symm (hdisj i hi))]; exact hval⟩

private theorem fnEnvSlotMatch_to_body {vars : List LowerVar} {env : List EnvEntry} {σ : SlotEnv}
    {top : Slot} {todo : List Slot} (e : Exp)
    (hfs : FnSlotInv top todo vars)
    (hm : FnEnvSlotMatch vars env σ) :
    let vars0 := initVarUses e 0 vars
    EnvSlotMatch vars0 env σ ∧
    VarsNonzero vars0 ∧
    VarsSlotInv top vars0 ∧
    (∀ i (hi : i < vars0.length), countVar i e ≤ vars0[i].remUses) := by
  dsimp only
  refine ⟨⟨(initVarUses_length e 0 vars).trans hm.1, fun i hi => ?_⟩, fun i hi => ?_,
    ⟨fun i hi _ => ?_, fun i j hi hj hne _ _ hnz => ?_⟩, fun i hi => ?_⟩
  · have hi0 : i < vars.length := by rw [initVarUses_length] at hi; exact hi
    rw [initVarUses_getElem e 0 vars i hi0]
    obtain ⟨_, hu, hsf, hused, hval⟩ := hm.2 i hi0
    exact ⟨hu, hsf.trans hused.symm, fun _ => hval⟩
  · have hi0 : i < vars.length := by rw [initVarUses_length] at hi; exact hi
    rw [initVarUses_getElem e 0 vars i hi0]
    exact (hm.2 i hi0).1
  · have hi0 : i < vars.length := by rw [initVarUses_length] at hi; exact hi
    rw [initVarUses_getElem e 0 vars i hi0]
    exact hfs.2.2.1 i hi0
  · have hi0 : i < vars.length := by rw [initVarUses_length] at hi; exact hi
    have hj0 : j < vars.length := by rw [initVarUses_length] at hj; exact hj
    rw [initVarUses_getElem e 0 vars i hi0] at hnz ⊢
    rw [initVarUses_getElem e 0 vars j hj0]
    exact hfs.2.2.2.1 i j hi0 hj0 hne hnz
  · have hi0 : i < vars.length := by rw [initVarUses_length] at hi; exact hi
    rw [initVarUses_getElem e 0 vars i hi0]
    simp

private theorem sliceArgs_zero_empty (σ : SlotEnv) (up : Nat) :
    σ.sliceArgs up 0 = SlotEnv.empty := by
  funext s
  exact SlotEnv.sliceArgs_out σ (by omega)

/-- Boxed 1-argument parallel-move setup (`emitParallelMoves fromSlot top1 #[sArg]`): executes in
`movOps.size` straight-line steps (`0` transitions), sets `σM.sliceArgs up 1 = SlotEnv.empty.set 1 pv`,
and when `isTail = false` preserves every slot `< st1.top`! -/
private theorem exec_boxed_call_setup {cfg : FarConfig} {file : IrFile} {funIdx : Nat} {fFun : IrFun}
    (hf : file.funs[funIdx]? = some fFun)
    {isTail : Bool} {sArg : Slot} {st1 : LowerSt} {σ1 : SlotEnv} {est1 : EvalState} {pv : State.PVal}
    {movOps : Array IrOp} {newTop : Nat}
    (hsArg_lt : sArg < st1.top)
    (hσArg : σ1 sArg = some pv)
    (hpm : emitParallelMoves ((if isTail then 0 else st1.top) + 1)
      (Nat.max st1.top ((if isTail then 0 else st1.top) + 1 + 1)) #[sArg] = (movOps, newTop))
    (hext : OpsExtends (st1.emitAll movOps).ops fFun.ops) :
    ∃ σM,
      IrExecPc cfg file funIdx st1.ops.size (st1.ops.size + movOps.size) σ1 est1 movOps.size 0 (.inl (σM, est1)) ∧
      σM.sliceArgs (if isTail then 0 else st1.top) 1 = SlotEnv.empty.set 1 pv ∧
      st1.top ≤ newTop ∧
      (isTail = false → ∀ s, s < st1.top → σM s = σ1 s) := by
  let up := if isTail then 0 else st1.top
  let fromSlot := up + 1
  let top1 := Nat.max st1.top (fromSlot + 1)
  have htop_le : fromSlot + (#[sArg] : Array Slot).size ≤ top1 := by
    simpa [top1] using Nat.le_max_right st1.top (fromSlot + 1)
  have hsrc_lt : ∀ j (hj : j < (#[sArg] : Array Slot).size), (#[sArg] : Array Slot)[j]'hj < top1 := by
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact Nat.lt_of_lt_of_le hsArg_lt (Nat.le_max_left _ _)
  have hdist : NonFixedDistinctInDest fromSlot #[sArg] := by
    intro i j hi hj hij _ _; simp at hi hj; omega
  have hspec := execMoves_spec_nonFixed fromSlot top1 #[sArg] σ1 htop_le hsrc_lt hdist
  change emitParallelMoves fromSlot top1 #[sArg] = (movOps, newTop) at hpm
  rw [hpm] at hspec
  obtain ⟨hassign, hframe, hnt_ge, _, _, _, hdef_fn⟩ := hspec
  have hdef : MovesDefined movOps σ1 := hdef_fn fun j hj _ => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0; simp [hσArg]
  have hslice : ∀ i (hi : i < movOps.size), fFun.ops[st1.ops.size + i]? = some movOps[i] := by
    intro i hi
    have hlt : st1.ops.size + i < (st1.emitAll movOps).ops.size := by simp [LowerSt.emitAll]; omega
    rw [hext.2 (st1.ops.size + i) hlt]
    simp only [LowerSt.emitAll]
    rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_append_right (Nat.le_add_right _ _)]
    simp
  refine ⟨execMoves movOps σ1, IrExecPc.of_execMoves hf est1 hslice hdef, ?_,
    Nat.le_trans (Nat.le_max_left _ _) hnt_ge, fun hnt s hs => ?_⟩
  · funext k
    by_cases hk : k = 1
    · subst hk
      rw [SlotEnv.sliceArgs_in _ (Nat.le_refl 1) (Nat.le_refl 1), SlotEnv.set_self]
      have h0 := hassign 0 (by simp)
      simpa [fromSlot, up, hσArg] using h0
    · rw [SlotEnv.sliceArgs_out _ (fun ⟨h1, h2⟩ => hk (Nat.le_antisymm h2 h1)),
        SlotEnv.set_ne _ _ hk]; rfl
  · have hlt_from : s < fromSlot := by
      simp only [fromSlot, up, hnt, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_lt hs
    exact hframe s (Or.inl hlt_from)

/-- Unboxed `k`-pair right-spine parallel-move setup (`emitParallelMoves fromSlot top1 (buildUnboxedSrc ...)`):
executes in `movOps.size` straight-line steps (`0` transitions), populates all `k + 1` spine leaf slots
in `σM.sliceArgs up (2 * k + 1)`, and when `isTail = false` preserves every slot `< st1.top`! -/
private theorem exec_unboxed_call_setup {cfg : FarConfig} {file : IrFile} {funIdx k : Nat} {fFun : IrFun}
    (hf : file.funs[funIdx]? = some fFun)
    {isTail : Bool} {leafSlots : Array Slot} {leafVals : List State.PVal}
    {st1 : LowerSt} {σ1 : SlotEnv} {est1 : EvalState}
    {movOps : Array IrOp} {newTop : Nat}
    (hlsz : leafSlots.size = k + 1)
    (hvlen : leafVals.length = k + 1)
    (hslots_lt : ∀ i (hi : i < leafSlots.size), leafSlots[i] < st1.top)
    (hpair : ∀ i j (hi : i < leafSlots.size) (hj : j < leafSlots.size), i ≠ j → leafSlots[i] ≠ 0 → leafSlots[i] ≠ leafSlots[j])
    (hvals : ∀ i (hi : i < k + 1), σ1 (leafSlots[i]'(by omega)) = some (leafVals[i]'(by omega)))
    (hpm : emitParallelMoves ((if isTail then 0 else st1.top) + 1)
      (Nat.max st1.top ((if isTail then 0 else st1.top) + 1 + (2 * k + 1)))
      (buildUnboxedSrc ((if isTail then 0 else st1.top) + 1) k leafSlots) = (movOps, newTop))
    (hext : OpsExtends (st1.emitAll movOps).ops fFun.ops) :
    ∃ σM,
      IrExecPc cfg file funIdx st1.ops.size (st1.ops.size + movOps.size) σ1 est1 movOps.size 0 (.inl (σM, est1)) ∧
      (∀ i (hi : i ≤ k), (σM.sliceArgs (if isTail then 0 else st1.top) (2 * k + 1)) (spineLeafSlot k i) =
        some (leafVals[i]'(by omega))) ∧
      st1.top ≤ newTop ∧
      (isTail = false → ∀ s, s < st1.top → σM s = σ1 s) := by
  let up := if isTail then 0 else st1.top
  let fromSlot := up + 1
  let arity := 2 * k + 1
  let top1 := Nat.max st1.top (fromSlot + arity)
  let src := buildUnboxedSrc fromSlot k leafSlots
  have htop_le : fromSlot + src.size ≤ top1 := by
    simpa [src, top1, arity] using Nat.le_max_right st1.top (fromSlot + (2 * k + 1))
  have hsrc_lt : ∀ j (hj : j < src.size), src[j]'hj < top1 :=
    buildUnboxedSrc_lt (Nat.le_max_right st1.top (fromSlot + (2 * k + 1))) hlsz fun li hli =>
      Nat.lt_of_lt_of_le (hslots_lt li (by omega)) (Nat.le_max_left _ _)
  have hdist : NonFixedDistinctInDest fromSlot src :=
    buildUnboxedSrc_nonFixedDistinct (Nat.le_add_left 1 up) hlsz fun a b ha hb hab hne0 =>
      hpair a b (by omega) (by omega) hab hne0
  have hspec := execMoves_spec_nonFixed fromSlot top1 src σ1 htop_le hsrc_lt hdist
  change emitParallelMoves fromSlot top1 src = (movOps, newTop) at hpm
  rw [hpm] at hspec
  obtain ⟨hassign, hframe, hnt_ge, _, _, _, hdef_fn⟩ := hspec
  have hdef : MovesDefined movOps σ1 := hdef_fn fun j hj hne => by
    have hj_lt : j < 2 * k + 1 := by simpa [src] using hj
    by_cases hlt2k : j < 2 * k
    · by_cases hev : j % 2 = 0
      · have hj_eq : j = 2 * (j / 2) := by omega
        have heq_f : src[j]'hj = fromSlot + j := by
          have := buildUnboxedSrc_even (fromSlot := fromSlot) (k := k) (j := j / 2) (leafSlots := leafSlots) (by omega)
          simpa [src, ← hj_eq] using this
        exact absurd heq_f hne
      · have hj_eq : j = 2 * (j / 2) + 1 := by omega
        have hodd : src[j]'hj = leafSlots[j / 2]'(by omega) := by
          have := buildUnboxedSrc_odd (fromSlot := fromSlot) (k := k) (j := j / 2) (leafSlots := leafSlots) (by omega) hlsz
          simpa [src, ← hj_eq] using this
        rw [hodd, hvals (j / 2) (by omega)]; rfl
    · have hjk : j = 2 * k := by omega
      have hlast : src[j]'hj = leafSlots[k]'(by omega) := by
        have := buildUnboxedSrc_last (fromSlot := fromSlot) (k := k) (leafSlots := leafSlots) hlsz
        simpa [src, ← hjk] using this
      rw [hlast, hvals k (by omega)]; rfl
  have hslice : ∀ i (hi : i < movOps.size), fFun.ops[st1.ops.size + i]? = some movOps[i] := by
    intro i hi
    have hlt : st1.ops.size + i < (st1.emitAll movOps).ops.size := by simp [LowerSt.emitAll]; omega
    rw [hext.2 (st1.ops.size + i) hlt]
    simp only [LowerSt.emitAll]
    rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_append_right (Nat.le_add_right _ _)]
    simp
  refine ⟨execMoves movOps σ1, IrExecPc.of_execMoves hf est1 hslice hdef, fun i hi => ?_,
    Nat.le_trans (Nat.le_max_left _ _) hnt_ge, fun hnt s hs => ?_⟩
  · by_cases hilt : i < k
    · have hslot : spineLeafSlot k i = 2 * i + 2 := by simp [spineLeafSlot, hilt]
      rw [hslot, SlotEnv.sliceArgs_in _ (by omega) (by omega)]
      have heq_idx : (if isTail then 0 else st1.top) + (2 * i + 2) = fromSlot + (2 * i + 1) := by
        show up + (2 * i + 2) = (up + 1) + (2 * i + 1)
        rw [Nat.add_assoc, Nat.add_comm 1 (2 * i + 1)]
      rw [heq_idx, hassign (2 * i + 1) (by simp [src]; omega)]
      have hodd := buildUnboxedSrc_odd (fromSlot := fromSlot) (k := k) (j := i) (leafSlots := leafSlots) hilt hlsz
      simpa [src] using hodd ▸ hvals i (by omega)
    · have hik : i = k := by omega
      subst i
      have hslot : spineLeafSlot k k = 2 * k + 1 := by simp [spineLeafSlot]
      rw [hslot, SlotEnv.sliceArgs_in _ (by omega) (by omega)]
      have heq_idx : (if isTail then 0 else st1.top) + (2 * k + 1) = fromSlot + 2 * k := by
        show up + (2 * k + 1) = (up + 1) + 2 * k
        rw [Nat.add_assoc, Nat.add_comm 1 (2 * k)]
      rw [heq_idx, hassign (2 * k) (by simp [src])]
      have hlast := buildUnboxedSrc_last (fromSlot := fromSlot) (k := k) (leafSlots := leafSlots) hlsz
      simpa [src] using hlast ▸ hvals k (by omega)
  · have hlt_from : s < fromSlot := by
      simp only [fromSlot, up, hnt, Bool.false_eq_true, ↓reduceIte]
      exact Nat.lt_succ_of_lt hs
    exact hframe s (Or.inl hlt_from)

/-- Executing `emitMatArmPeel` matches NanoBend's `.mat` cell-read gating
(`startsWithErase armFn || !(injHasCell inner)`) branch-for-branch in 1 IR step (`0` transitions)! -/
private theorem exec_mat_arm_peel {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx : Nat} {fFun : IrFun}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    {slot : Slot} {armTy : Ty} {armFn : Fn} {stB : LowerSt}
    {σ : SlotEnv} {est : EvalState} {orig : State.Origin} {side : Bool} {inner : State.PVal}
    (hext : OpsExtends (emitMatArmPeel tbl slot armTy armFn stB).ops fFun.ops)
    (hσ : σ slot = some (.inj orig side inner))
    (hv : ValOk tbl inner armTy) :
    let stP := emitMatArmPeel tbl slot armTy armFn stB
    if startsWithErase armFn || !(injHasCell inner) then
      IrExecPc cfg (lowerFileCore tbl defs) funIdx stB.ops.size stP.ops.size σ est 1 0
        (.inl (σ.set slot inner, est))
    else
      match chargeCellRead cfg defs.size orig est with
      | none =>
        IrExecPc cfg (lowerFileCore tbl defs) funIdx stB.ops.size stP.ops.size σ est 1 0
          (.inr (.outOfWork, est))
      | some est2 =>
        IrExecPc cfg (lowerFileCore tbl defs) funIdx stB.ops.size stP.ops.size σ est 1 0
          (.inl (σ.set slot inner, est2)) := by
  have hsz_file : (lowerFileCore tbl defs).funs.size = defs.size := lowerFileCore_size tbl defs
  dsimp only
  have hsz_p : (emitMatArmPeel tbl slot armTy armFn stB).ops.size = stB.ops.size + 1 :=
    (emitMatArmPeel_struct tbl slot armTy armFn stB).2.2.2.2.2
  rw [hsz_p]
  unfold emitMatArmPeel at hext
  by_cases her : startsWithErase armFn = true
  · simp only [her, ↓reduceIte] at hext
    simp only [her, Bool.true_or, ↓reduceIte]
    have hop : fFun.ops[stB.ops.size]? = some (.matPeel slot false) := by
      have hlt : stB.ops.size < (stB.emit (.matPeel slot false)).ops.size := by simp [LowerSt.emit]
      rw [hext.2 stB.ops.size hlt]; simp [LowerSt.emit]
    apply IrExecPc.of_step
    · intro extraFrames; simp [stepIr, hf, hop, hσ]
    · simp [opTransCost, hf, hop]
  · simp only [her] at hext
    simp only [her, Bool.false_or]
    cases hs : shapeForm tbl armTy with
    | some u =>
      cases u with
      | u64 =>
        simp only [hs] at hext
        obtain ⟨n, rfl⟩ := valOk_elim_u64 hs hv
        have hcell : injHasCell (.num n) = true := rfl
        simp only [hcell, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hop : fFun.ops[stB.ops.size]? = some (.matOpenU64 slot) := by
          have hlt : stB.ops.size < (stB.emit (.matOpenU64 slot)).ops.size := by simp [LowerSt.emit]
          rw [hext.2 stB.ops.size hlt]; simp [LowerSt.emit]
        cases hcr : chargeCellRead cfg defs.size orig est with
        | none =>
          apply IrExecPc.of_halt
          intro extraFrames
          simp [stepIr, hf, hop, hσ, chargeCellReadIr, hsz_file, IrState.toEvalState_ofEvalState, hcr]
        | some est2 =>
          apply IrExecPc.of_step
          · intro extraFrames
            simp only [stepIr, hf, hop, hσ, chargeCellReadIr, hsz_file, IrState.toEvalState_ofEvalState,
              IrState.withEvalState, hcr]
            rfl
          · simp [opTransCost, hf, hop]
      | top =>
        simp only [hs] at hext
        have hone : inner = .one := valOk_elim_top hs hv
        subst hone
        have hnocell : injHasCell .one = false := rfl
        simp only [hnocell, Bool.not_false, ↓reduceIte]
        have hop : fFun.ops[stB.ops.size]? = some (.matPeel slot false) := by
          have hlt : stB.ops.size < (stB.emit (.matPeel slot false)).ops.size := by simp [LowerSt.emit]
          rw [hext.2 stB.ops.size hlt]; simp [LowerSt.emit]
        apply IrExecPc.of_step
        · intro extraFrames; simp [stepIr, hf, hop, hσ]
        · simp [opTransCost, hf, hop]
      | bot | ref _ | and _ _ | sum _ _ =>
        simp only [hs] at hext
        have hop : fFun.ops[stB.ops.size]? = some (.matPeel slot true) := by
          have hlt : stB.ops.size < (stB.emit (.matPeel slot true)).ops.size := by simp [LowerSt.emit]
          rw [hext.2 stB.ops.size hlt]; simp [LowerSt.emit]
        cases hcell : injHasCell inner with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          apply IrExecPc.of_step
          · intro extraFrames; simp [stepIr, hf, hop, hσ, hcell]
          · simp [opTransCost, hf, hop]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hcr : chargeCellRead cfg defs.size orig est with
          | none =>
            apply IrExecPc.of_halt
            intro extraFrames
            simp [stepIr, hf, hop, hσ, hcell, chargeCellReadIr, hsz_file, IrState.toEvalState_ofEvalState, hcr]
          | some est2 =>
            apply IrExecPc.of_step
            · intro extraFrames
              simp only [stepIr, hf, hop, hσ, hcell, chargeCellReadIr, hsz_file, IrState.toEvalState_ofEvalState,
                IrState.withEvalState, hcr]
              rfl
            · simp [opTransCost, hf, hop]
    | none =>
      simp only [hs] at hext
      have hop : fFun.ops[stB.ops.size]? = some (.matPeel slot true) := by
        have hlt : stB.ops.size < (stB.emit (.matPeel slot true)).ops.size := by simp [LowerSt.emit]
        rw [hext.2 stB.ops.size hlt]; simp [LowerSt.emit]
      cases hcell : injHasCell inner with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        apply IrExecPc.of_step
        · intro extraFrames; simp [stepIr, hf, hop, hσ, hcell]
        · simp [opTransCost, hf, hop]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hcr : chargeCellRead cfg defs.size orig est with
        | none =>
          apply IrExecPc.of_halt
          intro extraFrames
          simp [stepIr, hf, hop, hσ, hcell, chargeCellReadIr, hsz_file, IrState.toEvalState_ofEvalState, hcr]
        | some est2 =>
          apply IrExecPc.of_step
          · intro extraFrames
            simp only [stepIr, hf, hop, hσ, hcell, chargeCellReadIr, hsz_file, IrState.toEvalState_ofEvalState,
              IrState.withEvalState, hcr]
            rfl
          · simp [opTransCost, hf, hop]

/-- Resolve `elseLbl` inside `lowerFn` on `.mat lOpt rOpt`: `fFun.labelPc? st.nextLabel = some stAfterL.ops.size`,
`fFun.ops[stAfterL.ops.size]? = some (.label st.nextLabel)`, and `LabelsBelow stAtR.ops stAtR.nextLabel`! -/
private theorem lowerFn_mat_else_label (tbl : TyTable) (defs : Array Def) (funId : Nat)
    (s : Slot) (restSlots : List Slot) (T : Ty) (restTys : List Ty) (lOpt rOpt : Option Fn)
    (st : LowerSt) (fFun : IrFun)
    (htop0 : 1 ≤ st.top) (hlb : LabelsBelow st.ops st.nextLabel)
    (hfs : FnSlotInv st.top (s :: restSlots) st.vars)
    (hextF : OpsExtends (lowerFn tbl defs funId (s :: restSlots) (T :: restTys) (.mat lOpt rOpt) st).ops fFun.ops) :
    let tyPair := match shapeForm tbl T with | some (.sum A B) => (A, B) | _ => (.top, .top)
    let elseLbl := st.nextLabel
    let stBranch : LowerSt := { (st.emit (.pay 1)).emit (.matBranch s true elseLbl) with nextLabel := elseLbl + 1 }
    let stAfterL :=
      match lOpt with
      | none => stBranch.emit (.halt funId false 0)
      | some fl =>
        lowerFn tbl defs funId (s :: restSlots) (tyPair.1 :: restTys) fl
          (emitMatArmPeel tbl s tyPair.1 fl stBranch)
    let stAtR : LowerSt :=
      { ops := stAfterL.ops.push (.label elseLbl)
        nextLabel := stAfterL.nextLabel
        top := Nat.max stAfterL.top stBranch.top
        vars := stBranch.vars }
    OpsExtends stBranch.ops stAfterL.ops ∧
    OpsExtends stAtR.ops fFun.ops ∧
    LabelsBelow stBranch.ops stBranch.nextLabel ∧
    LabelsBelow stAtR.ops stAtR.nextLabel ∧
    fFun.labelPc? elseLbl = some stAfterL.ops.size ∧
    fFun.ops[stAfterL.ops.size]? = some (.label elseLbl) := by
  rw [lowerFn] at hextF
  dsimp only at hextF ⊢
  let tyPair := match shapeForm tbl T with | some (.sum A B) => (A, B) | _ => (.top, .top)
  let elseLbl := st.nextLabel
  let stPay := st.emit (.pay 1)
  let stBranch : LowerSt := { stPay.emit (.matBranch s true elseLbl) with nextLabel := elseLbl + 1 }
  have hext0B : OpsExtends st.ops stBranch.ops := (OpsExtends.push _ _).trans (OpsExtends.push _ _)
  have hstB_0 : stBranch.ops[st.ops.size]? = some (.pay 1) := by
    have := OpsExtends.push stPay.ops (.matBranch s true elseLbl)
    rw [show stBranch.ops = stPay.ops.push (.matBranch s true elseLbl) from rfl]
    rw [this.2 st.ops.size (by simp [stPay, LowerSt.emit])]; simp [stPay, LowerSt.emit]
  have hstB_1 : stBranch.ops[st.ops.size + 1]? = some (.matBranch s true elseLbl) := by
    have hszp : st.ops.size + 1 = stPay.ops.size := by simp [stPay, LowerSt.emit]
    rw [hszp, show stBranch.ops = stPay.ops.push (.matBranch s true elseLbl) from rfl]
    rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]
  have hstB_sz : stBranch.ops.size = st.ops.size + 2 := by simp [stBranch, stPay, LowerSt.emit]
  have hlbB : LabelsBelow stBranch.ops stBranch.nextLabel := by
    intro pc l hpc
    by_cases hlt : pc < st.ops.size
    · rw [hext0B.2 pc hlt] at hpc; exact Nat.lt_succ_of_lt (hlb pc l hpc)
    · have hlt2 : pc < stBranch.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
      by_cases heq1 : pc = st.ops.size
      · subst heq1; rw [hstB_0] at hpc; nomatch hpc
      · have heq2 : pc = st.ops.size + 1 := by omega
        subst heq2; rw [hstB_1] at hpc; nomatch hpc
  have hnoLbl0B : ∀ pc l, st.ops.size ≤ pc → stBranch.ops[pc]? = some (.label l) → False := by
    intro pc l hge hpc
    have hlt2 : pc < stBranch.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
    by_cases heq1 : pc = st.ops.size
    · subst heq1; rw [hstB_0] at hpc; nomatch hpc
    · have heq2 : pc = st.ops.size + 1 := by omega
      subst heq2; rw [hstB_1] at hpc; nomatch hpc
  let stAfterL :=
    match lOpt with
    | none => stBranch.emit (.halt funId false 0)
    | some fl =>
      lowerFn tbl defs funId (s :: restSlots) (tyPair.1 :: restTys) fl
        (emitMatArmPeel tbl s tyPair.1 fl stBranch)
  have hL : OpsExtends stBranch.ops stAfterL.ops ∧
      stBranch.nextLabel ≤ stAfterL.nextLabel ∧
      LabelsBelow stAfterL.ops stAfterL.nextLabel ∧
      (∀ pc l, stBranch.ops.size ≤ pc → stAfterL.ops[pc]? = some (.label l) → stBranch.nextLabel ≤ l) := by
    cases lOpt with
    | none =>
      exact ⟨OpsExtends.push _ _, Nat.le_refl _,
        labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlbB,
        fun pc l hge hl => by have := straightExt_push stBranch.ops (op := .halt funId false 0) rfl pc (.label l) hge hl; simp [isStraightOp] at this⟩
    | some fl =>
      obtain ⟨hextP, hstrP, hnlP, htopP, hvarsP, _⟩ := emitMatArmPeel_struct tbl s tyPair.1 fl stBranch
      let stP := emitMatArmPeel tbl s tyPair.1 fl stBranch
      have hlbP : LabelsBelow stP.ops stP.nextLabel := by
        rw [hnlP]; exact labelsBelow_of_straightExt hextP hstrP hlbB
      have hfsP : FnSlotInv stP.top (s :: restSlots) stP.vars := by
        rw [htopP, hvarsP]; exact hfs
      obtain ⟨hextL, hnlL, _, hlbL, _, hlblL, _⟩ :=
        lowerFn_struct tbl defs funId fl (s :: restSlots) (tyPair.1 :: restTys) stP (by rw [htopP]; exact htop0) hlbP hfsP
      refine ⟨hextP.trans hextL, by rw [← hnlP]; exact hnlL, hlbL, fun pc l hge hl => ?_⟩
      by_cases hlt : pc < stP.ops.size
      · rw [hextL.2 pc hlt] at hl; have := hstrP pc (.label l) hge hl; simp [isStraightOp] at this
      · rw [← hnlP]; exact hlblL pc l (by omega) hl
  obtain ⟨hextBL, hnlBL, hlbL, hlblL⟩ := hL
  let stAtR : LowerSt :=
    { ops := stAfterL.ops.push (.label elseLbl)
      nextLabel := stAfterL.nextLabel
      top := Nat.max stAfterL.top stBranch.top
      vars := stBranch.vars }
  have hfind_else : (stAtR.ops.findIdx? fun | .label l => l == elseLbl | _ => false) = some stAfterL.ops.size := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨by simp [stAtR], by simp [stAtR], fun j hj => ?_⟩
    have hj_lt : j < stAfterL.ops.size := hj
    have hget : stAtR.ops[j]'(by simp [stAtR]; omega) = stAfterL.ops[j]'hj_lt := by
      simp only [stAtR]; exact Array.getElem_push_lt hj_lt
    rw [hget]
    cases hopt : stAfterL.ops[j]'hj_lt with
    | label l =>
      have hget_opt : stAfterL.ops[j]? = some (.label l) := by
        rw [Array.getElem?_eq_getElem hj_lt, hopt]
      have hlne : l ≠ elseLbl := by
        by_cases h1 : j < st.ops.size
        · rw [(hext0B.trans hextBL).2 j h1] at hget_opt; exact Nat.ne_of_lt (hlb j l hget_opt)
        · by_cases h2 : j < stBranch.ops.size
          · rw [hextBL.2 j h2] at hget_opt; exact False.elim (hnoLbl0B j l (by omega) hget_opt)
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hlblL j l (by omega) hget_opt))
      simp [beq_eq_false_iff_ne.mpr hlne]
    | _ => simp
  have hextL_R : OpsExtends stAfterL.ops stAtR.ops := OpsExtends.push _ _
  have hlbR0 : LabelsBelow stAtR.ops stAtR.nextLabel := by
    intro pc l hpc
    by_cases hlt : pc < stAfterL.ops.size
    · rw [hextL_R.2 pc hlt] at hpc; exact hlbL pc l hpc
    · have hsz : pc < stAtR.ops.size := (Array.getElem?_eq_some_iff.mp hpc).1
      have heq : pc = stAfterL.ops.size := by simp [stAtR] at hsz; omega
      subst heq; simp only [stAtR] at hpc
      rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq] at hpc
      injection hpc with hpc; injection hpc with hpc; subst hpc
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hnlBL
  have hextR_End : OpsExtends stAtR.ops
      (match rOpt with
       | none => stAtR.emit (.halt funId true 0)
       | some fr =>
         lowerFn tbl defs funId (s :: restSlots) (tyPair.2 :: restTys) fr
           (emitMatArmPeel tbl s tyPair.2 fr stAtR)).ops := by
    cases rOpt with
    | none => exact OpsExtends.push _ _
    | some fr =>
      obtain ⟨hextP, hstrP, hnlP, htopP, hvarsP, _⟩ := emitMatArmPeel_struct tbl s tyPair.2 fr stAtR
      let stP := emitMatArmPeel tbl s tyPair.2 fr stAtR
      have hlbP : LabelsBelow stP.ops stP.nextLabel := by
        rw [hnlP]; exact labelsBelow_of_straightExt hextP hstrP hlbR0
      have hfsP : FnSlotInv stP.top (s :: restSlots) stP.vars := by
        rw [htopP, hvarsP]; exact fnSlotInv_mono hfs (Nat.le_max_right _ _)
      have htopP0 : 1 ≤ stP.top := by rw [htopP]; exact Nat.le_trans htop0 (Nat.le_max_right _ _)
      exact hextP.trans (lowerFn_struct tbl defs funId fr (s :: restSlots) (tyPair.2 :: restTys) stP htopP0 hlbP hfsP).1
  have hextAtR_F : OpsExtends stAtR.ops fFun.ops := hextR_End.trans hextF
  have hop_lbl : fFun.ops[stAfterL.ops.size]? = some (.label elseLbl) := by
    have hlt : stAfterL.ops.size < stAtR.ops.size := by simp [stAtR]
    rw [hextAtR_F.2 stAfterL.ops.size hlt]
    simp only [stAtR]
    rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq]
  exact ⟨hextBL, hextAtR_F, hlbB, hlbR0, hextAtR_F.findIdx?_some hfind_else, hop_lbl⟩

private theorem opsExtends_push_getElem? {ops fOps : Array IrOp} {op : IrOp}
    (h : OpsExtends (ops.push op) fOps) : fOps[ops.size]? = some op := by
  have hlt : ops.size < (ops.push op).size := by simp
  rw [h.2 ops.size hlt, Array.getElem?_eq_getElem hlt, Array.getElem_push_eq]

private theorem opsExtends_emit2 {st : LowerSt} {op1 op2 : IrOp} {fOps : Array IrOp}
    (h : OpsExtends ((st.emit op1).emit op2).ops fOps) :
    OpsExtends st.ops fOps ∧ fOps[st.ops.size]? = some op1 ∧ fOps[st.ops.size + 1]? = some op2 := by
  have h1 : OpsExtends (st.emit op1).ops fOps := (OpsExtends.push _ _).trans h
  exact ⟨(OpsExtends.push _ _).trans h1, opsExtends_push_getElem? h1,
    by simpa [LowerSt.emit] using opsExtends_push_getElem? h⟩

private theorem opsExtends_emit3 {st : LowerSt} {op1 op2 op3 : IrOp} {fOps : Array IrOp}
    (h : OpsExtends (((st.emit op1).emit op2).emit op3).ops fOps) :
    OpsExtends st.ops fOps ∧ fOps[st.ops.size]? = some op1 ∧
    fOps[st.ops.size + 1]? = some op2 ∧ fOps[st.ops.size + 2]? = some op3 := by
  have h12 : OpsExtends ((st.emit op1).emit op2).ops fOps := (OpsExtends.push _ _).trans h
  obtain ⟨h0, hop1, hop2⟩ := opsExtends_emit2 h12
  exact ⟨h0, hop1, hop2, by simpa [LowerSt.emit] using opsExtends_push_getElem? h⟩

private theorem chargeWork_cellsBorn_eq {D w : Nat} {st st' : EvalState}
    (hcw : chargeWork D w st = some st') : st'.cellsBorn = st.cellsBorn := by
  unfold chargeWork at hcw
  split at hcw
  · injection hcw with hcw; subst hcw; rfl
  · nomatch hcw

/-! #### Hoare / Emit-Execution Step Combinators -/

/-- Generic 1-instruction `LowerSt.emit` Hoare step for any non-transition IR opcode. -/
private theorem ir_emit_step {cfg : FarConfig} {file : IrFile} {funIdx : Nat} {fFun : IrFun}
    (_hf : file.funs[funIdx]? = some fFun) {st : LowerSt} {op : IrOp}
    {σ σ' : SlotEnv} {est est' : EvalState}
    (_hext : OpsExtends (st.emit op).ops fFun.ops)
    (hstep : ∀ extraFrames,
      stepIr cfg file funIdx st.ops.size σ (IrState.ofEvalState est extraFrames) =
        .cont funIdx (st.ops.size + 1) σ' (IrState.ofEvalState est' extraFrames))
    (hcost : opTransCost file funIdx st.ops.size = 0) :
    IrExecPc cfg file funIdx st.ops.size (st.emit op).ops.size σ est 1 0 (.inl (σ', est')) := by
  rw [LowerSt.emit_ops_size]
  exact IrExecPc.of_step hstep hcost

private theorem exec_pay_none {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc pcEnd w : Nat} {fFun : IrFun} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.pay w))
    (hcw : chargeWork defs.size w est = none) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc pcEnd σ est 1 0 (.inr (.outOfWork, est)) :=
  IrExecPc.of_halt fun extraFrames => by
    simp [stepIr, hf, hop, chargeWorkIr, lowerFileCore_size, IrState.toEvalState_ofEvalState, hcw]

private theorem ret_pay_none {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc w : Nat} {fFun : IrFun} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.pay w))
    (hcw : chargeWork defs.size w est = none) :
    IrExecRet cfg (lowerFileCore tbl defs) funIdx pc σ est 1 0 .outOfWork est :=
  IrExecRet.of_halt (fun _ h => nomatch h) fun extraFrames => by
    simp [stepIr, hf, hop, chargeWorkIr, lowerFileCore_size, IrState.toEvalState_ofEvalState, hcw]

private theorem exec_pay_some {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc w : Nat} {fFun : IrFun} {σ : SlotEnv} {est est' : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.pay w))
    (hcw : chargeWork defs.size w est = some est') :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ, est')) :=
  IrExecPc.of_step
    (fun extraFrames => by
      simp only [stepIr, hf, hop, chargeWorkIr, lowerFileCore_size,
        IrState.toEvalState_ofEvalState, IrState.withEvalState, hcw]; rfl)
    (by simp [opTransCost, hf, hop])

private theorem ret_pay_step {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc w k t : Nat} {fFun : IrFun} {σ : SlotEnv} {est est' estEnd : EvalState} {out : RawOutcome}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.pay w))
    (hcw : chargeWork defs.size w est = some est')
    (hnext : IrExecRet cfg (lowerFileCore tbl defs) funIdx (pc + 1) σ est' k t out estEnd) :
    IrExecRet cfg (lowerFileCore tbl defs) funIdx pc σ est (k + 1) t out estEnd := by
  rw [Nat.add_comm k 1]
  simpa using (exec_pay_some hf hop hcw).transReturn hnext

private theorem exec_mov {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {dst src : Slot} {pv : State.PVal} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.mov dst src)) (hσ : σ src = some pv) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ.set dst pv, est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop, hσ]) (by simp [opTransCost, hf, hop])

private theorem exec_one {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {dst : Slot} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.one dst [])) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ.set dst .one, est)) :=
  IrExecPc.of_step
    (fun extraFrames => by
      simp only [stepIr, hf, hop, allocSigns, allocSignsEval_nil,
        IrState.toEvalState_ofEvalState, IrState.withEvalState]; rfl)
    (by simp [opTransCost, hf, hop])

private theorem exec_lit {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {dst : Slot} {n : UInt64} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.lit dst n)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ.set dst (.num n), est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop]) (by simp [opTransCost, hf, hop])

private theorem exec_inj1 {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {slot : Slot} {side : Bool} {pv pv' : State.PVal}
    {σ : SlotEnv} {est est' : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.inj slot [side] false))
    (hσ : σ slot = some pv) (hali : allocInj side pv est = (pv', est')) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ.set slot pv', est')) :=
  IrExecPc.of_step
    (fun extraFrames => by
      simp only [stepIr, hf, hop, hσ, allocSigns, allocSignsEval_cons, allocSignsEval_nil,
        IrState.toEvalState_ofEvalState, IrState.withEvalState, hali]; rfl)
    (by simp [opTransCost, hf, hop])

private theorem exec_tup0 {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {sa sb : Slot} {pva pvb : State.PVal}
    {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.tup sa sb []))
    (hσa : σ sa = some pva) (hσb : σ sb = some pvb) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0
      (.inl (σ.set sa (allocTup pva pvb est).1, (allocTup pva pvb est).2)) :=
  IrExecPc.of_step
    (fun extraFrames => by
      simp only [stepIr, hf, hop, hσa, hσb, allocTupIr, allocSigns, allocSignsEval_nil,
        IrState.toEvalState_ofEvalState, IrState.withEvalState]; rfl)
    (by simp [opTransCost, hf, hop])

private theorem exec_oprRI {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {op : Op} {dst sa : Slot} {x imm : UInt64}
    {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.oprRI op dst sa imm)) (hσa : σ sa = some (.num x)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0
      (.inl (σ.set dst (opValToPVal (op.apply x imm)), est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop, hσa]) (by simp [opTransCost, hf, hop])

private theorem exec_oprIR {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {op : Op} {dst sb : Slot} {imm y : UInt64}
    {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.oprIR op dst imm sb)) (hσb : σ sb = some (.num y)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0
      (.inl (σ.set dst (opValToPVal (op.apply imm y)), est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop, hσb]) (by simp [opTransCost, hf, hop])

private theorem exec_oprRR {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {op : Op} {dst sa sb : Slot} {x y : UInt64}
    {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.oprRR op dst sa sb))
    (hσa : σ sa = some (.num x)) (hσb : σ sb = some (.num y)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0
      (.inl (σ.set dst (opValToPVal (op.apply x y)), est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop, hσa, hσb]) (by simp [opTransCost, hf, hop])

private theorem exec_bumpCells {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc k : Nat} {fFun : IrFun} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.bumpCells k)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0
      (.inl (σ, { est with cellsBorn := est.cellsBorn + k })) :=
  IrExecPc.of_step
    (fun extraFrames => by simp [stepIr, hf, hop, IrState.ofEvalState])
    (by simp [opTransCost, hf, hop])

private theorem ret_get_none {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {s dstA dstB : Slot} {orig : State.Origin} {a b : State.PVal}
    {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.get s dstA dstB))
    (hσ : σ s = some (.tup orig a b))
    (hcr : chargeCellRead cfg defs.size orig est = none) :
    IrExecRet cfg (lowerFileCore tbl defs) funIdx pc σ est 1 0 .outOfWork est :=
  IrExecRet.of_halt (fun _ h => nomatch h) fun extraFrames => by
    simp [stepIr, hf, hop, hσ, chargeCellReadIr, lowerFileCore_size, IrState.toEvalState_ofEvalState, hcr]

private theorem exec_get_some {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {s dstA dstB : Slot} {orig : State.Origin} {a b : State.PVal}
    {σ : SlotEnv} {est est' : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.get s dstA dstB))
    (hσ : σ s = some (.tup orig a b))
    (hcr : chargeCellRead cfg defs.size orig est = some est') :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0
      (.inl ((σ.set dstA a).set dstB b, est')) :=
  IrExecPc.of_step
    (fun extraFrames => by
      simp only [stepIr, hf, hop, hσ, chargeCellReadIr, lowerFileCore_size,
        IrState.toEvalState_ofEvalState, IrState.withEvalState, hcr]; rfl)
    (by simp [opTransCost, hf, hop])

private theorem exec_matBranch_fall {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {s : Slot} {elseLbl : LabelId}
    {orig : State.Origin} {inner : State.PVal} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.matBranch s true elseLbl))
    (hσ : σ s = some (.inj orig false inner)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ, est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop, hσ]) (by simp [opTransCost, hf, hop])

private theorem exec_matBranch_jump {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc targetPc : Nat} {fFun : IrFun} {s : Slot} {elseLbl : LabelId}
    {orig : State.Origin} {inner : State.PVal} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.matBranch s true elseLbl))
    (hσ : σ s = some (.inj orig true inner))
    (hlbl : fFun.labelPc? elseLbl = some targetPc) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc targetPc σ est 1 0 (.inl (σ, est)) :=
  IrExecPc.of_step
    (fun extraFrames => by simp [stepIr, hf, hop, hσ, hlbl])
    (by simp [opTransCost, hf, hop])

private theorem exec_label {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc : Nat} {fFun : IrFun} {lbl : LabelId} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.label lbl)) :
    IrExecPc cfg (lowerFileCore tbl defs) funIdx pc (pc + 1) σ est 1 0 (.inl (σ, est)) :=
  IrExecPc.of_step (fun extraFrames => by simp [stepIr, hf, hop]) (by simp [opTransCost, hf, hop])

private theorem ret_halt_noArm {tbl : TyTable} {cfg : FarConfig} {defs : Array Def}
    {funIdx pc fid : Nat} {side : Bool} {fFun : IrFun} {σ : SlotEnv} {est : EvalState}
    (hf : (lowerFileCore tbl defs).funs[funIdx]? = some fFun)
    (hop : fFun.ops[pc]? = some (.halt fid side 0)) :
    IrExecRet cfg (lowerFileCore tbl defs) funIdx pc σ est 1 0 .noArm est :=
  IrExecRet.of_halt (fun _ h => nomatch h) fun extraFrames => by
    have hcw0 : chargeWorkIr defs.size 0 (IrState.ofEvalState est extraFrames) =
        some (IrState.ofEvalState est extraFrames) := by
      cases est; unfold chargeWorkIr chargeWork IrState.toEvalState IrState.withEvalState IrState.ofEvalState; simp
    simp [stepIr, hf, hop, lowerFileCore_size, hcw0]

private theorem boxedCall_callee_init (tbl : TyTable) (defs : Array Def) (f : Nat) {df : Def} {argTy : Ty}
    (hargTy : df.arg = some argTy) :
    let k := rightSpineDepth tbl df
    let st0 : LowerSt := { ops := boxedEntryOps k, nextLabel := 0, top := 2 * k + 2, vars := [] }
    1 ≤ st0.top ∧
    LabelsBelow st0.ops st0.nextLabel ∧
    FnSlotInv st0.top (spineInitTodo k) st0.vars ∧
    OpsExtends (lowerFn tbl defs f (spineInitTodo k) [argTy] df.tree st0).ops (lowerDefCore tbl defs f df).ops ∧
    (lowerDefCore tbl defs f df).unboxedOpIdx = st0.ops.size := by
  let k := rightSpineDepth tbl df
  refine ⟨by change 1 ≤ 2 * k + 2; omega, labelsBelow_boxedEntryOps k, spineInitTodo_fnSlotInv k, ?_, ?_⟩
  · unfold lowerDefCore; rw [hargTy]; exact OpsExtends.refl _
  · simp [lowerDefCore, hargTy]

private theorem evalFnAux_todo_ne_empty_constFuel {D w : Nat} {st st1 : EvalState}
    (hw : 0 < w) (hcw : chargeWork D w st = some st1) : st1.constFuel = D := by
  unfold chargeWork at hcw
  split at hcw
  · injection hcw with hcw; subst hcw; simp
  · nomatch hcw

private theorem lowerFn_body_eq (tbl : TyTable) (defs : Array Def) (funId : Nat)
    (todo : List Slot) (todoTys : List Ty) (e : Exp) (st : LowerSt) :
    lowerFn tbl defs funId todo todoTys (.body e) st =
      let st0 := { st with vars := initVarUses e 0 st.vars }
      match e with
      | .call _ _ | .const _ => (lowerExp tbl defs true e st0).2
      | .one => st0.emit (.retOne [] 0)
      | _ => let (sRes, st1) := lowerExp tbl defs false e st0; st1.emit (.ret sRes 0) := by
  cases e <;> (rw [lowerFn] <;> first | rfl | (intro _ _ h; nomatch h) | (intro _ h; nomatch h) | (intro h; nomatch h))

private theorem lowerExp_call_unboxed_nonTail_eq (tbl : TyTable) (defs : Array Def)
    (f : Nat) (arg : Exp) (st : LowerSt) {df : Def} {leaves : List Exp}
    (hdf : defs[f]? = some df) (hk : rightSpineDepth tbl df > 0)
    (hsp : splitRightSpineExp (rightSpineDepth tbl df) arg = some leaves) :
    lowerExp tbl defs false (.call f arg) st =
      let k := rightSpineDepth tbl df
      let (leafSlots, st1) := lowerExpList tbl defs leaves st
      let fromSlot := st1.top + 1
      let arity := 2 * k + 1
      let top1 := Nat.max st1.top (fromSlot + arity)
      let src := buildUnboxedSrc fromSlot k leafSlots
      let (movOps, newTop) := emitParallelMoves fromSlot top1 src
      let st2 := ((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)
      (newTop, { (st2.emit (.pay 1)).emit (.call (.localFun f true) st1.top arity newTop) with top := newTop + 1 }) := by
  rw [lowerExp]; simp only [hdf, hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; split <;> simp_all

private theorem lowerExp_call_unboxed_tail_eq (tbl : TyTable) (defs : Array Def)
    (f : Nat) (arg : Exp) (st : LowerSt) {df : Def} {leaves : List Exp}
    (hdf : defs[f]? = some df) (hk : rightSpineDepth tbl df > 0)
    (hsp : splitRightSpineExp (rightSpineDepth tbl df) arg = some leaves) :
    lowerExp tbl defs true (.call f arg) st =
      let k := rightSpineDepth tbl df
      let (leafSlots, st1) := lowerExpList tbl defs leaves st
      let arity := 2 * k + 1
      let top1 := Nat.max st1.top (1 + arity)
      let src := buildUnboxedSrc 1 k leafSlots
      let (movOps, newTop) := emitParallelMoves 1 top1 src
      let st2 := ((st1.emitAll movOps).emit (.pay k)).emit (.bumpCells k)
      (0, { st2.emit (.tailCall (.localFun f true) 0 arity) with top := newTop }) := by
  rw [lowerExp]; simp only [hdf, hk, ↓reduceDIte, ↓reduceIte, Nat.zero_add]; split <;> simp_all

private theorem lowerExp_call_boxed_eq (tbl : TyTable) (defs : Array Def) (isTail : Bool)
    (f : Nat) (arg : Exp) (st : LowerSt) {df : Def}
    (hdf : defs[f]? = some df)
    (hno : rightSpineDepth tbl df = 0 ∨ splitRightSpineExp (rightSpineDepth tbl df) arg = none) :
    lowerExp tbl defs isTail (.call f arg) st =
      let (sArg, st1) := lowerExp tbl defs false arg st
      let up := if isTail then 0 else st1.top
      let fromSlot := up + 1
      let top1 := Nat.max st1.top (fromSlot + 1)
      let (movOps, newTop) := emitParallelMoves fromSlot top1 #[sArg]
      let st2 := st1.emitAll movOps
      if isTail then
        (0, { st2.emit (.tailCall (.localFun f false) 0 1) with top := newTop })
      else
        let retSlot := newTop
        (retSlot, { (st2.emit (.pay 1)).emit (.call (.localFun f false) up 1 retSlot) with top := retSlot + 1 }) := by
  rw [lowerExp]; simp only [hdf]
  rcases hno with h0 | hnone
  · simp [h0]
  · by_cases hk : rightSpineDepth tbl df > 0
    · simp only [hk, ↓reduceDIte]; split <;> simp_all
    · simp [hk]

/-- Observable `FarRunReport` / `IrRunReport` state fields (excluding internal call-stack `stackDepth`,
which `stepIr` leaves un-unwound on immediate `.noArm` halt). -/
private def SameObs (a b : EvalState) : Prop :=
  a.workLeft = b.workLeft ∧ a.toFarState = b.toFarState ∧ a.peakStack = b.peakStack

private theorem SameObs.refl (a : EvalState) : SameObs a a := ⟨rfl, rfl, rfl⟩

private theorem chargeWorkIr_zero (D : Nat) (est : EvalState) (fr : List IrFrame) :
    chargeWorkIr D 0 (IrState.ofEvalState est fr) = some (IrState.ofEvalState est fr) := by
  cases est; unfold chargeWorkIr chargeWork IrState.toEvalState IrState.withEvalState IrState.ofEvalState; simp

/-- Shared boxed-entry wrapper bridging `boxedEntry_exec` (at `pc = 0 .. k`) to `lowerFn_sim`
(at `pc = k`) for any 1-arg callee definition `df` (`df.arg = some argTy`). -/
private theorem boxedEntry_to_fnSim (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    {f rFuel : Nat} {df : Def} {argTy : Ty} {pv : State.PVal} {est : EvalState}
    (hdf : defs[f]? = some df)
    (harg : df.arg = some argTy)
    (hchkFn : checkFn tbl defs defs.size [] [argTy] df.ret df.tree = true)
    (hvpv : ValOk tbl pv argTy)
    (hnf : (evalFnAux cfg .leftToRight defs rFuel [] [pv] df.tree est).1 ≠ .fuelExhausted)
    (hfnSim : ∀ (origs : List State.Origin) (σK : SlotEnv) (estK : EvalState),
      let k := rightSpineDepth tbl df
      let st0 : LowerSt := { ops := boxedEntryOps k, nextLabel := 0, top := 2 * k + 2, vars := [] }
      TodoSpineMatch tbl (spineInitTodo k) [argTy] [pv] origs df.tree σK →
      applySpineReads cfg defs.size origs est = some estK →
      let (res, estRef') := evalFnAux cfg .leftToRight defs rFuel [] [pv] df.tree est
      res ≠ .typeErr ∧ ∃ steps t estIr',
        IrExecRet cfg (lowerFileCore tbl defs) f st0.ops.size σK estK steps t res estIr' ∧
        (match res with
         | .val _ => estIr' = estRef' ∧ estRef'.constFuel ≤ defs.size ∧ t + transPot defs.size estRef' + 3 ≤ transPot defs.size est
         | other => (other ≠ .outOfWork → SameObs estIr' estRef') ∧ estIr'.cellsBorn ≤ estRef'.cellsBorn ∧ (t = 0 ∨ t + 3 ≤ transPot defs.size est))) :
    let (res, estRef') := evalFnAux cfg .leftToRight defs rFuel [] [pv] df.tree est
    res ≠ .typeErr ∧ ∃ steps t estIr',
      IrExecRet cfg (lowerFileCore tbl defs) f 0 (SlotEnv.empty.set 1 pv) est steps t res estIr' ∧
      (match res with
       | .val _ => estIr' = estRef' ∧ estRef'.constFuel ≤ defs.size ∧ t + transPot defs.size estRef' + 3 ≤ transPot defs.size est
       | other => (other ≠ .outOfWork → SameObs estIr' estRef') ∧ estIr'.cellsBorn ≤ estRef'.cellsBorn ∧ (t = 0 ∨ t + 3 ≤ transPot defs.size est)) := by
  let file := lowerFileCore tbl defs
  let fFun := lowerDefCore tbl defs f df
  have hf_core : file.funs[f]? = some fFun := lowerFileCore_getElem? tbl defs hdf
  let k := rightSpineDepth tbl df
  have hdep_k : k ≤ spineDepthFromSpine tbl argTy df.tree := by
    simp only [k, rightSpineDepth, harg]; exact Nat.min_le_left _ _
  have hfun_unb : fFun.unboxedOpIdx = k := by simp [fFun, lowerDefCore, harg, k]
  have hgets : ∀ j, j < k → fFun.ops[j]? = some (.get (2 * j + 1) (2 * j + 2) (2 * j + 3)) := by
    intro j hj
    exact (lowerDefCore_struct tbl defs f df).2.2 j (hfun_unb.symm ▸ hj)
  by_cases hk : k = 0
  · have htodo0 : TodoSpineMatch tbl (spineInitTodo k) [argTy] [pv] [] df.tree (SlotEnv.empty.set 1 pv) := by
      rw [hk]; simp only [spineInitTodo, spineInitTodoFrom, Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
      refine TodoSpineMatch.plain rfl rfl fun i hi => ?_
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨Nat.one_ne_zero, SlotEnv.set_self _ _ _, hvpv⟩
    have hsim := hfnSim [] (SlotEnv.empty.set 1 pv) est htodo0 rfl
    simp only [boxedEntryOps_size, show rightSpineDepth tbl df = 0 from hk] at hsim
    exact hsim
  · have hk_pos : 0 < k := by omega
    obtain ⟨leaves, origs, hsp⟩ := spineUnpack_of_depth tbl k argTy df.tree pv (by omega) hvpv
    have hlenO : origs.length = k := (spineUnpack_lengths k pv leaves origs hsp).2
    have hbox := boxedEntry_exec (cfg := cfg) (est := est) hf_core hgets hsp
    rw [lowerFileCore_size] at hbox
    cases hap : applySpineReads cfg defs.size origs est with
    | none =>
      simp only [hap] at hbox
      obtain ⟨steps, estH, hexec, hcbH⟩ := hbox
      have hoow : (evalFnAux cfg .leftToRight defs rFuel [] [pv] df.tree est).1 = .outOfWork :=
        spinePrefix_outOfWork_of_reads_none tbl cfg defs df.tree rFuel defs.size [] [] [pv] [argTy] df.ret origs est
          (by intro h; simp [h] at hlenO; omega) hchkFn hap hnf
          (Or.inl ⟨argTy, pv, leaves, rfl, rfl, hvpv, by omega, hlenO ▸ hsp⟩)
      have hrb := evalFnAux_resourceBound cfg .leftToRight defs rFuel [] [pv] df.tree est
      rcases hev : evalFnAux cfg .leftToRight defs rFuel [] [pv] df.tree est with ⟨res, estRef'⟩
      rw [hev] at hoow hrb; dsimp only at hoow hrb; subst hoow
      refine ⟨RawOutcome.noConfusion, steps, 0, estH, hexec.toReturn_of_halt (fun _ h => nomatch h),
        fun h => absurd rfl h, by rw [hcbH]; exact hrb.born_ge, Or.inl rfl⟩
    | some estK =>
      simp only [hap] at hbox
      obtain ⟨σK, hexec, hleavesK⟩ := hbox
      have htodoK : TodoSpineMatch tbl (spineInitTodo k) [argTy] [pv] origs df.tree σK :=
        TodoSpineMatch.fromSpine (j := 0) (k := k) hk_pos (by omega) hvpv (by omega) (by simpa [hlenO] using hsp)
          (fun i hi => by simpa [Nat.zero_add] using hleavesK i (by omega))
      have hsim := hfnSim origs σK estK htodoK hap
      rcases hev : evalFnAux cfg .leftToRight defs rFuel [] [pv] df.tree est with ⟨res, estRef'⟩
      rw [hev] at hsim; dsimp only at hsim ⊢
      obtain ⟨hneT, steps2, t2, estIr', hret2, hrest2⟩ := hsim
      simp only [boxedEntryOps_size] at hret2
      exact ⟨hneT, k + steps2, t2, estIr', by simpa using hexec.transReturn hret2, hrest2⟩

/-! ### 6C-2. Acyclic Strong-Induction Compiler Simulation (`lowerExp_sim_step` .. `lowerFn_sim_step`, `lower_sim_all`) -/

private def ExpSimProp (tbl : TyTable) (cfg : FarConfig) (defs : Array Def) (rFuel : Nat) : Prop :=
  ∀ (funIdx cb : Nat) (fFun : IrFun)
    (ctx : List (Ty × Use)) (env : List EnvEntry) (e : Exp) (expected : Ty)
    (st : LowerSt) (σ : SlotEnv) (est : EvalState),
    (lowerFileCore tbl defs).funs[funIdx]? = some fFun →
    OpsExtends (lowerExp tbl defs false e st).2.ops fFun.ops →
    1 ≤ st.top →
    VarsSlotInv st.top st.vars →
    VarsNonzero st.vars →
    (∀ i (hi : i < st.vars.length), countVar i e ≤ st.vars[i].remUses) →
    cb ≤ defs.size →
    est.constFuel ≤ defs.size →
    checkExp tbl defs cb ctx e expected = true →
    EnvExpOk tbl ctx env e →
    EnvSlotMatch st.vars env σ →
    (evalExpAux cfg .leftToRight defs rFuel env false e est).1 ≠ .fuelExhausted →
    let (sRes, st') := lowerExp tbl defs false e st
    let (res, env', est') := evalExpAux cfg .leftToRight defs rFuel env false e est
    match res with
    | .val pv =>
      ∃ steps t σ',
        IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st'.ops.size σ est steps t (.inl (σ', est')) ∧
        sRes ≠ 0 ∧ σ' sRes = some pv ∧
        EnvSlotMatch st'.vars env' σ' ∧
        ExpFramePreserved st σ σ' ∧
        est'.constFuel ≤ defs.size ∧
        t + transPot defs.size est' ≤ transPot defs.size est
    | other =>
      other ≠ .typeErr ∧ ∃ steps t estIr',
        IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st'.ops.size σ est steps t (.inr (other, estIr')) ∧
        (other ≠ .outOfWork → SameObs estIr' est') ∧
        estIr'.cellsBorn ≤ est'.cellsBorn ∧
        t ≤ transPot defs.size est

private def ExpListSimProp (tbl : TyTable) (cfg : FarConfig) (defs : Array Def) (rFuel : Nat) : Prop :=
  ∀ (funIdx cb : Nat) (fFun : IrFun)
    (ctx : List (Ty × Use)) (env : List EnvEntry) (es : List Exp) (esTys : List Ty)
    (hlenT : esTys.length = es.length)
    (st : LowerSt) (σ : SlotEnv) (est : EvalState),
    (lowerFileCore tbl defs).funs[funIdx]? = some fFun →
    OpsExtends (lowerExpList tbl defs es st).2.ops fFun.ops →
    1 ≤ st.top →
    VarsSlotInv st.top st.vars →
    VarsNonzero st.vars →
    (∀ i (hi : i < st.vars.length), countVarList i es ≤ st.vars[i].remUses) →
    cb ≤ defs.size →
    est.constFuel ≤ defs.size →
    (∀ i (hi : i < es.length), checkExp tbl defs cb ctx es[i] (esTys[i]'(hlenT ▸ hi)) = true) →
    EnvExpOkList tbl ctx env es →
    EnvSlotMatch st.vars env σ →
    (evalExpListAux cfg defs rFuel env es est).1 ≠ .fuelExhausted →
    let (ss, st') := lowerExpList tbl defs es st
    let (res, vals, env', est') := evalExpListAux cfg defs rFuel env es est
    match res with
    | .val _ =>
      ∃ steps t σ',
        IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st'.ops.size σ est steps t (.inl (σ', est')) ∧
        ∃ hssz : ss.size = es.length, ∃ hlenV : vals.length = es.length,
          (∀ i (hi : i < es.length),
            σ' (ss[i]'(hssz ▸ hi)) = some (vals[i]'(hlenV ▸ hi)) ∧
            ValOk tbl (vals[i]'(hlenV ▸ hi)) (esTys[i]'(hlenT ▸ hi))) ∧
          EnvSlotMatch st'.vars env' σ' ∧
          ExpFramePreserved st σ σ' ∧
          est'.constFuel ≤ defs.size ∧
          t + transPot defs.size est' ≤ transPot defs.size est
    | other =>
      other ≠ .typeErr ∧ ∃ steps t estIr',
        IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st'.ops.size σ est steps t (.inr (other, estIr')) ∧
        (other ≠ .outOfWork → SameObs estIr' est') ∧
        estIr'.cellsBorn ≤ est'.cellsBorn ∧
        t ≤ transPot defs.size est

private def BodySimProp (tbl : TyTable) (cfg : FarConfig) (defs : Array Def) (rFuel : Nat) : Prop :=
  ∀ (funIdx cb : Nat) (fFun : IrFun)
    (ctx : List (Ty × Use)) (env : List EnvEntry) (e : Exp) (expected : Ty)
    (st : LowerSt) (σ : SlotEnv) (est : EvalState),
    (lowerFileCore tbl defs).funs[funIdx]? = some fFun →
    OpsExtends
      (match e with
       | .call _ _ | .const _ => (lowerExp tbl defs true e st).2
       | .one => st.emit (.retOne [] 0)
       | _ => let (sRes, st1) := lowerExp tbl defs false e st; st1.emit (.ret sRes 0)).ops fFun.ops →
    1 ≤ st.top →
    VarsSlotInv st.top st.vars →
    VarsNonzero st.vars →
    (∀ i (hi : i < st.vars.length), countVar i e ≤ st.vars[i].remUses) →
    cb ≤ defs.size →
    est.constFuel ≤ defs.size →
    cb ≤ est.constFuel →
    checkExp tbl defs cb ctx e expected = true →
    EnvExpOk tbl ctx env e →
    EnvSlotMatch st.vars env σ →
    (evalExpAux cfg .leftToRight defs rFuel env true e est).1 ≠ .fuelExhausted →
    let (res, _, est') := evalExpAux cfg .leftToRight defs rFuel env true e est
    res ≠ .typeErr ∧ ∃ steps t estIr',
      IrExecRet cfg (lowerFileCore tbl defs) funIdx st.ops.size σ est steps t res estIr' ∧
      (match res with
       | .val _ => estIr' = est' ∧ est'.constFuel ≤ defs.size ∧ t + transPot defs.size est' ≤ transPot defs.size est + 1
       | other => (other ≠ .outOfWork → SameObs estIr' est') ∧ estIr'.cellsBorn ≤ est'.cellsBorn ∧ t ≤ transPot defs.size est + 1)

private def FnSimProp (tbl : TyTable) (cfg : FarConfig) (defs : Array Def) (rFuel : Nat) : Prop :=
  ∀ (funIdx cb : Nat) (fFun : IrFun)
    (ctx : List (Ty × Use)) (env : List EnvEntry)
    (todoSlots : List Slot) (todoTys : List Ty) (todoVals : List State.PVal)
    (origs : List State.Origin) (retTy : Ty) (fn : Fn)
    (st : LowerSt) (σ : SlotEnv) (estRef estIr : EvalState),
    (lowerFileCore tbl defs).funs[funIdx]? = some fFun →
    OpsExtends (lowerFn tbl defs funIdx todoSlots todoTys fn st).ops fFun.ops →
    1 ≤ st.top →
    LabelsBelow st.ops st.nextLabel →
    FnSlotInv st.top todoSlots st.vars →
    checkFn tbl defs cb ctx todoTys retTy fn = true →
    EnvFreshOk tbl ctx env →
    FnEnvSlotMatch st.vars env σ →
    TodoSpineMatch tbl todoSlots todoTys todoVals origs fn σ →
    applySpineReads cfg defs.size origs estRef = some estIr →
    cb ≤ defs.size →
    estRef.constFuel ≤ defs.size →
    (todoVals = [] → cb ≤ estRef.constFuel) →
    (evalFnAux cfg .leftToRight defs rFuel env todoVals fn estRef).1 ≠ .fuelExhausted →
    let (res, estRef') := evalFnAux cfg .leftToRight defs rFuel env todoVals fn estRef
    res ≠ .typeErr ∧ ∃ steps t estIr',
      IrExecRet cfg (lowerFileCore tbl defs) funIdx st.ops.size σ estIr steps t res estIr' ∧
      (match res with
       | .val _ =>
         estIr' = estRef' ∧ estRef'.constFuel ≤ defs.size ∧
         t + transPot defs.size estRef' + (if todoVals.isEmpty then 0 else 3) ≤
           transPot defs.size estRef + (if todoVals.isEmpty then 1 else 0)
       | other =>
         (other ≠ .outOfWork → SameObs estIr' estRef') ∧ estIr'.cellsBorn ≤ estRef'.cellsBorn ∧
         (if todoVals.isEmpty then t ≤ transPot defs.size estRef + 1
          else (t = 0 ∨ t + 3 ≤ transPot defs.size estRef)))

private def AllSimProp (tbl : TyTable) (cfg : FarConfig) (defs : Array Def) (rFuel : Nat) : Prop :=
  ExpSimProp tbl cfg defs rFuel ∧ ExpListSimProp tbl cfg defs rFuel ∧
  BodySimProp tbl cfg defs rFuel ∧ FnSimProp tbl cfg defs rFuel

/-- Non-tail expression simulation (`isTail = false`): `lowerExp` matches `evalExpAux` identically
on every well-typed expression, with exact `EvalState` agreement on `.val`, `SameObs` on `.noArm`,
`cellsBorn ≤` on `.outOfWork`, frame preservation, and transition potential `t + transPot est' ≤ transPot est`. -/
private theorem lowerExp_sim_step (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (hdefs : checkDefs tbl defs = true)
    (hwin : ∀ d ∈ defs.toList, rightSpineDepth tbl d < cfg.window)
    (rFuel : Nat) (hIH : ∀ f, f < rFuel → AllSimProp tbl cfg defs f) :
    ExpSimProp tbl cfg defs rFuel := by
  intro funIdx cb fFun ctx env e expected st σ est hf hextF htop0 hv hnz hcnt hcb hcf hchk henv hmatch hnf
  have hfile_sz : (lowerFileCore tbl defs).funs.size = defs.size := lowerFileCore_size tbl defs
  cases rFuel with
  | zero => exact absurd rfl hnf
  | succ rFuel' =>
    match e with
    | .var i =>
      rw [lowerExp] at hextF ⊢
      simp only [evalExpAux] at hnf ⊢
      simp only [checkExp] at hchk
      cases hci : ctx[i]? with
      | none => simp [hci] at hchk
      | some pair =>
        rcases pair with ⟨varTy, u⟩
        obtain ⟨hi_ctx, hct_eq⟩ := List.getElem?_eq_some_iff.mp hci
        have hi_env : i < env.length := by have := henv.1; omega
        have hi_vars : i < st.vars.length := by have := hmatch.1; omega
        obtain ⟨huse_e, _, hnev_e, honce_e⟩ := henv.2 i hi_env
        simp only [hct_eq] at huse_e hnev_e honce_e
        obtain ⟨huse_v, hseen_v, hval_v⟩ := hmatch.2 i hi_vars
        have hrem_pos : 0 < st.vars[i].remUses := by
          have := hcnt i hi_vars; simp only [countVar, beq_self_eq_true, ↓reduceIte] at this; omega
        have hσ_v : σ st.vars[i].slot = some env[i].val := hval_v hrem_pos
        have hslot_ne0 : st.vars[i].slot ≠ 0 := hnz i hi_vars
        simp only [List.getElem?_eq_getElem hi_vars, List.getElem?_eq_getElem hi_env] at hextF hnf ⊢
        -- Helper for finishing `.mov` vs steal after optional `.pay 1`:
        have hfinish : ∀ (st1 : LowerSt) (est1 : EvalState) (env1 : List EnvEntry) (k1 : Nat),
            st1.top = st.top → st1.vars = st.vars →
            EnvSlotMatch (st.vars.set i { st.vars[i] with seenFirst := true, remUses := st.vars[i].remUses - 1 }) env1 σ →
            IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st1.ops.size σ est k1 0 (.inl (σ, est1)) →
            est1.constFuel ≤ defs.size →
            transPot defs.size est1 ≤ transPot defs.size est →
            OpsExtends (let v' := { st.vars[i] with seenFirst := true, remUses := st.vars[i].remUses - 1 };
              let st2 := { st1 with vars := st1.vars.set i v' };
              (if st.vars[i].remUses > 1 then (st2.top, { st2.emit (.mov st2.top st.vars[i].slot) with top := st2.top + 1 }) else (st.vars[i].slot, st2)).2).ops fFun.ops →
            let v' := { st.vars[i] with seenFirst := true, remUses := st.vars[i].remUses - 1 }
            let st2 := { st1 with vars := st1.vars.set i v' }
            let (sRes, st') := if st.vars[i].remUses > 1 then (st2.top, { st2.emit (.mov st2.top st.vars[i].slot) with top := st2.top + 1 }) else (st.vars[i].slot, st2)
            ∃ steps t σ',
              IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st'.ops.size σ est steps t (.inl (σ', est1)) ∧
              sRes ≠ 0 ∧ σ' sRes = some env[i].val ∧
              EnvSlotMatch st'.vars env1 σ' ∧ ExpFramePreserved st σ σ' ∧
              est1.constFuel ≤ defs.size ∧ t + transPot defs.size est1 ≤ transPot defs.size est := by
          intro st1 est1 env1 k1 hst1_top hst1_vars hmatch2' hex1 hcf1 hpot1 hext2
          dsimp only at hext2 ⊢
          let v' : LowerVar := { st.vars[i] with seenFirst := true, remUses := st.vars[i].remUses - 1 }
          let st2 : LowerSt := { st1 with vars := st1.vars.set i v' }
          have hmatch2 : EnvSlotMatch st2.vars env1 σ := by simpa [st2, hst1_vars] using hmatch2'
          by_cases hgt1 : st.vars[i].remUses > 1
          · simp only [hgt1, ↓reduceIte] at hext2 ⊢
            have hop : fFun.ops[st1.ops.size]? = some (.mov st2.top st.vars[i].slot) := opsExtends_push_getElem? hext2
            have hstep := exec_mov (cfg := cfg) (est := est1) hf hop hσ_v
            have hdst_ne0 : st2.top ≠ 0 :=
              Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (by show 1 ≤ st1.top; rw [hst1_top]; exact htop0))
            have hown : SlotOwned (st2.top + 1) st2.vars st2.top := by
              refine ⟨Nat.lt_succ_self _, fun _ j hj hr => ?_⟩
              have hj0 : j < st.vars.length := by simpa [st2, hst1_vars] using hj
              have hlt : st2.vars[j].slot < st.top := by
                by_cases hji : j = i
                · subst hji; simp only [st2, hst1_vars, List.getElem_set_self]; exact hv.1 j hj0 hrem_pos
                · simp only [st2, hst1_vars, List.getElem_set_ne (Ne.symm hji)] at hr ⊢; exact hv.1 j hj0 hr
              rw [show st2.top = st.top from hst1_top]; exact Nat.ne_of_lt hlt
            refine ⟨k1 + 1, 0, σ.set st2.top env[i].val, by simpa [st2] using hex1.trans hstep,
              hdst_ne0, SlotEnv.set_self _ _ _,
              envSlotMatch_set_owned hmatch2 hown hdst_ne0,
              expFramePreserved_set_fresh (expFramePreserved_refl st σ) (by rw [show st2.top = st.top from hst1_top]; exact Nat.le_refl _),
              hcf1, by simpa using hpot1⟩
          · simp only [hgt1, ↓reduceIte] at hext2 ⊢
            exact ⟨k1, 0, σ, hex1, hslot_ne0, hσ_v, hmatch2, expFramePreserved_refl st σ, hcf1, by simpa using hpot1⟩
        cases hu : u with
        | never =>
          have := hnev_e hu; simp [countVar] at this
        | once =>
          have hc1 := honce_e hu; simp only [countVar, beq_self_eq_true, ↓reduceIte] at hc1
          have hentry_use : env[i].use = .once := huse_e.trans hu
          have hv_use : st.vars[i].use = .once := huse_v.trans hentry_use
          cases hused : env[i].used
          · have hv_seen : st.vars[i].seenFirst = false := hseen_v.trans hused
            have hcond : (st.vars[i].use == .many && st.vars[i].seenFirst) = false := by rw [hv_use, hv_seen]; rfl
            simp only [hcond, hentry_use, Bool.false_eq_true, ↓reduceIte] at hextF ⊢
            exact hfinish st est (env.set i { val := env[i].val, use := .once, used := true }) 0 rfl rfl
              (envSlotMatch_set hi_vars hmatch hv_use rfl (fun _ => hσ_v))
              (IrExecPc.refl _ _ _ _ _ _) hcf (Nat.le_refl _) hextF
          · rw [hused] at hc1; simp at hc1
        | many =>
          have hentry_use : env[i].use = .many := huse_e.trans hu
          have hv_use : st.vars[i].use = .many := huse_v.trans hentry_use
          cases hused : env[i].used
          · have hv_seen : st.vars[i].seenFirst = false := hseen_v.trans hused
            have hcond : (st.vars[i].use == .many && st.vars[i].seenFirst) = false := by rw [hv_use, hv_seen]; rfl
            simp only [hcond, hentry_use, Bool.false_eq_true, ↓reduceIte] at hextF ⊢
            exact hfinish st est (env.set i { val := env[i].val, use := .many, used := true }) 0 rfl rfl
              (envSlotMatch_set hi_vars hmatch hv_use rfl (fun _ => hσ_v))
              (IrExecPc.refl _ _ _ _ _ _) hcf (Nat.le_refl _) hextF
          · have hv_seen : st.vars[i].seenFirst = true := hseen_v.trans hused
            have hcond : (st.vars[i].use == .many && st.vars[i].seenFirst) = true := by rw [hv_use, hv_seen]; rfl
            simp only [hcond, hentry_use, ↓reduceIte] at hextF ⊢
            have hext_pay : OpsExtends (st.emit (.pay 1)).ops fFun.ops := by
              by_cases hgt1 : st.vars[i].remUses > 1 <;> simp only [hgt1, ↓reduceIte] at hextF
              · exact (OpsExtends.push _ _).trans hextF
              · exact hextF
            have hop_pay : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext_pay
            cases hcw : chargeWork defs.size 1 est with
            | none =>
              exact ⟨RawOutcome.noConfusion, 1, 0, est, exec_pay_none hf hop_pay hcw,
                fun h => absurd rfl h, Nat.le_refl _, Nat.zero_le _⟩
            | some est1 =>
              dsimp only
              obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
              exact hfinish (st.emit (.pay 1)) est1 env 1 rfl rfl
                (envSlotMatch_set_var hi_vars hmatch huse_v hused.symm (fun _ => hσ_v))
                (by simpa using exec_pay_some (cfg := cfg) (σ := σ) hf hop_pay hcw) hcf1 (by omega) hextF
    | .one =>
      rw [lowerExp] at hextF ⊢
      simp only [evalExpAux] at hextF ⊢
      have hop : fFun.ops[st.ops.size]? = some (.one st.top []) := opsExtends_push_getElem? hextF
      have hdst_ne0 : st.top ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one htop0)
      refine ⟨1, 0, σ.set st.top .one, by simpa using exec_one (cfg := cfg) (est := est) hf hop,
        hdst_ne0, SlotEnv.set_self _ _ _,
        envSlotMatch_set_fresh htop0 (Nat.le_refl _) hv hmatch,
        expFramePreserved_set_fresh (expFramePreserved_refl st σ) (Nat.le_refl _), hcf, by omega⟩
    | .num n =>
      rw [lowerExp] at hextF ⊢
      simp only [evalExpAux]
      obtain ⟨_, hop1, hop2⟩ := opsExtends_emit2 hextF
      cases hcw : chargeWork defs.size 1 est with
      | none =>
        exact ⟨RawOutcome.noConfusion, 1, 0, est, exec_pay_none hf hop1 hcw,
          fun h => absurd rfl h, Nat.le_refl _, Nat.zero_le _⟩
      | some est1 =>
        dsimp only
        obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
        have hdst_ne0 : st.top ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one htop0)
        refine ⟨2, 0, σ.set st.top (.num n),
          by simpa using (exec_pay_some (cfg := cfg) (σ := σ) hf hop1 hcw).trans (exec_lit hf hop2),
          hdst_ne0, SlotEnv.set_self _ _ _,
          envSlotMatch_set_fresh htop0 (Nat.le_refl _) hv hmatch,
          expFramePreserved_set_fresh (expFramePreserved_refl st σ) (Nat.le_refl _), hcf1, by omega⟩
    | .inj side sub =>
      rw [lowerExp] at hextF ⊢
      simp only [checkExp] at hchk
      cases hs : shapeForm tbl expected with
      | none => simp [hs] at hchk
      | some u =>
        cases u with
        | top | u64 | bot | ref _ | and _ _ => simp [hs] at hchk
        | sum A B =>
          simp only [hs] at hchk
          have hst_sub := lowerExp_struct tbl defs false sub st htop0 hv hcnt
          rcases hl_sub : lowerExp tbl defs false sub st with ⟨sSub, st1⟩
          simp only [hl_sub] at hextF hst_sub ⊢
          obtain ⟨_, _, _, htop1, hv1, _, hown1, _⟩ := hst_sub
          obtain ⟨hown_s, hloc_s⟩ := hown1 trivial
          obtain ⟨hext_sub, hop1, hop2⟩ := opsExtends_emit2 hextF
          simp only [evalExpAux] at hnf ⊢
          rcases hev_sub : evalExpAux cfg .leftToRight defs rFuel' env false sub est with ⟨rSub, env1, st1E⟩
          simp only [hev_sub] at hnf ⊢
          have hnf_sub : rSub ≠ .fuelExhausted := by
            cases rSub <;> first | exact RawOutcome.noConfusion | exact hnf
          have hih := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env sub
            (if side then B else A) st σ est hf (by rw [hl_sub]; exact hext_sub) htop0 hv hnz hcnt hcb hcf hchk
            ⟨henv.1, henv.2⟩ hmatch (by rw [hev_sub]; exact hnf_sub)
          simp only [hl_sub, hev_sub] at hih
          cases rSub with
          | val pvSub =>
            obtain ⟨k1, t1, σ1, hex1, hs_ne0, hσ1, hm1, hfr1, hcf1, hpot1⟩ := hih
            cases hcw : chargeWork defs.size 1 st1E with
            | none =>
              exact ⟨RawOutcome.noConfusion, k1 + 1, t1, st1E,
                by simpa using hex1.trans (exec_pay_none hf hop1 hcw),
                fun h => absurd rfl h, Nat.le_refl _, by omega⟩
            | some st2E =>
              dsimp only
              obtain ⟨hcf2, hpot2⟩ := transPot_chargeWork Nat.zero_lt_one hcw
              rcases hali : allocInj side pvSub st2E with ⟨pv', st3E⟩
              dsimp only
              have hst3_fields : st3E.constFuel = st2E.constFuel ∧ transPot defs.size st3E = transPot defs.size st2E := by
                have hsf := allocSignsEval_state_fields [side] pvSub st2E
                simp only [allocSignsEval_cons, allocSignsEval_nil, hali] at hsf
                exact ⟨hsf.2.2.1, by simp [transPot, hsf.1, hsf.2.2.1]⟩
              refine ⟨k1 + 2, t1, σ1.set sSub pv',
                by simpa [Nat.add_assoc] using (hex1.trans (exec_pay_some hf hop1 hcw)).trans (exec_inj1 hf hop2 hσ1 hali),
                hs_ne0, SlotEnv.set_self _ _ _,
                envSlotMatch_set_owned hm1 hown_s hs_ne0,
                expFramePreserved_set_owned_loc hfr1 hs_ne0 hloc_s,
                by rw [hst3_fields.1]; exact hcf2, by rw [hst3_fields.2]; omega⟩
          | noArm | outOfWork | typeErr | fuelExhausted =>
            obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hih
            exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
    | .tup a b =>
      rw [lowerExp] at hextF ⊢
      simp only [checkExp] at hchk
      cases hs : shapeForm tbl expected with
      | none => simp [hs] at hchk
      | some u =>
        cases u with
        | top | u64 | bot | ref _ | sum _ _ => simp [hs] at hchk
        | and A B =>
          simp only [hs, Bool.and_eq_true] at hchk
          obtain ⟨hchkA, hchkB⟩ := hchk
          have hcntA : ∀ i (hi : i < st.vars.length), countVar i a ≤ st.vars[i].remUses := fun i hi => by
            have := hcnt i hi; simp only [countVar] at this; omega
          have hstA := lowerExp_struct tbl defs false a st htop0 hv hcntA
          rcases hlA : lowerExp tbl defs false a st with ⟨sa, st1⟩
          simp only [hlA] at hextF hstA ⊢
          obtain ⟨_, _, _, htop1, hv1, hvs1, hown1, _⟩ := hstA
          obtain ⟨hown_a, hloc_a⟩ := hown1 trivial
          have hnz1 : VarsNonzero st1.vars := fun i hi => by
            have hi0 : i < st.vars.length := hvs1.1 ▸ hi
            rw [(hvs1.2 i hi0).2.1]; exact hnz i hi0
          have hcntB : ∀ i (hi : i < st1.vars.length), countVar i b ≤ st1.vars[i].remUses := fun i hi => by
            have hi0 : i < st.vars.length := hvs1.1 ▸ hi
            have hc := hcnt i hi0; simp only [countVar] at hc
            have hr := (hvs1.2 i hi0).2.2; dsimp only at hr; omega
          have hstB := lowerExp_struct tbl defs false b st1 (Nat.le_trans htop0 htop1) hv1 hcntB
          rcases hlB : lowerExp tbl defs false b st1 with ⟨sb, st2⟩
          simp only [hlB] at hextF hstB ⊢
          obtain ⟨hext12, _, _, htop2, hv2, hvs2, _, _⟩ := hstB
          have hext_st2 : OpsExtends st2.ops fFun.ops := ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hextF
          have hext_st1 : OpsExtends st1.ops fFun.ops := hext12.trans hext_st2
          obtain ⟨henvA, hnextB⟩ := envExpOk_split_local (e := .tup a b) (fun _ => rfl) henv
          simp only [evalExpAux] at hnf ⊢
          rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false a est with ⟨ra, env1, st1E⟩
          simp only [hevA] at hnf ⊢
          have hnfA : ra ≠ .fuelExhausted := by cases ra <;> first | exact RawOutcome.noConfusion | exact hnf
          have hihA := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env a A st σ est
            hf (by rw [hlA]; exact hext_st1) htop0 hv hnz hcntA hcb hcf hchkA henvA hmatch (by rw [hevA]; exact hnfA)
          simp only [hlA, hevA] at hihA
          cases ra with
          | noArm | outOfWork | typeErr | fuelExhausted =>
            obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihA
            exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
          | val pva =>
            obtain ⟨k1, t1, σ1, hex1, hsa_ne0, hσ1a, hm1, hfr1, hcf1, hpot1⟩ := hihA
            have htsA := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env false a A est
              hcb (fun h => nomatch h) hchkA henvA
            rw [hevA] at htsA
            have henvB := hnextB (htsA.2 pva rfl).2
            rcases hevB : evalExpAux cfg .leftToRight defs rFuel' env1 false b st1E with ⟨rb, env2, st2E⟩
            simp only [hevB] at hnf ⊢
            have hnfB : rb ≠ .fuelExhausted := by cases rb <;> first | exact RawOutcome.noConfusion | exact hnf
            have hihB := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env1 b B st1 σ1 st1E
              hf (by rw [hlB]; exact hext_st2) (Nat.le_trans htop0 htop1) hv1 hnz1 hcntB hcb hcf1 hchkB henvB hm1 (by rw [hevB]; exact hnfB)
            simp only [hlB, hevB] at hihB
            cases rb with
            | noArm | outOfWork | typeErr | fuelExhausted =>
              obtain ⟨hneT, k2, t2, estIr', hex2, heq2, hcb2, hpot2⟩ := hihB
              exact ⟨hneT, k1 + k2, t1 + t2, estIr', (hex1.trans hex2).weaken_halt, heq2, hcb2, by omega⟩
            | val pvb =>
              obtain ⟨k2, t2, σ2, hex2, _, hσ2b, hm2, hfr2, hcf2, hpot2⟩ := hihB
              have hσ2a : σ2 sa = some pva := (hfr2 sa hown_a.1 (hown_a.2 hsa_ne0)).trans hσ1a
              obtain ⟨_, hop1, hop2⟩ := opsExtends_emit2 hextF
              cases hcw : chargeWork defs.size 1 st2E with
              | none =>
                exact ⟨RawOutcome.noConfusion, k1 + k2 + 1, t1 + t2, st2E,
                  by simpa [Nat.add_assoc] using (hex1.trans hex2).trans (exec_pay_none hf hop1 hcw),
                  fun h => absurd rfl h, Nat.le_refl _, by omega⟩
              | some st3E =>
                obtain ⟨hcf3, hpot3⟩ := transPot_chargeWork Nat.zero_lt_one hcw
                have hown_a2 : SlotOwned st2.top st2.vars sa := slotOwned_of_step hown_a htop2 hvs2
                refine ⟨k1 + k2 + 2, t1 + t2, σ2.set sa (allocTup pva pvb st3E).1,
                  by simpa [Nat.add_assoc] using ((hex1.trans hex2).trans (exec_pay_some hf hop1 hcw)).trans (exec_tup0 hf hop2 hσ2a hσ2b),
                  hsa_ne0, SlotEnv.set_self _ _ _,
                  envSlotMatch_set_owned hm2 hown_a2 hsa_ne0,
                  expFramePreserved_set_owned_loc (expFramePreserved_trans htop1 hvs1 hfr1 hfr2) hsa_ne0 hloc_a,
                  by simpa [allocTup] using hcf3, by dsimp only [allocTup, transPot] at hpot3 hpot2 hpot1 ⊢; omega⟩
    | .opr op a b =>
      simp only [checkExp, Bool.and_eq_true] at hchk
      obtain ⟨⟨_, hchkA⟩, hchkB⟩ := hchk
      obtain ⟨henvA, hnextB⟩ := envExpOk_split_local (e := .opr op a b) (fun _ => rfl) henv
      by_cases hbnum : ∃ imm, b = .num imm
      · rcases hbnum with ⟨imm, rfl⟩
        have hred : lowerExp tbl defs false (.opr op a (.num imm)) st =
            let (sa, st1) := lowerExp tbl defs false a st
            let dst := st1.top
            (dst, { ((st1.emit (.pay 1)).emit (.pay 1)).emit (.oprRI op dst sa imm) with top := dst + 1 }) := by
          rw [lowerExp]
        rw [hred] at hextF ⊢; dsimp only at hextF ⊢
        have hcntA : ∀ i (hi : i < st.vars.length), countVar i a ≤ st.vars[i].remUses := fun i hi => by
          have := hcnt i hi; simp only [countVar] at this; omega
        have hstA := lowerExp_struct tbl defs false a st htop0 hv hcntA
        rcases hlA : lowerExp tbl defs false a st with ⟨sa, st1⟩
        simp only [hlA] at hextF hstA ⊢
        obtain ⟨_, _, _, htop1, hv1, _, _, _⟩ := hstA
        have hext_st1 : OpsExtends st1.ops fFun.ops :=
          (((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans (OpsExtends.push _ _)).trans hextF
        simp only [evalExpAux] at hnf ⊢
        rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false a est with ⟨ra, env1, st1E⟩
        simp only [hevA] at hnf ⊢
        have hnfA : ra ≠ .fuelExhausted := by cases ra <;> first | exact RawOutcome.noConfusion | exact hnf
        have hihA := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env a .u64 st σ est
          hf (by rw [hlA]; exact hext_st1) htop0 hv hnz hcntA hcb hcf hchkA henvA hmatch (by rw [hevA]; exact hnfA)
        simp only [hlA, hevA] at hihA
        cases ra with
        | noArm | outOfWork | typeErr | fuelExhausted =>
          obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihA
          exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
        | val pva =>
          obtain ⟨k1, t1, σ1, hex1, _, hσ1a, hm1, hfr1, hcf1, hpot1⟩ := hihA
          have htsA := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env false a .u64 est
            hcb (fun h => nomatch h) hchkA henvA
          rw [hevA] at htsA
          obtain ⟨x, rfl⟩ := valOk_elim_u64 (show shapeForm tbl .u64 = some .u64 from rfl) (htsA.2 pva rfl).1
          cases rFuel' with
          | zero => exact absurd rfl hnf
          | succ rFuel'' =>
            simp only [evalExpAux] at hnf ⊢
            obtain ⟨_, hop1, hop2, hop3⟩ := opsExtends_emit3 hextF
            cases hcw1 : chargeWork defs.size 1 st1E with
            | none =>
              exact ⟨RawOutcome.noConfusion, k1 + 1, t1, st1E,
                by simpa using hex1.trans (exec_pay_none hf hop1 hcw1),
                fun h => absurd rfl h, Nat.le_refl _, by omega⟩
            | some st2E =>
              dsimp only
              obtain ⟨hcf2, hpot2⟩ := transPot_chargeWork Nat.zero_lt_one hcw1
              have hstep1 := exec_pay_some (cfg := cfg) (σ := σ1) hf hop1 hcw1
              cases hcw2 : chargeWork defs.size 1 st2E with
              | none =>
                exact ⟨RawOutcome.noConfusion, k1 + 2, t1, st2E,
                  by simpa [Nat.add_assoc] using (hex1.trans hstep1).trans (exec_pay_none hf hop2 hcw2),
                  fun h => absurd rfl h, Nat.le_refl _, by omega⟩
              | some st3E =>
                dsimp only
                obtain ⟨hcf3, hpot3⟩ := transPot_chargeWork Nat.zero_lt_one hcw2
                have hdst_ne0 : st1.top ≠ 0 :=
                  Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans htop0 htop1))
                refine ⟨k1 + 3, t1, σ1.set st1.top (opValToPVal (op.apply x imm)),
                  by simpa [Nat.add_assoc] using (((hex1.trans hstep1).trans (exec_pay_some hf hop2 hcw2)).trans (exec_oprRI hf hop3 hσ1a)),
                  hdst_ne0, SlotEnv.set_self _ _ _,
                  envSlotMatch_set_fresh (Nat.le_trans htop0 htop1) (Nat.le_refl _) hv1 hm1,
                  expFramePreserved_set_fresh hfr1 htop1, hcf3, by omega⟩
      · by_cases hanum : ∃ imm, a = .num imm
        · rcases hanum with ⟨imm, rfl⟩
          have hbn : ∀ imm', b ≠ .num imm' := fun imm' h => hbnum ⟨imm', h⟩
          have hred : lowerExp tbl defs false (.opr op (.num imm) b) st =
              let st0 := st.emit (.pay 1)
              let (sb, st1) := lowerExp tbl defs false b st0
              let dst := st1.top
              (dst, { (st1.emit (.pay 1)).emit (.oprIR op dst imm sb) with top := dst + 1 }) := by
            generalize h : lowerExp tbl defs false b (st.emit (.pay 1)) = rhs
            rw [lowerExp]
            · exact hbn
            all_goals rw [h]
          rw [hred] at hextF ⊢; dsimp only at hextF ⊢
          let st0 := st.emit (.pay 1)
          have hcntB : ∀ i (hi : i < st0.vars.length), countVar i b ≤ st0.vars[i].remUses := fun i hi => by
            have := hcnt i hi; simp only [countVar] at this; dsimp only [st0, LowerSt.emit]; omega
          have hstB := lowerExp_struct tbl defs false b st0 htop0 hv hcntB
          dsimp only [st0] at hstB
          rcases hlB : lowerExp tbl defs false b (st.emit (.pay 1)) with ⟨sb, st1⟩
          simp only [hlB] at hextF hstB ⊢
          obtain ⟨hext01, _, _, htop1, hv1, _, _, _⟩ := hstB
          have hext_st1 : OpsExtends st1.ops fFun.ops :=
            ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hextF
          have hext_st0 : OpsExtends st0.ops fFun.ops := hext01.trans hext_st1
          have hop0 : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext_st0
          simp only [evalExpAux] at hnf ⊢
          cases rFuel' with
          | zero => exact absurd rfl hnf
          | succ rFuel'' =>
            have hevNum : evalExpAux cfg .leftToRight defs (rFuel'' + 1) env false (.num imm) est =
                match chargeWork defs.size 1 est with
                | none => (.outOfWork, env, est)
                | some st' => (.val (.num imm), env, st') := rfl
            rw [hevNum] at hnf ⊢
            cases hcw0 : chargeWork defs.size 1 est with
            | none =>
              exact ⟨RawOutcome.noConfusion, 1, 0, est, exec_pay_none hf hop0 hcw0,
                fun h => absurd rfl h, Nat.le_refl _, Nat.zero_le _⟩
            | some est0 =>
              rw [hcw0] at hnf; dsimp only at hnf ⊢
              obtain ⟨hcf0, hpot0⟩ := transPot_chargeWork Nat.zero_lt_one hcw0
              have hstep0 : IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size st0.ops.size
                  σ est 1 0 (.inl (σ, est0)) := by simpa [st0] using exec_pay_some (cfg := cfg) (σ := σ) hf hop0 hcw0
              have henvB : EnvExpOk tbl ctx env b :=
                hnextB ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
              rcases hevB : evalExpAux cfg .leftToRight defs (rFuel'' + 1) env false b est0 with ⟨rb, env1, st1E⟩
              rw [hevB] at hnf; dsimp only at hnf ⊢
              have hnfB : rb ≠ .fuelExhausted := by cases rb <;> first | exact RawOutcome.noConfusion | exact hnf
              have hihB := (hIH (rFuel'' + 1) (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env b .u64 (st.emit (.pay 1)) σ est0
                hf (by rw [hlB]; exact hext_st1) htop0 hv hnz hcntB hcb hcf0 hchkB henvB hmatch (by rw [hevB]; exact hnfB)
              simp only [hlB, hevB] at hihB
              cases rb with
              | noArm | outOfWork | typeErr | fuelExhausted =>
                obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihB
                exact ⟨hneT, 1 + k1, t1, estIr', by simpa using (hstep0.trans hex1).weaken_halt, heq1, hcb1, by omega⟩
              | val pvb =>
                obtain ⟨k1, t1, σ1, hex1, _, hσ1b, hm1, hfr1, hcf1, hpot1⟩ := hihB
                have htsB := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs (rFuel'' + 1) cb ctx env false b .u64 est0
                  hcb (fun h => nomatch h) hchkB henvB
                rw [hevB] at htsB
                obtain ⟨y, rfl⟩ := valOk_elim_u64 (show shapeForm tbl .u64 = some .u64 from rfl) (htsB.2 pvb rfl).1
                obtain ⟨_, hop1, hop2⟩ := opsExtends_emit2 hextF
                cases hcw1 : chargeWork defs.size 1 st1E with
                | none =>
                  exact ⟨RawOutcome.noConfusion, 1 + k1 + 1, t1, st1E,
                    by simpa [Nat.add_assoc] using (hstep0.trans hex1).trans (exec_pay_none hf hop1 hcw1),
                    fun h => absurd rfl h, Nat.le_refl _, by omega⟩
                | some st2E =>
                  dsimp only
                  obtain ⟨hcf2, hpot2⟩ := transPot_chargeWork Nat.zero_lt_one hcw1
                  have hdst_ne0 : st1.top ≠ 0 :=
                    Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans htop0 htop1))
                  refine ⟨1 + k1 + 2, t1, σ1.set st1.top (opValToPVal (op.apply imm y)),
                    by simpa [Nat.add_assoc] using (((hstep0.trans hex1).trans (exec_pay_some hf hop1 hcw1)).trans (exec_oprIR hf hop2 hσ1b)),
                    hdst_ne0, SlotEnv.set_self _ _ _,
                    envSlotMatch_set_fresh (Nat.le_trans htop0 htop1) (Nat.le_refl _) hv1 hm1,
                    expFramePreserved_set_fresh hfr1 htop1, hcf2, by omega⟩
        · have hbn : ∀ imm', b ≠ .num imm' := fun imm' h => hbnum ⟨imm', h⟩
          have han : ∀ imm', a ≠ .num imm' := fun imm' h => hanum ⟨imm', h⟩
          have hred : lowerExp tbl defs false (.opr op a b) st =
              let (sa, st1) := lowerExp tbl defs false a st
              let (sb, st2) := lowerExp tbl defs false b st1
              let dst := st2.top
              (dst, { (st2.emit (.pay 1)).emit (.oprRR op dst sa sb) with top := dst + 1 }) := by
            generalize ha_eq : lowerExp tbl defs false a st = rA
            rw [lowerExp]
            · rw [ha_eq]
            · exact han
            · exact hbn
          rw [hred] at hextF ⊢; dsimp only at hextF ⊢
          have hcntA : ∀ i (hi : i < st.vars.length), countVar i a ≤ st.vars[i].remUses := fun i hi => by
            have := hcnt i hi; simp only [countVar] at this; omega
          have hstA := lowerExp_struct tbl defs false a st htop0 hv hcntA
          rcases hlA : lowerExp tbl defs false a st with ⟨sa, st1⟩
          simp only [hlA] at hextF hstA ⊢
          obtain ⟨_, _, _, htop1, hv1, hvs1, hown1, _⟩ := hstA
          obtain ⟨hown_a, _⟩ := hown1 trivial
          have hnz1 : VarsNonzero st1.vars := fun i hi => by
            have hi0 : i < st.vars.length := hvs1.1 ▸ hi
            rw [(hvs1.2 i hi0).2.1]; exact hnz i hi0
          have hcntB : ∀ i (hi : i < st1.vars.length), countVar i b ≤ st1.vars[i].remUses := fun i hi => by
            have hi0 : i < st.vars.length := hvs1.1 ▸ hi
            have hc := hcnt i hi0; simp only [countVar] at hc
            have hr := (hvs1.2 i hi0).2.2; dsimp only at hr; omega
          have hstB := lowerExp_struct tbl defs false b st1 (Nat.le_trans htop0 htop1) hv1 hcntB
          rcases hlB : lowerExp tbl defs false b st1 with ⟨sb, st2⟩
          simp only [hlB] at hextF hstB ⊢
          obtain ⟨hext12, _, _, htop2, hv2, _, _, _⟩ := hstB
          have hext_st2 : OpsExtends st2.ops fFun.ops := ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hextF
          have hext_st1 : OpsExtends st1.ops fFun.ops := hext12.trans hext_st2
          simp only [evalExpAux] at hnf ⊢
          rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false a est with ⟨ra, env1, st1E⟩
          simp only [hevA] at hnf ⊢
          have hnfA : ra ≠ .fuelExhausted := by cases ra <;> first | exact RawOutcome.noConfusion | exact hnf
          have hihA := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env a .u64 st σ est
            hf (by rw [hlA]; exact hext_st1) htop0 hv hnz hcntA hcb hcf hchkA henvA hmatch (by rw [hevA]; exact hnfA)
          simp only [hlA, hevA] at hihA
          cases ra with
          | noArm | outOfWork | typeErr | fuelExhausted =>
            obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihA
            exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
          | val pva =>
            obtain ⟨k1, t1, σ1, hex1, hsa_ne0, hσ1a, hm1, hfr1, hcf1, hpot1⟩ := hihA
            have htsA := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env false a .u64 est
              hcb (fun h => nomatch h) hchkA henvA
            rw [hevA] at htsA
            obtain ⟨x, rfl⟩ := valOk_elim_u64 (show shapeForm tbl .u64 = some .u64 from rfl) (htsA.2 pva rfl).1
            have henvB := hnextB (htsA.2 (.num x) rfl).2
            rcases hevB : evalExpAux cfg .leftToRight defs rFuel' env1 false b st1E with ⟨rb, env2, st2E⟩
            simp only [hevB] at hnf ⊢
            have hnfB : rb ≠ .fuelExhausted := by cases rb <;> first | exact RawOutcome.noConfusion | exact hnf
            have hihB := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env1 b .u64 st1 σ1 st1E
              hf (by rw [hlB]; exact hext_st2) (Nat.le_trans htop0 htop1) hv1 hnz1 hcntB hcb hcf1 hchkB henvB hm1 (by rw [hevB]; exact hnfB)
            simp only [hlB, hevB] at hihB
            cases rb with
            | noArm | outOfWork | typeErr | fuelExhausted =>
              obtain ⟨hneT, k2, t2, estIr', hex2, heq2, hcb2, hpot2⟩ := hihB
              exact ⟨hneT, k1 + k2, t1 + t2, estIr', (hex1.trans hex2).weaken_halt, heq2, hcb2, by omega⟩
            | val pvb =>
              obtain ⟨k2, t2, σ2, hex2, _, hσ2b, hm2, hfr2, hcf2, hpot2⟩ := hihB
              have htsB := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env1 false b .u64 st1E
                hcb (fun h => nomatch h) hchkB henvB
              rw [hevB] at htsB
              obtain ⟨y, rfl⟩ := valOk_elim_u64 (show shapeForm tbl .u64 = some .u64 from rfl) (htsB.2 pvb rfl).1
              have hσ2a : σ2 sa = some (.num x) := (hfr2 sa hown_a.1 (hown_a.2 hsa_ne0)).trans hσ1a
              obtain ⟨_, hop1, hop2⟩ := opsExtends_emit2 hextF
              cases hcw : chargeWork defs.size 1 st2E with
              | none =>
                exact ⟨RawOutcome.noConfusion, k1 + k2 + 1, t1 + t2, st2E,
                  by simpa [Nat.add_assoc] using (hex1.trans hex2).trans (exec_pay_none hf hop1 hcw),
                  fun h => absurd rfl h, Nat.le_refl _, by omega⟩
              | some st3E =>
                dsimp only
                obtain ⟨hcf3, hpot3⟩ := transPot_chargeWork Nat.zero_lt_one hcw
                have hdst_ne0 : st2.top ≠ 0 :=
                  Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans htop0 htop1) htop2))
                refine ⟨k1 + k2 + 2, t1 + t2, σ2.set st2.top (opValToPVal (op.apply x y)),
                  by simpa [Nat.add_assoc] using (((hex1.trans hex2).trans (exec_pay_some hf hop1 hcw)).trans (exec_oprRR hf hop2 hσ2a hσ2b)),
                  hdst_ne0, SlotEnv.set_self _ _ _,
                  envSlotMatch_set_fresh (Nat.le_trans (Nat.le_trans htop0 htop1) htop2) (Nat.le_refl _) hv2 hm2,
                  expFramePreserved_set_fresh (expFramePreserved_trans htop1 hvs1 hfr1 hfr2) (Nat.le_trans htop1 htop2),
                  hcf3, by omega⟩
    | .const c =>
      obtain ⟨dc, ec, hc_lt_cb, hdc, hdc_arg, hdc_tree, _, hdc_chk⟩ := checkExp_const_inv_local hdefs hchk
      rw [show lowerExp tbl defs false (.const c) st =
            (st.top, { (st.emit (.pay 1)).emit (.call (.localFun c false) st.top 0 st.top) with top := st.top + 1 })
            by rw [lowerExp]; rfl] at hextF ⊢
      dsimp only at hextF ⊢
      simp only [evalExpAux, Bool.false_eq_true, ↓reduceIte] at hnf ⊢
      obtain ⟨_, hop1, hop2⟩ := opsExtends_emit2 hextF
      cases hcw : chargeWork defs.size 1 est with
      | none =>
        exact ⟨RawOutcome.noConfusion, 1, 0, est, exec_pay_none hf hop1 hcw,
          fun h => absurd rfl h, Nat.le_refl _, Nat.zero_le _⟩
      | some est1 =>
        simp only [hcw, hdc, hdc_arg, hdc_tree] at hnf ⊢
        obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
        have hstep1 := exec_pay_some (cfg := cfg) (σ := σ) hf hop1 hcw
        let estCall : EvalState := { est1 with stackDepth := est1.stackDepth + 1, peakStack := Nat.max est1.peakStack (est1.stackDepth + 1) }
        have hcal_core : (lowerFileCore tbl defs).funs[c]? = some (lowerDefCore tbl defs c dc) :=
          lowerFileCore_getElem? tbl defs hdc
        have hext_cal : OpsExtends (match ec with
            | .call _ _ | .const _ => (lowerExp tbl defs true ec { ops := #[], nextLabel := 0, top := 1, vars := [] }).2
            | .one => ({ ops := #[], nextLabel := 0, top := 1, vars := [] } : LowerSt).emit (.retOne [] 0)
            | _ => let (sRes, st1) := lowerExp tbl defs false ec { ops := #[], nextLabel := 0, top := 1, vars := [] }; st1.emit (.ret sRes 0)).ops
            (lowerDefCore tbl defs c dc).ops := by
          unfold lowerDefCore; rw [hdc_arg, hdc_tree]; dsimp only; rw [lowerFn_body_eq]; exact OpsExtends.refl _
        have hcf1_eq : est1.constFuel = defs.size := evalFnAux_todo_ne_empty_constFuel Nat.zero_lt_one hcw
        change (evalExpAux cfg .leftToRight defs rFuel' [] true ec estCall).1 ≠ .fuelExhausted at hnf
        rcases hevC : evalExpAux cfg .leftToRight defs rFuel' [] true ec estCall with ⟨rc, _, estC⟩
        simp only [hevC] at hnf ⊢
        have hihC := (hIH rFuel' (Nat.lt_succ_self _)).2.2.1 c c (lowerDefCore tbl defs c dc)
          [] [] ec dc.ret { ops := #[], nextLabel := 0, top := 1, vars := [] } SlotEnv.empty estCall
          hcal_core hext_cal (Nat.le_refl 1)
          ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (by omega) (by dsimp only [estCall]; exact hcf1) (by dsimp only [estCall]; omega)
          hdc_chk ⟨rfl, fun _ h => nomatch h⟩ ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          (by rw [hevC]; exact hnf)
        rw [hevC] at hihC; dsimp only at hihC
        obtain ⟨hneT, kC, tC, estIrC, hretC, hrestC⟩ := hihC
        have hcall := IrExecPc.of_call (cfg := cfg) (file := lowerFileCore tbl defs) (σ := σ) (est := est1)
          hf hop2 hcal_core (by simpa [sliceArgs_zero_empty, estCall] using hretC)
        cases rc with
        | val pvc =>
          obtain ⟨heqC, hcfC, hpotC'⟩ := hrestC
          subst heqC
          have hdst_ne0 : st.top ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one htop0)
          refine ⟨1 + (kC + 1), tC + 2, σ.set st.top pvc,
            by simpa [Nat.add_assoc] using hstep1.trans hcall,
            hdst_ne0, SlotEnv.set_self _ _ _,
            envSlotMatch_set_fresh htop0 (Nat.le_refl _) hv hmatch,
            expFramePreserved_set_fresh (expFramePreserved_refl st σ) (Nat.le_refl _),
            hcfC, by dsimp only [transPot, estCall] at hpotC' hpot1 ⊢; omega⟩
        | noArm | outOfWork | typeErr | fuelExhausted =>
          obtain ⟨hobsC, hcbC, hpotC'⟩ := hrestC
          exact ⟨hneT, 1 + (kC + 1), tC + 1, estIrC,
            by simpa [Nat.add_assoc] using hstep1.trans hcall,
            fun hno => hobsC hno, by simpa using hcbC, by dsimp only [transPot, estCall] at hpotC' hpot1 ⊢; omega⟩
    | .call f arg =>
      obtain ⟨df, argTy, hdf, hdf_mem, hargTy, _, hchkArg, hchkFn⟩ := checkExp_call_inv_local hdefs hchk
      have hcntArg : ∀ i (hi : i < st.vars.length), countVar i arg ≤ st.vars[i].remUses := fun i hi => by
        simpa [countVar] using hcnt i hi
      -- Shared boxed call helper (used both when `k = 0` and when `splitRightSpineExp k arg = none`)
      have hboxed_case :
          let (sArg, st1) := lowerExp tbl defs false arg st
          let up := st1.top
          let fromSlot := up + 1
          let top1 := Nat.max st1.top (fromSlot + 1)
          let (movOps, newTop) := emitParallelMoves fromSlot top1 #[sArg]
          let st2 := st1.emitAll movOps
          let stF := { (st2.emit (.pay 1)).emit (.call (.localFun f false) up 1 newTop) with top := newTop + 1 }
          OpsExtends stF.ops fFun.ops →
          let (res, env', est') := evalExpAux cfg .leftToRight defs (rFuel' + 1) env false (.call f arg) est
          match res with
          | .val pv =>
            ∃ steps t σ',
              IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size stF.ops.size σ est steps t (.inl (σ', est')) ∧
              newTop ≠ 0 ∧ σ' newTop = some pv ∧
              EnvSlotMatch stF.vars env' σ' ∧ ExpFramePreserved st σ σ' ∧
              est'.constFuel ≤ defs.size ∧ t + transPot defs.size est' ≤ transPot defs.size est
          | other =>
            other ≠ .typeErr ∧ ∃ steps t estIr',
              IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size stF.ops.size σ est steps t (.inr (other, estIr')) ∧
              (other ≠ .outOfWork → SameObs estIr' est') ∧ estIr'.cellsBorn ≤ est'.cellsBorn ∧ t ≤ transPot defs.size est := by
        have hstA := lowerExp_struct tbl defs false arg st htop0 hv hcntArg
        rcases hlA : lowerExp tbl defs false arg st with ⟨sArg, st1⟩
        simp only [hlA] at hstA ⊢
        obtain ⟨_, _, _, htop1, hv1, _, hown1, _⟩ := hstA
        rcases hpm : emitParallelMoves (st1.top + 1) (Nat.max st1.top (st1.top + 1 + 1)) #[sArg] with ⟨movOps, newTop⟩
        intro hextB
        let st2 := st1.emitAll movOps
        have hext_st2 : OpsExtends st2.ops fFun.ops := ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hextB
        have hext_st1 : OpsExtends st1.ops fFun.ops := (OpsExtends.append _ _).trans hext_st2
        simp only [evalExpAux, Bool.false_eq_true, ↓reduceIte] at hnf ⊢
        rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false arg est with ⟨ra, env1, st1E⟩
        simp only [hevA] at hnf ⊢
        have hnfA : ra ≠ .fuelExhausted := by cases ra <;> first | exact RawOutcome.noConfusion | exact hnf
        have hihA := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env arg argTy st σ est
          hf (by rw [hlA]; exact hext_st1) htop0 hv hnz hcntArg hcb hcf hchkArg ⟨henv.1, henv.2⟩ hmatch (by rw [hevA]; exact hnfA)
        simp only [hlA, hevA] at hihA
        cases ra with
        | noArm | outOfWork | typeErr | fuelExhausted =>
          obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihA
          exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
        | val pvArg =>
          obtain ⟨k1, t1, σ1, hex1, _, hσ1a, hm1, hfr1, hcf1, hpot1⟩ := hihA
          have htsA := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env false arg argTy est
            hcb (fun h => nomatch h) hchkArg ⟨henv.1, henv.2⟩
          rw [hevA] at htsA
          have hvpv : ValOk tbl pvArg argTy := (htsA.2 pvArg rfl).1
          obtain ⟨σM, hexM, hsliceM, hnt_ge, hfrM⟩ :=
            exec_boxed_call_setup (isTail := false) hf (hown1 trivial).1.1 hσ1a hpm hext_st2
          simp only [Bool.false_eq_true, ↓reduceIte] at hsliceM
          obtain ⟨_, hop_pay, hop_call⟩ := opsExtends_emit2 hextB
          have hst2_sz : st2.ops.size = st1.ops.size + movOps.size := by simp [st2]
          rw [← hst2_sz] at hexM
          cases hcw : chargeWork defs.size 1 st1E with
          | none =>
            exact ⟨RawOutcome.noConfusion, k1 + movOps.size + 1, t1, st1E,
              by simpa [Nat.add_assoc] using (hex1.trans hexM).trans (exec_pay_none hf hop_pay hcw),
              fun h => absurd rfl h, Nat.le_refl _, by omega⟩
          | some st2E =>
            simp only [hcw, hdf, hargTy, Option.isSome_some, ↓reduceIte] at hnf ⊢
            obtain ⟨hcf2, hpot2⟩ := transPot_chargeWork Nat.zero_lt_one hcw
            have hstep_pay := exec_pay_some (cfg := cfg) (σ := σM) hf hop_pay hcw
            let estCall : EvalState := { st2E with stackDepth := st2E.stackDepth + 1, peakStack := Nat.max st2E.peakStack (st2E.stackDepth + 1) }
            change (evalFnAux cfg .leftToRight defs rFuel' [] [pvArg] df.tree estCall).1 ≠ .fuelExhausted at hnf
            have hcal_core : (lowerFileCore tbl defs).funs[f]? = some (lowerDefCore tbl defs f df) :=
              lowerFileCore_getElem? tbl defs hdf
            obtain ⟨htop0C, hlb0C, hfs0C, hextC, _⟩ := boxedCall_callee_init tbl defs f hargTy
            have hbox_fn := boxedEntry_to_fnSim tbl cfg defs hdf hargTy hchkFn hvpv hnf
              fun origs σK estK htodoK hapK =>
                (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 f defs.size (lowerDefCore tbl defs f df)
                  [] [] (spineInitTodo (rightSpineDepth tbl df)) [argTy] [pvArg] origs df.ret df.tree _ σK estCall estK
                  hcal_core hextC htop0C hlb0C hfs0C
                  hchkFn ⟨rfl, fun _ h => nomatch h⟩ (fnEnvSlotMatch_nil σK) htodoK hapK
                  (Nat.le_refl _) (by dsimp only [estCall]; exact hcf2) (fun h => nomatch h) hnf
            rcases hevF : evalFnAux cfg .leftToRight defs rFuel' [] [pvArg] df.tree estCall with ⟨rf, st3E⟩
            simp only [hevF] at hbox_fn ⊢
            obtain ⟨hneT, kF, tF, estIrF, hretF, hrestF⟩ := hbox_fn
            have hcall := IrExecPc.of_call (cfg := cfg) (file := lowerFileCore tbl defs) (σ := σM) (est := st2E)
              hf hop_call hcal_core (by simpa [hsliceM, estCall] using hretF)
            cases rf with
            | val pvf =>
              obtain ⟨heqF, hcfF, hpotF'⟩ := hrestF
              subst heqF
              have hnt_ne0 : newTop ≠ 0 :=
                Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans htop0 htop1) hnt_ge))
              have hmM : EnvSlotMatch st1.vars env1 σM :=
                ⟨hm1.1, fun i hi => let ⟨hu, hs, hvl⟩ := hm1.2 i hi
                  ⟨hu, hs, fun hr => (hfrM rfl _ (hv1.1 i hi hr)).trans (hvl hr)⟩⟩
              have hfr_end : ExpFramePreserved st σ (σM.set newTop pvf) := fun s hs hdisj => by
                have hs1 : s < st1.top := Nat.lt_of_lt_of_le hs htop1
                rw [SlotEnv.set_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hs1 hnt_ge)), hfrM rfl s hs1]
                exact hfr1 s hs hdisj
              refine ⟨k1 + movOps.size + 1 + (kF + 1), t1 + (tF + 2), σM.set newTop pvf,
                by simpa [Nat.add_assoc] using ((hex1.trans hexM).trans hstep_pay).trans hcall,
                hnt_ne0, SlotEnv.set_self _ _ _,
                envSlotMatch_set_fresh (Nat.le_trans htop0 htop1) hnt_ge hv1 hmM, hfr_end,
                hcfF, by dsimp only [transPot, estCall] at hpotF' hpot2 hpot1 ⊢; omega⟩
            | noArm | outOfWork | typeErr | fuelExhausted =>
              obtain ⟨hobsF, hcbF, hpotF⟩ := hrestF
              refine ⟨hneT, k1 + movOps.size + 1 + (kF + 1), t1 + (tF + 1), estIrF,
                by simpa [Nat.add_assoc] using ((hex1.trans hexM).trans hstep_pay).trans hcall,
                fun hno => hobsF hno, by simpa using hcbF, ?_⟩
              rcases hpotF with rfl | hle3 <;> (dsimp only [transPot, estCall] at * ; omega)
      -- Now dispatch on `rightSpineDepth tbl df` and `splitRightSpineExp`
      by_cases hk : rightSpineDepth tbl df > 0
      · cases hsp : splitRightSpineExp (rightSpineDepth tbl df) arg with
        | none =>
          rw [lowerExp_call_boxed_eq tbl defs false f arg st hdf (Or.inr hsp)] at hextF ⊢
          exact hboxed_case hextF
        | some leaves =>
          rw [lowerExp_call_unboxed_nonTail_eq tbl defs f arg st hdf hk hsp] at hextF ⊢
          dsimp only at hextF ⊢
          let k := rightSpineDepth tbl df
          change splitRightSpineExp k arg = some leaves at hsp
          have hlen_l : leaves.length = k + 1 := splitRightSpineExp_length k arg leaves hsp
          obtain ⟨leafTys, hlenT, hchkL, hpackTy⟩ := checkRightSpineSplit tbl defs cb ctx k arg leaves argTy hsp hchkArg
          have henvL : EnvExpOkList tbl ctx env leaves := envExpOkList_of_split hsp ⟨henv.1, henv.2⟩
          have hcntL : ∀ i (hi : i < st.vars.length), countVarList i leaves ≤ st.vars[i].remUses := fun i hi => by
            rw [splitRightSpineExp_countVar k arg leaves i hsp]; exact hcntArg i hi
          have hstL := lowerExpList_struct tbl defs leaves st htop0 hv hcntL
          rcases hlL : lowerExpList tbl defs leaves st with ⟨leafSlots, st1⟩
          simp only [hlL] at hextF hstL ⊢
          obtain ⟨_, _, _, htop1, hv1, _, hlsz, hlown, hlpair, _⟩ := hstL
          have hlsz' : leafSlots.size = k + 1 := by omega
          rcases hpm : emitParallelMoves (st1.top + 1) (Nat.max st1.top (st1.top + 1 + (2 * rightSpineDepth tbl df + 1)))
              (buildUnboxedSrc (st1.top + 1) (rightSpineDepth tbl df) leafSlots) with ⟨movOps, newTop⟩
          simp only [hpm] at hextF ⊢
          change emitParallelMoves (st1.top + 1) (Nat.max st1.top (st1.top + 1 + (2 * k + 1)))
              (buildUnboxedSrc (st1.top + 1) k leafSlots) = (movOps, newTop) at hpm
          let stM := st1.emitAll movOps
          let st2 := (stM.emit (.pay k)).emit (.bumpCells k)
          let stF := { (st2.emit (.pay 1)).emit (.call (.localFun f true) st1.top (2 * k + 1) newTop) with top := newTop + 1 }
          have hext_st2 : OpsExtends st2.ops fFun.ops := ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hextF
          have hext_stM : OpsExtends stM.ops fFun.ops := ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hext_st2
          have hext_st1 : OpsExtends st1.ops fFun.ops := (OpsExtends.append _ _).trans hext_stM
          have hsplit := evalExpAux_splitRightSpine cfg defs k rFuel' arg leaves env est hsp
          simp only [evalExpAux, Bool.false_eq_true, ↓reduceIte] at hnf ⊢
          obtain ⟨rL, leafVals, env1, st1E, hevL⟩ : ∃ a b c d, evalExpListAux cfg defs rFuel' env leaves est = (a, b, c, d) := ⟨_, _, _, _, rfl⟩
          simp only [hevL] at hsplit
          cases rL with
          | noArm | outOfWork | typeErr | fuelExhausted =>
            rw [hsplit] at hnf ⊢
            have hnfL : (evalExpListAux cfg defs rFuel' env leaves est).1 ≠ .fuelExhausted := by
              rw [hevL]; exact hnf
            have hihL := (hIH rFuel' (Nat.lt_succ_self _)).2.1 funIdx cb fFun ctx env leaves leafTys hlenT
              st σ est hf (by rw [hlL]; exact hext_st1) htop0 hv hnz hcntL hcb hcf hchkL henvL hmatch hnfL
            simp only [hlL, hevL] at hihL
            obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihL
            exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
          | val _ =>
            obtain ⟨hvlen, hpaid_eq⟩ := hsplit
            have hihL := (hIH rFuel' (Nat.lt_succ_self _)).2.1 funIdx cb fFun ctx env leaves leafTys hlenT
              st σ est hf (by rw [hlL]; exact hext_st1) htop0 hv hnz hcntL hcb hcf hchkL henvL hmatch (by rw [hevL]; exact RawOutcome.noConfusion)
            simp only [hlL, hevL] at hihL
            obtain ⟨k1, t1, σ1, hex1, hsszV, hlenV, hleafVals, hm1, hfr1, hcf1, hpot1⟩ := hihL
            obtain ⟨σM, hexM, hsliceM, hnt_ge, hfrM⟩ :=
              exec_unboxed_call_setup (isTail := false) hf hlsz' hvlen
                (fun i hi => (hlown i hi).1.1) hlpair
                (fun i hi => (hleafVals i (by omega)).1) hpm hext_stM
            have hstM_sz : stM.ops.size = st1.ops.size + movOps.size := by simp [stM]
            rw [← hstM_sz] at hexM
            obtain ⟨_, hop_pk, hop_bc⟩ := opsExtends_emit2 hext_st2
            obtain ⟨_, hop_p1, hop_call⟩ := opsExtends_emit2 hextF
            simp only [LowerSt.emit_ops_size, Nat.add_assoc] at hop_p1 hop_call
            cases hcwK : chargeWork defs.size k st1E with
            | none =>
              simp only [hcwK] at hpaid_eq
              rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false arg est with ⟨rA, envA, stAE⟩
              rw [hevA] at hpaid_eq; dsimp only at hpaid_eq hnf ⊢
              obtain ⟨hrA, hcbA⟩ := hpaid_eq
              subst hrA
              exact ⟨RawOutcome.noConfusion, k1 + movOps.size + 1, t1, st1E,
                by simpa [st2, Nat.add_assoc] using (hex1.trans hexM).trans (exec_pay_none hf hop_pk hcwK),
                fun h => absurd rfl h, hcbA, by omega⟩
            | some stPaid =>
              simp only [hcwK] at hpaid_eq
              rw [hpaid_eq] at hnf ⊢; dsimp only at hnf ⊢
              obtain ⟨hcfP, hpotP⟩ := transPot_chargeWork hk hcwK
              have hstep_pk := exec_pay_some (cfg := cfg) (σ := σM) hf hop_pk hcwK
              have hpack_st : (packRightSpine leafVals stPaid).2 = { stPaid with cellsBorn := stPaid.cellsBorn + k } := by
                have := packRightSpine_state leafVals stPaid (by intro h; simp [h] at hvlen)
                simpa [hvlen] using this
              rw [hpack_st] at hnf ⊢
              let stBumped : EvalState := { stPaid with cellsBorn := stPaid.cellsBorn + k }
              have hstep_bc : IrExecPc cfg (lowerFileCore tbl defs) funIdx (stM.ops.size + 1) (stM.ops.size + 2)
                  σM stPaid 1 0 (.inl (σM, stBumped)) := exec_bumpCells hf hop_bc
              cases hcw1 : chargeWork defs.size 1 stBumped with
              | none =>
                exact ⟨RawOutcome.noConfusion, k1 + movOps.size + 3, t1, stBumped,
                  by simpa [st2, Nat.add_assoc] using (((hex1.trans hexM).trans hstep_pk).trans hstep_bc).trans (exec_pay_none hf hop_p1 hcw1),
                  fun h => absurd rfl h, Nat.le_refl _, by omega⟩
              | some st2E =>
                have hcb2 : st2E.cellsBorn = stPaid.cellsBorn + k := chargeWork_cellsBorn_eq hcw1
                dsimp only [stBumped] at hcw1
                rw [hcw1] at hnf
                simp only [hdf, hargTy, Option.isSome_some, ↓reduceIte] at hnf ⊢
                obtain ⟨hcf2, hpot2⟩ := transPot_chargeWork Nat.zero_lt_one hcw1
                have hstep_p1 : IrExecPc cfg (lowerFileCore tbl defs) funIdx (stM.ops.size + 2) (stM.ops.size + 3)
                    σM stBumped 1 0 (.inl (σM, st2E)) := exec_pay_some hf hop_p1 hcw1
                let estCall : EvalState := { st2E with stackDepth := st2E.stackDepth + 1, peakStack := Nat.max st2E.peakStack (st2E.stackDepth + 1) }
                change (evalFnAux cfg .leftToRight defs rFuel' [] [(packRightSpine leafVals stPaid).1] df.tree estCall).1 ≠ .fuelExhausted at hnf
                have hvpv : ValOk tbl (packRightSpine leafVals stPaid).1 argTy :=
                  hpackTy leafVals stPaid (by omega) fun i hi => (hleafVals i (by omega)).2
                obtain ⟨origs, hspP, hboundO⟩ := spineUnpack_packRightSpine k leafVals stPaid hvlen
                have hlenO : origs.length = k := (spineUnpack_lengths k _ leafVals origs hspP).2
                have hk_win : k < cfg.window := hwin df hdf_mem
                have hapC : applySpineReads cfg defs.size origs estCall = some estCall := by
                  apply applySpineReads_fresh_within_window
                  intro o ho
                  obtain ⟨cid, rfl, hlo, _⟩ := hboundO o ho
                  exact ⟨cid, rfl, by dsimp only [estCall]; omega⟩
                have hcal_core : (lowerFileCore tbl defs).funs[f]? = some (lowerDefCore tbl defs f df) :=
                  lowerFileCore_getElem? tbl defs hdf
                obtain ⟨htop0C, hlb0C, hfs0C, hextC, hunb_eq⟩ := boxedCall_callee_init tbl defs f hargTy
                have htodoC : TodoSpineMatch tbl (spineInitTodo k) [argTy] [(packRightSpine leafVals stPaid).1]
                    origs df.tree (σM.sliceArgs st1.top (2 * k + 1)) :=
                  TodoSpineMatch.fromSpine (j := 0) (k := k) hk (by omega) hvpv
                    (by rw [hlenO]; simp only [k, rightSpineDepth, hargTy]; exact Nat.min_le_left _ _)
                    (by simpa [hlenO] using hspP)
                    (fun i hi => by simpa [Nat.zero_add] using hsliceM i (by omega))
                have hfnC := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 f defs.size (lowerDefCore tbl defs f df)
                  [] [] (spineInitTodo k) [argTy] [(packRightSpine leafVals stPaid).1] origs df.ret df.tree
                  _ (σM.sliceArgs st1.top (2 * k + 1)) estCall estCall
                  hcal_core hextC htop0C hlb0C hfs0C
                  hchkFn ⟨rfl, fun _ h => nomatch h⟩ (fnEnvSlotMatch_nil _) htodoC hapC
                  (Nat.le_refl _) (by dsimp only [estCall]; exact hcf2) (fun h => nomatch h) hnf
                rcases hevF : evalFnAux cfg .leftToRight defs rFuel' [] [(packRightSpine leafVals stPaid).1] df.tree estCall with ⟨rf, st3E⟩
                simp only [hevF] at hfnC ⊢
                obtain ⟨hneT, kF, tF, estIrF, hretF, hrestF⟩ := hfnC
                have hcall := IrExecPc.of_call (cfg := cfg) (file := lowerFileCore tbl defs)
                  hf hop_call hcal_core (by simpa [hunb_eq, estCall] using hretF)
                have hpre := (((hex1.trans hexM).trans hstep_pk).trans hstep_bc).trans hstep_p1
                cases rf with
                | val pvf =>
                  obtain ⟨heqF, hcfF, hpotF'⟩ := hrestF
                  subst heqF
                  have hnt_ne0 : newTop ≠ 0 :=
                    Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_trans htop0 htop1) hnt_ge))
                  have hmM : EnvSlotMatch st1.vars env1 σM :=
                    ⟨hm1.1, fun i hi => let ⟨hu, hs, hvl⟩ := hm1.2 i hi
                      ⟨hu, hs, fun hr => (hfrM rfl _ (hv1.1 i hi hr)).trans (hvl hr)⟩⟩
                  have hfr_end : ExpFramePreserved st σ (σM.set newTop pvf) := fun s hs hdisj => by
                    have hs1 : s < st1.top := Nat.lt_of_lt_of_le hs htop1
                    rw [SlotEnv.set_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hs1 hnt_ge)), hfrM rfl s hs1]
                    exact hfr1 s hs hdisj
                  refine ⟨k1 + movOps.size + 3 + (kF + 1), t1 + (tF + 2), σM.set newTop pvf,
                    by simpa [st2, Nat.add_assoc] using hpre.trans hcall,
                    hnt_ne0, SlotEnv.set_self _ _ _,
                    envSlotMatch_set_fresh (Nat.le_trans htop0 htop1) hnt_ge hv1 hmM, hfr_end,
                    hcfF, by
                      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hpotF'
                      dsimp only [transPot, estCall, stBumped] at hpotF' hpot2 hpotP hpot1 ⊢; omega⟩
                | noArm | outOfWork | typeErr | fuelExhausted =>
                  obtain ⟨hobsF, hcbF, hpotF⟩ := hrestF
                  refine ⟨hneT, k1 + movOps.size + 3 + (kF + 1), t1 + (tF + 1), estIrF,
                    by simpa [st2, Nat.add_assoc] using hpre.trans hcall,
                    fun hno => hobsF hno, by simpa using hcbF, ?_⟩
                  rcases hpotF with rfl | hle3 <;> (dsimp only [transPot, estCall, stBumped] at * ; omega)
      · rw [lowerExp_call_boxed_eq tbl defs false f arg st hdf (Or.inl (by omega))] at hextF ⊢
        exact hboxed_case hextF
/-- Left-to-right spine-leaf list simulation matching `lowerExpList` against `evalExpListAux`. -/
private theorem lowerExpList_sim_step (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (hdefs : checkDefs tbl defs = true)
    (_hwin : ∀ d ∈ defs.toList, rightSpineDepth tbl d < cfg.window)
    (rFuel : Nat) (hIH : ∀ f, f < rFuel → AllSimProp tbl cfg defs f)
    (hExp : ExpSimProp tbl cfg defs rFuel) :
    ExpListSimProp tbl cfg defs rFuel := by
  intro funIdx cb fFun ctx env es esTys hlenT st σ est hf hextF htop0 hv hnz hcnt hcb hcf hchk henv hmatch hnf
  match es with
  | [] =>
    rw [lowerExpList]
    simp only [evalExpListAux]
    exact ⟨0, 0, σ, IrExecPc.refl _ _ _ _ _ _, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      hmatch, expFramePreserved_refl st σ, hcf, by omega⟩
  | [e] =>
    rw [lowerExpList] at hextF ⊢
    rcases hlE : lowerExp tbl defs false e st with ⟨s, st1⟩
    have hlNil : lowerExpList tbl defs [] st1 = (#[], st1) := by rw [lowerExpList]
    simp only [hlE, hlNil] at hextF ⊢
    have hT0 : esTys.length = 1 := by simpa using hlenT
    have hchk0 : checkExp tbl defs cb ctx e (esTys[0]'(by omega)) = true := hchk 0 (by simp)
    have hcnt0 : ∀ i (hi : i < st.vars.length), countVar i e ≤ st.vars[i].remUses := fun i hi => by
      simpa [countVarList] using hcnt i hi
    have henv0 : EnvExpOk tbl ctx env e := envExpOk_of_singleton henv
    simp only [evalExpListAux] at hnf ⊢
    obtain ⟨re, env1, st1E, hevE⟩ : ∃ a b c, evalExpAux cfg .leftToRight defs rFuel env false e est = (a, b, c) := ⟨_, _, _, rfl⟩
    simp only [hevE] at hnf ⊢
    have hih := hExp funIdx cb fFun ctx env e (esTys[0]'(by omega))
      st σ est hf (by rw [hlE]; exact hextF) htop0 hv hnz hcnt0 hcb hcf hchk0 henv0 hmatch
      (by rw [hevE]; cases re <;> first | exact RawOutcome.noConfusion | exact hnf)
    simp only [hlE, hevE] at hih
    cases re with
    | val v =>
      obtain ⟨k1, t1, σ1, hex1, _, hσ1, hm1, hfr1, hcf1, hpot1⟩ := hih
      have hts := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel cb ctx env false e (esTys[0]'(by omega)) est
        hcb (fun h => nomatch h) hchk0 henv0
      rw [hevE] at hts
      refine ⟨k1, t1, σ1, hex1, rfl, rfl, fun i hi => ?_, hm1, hfr1, hcf1, hpot1⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      exact ⟨by simpa using hσ1, (hts.2 v rfl).1⟩
    | noArm | outOfWork | typeErr | fuelExhausted =>
      exact hih
  | e :: e2 :: rest =>
    cases rFuel with
    | zero => exact absurd rfl hnf
    | succ rFuel' =>
      rw [lowerExpList] at hextF ⊢
      have hcnt0 : ∀ i (hi : i < st.vars.length), countVar i e ≤ st.vars[i].remUses := fun i hi => by
        have := hcnt i hi; simp only [countVarList] at this; omega
      have hstE := lowerExp_struct tbl defs false e st htop0 hv hcnt0
      rcases hlE : lowerExp tbl defs false e st with ⟨s, st1⟩
      simp only [hlE] at hextF hstE ⊢
      obtain ⟨_, _, _, htop1, hv1, hstep1, hown1, _⟩ := hstE
      obtain ⟨hown_s, _⟩ := hown1 trivial
      have hnz1 : VarsNonzero st1.vars := fun i hi => by
        have hi0 : i < st.vars.length := hstep1.1 ▸ hi
        rw [(hstep1.2 i hi0).2.1]; exact hnz i hi0
      have hcntR : ∀ i (hi : i < st1.vars.length), countVarList i (e2 :: rest) ≤ st1.vars[i].remUses := fun i hi => by
        have hi0 : i < st.vars.length := hstep1.1 ▸ hi
        have hc := hcnt i hi0; simp only [countVarList] at hc ⊢
        have hr := (hstep1.2 i hi0).2.2; dsimp only at hr; omega
      have hstR := lowerExpList_struct tbl defs (e2 :: rest) st1 (Nat.le_trans htop0 htop1) hv1 hcntR
      rcases hlR : lowerExpList tbl defs (e2 :: rest) st1 with ⟨ss, st2⟩
      simp only [hlR] at hextF hstR ⊢
      obtain ⟨hext12, _, _, _, _, _, hssz, _, _, _⟩ := hstR
      have hext_st1 : OpsExtends st1.ops fFun.ops := hext12.trans hextF
      cases esTys with
      | nil => simp at hlenT
      | cons T0 restTys =>
        have hlenR : restTys.length = (e2 :: rest).length := by simp at hlenT; omega
        have hchk0 : checkExp tbl defs cb ctx e T0 = true := hchk 0 (by simp)
        have hchkR : ∀ i (hi : i < (e2 :: rest).length),
            checkExp tbl defs cb ctx (e2 :: rest)[i] (restTys[i]'(hlenR ▸ hi)) = true := fun i hi =>
          hchk (i + 1) (by simp at hi ⊢; omega)
        obtain ⟨henv0, hnextR⟩ := envExpOkList_cons_split henv
        simp only [evalExpListAux] at hnf ⊢
        obtain ⟨re, env1, st1E, hevE⟩ : ∃ a b c, evalExpAux cfg .leftToRight defs rFuel' env false e est = (a, b, c) := ⟨_, _, _, rfl⟩
        simp only [hevE] at hnf ⊢
        have hnfE : re ≠ .fuelExhausted := by cases re <;> first | exact RawOutcome.noConfusion | exact hnf
        have hihE := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env e T0 st σ est
          hf (by rw [hlE]; exact hext_st1) htop0 hv hnz hcnt0 hcb hcf hchk0 henv0 hmatch (by rw [hevE]; exact hnfE)
        simp only [hlE, hevE] at hihE
        cases re with
        | noArm | outOfWork | typeErr | fuelExhausted =>
          obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihE
          exact ⟨hneT, k1, t1, estIr', hex1.weaken_halt, heq1, hcb1, hpot1⟩
        | val v0 =>
          obtain ⟨k1, t1, σ1, hex1, hs_ne0, hσ1, hm1, hfr1, hcf1, hpot1⟩ := hihE
          have hts0 := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env false e T0 est
            hcb (fun h => nomatch h) hchk0 henv0
          rw [hevE] at hts0
          obtain ⟨hv0, hp0⟩ := hts0.2 v0 rfl
          have henvR := hnextR hp0
          obtain ⟨rR, vs, env2, st2E, hevR⟩ : ∃ a b c d, evalExpListAux cfg defs rFuel' env1 (e2 :: rest) st1E = (a, b, c, d) := ⟨_, _, _, _, rfl⟩
          simp only [hevR] at hnf ⊢
          have hnfR : rR ≠ .fuelExhausted := by cases rR <;> first | exact RawOutcome.noConfusion | exact hnf
          have hihR := (hIH rFuel' (Nat.lt_succ_self _)).2.1 funIdx cb fFun ctx env1 (e2 :: rest) restTys hlenR
            st1 σ1 st1E hf (by rw [hlR]; exact hextF) (Nat.le_trans htop0 htop1) hv1 hnz1 hcntR hcb hcf1 hchkR henvR hm1
            (by rw [hevR]; exact hnfR)
          simp only [hlR, hevR] at hihR
          cases rR with
          | noArm | outOfWork | typeErr | fuelExhausted =>
            obtain ⟨hneT, k2, t2, estIr', hex2, heq2, hcb2, hpot2⟩ := hihR
            exact ⟨hneT, k1 + k2, t1 + t2, estIr', (hex1.trans hex2).weaken_halt, heq2, hcb2, by omega⟩
          | val v2 =>
            obtain ⟨k2, t2, σ2, hex2, hsszR, hlenV, hvalsR, hm2, hfr2, hcf2, hpot2⟩ := hihR
            refine ⟨k1 + k2, t1 + t2, σ2, hex1.trans hex2, by simp [hsszR]; omega, by simp [hlenV], fun i hi => ?_,
              hm2, expFramePreserved_trans htop1 hstep1 hfr1 hfr2, hcf2, by dsimp only; omega⟩
            cases i with
            | zero =>
              simp only [Array.getElem_append_left (by simp : 0 < (#[s] : Array Slot).size),
                List.getElem_cons_zero]
              exact ⟨(hfr2 s hown_s.1 (hown_s.2 hs_ne0)).trans hσ1, hv0⟩
            | succ i' =>
              have hi' : i' < (e2 :: rest).length := by simp at hi; omega
              have hget : (#[s] ++ ss)[i' + 1]'(by simp [hssz] at hi' ⊢; omega) = ss[i']'(by omega) := by
                rw [Array.getElem_append_right (by simp)]; simp
              rw [hget]
              exact hvalsR i' hi'
/-- Tail-body simulation: lowering `Fn.body e` (`lowerBody` dispatch inside `lowerFn`) matches
`evalExpAux ... true e` with exact `IrExecRet` and transition budget `t + transPot est' ≤ transPot est + 1`. -/
private theorem lowerBody_sim_step (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (hdefs : checkDefs tbl defs = true)
    (hwin : ∀ d ∈ defs.toList, rightSpineDepth tbl d < cfg.window)
    (rFuel : Nat) (hIH : ∀ f, f < rFuel → AllSimProp tbl cfg defs f)
    (hExp : ExpSimProp tbl cfg defs rFuel) :
    BodySimProp tbl cfg defs rFuel := by
  intro funIdx cb fFun ctx env e expected st σ est hf hextF htop0 hv hnz hcnt hcb hcf hcf_cb hchk henv hmatch hnf
  have hfile_sz : (lowerFileCore tbl defs).funs.size = defs.size := lowerFileCore_size tbl defs
  cases rFuel with
  | zero => exact absurd rfl hnf
  | succ rFuel' =>
    by_cases h1 : e = .one
    · subst h1
      dsimp only at hextF
      simp only [evalExpAux]
      have hop : fFun.ops[st.ops.size]? = some (.retOne [] 0) := opsExtends_push_getElem? hextF
      exact ⟨RawOutcome.noConfusion, 1, 0, est, IrExecRet.of_retOne hf hop, rfl, hcf, by omega⟩
    · by_cases h2 : ∃ c, e = .const c
      · rcases h2 with ⟨c, rfl⟩
        dsimp only at hextF
        obtain ⟨dc, ec, hc_lt_cb, hdc, hdc_arg, hdc_tree, _, hdc_chk⟩ := checkExp_const_inv_local hdefs hchk
        rw [show lowerExp tbl defs true (.const c) st = (0, st.emit (.tailCall (.localFun c false) 0 0))
              by rw [lowerExp]; rfl] at hextF
        have hop : fFun.ops[st.ops.size]? = some (.tailCall (.localFun c false) 0 0) := opsExtends_push_getElem? hextF
        have hcf_ne0 : est.constFuel ≠ 0 := by omega
        have hcf_beq : (est.constFuel == 0) = false := beq_eq_false_iff_ne.mpr hcf_ne0
        simp only [evalExpAux, ↓reduceIte, hcf_beq, Bool.false_eq_true, hdc, hdc_arg, hdc_tree] at hnf ⊢
        let est1 : EvalState := { est with constFuel := est.constFuel - 1 }
        have hcal_core : (lowerFileCore tbl defs).funs[c]? = some (lowerDefCore tbl defs c dc) :=
          lowerFileCore_getElem? tbl defs hdc
        have hcal_st0 : lowerDefCore tbl defs c dc =
            let st0 : LowerSt := { ops := #[], nextLabel := 0, top := 1, vars := [] }
            let stF := lowerFn tbl defs c [] [] (.body ec) st0
            { funId := c, isConst := true, shapePairs := 0, unboxedOpIdx := 0,
              maxSlot := stF.top, maxUnpaidCells := 0, ops := stF.ops } := by
          unfold lowerDefCore; rw [hdc_arg, hdc_tree]
        have hcal_const : (lowerDefCore tbl defs c dc).isConst = true := by rw [hcal_st0]
        have hext_cal : OpsExtends (match ec with
            | .call _ _ | .const _ => (lowerExp tbl defs true ec { ops := #[], nextLabel := 0, top := 1, vars := [] }).2
            | .one => ({ ops := #[], nextLabel := 0, top := 1, vars := [] } : LowerSt).emit (.retOne [] 0)
            | _ => let (sRes, st1) := lowerExp tbl defs false ec { ops := #[], nextLabel := 0, top := 1, vars := [] }; st1.emit (.ret sRes 0)).ops
            (lowerDefCore tbl defs c dc).ops := by
          rw [hcal_st0]; dsimp only; rw [lowerFn_body_eq]; exact OpsExtends.refl _
        change (evalExpAux cfg .leftToRight defs rFuel' [] true ec est1).1 ≠ .fuelExhausted at hnf
        rcases hevC : evalExpAux cfg .leftToRight defs rFuel' [] true ec est1 with ⟨rc, _, estC⟩
        simp only [hevC] at hnf ⊢
        have hihC := (hIH rFuel' (Nat.lt_succ_self _)).2.2.1 c c (lowerDefCore tbl defs c dc)
          [] [] ec dc.ret { ops := #[], nextLabel := 0, top := 1, vars := [] } SlotEnv.empty est1
          hcal_core hext_cal (Nat.le_refl 1)
          ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (by omega) (by dsimp only [est1]; omega) (by dsimp only [est1]; omega)
          hdc_chk ⟨rfl, fun _ h => nomatch h⟩ ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          (by rw [hevC]; exact hnf)
        rw [hevC] at hihC; dsimp only at hihC
        obtain ⟨hneT, kC, tC, estIrC, hretC, hrestC⟩ := hihC
        have hstep : ∀ extraFrames,
            stepIr cfg (lowerFileCore tbl defs) funIdx st.ops.size σ (IrState.ofEvalState est extraFrames) =
              .cont c 0 SlotEnv.empty (IrState.ofEvalState est1 extraFrames) := by
          intro extraFrames
          have hcw0 := chargeWorkIr_zero defs.size est extraFrames
          simp only [stepIr, hf, hop, hfile_sz, hcw0, hcal_core, hcal_const, ↓reduceIte,
            Bool.false_eq_true, sliceArgs_zero_empty]
          simp [IrState.ofEvalState, hcf_beq, est1]
        have hret := IrExecRet.of_step (c := 1) hstep (by simp [opTransCost, hf, hop]) hretC
        have htp_drop : transPot defs.size est1 + 2 = transPot defs.size est := by
          dsimp only [transPot, est1]; omega
        refine ⟨hneT, kC + 1, 1 + tC, estIrC, hret, ?_⟩
        cases rc with
        | val _ => obtain ⟨heqC, hcfC, hpotC⟩ := hrestC; exact ⟨heqC, hcfC, by omega⟩
        | noArm | outOfWork | typeErr | fuelExhausted =>
          obtain ⟨hobsC, hcbC, hpotC⟩ := hrestC; exact ⟨hobsC, hcbC, by omega⟩
      · by_cases h3 : ∃ f arg, e = .call f arg
        · rcases h3 with ⟨f, arg, rfl⟩
          dsimp only at hextF
          obtain ⟨df, argTy, hdf, hdf_mem, hargTy, _, hchkArg, hchkFn⟩ := checkExp_call_inv_local hdefs hchk
          have hcntArg : ∀ i (hi : i < st.vars.length), countVar i arg ≤ st.vars[i].remUses := fun i hi => by
            simpa [countVar] using hcnt i hi
          have hcal_core : (lowerFileCore tbl defs).funs[f]? = some (lowerDefCore tbl defs f df) :=
            lowerFileCore_getElem? tbl defs hdf
          have hcal_notConst : (lowerDefCore tbl defs f df).isConst = false := by
            unfold lowerDefCore; rw [hargTy]
          -- Shared tail boxed call helper
          have hboxed_tail :
              let (sArg, st1) := lowerExp tbl defs false arg st
              let (movOps, newTop) := emitParallelMoves 1 (Nat.max st1.top 2) #[sArg]
              let stF := { (st1.emitAll movOps).emit (.tailCall (.localFun f false) 0 1) with top := newTop }
              OpsExtends stF.ops fFun.ops →
              let (res, _, est') := evalExpAux cfg .leftToRight defs (rFuel' + 1) env true (.call f arg) est
              res ≠ .typeErr ∧ ∃ steps t estIr',
                IrExecRet cfg (lowerFileCore tbl defs) funIdx st.ops.size σ est steps t res estIr' ∧
                (match res with
                 | .val _ => estIr' = est' ∧ est'.constFuel ≤ defs.size ∧ t + transPot defs.size est' ≤ transPot defs.size est + 1
                 | other => (other ≠ .outOfWork → SameObs estIr' est') ∧ estIr'.cellsBorn ≤ est'.cellsBorn ∧ t ≤ transPot defs.size est + 1) := by
            have hstA := lowerExp_struct tbl defs false arg st htop0 hv hcntArg
            rcases hlA : lowerExp tbl defs false arg st with ⟨sArg, st1⟩
            simp only [hlA] at hstA ⊢
            obtain ⟨_, _, _, htop1, hv1, _, hown1, _⟩ := hstA
            rcases hpm : emitParallelMoves 1 (Nat.max st1.top 2) #[sArg] with ⟨movOps, newTop⟩
            intro hextB
            let st2 := st1.emitAll movOps
            have hext_st2 : OpsExtends st2.ops fFun.ops := (OpsExtends.push _ _).trans hextB
            have hext_st1 : OpsExtends st1.ops fFun.ops := (OpsExtends.append _ _).trans hext_st2
            simp only [evalExpAux, ↓reduceIte] at hnf ⊢
            rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false arg est with ⟨ra, env1, st1E⟩
            simp only [hevA] at hnf ⊢
            have hnfA : ra ≠ .fuelExhausted := by cases ra <;> first | exact RawOutcome.noConfusion | exact hnf
            have hihA := (hIH rFuel' (Nat.lt_succ_self _)).1 funIdx cb fFun ctx env arg argTy st σ est
              hf (by rw [hlA]; exact hext_st1) htop0 hv hnz hcntArg hcb hcf hchkArg ⟨henv.1, henv.2⟩ hmatch (by rw [hevA]; exact hnfA)
            simp only [hlA, hevA] at hihA
            cases ra with
            | noArm | outOfWork | typeErr | fuelExhausted =>
              obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihA
              exact ⟨hneT, k1, t1, estIr', hex1.toReturn_of_halt (fun _ h => nomatch h), heq1, hcb1, by omega⟩
            | val pvArg =>
              obtain ⟨k1, t1, σ1, hex1, _, hσ1a, _, _, hcf1, hpot1⟩ := hihA
              have htsA := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs rFuel' cb ctx env false arg argTy est
                hcb (fun h => nomatch h) hchkArg ⟨henv.1, henv.2⟩
              rw [hevA] at htsA
              have hvpv : ValOk tbl pvArg argTy := (htsA.2 pvArg rfl).1
              obtain ⟨σM, hexM, hsliceM, _, _⟩ :=
                exec_boxed_call_setup (isTail := true) hf (hown1 trivial).1.1 hσ1a hpm hext_st2
              have hst2_sz : st2.ops.size = st1.ops.size + movOps.size := by simp [st2, LowerSt.emitAll]
              rw [← hst2_sz] at hexM
              have hop_tc : fFun.ops[st2.ops.size]? = some (.tailCall (.localFun f false) 0 1) :=
                opsExtends_push_getElem? hextB
              simp only [hdf, hargTy, Option.isSome_some, ↓reduceIte] at hnf ⊢
              obtain ⟨htop0C, hlb0C, hfs0C, hextC, _⟩ := boxedCall_callee_init tbl defs f hargTy
              have hbox_fn := boxedEntry_to_fnSim tbl cfg defs hdf hargTy hchkFn hvpv hnf
                fun origs σK estK htodoK hapK =>
                  (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 f defs.size (lowerDefCore tbl defs f df)
                    [] [] (spineInitTodo (rightSpineDepth tbl df)) [argTy] [pvArg] origs df.ret df.tree _ σK st1E estK
                    hcal_core hextC htop0C hlb0C hfs0C
                    hchkFn ⟨rfl, fun _ h => nomatch h⟩ (fnEnvSlotMatch_nil σK) htodoK hapK
                    (Nat.le_refl _) hcf1 (fun h => nomatch h) hnf
              rcases hevF : evalFnAux cfg .leftToRight defs rFuel' [] [pvArg] df.tree st1E with ⟨rf, st2E⟩
              simp only [hevF] at hbox_fn ⊢
              obtain ⟨hneT, kF, tF, estIrF, hretF, hrestF⟩ := hbox_fn
              have hstep_tc : ∀ extraFrames,
                  stepIr cfg (lowerFileCore tbl defs) funIdx st2.ops.size σM (IrState.ofEvalState st1E extraFrames) =
                    .cont f 0 (SlotEnv.empty.set 1 pvArg) (IrState.ofEvalState st1E extraFrames) := by
                intro extraFrames
                have hcw0 := chargeWorkIr_zero defs.size st1E extraFrames
                simp only [stepIr, hf, hop_tc, hfile_sz, hcw0, hcal_core, hcal_notConst, Bool.false_eq_true, ↓reduceIte]
                rw [show σM.sliceArgs 0 1 = SlotEnv.empty.set 1 pvArg from hsliceM]
              have hret_tc := IrExecRet.of_step (c := 1) hstep_tc (by simp [opTransCost, hf, hop_tc]) hretF
              refine ⟨hneT, (k1 + movOps.size) + (kF + 1), t1 + (1 + tF), estIrF,
                by simpa using (hex1.trans hexM).transReturn hret_tc, ?_⟩
              cases rf with
              | val _ => obtain ⟨heqF, hcfF, hpotF⟩ := hrestF; exact ⟨heqF, hcfF, by omega⟩
              | noArm | outOfWork | typeErr | fuelExhausted =>
                obtain ⟨hobsF, hcbF, hpotF⟩ := hrestF
                exact ⟨hobsF, hcbF, by rcases hpotF with rfl | hle3 <;> omega⟩
          by_cases hk : rightSpineDepth tbl df > 0
          · cases hsp : splitRightSpineExp (rightSpineDepth tbl df) arg with
            | none =>
              rw [lowerExp_call_boxed_eq tbl defs true f arg st hdf (Or.inr hsp)] at hextF
              exact hboxed_tail hextF
            | some leaves =>
              rw [lowerExp_call_unboxed_tail_eq tbl defs f arg st hdf hk hsp] at hextF
              dsimp only at hextF
              let k := rightSpineDepth tbl df
              change splitRightSpineExp k arg = some leaves at hsp
              have hlen_l : leaves.length = k + 1 := splitRightSpineExp_length k arg leaves hsp
              obtain ⟨leafTys, hlenT, hchkL, hpackTy⟩ := checkRightSpineSplit tbl defs cb ctx k arg leaves argTy hsp hchkArg
              have henvL : EnvExpOkList tbl ctx env leaves := envExpOkList_of_split hsp ⟨henv.1, henv.2⟩
              have hcntL : ∀ i (hi : i < st.vars.length), countVarList i leaves ≤ st.vars[i].remUses := fun i hi => by
                rw [splitRightSpineExp_countVar k arg leaves i hsp]; exact hcntArg i hi
              have hstL := lowerExpList_struct tbl defs leaves st htop0 hv hcntL
              rcases hlL : lowerExpList tbl defs leaves st with ⟨leafSlots, st1⟩
              simp only [hlL] at hextF hstL
              obtain ⟨_, _, _, htop1, hv1, _, hlsz, hlown, hlpair, _⟩ := hstL
              have hlsz' : leafSlots.size = k + 1 := by omega
              rcases hpm : emitParallelMoves 1 (Nat.max st1.top (1 + (2 * rightSpineDepth tbl df + 1)))
                  (buildUnboxedSrc 1 (rightSpineDepth tbl df) leafSlots) with ⟨movOps, newTop⟩
              simp only [hpm] at hextF
              change emitParallelMoves 1 (Nat.max st1.top (1 + (2 * k + 1)))
                  (buildUnboxedSrc 1 k leafSlots) = (movOps, newTop) at hpm
              let stM := st1.emitAll movOps
              let st2 := (stM.emit (.pay k)).emit (.bumpCells k)
              have hext_st2 : OpsExtends st2.ops fFun.ops := (OpsExtends.push _ _).trans hextF
              have hext_stM : OpsExtends stM.ops fFun.ops := ((OpsExtends.push _ _).trans (OpsExtends.push _ _)).trans hext_st2
              have hext_st1 : OpsExtends st1.ops fFun.ops := (OpsExtends.append _ _).trans hext_stM
              have hsplit := evalExpAux_splitRightSpine cfg defs k rFuel' arg leaves env est hsp
              simp only [evalExpAux, ↓reduceIte] at hnf ⊢
              rcases hevL : evalExpListAux cfg defs rFuel' env leaves est with ⟨rL, leafVals, env1, st1E⟩
              simp only [hevL] at hsplit
              cases rL with
              | noArm | outOfWork | typeErr | fuelExhausted =>
                rw [hsplit] at hnf ⊢
                have hihL := (hIH rFuel' (Nat.lt_succ_self _)).2.1 funIdx cb fFun ctx env leaves leafTys hlenT
                  st σ est hf (by rw [hlL]; exact hext_st1) htop0 hv hnz hcntL hcb hcf hchkL henvL hmatch
                  (by rw [hevL]; exact hnf)
                simp only [hlL, hevL] at hihL
                obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hihL
                exact ⟨hneT, k1, t1, estIr', hex1.toReturn_of_halt (fun _ h => nomatch h), heq1, hcb1, by omega⟩
              | val _ =>
                obtain ⟨hvlen, hpaid_eq⟩ := hsplit
                have hihL := (hIH rFuel' (Nat.lt_succ_self _)).2.1 funIdx cb fFun ctx env leaves leafTys hlenT
                  st σ est hf (by rw [hlL]; exact hext_st1) htop0 hv hnz hcntL hcb hcf hchkL henvL hmatch (by rw [hevL]; exact RawOutcome.noConfusion)
                simp only [hlL, hevL] at hihL
                obtain ⟨k1, t1, σ1, hex1, hsszV, hlenV, hleafVals, _, _, hcf1, hpot1⟩ := hihL
                obtain ⟨σM, hexM, hsliceM, _, _⟩ :=
                  exec_unboxed_call_setup (isTail := true) hf hlsz' hvlen
                    (fun i hi => (hlown i hi).1.1) hlpair
                    (fun i hi => (hleafVals i (by omega)).1) hpm hext_stM
                have hstM_sz : stM.ops.size = st1.ops.size + movOps.size := by simp [stM]
                rw [← hstM_sz] at hexM
                obtain ⟨_, hop_pk, hop_bc, hop_tc⟩ := opsExtends_emit3 hextF
                change fFun.ops[stM.ops.size + 2]? = _ at hop_tc
                cases hcwK : chargeWork defs.size k st1E with
                | none =>
                  simp only [hcwK] at hpaid_eq
                  rcases hevA : evalExpAux cfg .leftToRight defs rFuel' env false arg est with ⟨rA, envA, stAE⟩
                  rw [hevA] at hpaid_eq; dsimp only at hpaid_eq hnf ⊢
                  obtain ⟨hrA, hcbA⟩ := hpaid_eq
                  subst hrA
                  exact ⟨RawOutcome.noConfusion, (k1 + movOps.size) + 1, t1, st1E,
                    by simpa using (hex1.trans hexM).transReturn (ret_pay_none hf hop_pk hcwK),
                    fun h => absurd rfl h, hcbA, by omega⟩
                | some stPaid =>
                  simp only [hcwK] at hpaid_eq
                  rw [hpaid_eq] at hnf ⊢; dsimp only at hnf ⊢
                  obtain ⟨hcfP, hpotP⟩ := transPot_chargeWork hk hcwK
                  have hstep_pk := exec_pay_some (cfg := cfg) (σ := σM) hf hop_pk hcwK
                  have hpack_st : (packRightSpine leafVals stPaid).2 = { stPaid with cellsBorn := stPaid.cellsBorn + k } := by
                    have := packRightSpine_state leafVals stPaid (by intro h; simp [h] at hvlen)
                    simpa [hvlen] using this
                  rw [hpack_st] at hnf ⊢
                  let stBumped : EvalState := { stPaid with cellsBorn := stPaid.cellsBorn + k }
                  have hstep_bc : IrExecPc cfg (lowerFileCore tbl defs) funIdx (stM.ops.size + 1) (stM.ops.size + 2)
                      σM stPaid 1 0 (.inl (σM, stBumped)) := exec_bumpCells hf hop_bc
                  simp only [hdf, hargTy, Option.isSome_some, ↓reduceIte] at hnf ⊢
                  have hvpv : ValOk tbl (packRightSpine leafVals stPaid).1 argTy :=
                    hpackTy leafVals stPaid (by omega) fun i hi => (hleafVals i (by omega)).2
                  obtain ⟨origs, hspP, hboundO⟩ := spineUnpack_packRightSpine k leafVals stPaid hvlen
                  have hlenO : origs.length = k := (spineUnpack_lengths k _ leafVals origs hspP).2
                  have hk_win : k < cfg.window := hwin df hdf_mem
                  have hapC : applySpineReads cfg defs.size origs stBumped = some stBumped := by
                    apply applySpineReads_fresh_within_window
                    intro o ho
                    obtain ⟨cid, rfl, hlo, _⟩ := hboundO o ho
                    exact ⟨cid, rfl, by dsimp only [stBumped]; omega⟩
                  obtain ⟨htop0C, hlb0C, hfs0C, hextC, hunb_eq⟩ := boxedCall_callee_init tbl defs f hargTy
                  let st0C : LowerSt := { ops := boxedEntryOps k, nextLabel := 0, top := 2 * k + 2, vars := [] }
                  have hunb_eq' : (lowerDefCore tbl defs f df).unboxedOpIdx = st0C.ops.size := hunb_eq
                  have htodoC : TodoSpineMatch tbl (spineInitTodo k) [argTy] [(packRightSpine leafVals stPaid).1]
                      origs df.tree (σM.sliceArgs 0 (2 * k + 1)) :=
                    TodoSpineMatch.fromSpine (j := 0) (k := k) hk (by omega) hvpv
                      (by rw [hlenO]; simp only [k, rightSpineDepth, hargTy]; exact Nat.min_le_left _ _)
                      (by simpa [hlenO] using hspP)
                      (fun i hi => by simpa [Nat.zero_add] using hsliceM i (by omega))
                  have hfnC := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 f defs.size (lowerDefCore tbl defs f df)
                    [] [] (spineInitTodo k) [argTy] [(packRightSpine leafVals stPaid).1] origs df.ret df.tree
                    st0C (σM.sliceArgs 0 (2 * k + 1)) stBumped stBumped
                    hcal_core hextC htop0C hlb0C hfs0C
                    hchkFn ⟨rfl, fun _ h => nomatch h⟩ (fnEnvSlotMatch_nil _) htodoC hapC
                    (Nat.le_refl _) (by simpa [stBumped] using hcfP) (fun h => nomatch h) hnf
                  rcases hevF : evalFnAux cfg .leftToRight defs rFuel' [] [(packRightSpine leafVals stPaid).1] df.tree stBumped with ⟨rf, st2E⟩
                  simp only [hevF] at hfnC ⊢
                  obtain ⟨hneT, kF, tF, estIrF, hretF, hrestF⟩ := hfnC
                  have hstep_tc : ∀ extraFrames,
                      stepIr cfg (lowerFileCore tbl defs) funIdx (stM.ops.size + 2) σM (IrState.ofEvalState stBumped extraFrames) =
                        .cont f st0C.ops.size (σM.sliceArgs 0 (2 * k + 1)) (IrState.ofEvalState stBumped extraFrames) := by
                    intro extraFrames
                    have hcw0 := chargeWorkIr_zero defs.size stBumped extraFrames
                    simp only [stepIr, hf, hop_tc, hfile_sz, hcw0, hcal_core, hcal_notConst, Bool.false_eq_true, ↓reduceIte, hunb_eq']; rfl
                  have hret_tc := IrExecRet.of_step (c := 1) hstep_tc (by simp [opTransCost, hf, hop_tc]) hretF
                  have hpre := ((hex1.trans hexM).trans hstep_pk).trans hstep_bc
                  refine ⟨hneT, ((k1 + movOps.size) + 1 + 1) + (kF + 1), t1 + (1 + tF), estIrF,
                    by simpa using hpre.transReturn hret_tc, ?_⟩
                  cases rf with
                  | val _ =>
                    obtain ⟨heqF, hcfF, hpotF⟩ := hrestF
                    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hpotF
                    exact ⟨heqF, hcfF, by dsimp only [transPot, stBumped] at hpotF hpotP hpot1 ⊢; omega⟩
                  | noArm | outOfWork | typeErr | fuelExhausted =>
                    obtain ⟨hobsF, hcbF, hpotF⟩ := hrestF
                    exact ⟨hobsF, hcbF, by rcases hpotF with rfl | hle3 <;> (dsimp only [transPot, stBumped] at * ; omega)⟩
          · rw [lowerExp_call_boxed_eq tbl defs true f arg st hdf (Or.inl (by omega))] at hextF
            exact hboxed_tail hextF
        · have hne_call : ∀ f a, e ≠ .call f a := fun f a h => h3 ⟨f, a, h⟩
          have hne_const : ∀ c, e ≠ .const c := fun c h => h2 ⟨c, h⟩
          have hhext : OpsExtends (let (sRes, st1) := lowerExp tbl defs false e st; st1.emit (.ret sRes 0)).ops fFun.ops := by
            cases e with
            | one => exact absurd rfl h1
            | const c => exact absurd rfl (hne_const c)
            | call f a => exact absurd rfl (hne_call f a)
            | var _ | num _ | inj _ _ | tup _ _ | opr _ _ _ => exact hextF
          rcases hlE : lowerExp tbl defs false e st with ⟨sRes, st1⟩
          rw [hlE] at hhext; dsimp only at hhext
          have hext1 : OpsExtends st1.ops fFun.ops := (OpsExtends.push _ _).trans hhext
          have hop_ret : fFun.ops[st1.ops.size]? = some (.ret sRes 0) := opsExtends_push_getElem? hhext
          have hirrel : evalExpAux cfg .leftToRight defs (rFuel' + 1) env true e est =
              evalExpAux cfg .leftToRight defs (rFuel' + 1) env false e est :=
            evalExpAux_isTail_irrel cfg .leftToRight defs (rFuel' + 1) env e est hne_call hne_const
          rw [hirrel] at hnf ⊢
          have hih := hExp funIdx cb fFun ctx env e expected
            st σ est hf (by rw [hlE]; exact hext1) htop0 hv hnz hcnt hcb hcf hchk henv hmatch hnf
          rcases hevE : evalExpAux cfg .leftToRight defs (rFuel' + 1) env false e est with ⟨re, env1, est'⟩
          simp only [hlE, hevE] at hih
          dsimp only
          cases re with
          | val pv =>
            obtain ⟨k1, t1, σ1, hex1, _, hσ1, _, _, hcf1, hpot1⟩ := hih
            exact ⟨RawOutcome.noConfusion, k1 + 1, t1, est',
              by simpa using hex1.transReturn (IrExecRet.of_ret hf hop_ret hσ1),
              rfl, hcf1, by omega⟩
          | noArm | outOfWork | typeErr | fuelExhausted =>
            obtain ⟨hneT, k1, t1, estIr', hex1, heq1, hcb1, hpot1⟩ := hih
            exact ⟨hneT, k1, t1, estIr', hex1.toReturn_of_halt (fun _ h => nomatch h), heq1, hcb1, by omega⟩
/-- Function-tree simulation: `lowerFn` (both plain and inside active D6 right-spine prefixes)
matches `evalFnAux` identically with exact `IrExecRet` and transition-count potential! -/
private theorem lowerFn_sim_step (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (_hdefs : checkDefs tbl defs = true)
    (_hwin : ∀ d ∈ defs.toList, rightSpineDepth tbl d < cfg.window)
    (rFuel : Nat) (hIH : ∀ f, f < rFuel → AllSimProp tbl cfg defs f) :
    FnSimProp tbl cfg defs rFuel := by
  intro funIdx cb fFun ctx env todoSlots todoTys todoVals origs retTy fn st σ estRef estIr
    hf hextF htop0 hlb hfs hchk henvF hfnMatch htodo hap hcb hcf hcf_empty hnf
  have hfile_sz : (lowerFileCore tbl defs).funs.size = defs.size := lowerFileCore_size tbl defs
  have hcb_ir : estIr.cellsBorn = estRef.cellsBorn := (applySpineReads_cellsBorn cfg defs.size origs estRef estIr hap).1
  cases rFuel with
  | zero => exact absurd rfl hnf
  | succ rFuel' =>
    match fn with
    | .body e =>
      simp only [checkFn, Bool.and_eq_true] at hchk
      obtain ⟨⟨hemp, hchkE⟩, hlin⟩ := hchk
      cases htodo with
      | fromSpine hlt hlenO _ hdep _ _ => simp only [spineDepthFromSpine] at hdep; omega
      | afterLeft _ _ hlt hlenO _ _ _ hdep _ _ => simp only [spineDepthAfterLeft] at hdep; omega
      | plain hlen1 hlen2 hslots =>
        cases todoTys with
        | cons _ _ => simp at hemp
        | nil =>
          cases todoVals with
          | cons _ _ => simp at hlen2
          | nil =>
            cases todoSlots with
            | cons _ _ => simp at hlen1
            | nil =>
              injection hap with hap; subst hap
              rw [lowerFn_body_eq] at hextF
              simp only [evalFnAux] at hnf ⊢
              obtain ⟨hm0, hnz0, hv0, hcnt0⟩ := fnEnvSlotMatch_to_body e hfs hfnMatch
              have henvE := envExpOk_of_fresh_local tbl henvF hlin
              exact (hIH rFuel' (Nat.lt_succ_self _)).2.2.1 funIdx cb fFun ctx env e retTy
                { st with vars := initVarUses e 0 st.vars } σ estRef hf hextF htop0 hv0 hnz0 hcnt0
                hcb hcf (hcf_empty rfl) hchkE henvE hm0 hnf
    | .lam use body =>
      cases htodo with
      | fromSpine hlt hlenO _ hdep _ _ => simp only [spineDepthFromSpine] at hdep; omega
      | plain hlen1 hlen2 hslots =>
        injection hap with hap; subst hap
        cases todoSlots with
        | nil =>
          cases todoVals with
          | nil => cases todoTys with | nil => simp [checkFn] at hchk | cons _ _ => simp at hlen2
          | cons _ _ => simp at hlen1
        | cons s restSlots =>
          cases todoVals with
          | nil => simp at hlen1
          | cons pv restVals =>
            cases todoTys with
            | nil => simp at hlen2
            | cons T restTys =>
              rw [lowerFn] at hextF
              simp only [checkFn] at hchk
              simp only [evalFnAux] at hnf ⊢
              obtain ⟨hs_ne0, hσs, hvS⟩ := hslots 0 (by simp)
              simp only [List.getElem_cons_zero] at hs_ne0 hσs hvS
              let st1 : LowerSt := { st.emit (.pay 1) with vars := { use := use, slot := s, remUses := 0, seenFirst := false } :: st.vars }
              have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_lam hfs
              have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
                labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
              have hext1 : OpsExtends st1.ops fFun.ops :=
                (lowerFn_struct tbl defs funIdx body restSlots restTys st1 htop0 hlb1 hfs1).1.trans hextF
              have hop : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext1
              cases hcw : chargeWork defs.size 1 estRef with
              | none =>
                exact ⟨RawOutcome.noConfusion, 1, 0, estRef, ret_pay_none hf hop hcw,
                  fun h => absurd rfl h, Nat.le_refl _, Or.inl rfl⟩
              | some est1 =>
                simp only [hcw] at hnf ⊢
                obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
                have hcf1_eq : est1.constFuel = defs.size := evalFnAux_todo_ne_empty_constFuel Nat.zero_lt_one hcw
                have henvF1 : EnvFreshOk tbl ((T, use) :: ctx) ({ val := pv, use := use, used := false } :: env) := by
                  refine ⟨by simp [henvF.1], fun i hi => ?_⟩
                  cases i with | zero => exact ⟨rfl, rfl, hvS⟩ | succ i' => exact henvF.2 i' (by simp at hi; omega)
                have htodo1 : TodoSpineMatch tbl restSlots restTys restVals [] body σ :=
                  TodoSpineMatch.plain (by simp at hlen1; omega) (by simp at hlen2; omega)
                    fun i hi => hslots (i + 1) (by simp; omega)
                have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun
                  ((T, use) :: ctx) ({ val := pv, use := use, used := false } :: env)
                  restSlots restTys restVals [] retTy body st1 σ est1 est1
                  hf hextF htop0 hlb1 hfs1 hchk henvF1 (fnEnvSlotMatch_cons hfnMatch hs_ne0 hσs) htodo1 rfl
                  hcb hcf1 (fun _ => hcf1_eq ▸ hcb) hnf
                rcases hevB : evalFnAux cfg .leftToRight defs rFuel' ({ val := pv, use := use, used := false } :: env) restVals body est1 with ⟨rb, estRef'⟩
                simp only [hevB] at hih ⊢
                obtain ⟨hneT, kB, tB, estIr', hretB, hrestB⟩ := hih
                refine ⟨hneT, kB + 1, tB, estIr', ret_pay_step hf hop hcw (by simpa [st1] using hretB), ?_⟩
                cases rb with
                | val _ =>
                  obtain ⟨heqB, hcfB, hpotB⟩ := hrestB
                  exact ⟨heqB, hcfB, by cases restVals <;> simp at hpotB ⊢ <;> omega⟩
                | noArm | outOfWork | typeErr | fuelExhausted =>
                  obtain ⟨hobsB, hcbB, hpotB⟩ := hrestB
                  refine ⟨hobsB, hcbB, Or.inr ?_⟩
                  cases restVals <;> simp at hpotB
                  · omega
                  · rcases hpotB with rfl | hle3 <;> omega
      | afterLeft hsL_ne0 hsL_lt hlt hlenO hvL hvS hσL hdep hsp hleaves =>
        rename_i sL j k L R leftVal curSpine leaves
        rw [lowerFn] at hextF
        simp only [checkFn] at hchk
        simp only [spineDepthAfterLeft] at hdep
        simp only [evalFnAux] at hnf ⊢
        let restSlots := spineInitTodoFrom j k
        let st1 : LowerSt := { st.emit (.pay 1) with vars := { use := use, slot := sL, remUses := 0, seenFirst := false } :: st.vars }
        have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_lam hfs
        have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
          labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
        have hext1 : OpsExtends st1.ops fFun.ops :=
          (lowerFn_struct tbl defs funIdx body restSlots [R] st1 htop0 hlb1 hfs1).1.trans hextF
        have hop : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext1
        have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one origs estRef
        rw [hap] at hcomm
        cases hcwIr : chargeWork defs.size 1 estIr with
        | none =>
          simp only [hcwIr, Bind.bind, Option.bind] at hcomm
          have hhalt := ret_pay_none (cfg := cfg) (σ := σ) hf hop hcwIr
          cases hcwRef : chargeWork defs.size 1 estRef with
          | none =>
            exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h, Nat.le_of_eq hcb_ir, Or.inl rfl⟩
          | some estRef1 =>
            simp only [hcwRef] at hcomm hnf ⊢
            have hoow : (evalFnAux cfg .leftToRight defs rFuel' ({ val := leftVal, use := use, used := false } :: env) [curSpine] body estRef1).1 = .outOfWork :=
              spinePrefix_outOfWork_of_reads_none tbl cfg defs body rFuel' cb ((L, use) :: ctx)
                ({ val := leftVal, use := use, used := false } :: env) [curSpine] [R] retTy origs estRef1
                (by intro h; simp [h] at hlenO; omega) hchk hcomm hnf
                (Or.inl ⟨R, curSpine, leaves, rfl, rfl, hvS, hdep, hsp⟩)
            have hrb := evalFnAux_resourceBound cfg .leftToRight defs rFuel' ({ val := leftVal, use := use, used := false } :: env) [curSpine] body estRef1
            have hcb1 : estRef1.cellsBorn = estRef.cellsBorn := chargeWork_cellsBorn_eq hcwRef
            rcases hevB : evalFnAux cfg .leftToRight defs rFuel' ({ val := leftVal, use := use, used := false } :: env) [curSpine] body estRef1 with ⟨rb, estRef'⟩
            simp only [hevB] at hoow hrb ⊢; subst hoow
            exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h,
              by rw [hcb_ir, ← hcb1]; exact hrb.born_ge, Or.inl rfl⟩
        | some estIr1 =>
          simp only [hcwIr, Bind.bind, Option.bind] at hcomm
          cases hcwRef : chargeWork defs.size 1 estRef with
          | none => rw [hcwRef] at hcomm; simp at hcomm
          | some estRef1 =>
            simp only [hcwRef] at hcomm hnf ⊢
            obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcwRef
            have henvF1 : EnvFreshOk tbl ((L, use) :: ctx) ({ val := leftVal, use := use, used := false } :: env) := by
              refine ⟨by simp [henvF.1], fun i hi => ?_⟩
              cases i with | zero => exact ⟨rfl, rfl, hvL⟩ | succ i' => exact henvF.2 i' (by simp at hi; omega)
            have htodo1 : TodoSpineMatch tbl restSlots [R] [curSpine] origs body σ :=
              TodoSpineMatch.fromSpine hlt hlenO hvS hdep hsp hleaves
            have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun
              ((L, use) :: ctx) ({ val := leftVal, use := use, used := false } :: env)
              restSlots [R] [curSpine] origs retTy body st1 σ estRef1 estIr1
              hf hextF htop0 hlb1 hfs1 hchk henvF1 (fnEnvSlotMatch_cons hfnMatch hsL_ne0 hσL) htodo1 hcomm
              hcb hcf1 (fun h => nomatch h) hnf
            rcases hevB : evalFnAux cfg .leftToRight defs rFuel' ({ val := leftVal, use := use, used := false } :: env) [curSpine] body estRef1 with ⟨rb, estRef'⟩
            simp only [hevB] at hih ⊢
            obtain ⟨hneT, kB, tB, estIr', hretB, hrestB⟩ := hih
            refine ⟨hneT, kB + 1, tB, estIr', ret_pay_step hf hop hcwIr (by simpa [st1] using hretB), ?_⟩
            cases rb with
            | val _ => obtain ⟨heqB, hcfB, hpotB⟩ := hrestB; exact ⟨heqB, hcfB, by simp at hpotB ⊢; omega⟩
            | noArm | outOfWork | typeErr | fuelExhausted =>
              obtain ⟨hobsB, hcbB, hpotB⟩ := hrestB
              exact ⟨hobsB, hcbB, Or.inr (by simp at hpotB; rcases hpotB with rfl | hle3 <;> omega)⟩
    | .uni body =>
      cases htodo with
      | fromSpine hlt hlenO _ hdep _ _ => simp only [spineDepthFromSpine] at hdep; omega
      | plain hlen1 hlen2 hslots =>
        injection hap with hap; subst hap
        cases todoSlots with
        | nil =>
          cases todoVals with
          | nil => cases todoTys with | nil => simp [checkFn] at hchk | cons _ _ => simp at hlen2
          | cons _ _ => simp at hlen1
        | cons s restSlots =>
          cases todoVals with
          | nil => simp at hlen1
          | cons pv restVals =>
            cases todoTys with
            | nil => simp at hlen2
            | cons T restTys =>
              rw [lowerFn] at hextF
              simp only [checkFn, Bool.and_eq_true, beq_iff_eq] at hchk
              obtain ⟨hTtop, hchkB⟩ := hchk
              obtain ⟨_, _, hvS⟩ := hslots 0 (by simp)
              simp only [List.getElem_cons_zero] at hvS
              have hone : pv = .one := valOk_elim_top hTtop hvS
              subst hone
              simp only [evalFnAux] at hnf ⊢
              let st1 := st.emit (.pay 1)
              have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_tail hfs
              have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
                labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
              have hext1 : OpsExtends st1.ops fFun.ops :=
                (lowerFn_struct tbl defs funIdx body restSlots restTys st1 htop0 hlb1 hfs1).1.trans hextF
              have hop : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext1
              cases hcw : chargeWork defs.size 1 estRef with
              | none =>
                exact ⟨RawOutcome.noConfusion, 1, 0, estRef, ret_pay_none hf hop hcw,
                  fun h => absurd rfl h, Nat.le_refl _, Or.inl rfl⟩
              | some est1 =>
                simp only [hcw] at hnf ⊢
                obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
                have hcf1_eq : est1.constFuel = defs.size := evalFnAux_todo_ne_empty_constFuel Nat.zero_lt_one hcw
                have htodo1 : TodoSpineMatch tbl restSlots restTys restVals [] body σ :=
                  TodoSpineMatch.plain (by simp at hlen1; omega) (by simp at hlen2; omega)
                    fun i hi => hslots (i + 1) (by simp; omega)
                have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
                  restSlots restTys restVals [] retTy body st1 σ est1 est1
                  hf hextF htop0 hlb1 hfs1 hchkB henvF hfnMatch htodo1 rfl
                  hcb hcf1 (fun _ => hcf1_eq ▸ hcb) hnf
                rcases hevB : evalFnAux cfg .leftToRight defs rFuel' env restVals body est1 with ⟨rb, estRef'⟩
                simp only [hevB] at hih ⊢
                obtain ⟨hneT, kB, tB, estIr', hretB, hrestB⟩ := hih
                refine ⟨hneT, kB + 1, tB, estIr', ret_pay_step hf hop hcw (by simpa [st1] using hretB), ?_⟩
                cases rb with
                | val _ =>
                  obtain ⟨heqB, hcfB, hpotB⟩ := hrestB
                  exact ⟨heqB, hcfB, by cases restVals <;> simp at hpotB ⊢ <;> omega⟩
                | noArm | outOfWork | typeErr | fuelExhausted =>
                  obtain ⟨hobsB, hcbB, hpotB⟩ := hrestB
                  refine ⟨hobsB, hcbB, Or.inr ?_⟩
                  cases restVals <;> simp at hpotB
                  · omega
                  · rcases hpotB with rfl | hle3 <;> omega
      | afterLeft hsL_ne0 hsL_lt hlt hlenO hvL hvS hσL hdep hsp hleaves =>
        rename_i sL j k L R leftVal curSpine leaves
        rw [lowerFn] at hextF
        simp only [checkFn, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨hLtop, hchkB⟩ := hchk
        simp only [spineDepthAfterLeft] at hdep
        have hone : leftVal = .one := valOk_elim_top hLtop hvL
        subst hone
        simp only [evalFnAux] at hnf ⊢
        let restSlots := spineInitTodoFrom j k
        let st1 := st.emit (.pay 1)
        have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_tail hfs
        have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
          labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
        have hext1 : OpsExtends st1.ops fFun.ops :=
          (lowerFn_struct tbl defs funIdx body restSlots [R] st1 htop0 hlb1 hfs1).1.trans hextF
        have hop : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext1
        have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one origs estRef
        rw [hap] at hcomm
        cases hcwIr : chargeWork defs.size 1 estIr with
        | none =>
          simp only [hcwIr, Bind.bind, Option.bind] at hcomm
          have hhalt := ret_pay_none (cfg := cfg) (σ := σ) hf hop hcwIr
          cases hcwRef : chargeWork defs.size 1 estRef with
          | none =>
            exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h, Nat.le_of_eq hcb_ir, Or.inl rfl⟩
          | some estRef1 =>
            simp only [hcwRef] at hcomm hnf ⊢
            have hoow : (evalFnAux cfg .leftToRight defs rFuel' env [curSpine] body estRef1).1 = .outOfWork :=
              spinePrefix_outOfWork_of_reads_none tbl cfg defs body rFuel' cb ctx env [curSpine] [R] retTy origs estRef1
                (by intro h; simp [h] at hlenO; omega) hchkB hcomm hnf
                (Or.inl ⟨R, curSpine, leaves, rfl, rfl, hvS, hdep, hsp⟩)
            have hrb := evalFnAux_resourceBound cfg .leftToRight defs rFuel' env [curSpine] body estRef1
            have hcb1 : estRef1.cellsBorn = estRef.cellsBorn := chargeWork_cellsBorn_eq hcwRef
            rcases hevB : evalFnAux cfg .leftToRight defs rFuel' env [curSpine] body estRef1 with ⟨rb, estRef'⟩
            simp only [hevB] at hoow hrb ⊢; subst hoow
            exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h,
              by rw [hcb_ir, ← hcb1]; exact hrb.born_ge, Or.inl rfl⟩
        | some estIr1 =>
          simp only [hcwIr, Bind.bind, Option.bind] at hcomm
          cases hcwRef : chargeWork defs.size 1 estRef with
          | none => rw [hcwRef] at hcomm; simp at hcomm
          | some estRef1 =>
            simp only [hcwRef] at hcomm hnf ⊢
            obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcwRef
            have htodo1 : TodoSpineMatch tbl restSlots [R] [curSpine] origs body σ :=
              TodoSpineMatch.fromSpine hlt hlenO hvS hdep hsp hleaves
            have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
              restSlots [R] [curSpine] origs retTy body st1 σ estRef1 estIr1
              hf hextF htop0 hlb1 hfs1 hchkB henvF hfnMatch htodo1 hcomm
              hcb hcf1 (fun h => nomatch h) hnf
            rcases hevB : evalFnAux cfg .leftToRight defs rFuel' env [curSpine] body estRef1 with ⟨rb, estRef'⟩
            simp only [hevB] at hih ⊢
            obtain ⟨hneT, kB, tB, estIr', hretB, hrestB⟩ := hih
            refine ⟨hneT, kB + 1, tB, estIr', ret_pay_step hf hop hcwIr (by simpa [st1] using hretB), ?_⟩
            cases rb with
            | val _ => obtain ⟨heqB, hcfB, hpotB⟩ := hrestB; exact ⟨heqB, hcfB, by simp at hpotB ⊢; omega⟩
            | noArm | outOfWork | typeErr | fuelExhausted =>
              obtain ⟨hobsB, hcbB, hpotB⟩ := hrestB
              exact ⟨hobsB, hcbB, Or.inr (by simp at hpotB; rcases hpotB with rfl | hle3 <;> omega)⟩
    | .get body =>
      cases htodo with
      | afterLeft _ _ hlt hlenO _ _ _ hdep _ _ => simp only [spineDepthAfterLeft] at hdep; omega
      | plain hlen1 hlen2 hslots =>
        injection hap with hap; subst hap
        cases todoSlots with
        | nil =>
          cases todoVals with
          | nil => cases todoTys with | nil => simp [checkFn] at hchk | cons _ _ => simp at hlen2
          | cons _ _ => simp at hlen1
        | cons s restSlots =>
          cases todoVals with
          | nil => simp at hlen1
          | cons pv restVals =>
            cases todoTys with
            | nil => simp at hlen2
            | cons T restTys =>
              simp only [checkFn] at hchk
              cases hs : shapeForm tbl T with
              | none => simp [hs] at hchk
              | some u =>
                cases u with
                | top | u64 | bot | ref _ | sum _ _ => simp [hs] at hchk
                | and A B =>
                  simp only [hs] at hchk
                  obtain ⟨hs_ne0, hσs, hvS⟩ := hslots 0 (by simp)
                  simp only [List.getElem_cons_zero] at hs_ne0 hσs hvS
                  obtain ⟨orig, a, b, rfl, hva, hvb⟩ := valOk_elim_and hs hvS
                  have hs_beq0 : (s == 0) = false := beq_eq_false_iff_ne.mpr hs_ne0
                  rw [lowerFn] at hextF
                  simp only [hs, hs_beq0, Bool.false_eq_true, ↓reduceIte] at hextF
                  let st1 := st.emit (.pay 1)
                  let dstA := st1.top
                  let dstB := dstA + 1
                  let st2 : LowerSt := { st1.emit (.get s dstA dstB) with top := dstB + 1 }
                  have hfs2 : FnSlotInv st2.top (dstA :: dstB :: restSlots) st2.vars := fnSlotInv_get hfs
                  have hlb2 : LabelsBelow st2.ops st2.nextLabel :=
                    labelsBelow_of_straightExt ((OpsExtends.push _ _).trans (OpsExtends.push _ _))
                      (straightExt_trans (OpsExtends.push _ _) (straightExt_push _ rfl) (straightExt_push _ rfl)) hlb
                  have hext2 : OpsExtends st2.ops fFun.ops :=
                    (lowerFn_struct tbl defs funIdx body (dstA :: dstB :: restSlots) (A :: B :: restTys) st2
                      (Nat.le_trans htop0 (Nat.le_add_right _ 2)) hlb2 hfs2).1.trans hextF
                  obtain ⟨_, hop1, hop2⟩ := opsExtends_emit2 (show OpsExtends ((st.emit (.pay 1)).emit (.get s dstA dstB)).ops fFun.ops from hext2)
                  simp only [evalFnAux] at hnf ⊢
                  cases hcw : chargeWork defs.size 1 estRef with
                  | none =>
                    exact ⟨RawOutcome.noConfusion, 1, 0, estRef, ret_pay_none hf hop1 hcw,
                      fun h => absurd rfl h, Nat.le_refl _, Or.inl rfl⟩
                  | some est1 =>
                    simp only [hcw] at hnf ⊢
                    obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
                    have hstep1 := exec_pay_some (cfg := cfg) (σ := σ) hf hop1 hcw
                    cases hcr : chargeCellRead cfg defs.size orig est1 with
                    | none =>
                      exact ⟨RawOutcome.noConfusion, 2, 0, est1,
                        by simpa using hstep1.transReturn (ret_get_none hf hop2 hσs hcr),
                        fun h => absurd rfl h, Nat.le_refl _, Or.inl rfl⟩
                    | some est2 =>
                      simp only [hcr] at hnf ⊢
                      obtain ⟨hcf2, hpot2⟩ := transPot_chargeCellRead hcf1 hcr
                      let σ2 := (σ.set dstA a).set dstB b
                      have hstep2 : IrExecPc cfg (lowerFileCore tbl defs) funIdx (st.ops.size + 1) st2.ops.size
                          σ est1 1 0 (.inl (σ2, est2)) := by
                        simpa [st2, st1] using exec_get_some (cfg := cfg) hf hop2 hσs hcr
                      have hfnMatch2 : FnEnvSlotMatch st2.vars env σ2 :=
                        fnEnvSlotMatch_set_disjoint
                          (fnEnvSlotMatch_set_disjoint hfnMatch fun i hi => Nat.ne_of_gt (hfs.2.2.1 i hi))
                          (fun i hi => Nat.ne_of_gt (Nat.lt_succ_of_lt (hfs.2.2.1 i hi)))
                      have hdstA_ne0 : dstA ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one htop0)
                      have hdstB_ne0 : dstB ≠ 0 := Nat.succ_ne_zero _
                      have hneAB : dstA ≠ dstB := Nat.ne_of_lt (Nat.lt_succ_self _)
                      have htodo2 : TodoSpineMatch tbl (dstA :: dstB :: restSlots) (A :: B :: restTys) (a :: b :: restVals) [] body σ2 := by
                        refine TodoSpineMatch.plain (by simp at hlen1 ⊢; omega) (by simp at hlen2 ⊢; omega) fun i hi => ?_
                        cases i with
                        | zero => exact ⟨hdstA_ne0, by simp [σ2, SlotEnv.set_ne _ _ hneAB, SlotEnv.set_self], hva⟩
                        | succ i' =>
                          cases i' with
                          | zero => exact ⟨hdstB_ne0, by simp [σ2, SlotEnv.set_self], hvb⟩
                          | succ i'' =>
                            have hi'' : i'' < restSlots.length := by simp at hi; omega
                            obtain ⟨hr0, hrσ, hrv⟩ := hslots (i'' + 1) (by simp; omega)
                            simp only [List.getElem_cons_succ] at hr0 hrσ hrv
                            have hrlt : restSlots[i''] < st.top := hfs.1 (i'' + 1) (by simp; omega)
                            refine ⟨hr0, ?_, hrv⟩
                            simp only [List.getElem_cons_succ, σ2, dstB, dstA, st1, LowerSt.emit_top]
                            rw [SlotEnv.set_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hrlt)),
                                SlotEnv.set_ne _ _ (Nat.ne_of_lt hrlt)]
                            exact hrσ
                      have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
                        (dstA :: dstB :: restSlots) (A :: B :: restTys) (a :: b :: restVals) [] retTy body st2 σ2 est2 est2
                        hf hextF (Nat.le_trans htop0 (Nat.le_add_right _ 2)) hlb2 hfs2 hchk henvF hfnMatch2 htodo2 rfl
                        hcb hcf2 (fun h => nomatch h) hnf
                      rcases hevB : evalFnAux cfg .leftToRight defs rFuel' env (a :: b :: restVals) body est2 with ⟨rb, estRef'⟩
                      simp only [hevB] at hih ⊢
                      obtain ⟨hneT, kB, tB, estIr', hretB, hrestB⟩ := hih
                      refine ⟨hneT, 2 + kB, tB, estIr', by simpa using (hstep1.trans hstep2).transReturn hretB, ?_⟩
                      cases rb with
                      | val _ => obtain ⟨heqB, hcfB, hpotB⟩ := hrestB; exact ⟨heqB, hcfB, by simp at hpotB ⊢; omega⟩
                      | noArm | outOfWork | typeErr | fuelExhausted =>
                        obtain ⟨hobsB, hcbB, hpotB⟩ := hrestB
                        exact ⟨hobsB, hcbB, Or.inr (by simp at hpotB; rcases hpotB with rfl | hle3 <;> omega)⟩
      | fromSpine hlt hlenO hvS hdep hsp hleaves =>
        rename_i j k T curSpine leaves
        simp only [spineDepthFromSpine] at hdep
        cases hs : shapeForm tbl T with
        | none => simp only [hs] at hdep; omega
        | some u =>
          cases u with
          | top | u64 | bot | ref _ | sum _ _ => simp only [hs] at hdep; omega
          | and A B =>
            simp only [hs] at hdep
            simp only [checkFn, hs] at hchk
            obtain ⟨orig, a, b, rfl, hva, hvb⟩ := valOk_elim_and hs hvS
            cases origs with
            | nil => simp at hlenO; omega
            | cons o restO =>
              simp only [List.length_cons, spineUnpack] at hsp
              cases hspB : spineUnpack restO.length b with
              | none => simp [hspB] at hsp
              | some p =>
                rcases p with ⟨restL, restO'⟩
                simp only [hspB, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hsp
                obtain ⟨rfl, rfl, rfl⟩ := hsp
                have htodo_eq : spineInitTodoFrom j k = 0 :: (2 * j + 2) :: spineInitTodoFrom (j + 1) k := by
                  rw [spineInitTodoFrom]; simp [hlt]
                rw [htodo_eq] at hextF hfs
                rw [lowerFn] at hextF
                simp only [hs, beq_self_eq_true, ↓reduceIte] at hextF
                let restSlots := (2 * j + 2) :: spineInitTodoFrom (j + 1) k
                let st1 := st.emit (.pay 1)
                have hfs1 : FnSlotInv st1.top restSlots st1.vars := fnSlotInv_tail hfs
                have hlb1 : LabelsBelow st1.ops st1.nextLabel :=
                  labelsBelow_of_straightExt (OpsExtends.push _ _) (straightExt_push _ rfl) hlb
                have hext1 : OpsExtends st1.ops fFun.ops :=
                  (lowerFn_struct tbl defs funIdx body restSlots [A, B] st1 htop0 hlb1 hfs1).1.trans hextF
                have hop : fFun.ops[st.ops.size]? = some (.pay 1) := opsExtends_push_getElem? hext1
                simp only [evalFnAux] at hnf ⊢
                have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one (orig :: restO') estRef
                rw [hap] at hcomm
                cases hcwIr : chargeWork defs.size 1 estIr with
                | none =>
                  simp only [hcwIr, Bind.bind, Option.bind, applySpineReads] at hcomm
                  have hhalt := ret_pay_none (cfg := cfg) (σ := σ) hf hop hcwIr
                  cases hcwRef : chargeWork defs.size 1 estRef with
                  | none =>
                    exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h, Nat.le_of_eq hcb_ir, Or.inl rfl⟩
                  | some estRef1 =>
                    simp only [hcwRef] at hcomm hnf ⊢
                    have hcb1 : estRef1.cellsBorn = estRef.cellsBorn := chargeWork_cellsBorn_eq hcwRef
                    cases hcr : chargeCellRead cfg defs.size orig estRef1 with
                    | none =>
                      exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h, Nat.le_of_eq (hcb_ir.trans hcb1.symm), Or.inl rfl⟩
                    | some estRef2 =>
                      simp only [hcr] at hcomm hnf ⊢
                      have hcb2 : estRef2.cellsBorn = estRef1.cellsBorn :=
                        (applySpineReads_cellsBorn cfg defs.size [orig] estRef1 estRef2 (by simp [applySpineReads, hcr])).1
                      cases hro : restO' with
                      | nil => rw [hro] at hcomm; simp [applySpineReads] at hcomm
                      | cons o2 rs2 =>
                        rw [hro] at hcomm hspB hdep
                        have hoow : (evalFnAux cfg .leftToRight defs rFuel' env [a, b] body estRef2).1 = .outOfWork :=
                          spinePrefix_outOfWork_of_reads_none tbl cfg defs body rFuel' cb ctx env [a, b] [A, B] retTy
                            (o2 :: rs2) estRef2 (List.cons_ne_nil _ _) hchk hcomm hnf
                            (Or.inr ⟨A, B, a, b, restL, rfl, rfl, hva, hvb, by simp only [List.length_cons] at hdep ⊢; omega, hspB⟩)
                        have hrb := evalFnAux_resourceBound cfg .leftToRight defs rFuel' env [a, b] body estRef2
                        rcases hevB : evalFnAux cfg .leftToRight defs rFuel' env [a, b] body estRef2 with ⟨rb, estRef'⟩
                        simp only [hevB] at hoow hrb ⊢; subst hoow
                        exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h,
                          by rw [hcb_ir, ← hcb1, ← hcb2]; exact hrb.born_ge, Or.inl rfl⟩
                | some estIr1 =>
                  simp only [hcwIr, Bind.bind, Option.bind, applySpineReads] at hcomm
                  cases hcwRef : chargeWork defs.size 1 estRef with
                  | none => rw [hcwRef] at hcomm; simp at hcomm
                  | some estRef1 =>
                    simp only [hcwRef] at hcomm hnf ⊢
                    cases hcr : chargeCellRead cfg defs.size orig estRef1 with
                    | none => rw [hcr] at hcomm; simp at hcomm
                    | some estRef2 =>
                      simp only [hcr] at hcomm hnf ⊢
                      obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcwRef
                      obtain ⟨hcf2, hpot2⟩ := transPot_chargeCellRead hcf1 hcr
                      have hσa : σ (2 * j + 2) = some a := by
                        simpa [spineLeafSlot, hlt] using hleaves 0 (Nat.zero_le _)
                      have htodo1 : TodoSpineMatch tbl restSlots [A, B] [a, b] restO' body σ := by
                        by_cases hj1 : j + 1 < k
                        · exact TodoSpineMatch.afterLeft (Nat.succ_ne_zero _) (show (2 * j + 2 : Nat) < 2 * (j + 1) + 1 by omega) hj1
                            (by simp at hlenO; omega) hva hvb hσa
                            (by simp only [List.length_cons] at hdep; omega) hspB
                            (fun i hi => by
                              simpa [Nat.add_assoc, Nat.add_comm 1 i] using hleaves (i + 1) (by simp only [List.length_cons]; omega))
                        · have hjk : j + 1 = k := by omega
                          have hro_nil : restO' = [] := by
                            cases restO' with | nil => rfl | cons _ _ => simp at hlenO; omega
                          subst hro_nil
                          simp only [List.length_nil, spineUnpack, Option.some.injEq, Prod.mk.injEq] at hspB
                          obtain ⟨rfl, _⟩ := hspB
                          have hrest_eq : restSlots = [2 * j + 2, 2 * k + 1] := by
                            dsimp only [restSlots]; rw [hjk, spineInitTodoFrom]; simp
                          rw [hrest_eq]
                          refine TodoSpineMatch.plain rfl rfl fun i hi => ?_
                          cases i with
                          | zero => exact ⟨Nat.succ_ne_zero _, hσa, hva⟩
                          | succ i' =>
                            have hi0 : i' = 0 := by simp at hi; omega
                            subst hi0
                            have h1 := hleaves 1 (by simp)
                            have hslot1 : spineLeafSlot k (j + 1) = 2 * k + 1 := by rw [hjk]; simp [spineLeafSlot]
                            rw [hslot1] at h1
                            exact ⟨Nat.succ_ne_zero _, h1, hvb⟩
                      have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
                        restSlots [A, B] [a, b] restO' retTy body st1 σ estRef2 estIr1
                        hf hextF htop0 hlb1 hfs1 hchk henvF hfnMatch htodo1 hcomm
                        hcb hcf2 (fun h => nomatch h) hnf
                      rcases hevB : evalFnAux cfg .leftToRight defs rFuel' env [a, b] body estRef2 with ⟨rb, estRef'⟩
                      simp only [hevB] at hih ⊢
                      obtain ⟨hneT, kB, tB, estIr', hretB, hrestB⟩ := hih
                      refine ⟨hneT, kB + 1, tB, estIr', ret_pay_step hf hop hcwIr (by simpa [st1] using hretB), ?_⟩
                      cases rb with
                      | val _ => obtain ⟨heqB, hcfB, hpotB⟩ := hrestB; exact ⟨heqB, hcfB, by simp at hpotB ⊢; omega⟩
                      | noArm | outOfWork | typeErr | fuelExhausted =>
                        obtain ⟨hobsB, hcbB, hpotB⟩ := hrestB
                        exact ⟨hobsB, hcbB, Or.inr (by simp at hpotB; rcases hpotB with rfl | hle3 <;> omega)⟩
    | .mat lOpt rOpt =>
      cases htodo with
      | fromSpine hlt hlenO _ hdep _ _ => simp only [spineDepthFromSpine] at hdep; omega
      | plain hlen1 hlen2 hslots =>
        injection hap with hap; subst hap
        cases todoSlots with
        | nil =>
          cases todoVals with
          | nil => cases todoTys with | nil => simp [checkFn] at hchk | cons _ _ => simp at hlen2
          | cons _ _ => simp at hlen1
        | cons s restSlots =>
          cases todoVals with
          | nil => simp at hlen1
          | cons pv restVals =>
            cases todoTys with
            | nil => simp at hlen2
            | cons T restTys =>
              simp only [checkFn] at hchk
              cases hs : shapeForm tbl T with
              | none => simp [hs] at hchk
              | some u =>
                cases u with
                | top | u64 | bot | ref _ | and _ _ => simp [hs] at hchk
                | sum A B =>
                  simp only [hs, Bool.and_eq_true] at hchk
                  obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
                  obtain ⟨hs_ne0, hσs, hvS⟩ := hslots 0 (by simp)
                  simp only [List.getElem_cons_zero] at hs_ne0 hσs hvS
                  obtain ⟨orig, side, inner, rfl, hvIn⟩ := valOk_elim_sum hs hvS
                  obtain ⟨hextBL, hextAtR_F, hlbB, hlbR, hlbl_else, hop_else⟩ :=
                    lowerFn_mat_else_label tbl defs funIdx s restSlots T restTys lOpt rOpt st fFun htop0 hlb hfs hextF
                  simp only [hs] at hextBL hextAtR_F hlbB hlbR hlbl_else hop_else
                  let elseLbl := st.nextLabel
                  let stBranch : LowerSt := { (st.emit (.pay 1)).emit (.matBranch s true elseLbl) with nextLabel := elseLbl + 1 }
                  let stAfterL :=
                    match lOpt with
                    | none => stBranch.emit (.halt funIdx false 0)
                    | some fl => lowerFn tbl defs funIdx (s :: restSlots) (A :: restTys) fl (emitMatArmPeel tbl s A fl stBranch)
                  let stAtR : LowerSt :=
                    { ops := stAfterL.ops.push (.label elseLbl), nextLabel := stAfterL.nextLabel,
                      top := Nat.max stAfterL.top stBranch.top, vars := stBranch.vars }
                  have hextB_F : OpsExtends stBranch.ops fFun.ops := (hextBL.trans (OpsExtends.push _ _)).trans hextAtR_F
                  obtain ⟨_, hop_pay, hop_br⟩ := opsExtends_emit2 (show OpsExtends ((st.emit (.pay 1)).emit (.matBranch s true elseLbl)).ops fFun.ops from hextB_F)
                  simp only [evalFnAux] at hnf ⊢
                  cases hcw : chargeWork defs.size 1 estRef with
                  | none =>
                    exact ⟨RawOutcome.noConfusion, 1, 0, estRef, ret_pay_none hf hop_pay hcw,
                      fun h => absurd rfl h, Nat.le_refl _, Or.inl rfl⟩
                  | some est1 =>
                    simp only [hcw] at hnf ⊢
                    obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcw
                    have hstep_pay := exec_pay_some (cfg := cfg) (σ := σ) hf hop_pay hcw
                    have hfnMatch_set : FnEnvSlotMatch st.vars env (σ.set s inner) :=
                      fnEnvSlotMatch_set_disjoint hfnMatch fun j hj => hfs.2.2.2.2 0 j (by simp) hj hs_ne0
                    have htodo_set : ∀ (armTy : Ty) (armFn : Fn), ValOk tbl inner armTy →
                        TodoSpineMatch tbl (s :: restSlots) (armTy :: restTys) (inner :: restVals) [] armFn (σ.set s inner) := by
                      intro armTy armFn hvA
                      refine TodoSpineMatch.plain hlen1 hlen2 fun i hi => ?_
                      cases i with
                      | zero => exact ⟨hs_ne0, SlotEnv.set_self _ _ _, hvA⟩
                      | succ i' =>
                        have hi' : i' < restSlots.length := by simp at hi; omega
                        obtain ⟨hr0, hrσ, hrv⟩ := hslots (i' + 1) (by simp; omega)
                        simp only [List.getElem_cons_succ] at hr0 hrσ hrv
                        have hne : restSlots[i'] ≠ s := Ne.symm (hfs.2.1 0 (i' + 1) (by simp) (by simp; omega) (by omega) hs_ne0)
                        exact ⟨hr0, by simp only [List.getElem_cons_succ, SlotEnv.set_ne _ _ hne]; exact hrσ, hrv⟩
                    -- Shared arm peel + continuation helper for both `false` and `true` arms
                    have harm_plain : ∀ (armSide : Bool) (armTy : Ty) (armOpt : Option Fn) (stArm : LowerSt) (kPre : Nat),
                        1 ≤ stArm.top → LabelsBelow stArm.ops stArm.nextLabel →
                        FnSlotInv stArm.top (s :: restSlots) stArm.vars → stArm.vars = st.vars →
                        IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size stArm.ops.size σ estRef kPre 0 (.inl (σ, est1)) →
                        σ s = some (.inj orig armSide inner) → ValOk tbl inner armTy →
                        (match armOpt with | some fa => checkFn tbl defs cb ctx (armTy :: restTys) retTy fa | none => true) = true →
                        OpsExtends (match armOpt with
                          | none => stArm.emit (.halt funIdx armSide 0)
                          | some fa => lowerFn tbl defs funIdx (s :: restSlots) (armTy :: restTys) fa (emitMatArmPeel tbl s armTy fa stArm)).ops fFun.ops →
                        (match armOpt with
                         | none => (RawOutcome.noArm, est1)
                         | some fa =>
                           if startsWithErase fa || !injHasCell inner then
                             evalFnAux cfg .leftToRight defs rFuel' env (inner :: restVals) fa est1
                           else
                             match chargeCellRead cfg defs.size orig est1 with
                             | none => (RawOutcome.outOfWork, est1)
                             | some est2 => evalFnAux cfg .leftToRight defs rFuel' env (inner :: restVals) fa est2).1 ≠ .fuelExhausted →
                        let (res, estRef') := match armOpt with
                          | none => (RawOutcome.noArm, est1)
                          | some fa =>
                            if startsWithErase fa || !injHasCell inner then
                              evalFnAux cfg .leftToRight defs rFuel' env (inner :: restVals) fa est1
                            else
                              match chargeCellRead cfg defs.size orig est1 with
                              | none => (RawOutcome.outOfWork, est1)
                              | some est2 => evalFnAux cfg .leftToRight defs rFuel' env (inner :: restVals) fa est2
                        res ≠ .typeErr ∧ ∃ steps t estIr',
                          IrExecRet cfg (lowerFileCore tbl defs) funIdx st.ops.size σ estRef steps t res estIr' ∧
                          (match res with
                           | .val _ =>
                             estIr' = estRef' ∧ estRef'.constFuel ≤ defs.size ∧
                             t + transPot defs.size estRef' + (if (State.PVal.inj orig armSide inner :: restVals).isEmpty then 0 else 3) ≤
                               transPot defs.size estRef + (if (State.PVal.inj orig armSide inner :: restVals).isEmpty then 1 else 0)
                           | other =>
                             (other ≠ .outOfWork → SameObs estIr' estRef') ∧ estIr'.cellsBorn ≤ estRef'.cellsBorn ∧
                             (if (State.PVal.inj orig armSide inner :: restVals).isEmpty then t ≤ transPot defs.size estRef + 1
                              else (t = 0 ∨ t + 3 ≤ transPot defs.size estRef))) := by
                      intro armSide armTy armOpt stArm kPre htopA hlbA hfsA hvarsA hpreA hσA hvA hchkA hextA hnfA
                      cases armOpt with
                      | none =>
                        have hop_h : fFun.ops[stArm.ops.size]? = some (.halt funIdx armSide 0) :=
                          opsExtends_push_getElem? hextA
                        exact ⟨RawOutcome.noConfusion, kPre + 1, 0, est1,
                          by simpa using hpreA.transReturn (ret_halt_noArm hf hop_h),
                          fun _ => SameObs.refl est1, Nat.le_refl _, Or.inl rfl⟩
                      | some fa =>
                        dsimp only at hchkA hextA hnfA ⊢
                        let stP := emitMatArmPeel tbl s armTy fa stArm
                        obtain ⟨hextP, hstrP, hnlP, htopP, hvarsP, _⟩ := emitMatArmPeel_struct tbl s armTy fa stArm
                        have hlbP : LabelsBelow stP.ops stP.nextLabel := by
                          rw [hnlP]; exact labelsBelow_of_straightExt hextP hstrP hlbA
                        have hfsP : FnSlotInv stP.top (s :: restSlots) stP.vars := by rw [htopP, hvarsP]; exact hfsA
                        have htopP0 : 1 ≤ stP.top := by rw [htopP]; exact htopA
                        have hextP_F : OpsExtends stP.ops fFun.ops :=
                          (lowerFn_struct tbl defs funIdx fa (s :: restSlots) (armTy :: restTys) stP htopP0 hlbP hfsP).1.trans hextA
                        have hpeel := exec_mat_arm_peel (cfg := cfg) (est := est1) hf hextP_F hσA hvA
                        by_cases hskip : startsWithErase fa || !injHasCell inner
                        · simp only [hskip, ↓reduceIte] at hpeel hnfA ⊢
                          have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
                            (s :: restSlots) (armTy :: restTys) (inner :: restVals) [] retTy fa stP (σ.set s inner) est1 est1
                            hf hextA htopP0 hlbP hfsP hchkA henvF (by rw [hvarsP, hvarsA]; exact hfnMatch_set)
                            (htodo_set armTy fa hvA) rfl hcb hcf1 (fun h => nomatch h) hnfA
                          rcases hevA : evalFnAux cfg .leftToRight defs rFuel' env (inner :: restVals) fa est1 with ⟨ra, estRef'⟩
                          simp only [hevA] at hih ⊢
                          obtain ⟨hneT, kA, tA, estIr', hretA, hrestA⟩ := hih
                          refine ⟨hneT, (kPre + 1) + kA, tA, estIr',
                            by simpa using (hpreA.trans hpeel).transReturn hretA, ?_⟩
                          cases ra with
                          | val _ => obtain ⟨heqA, hcfA, hpotA⟩ := hrestA; exact ⟨heqA, hcfA, by simp at hpotA ⊢; omega⟩
                          | noArm | outOfWork | typeErr | fuelExhausted =>
                            obtain ⟨hobsA, hcbA, hpotA⟩ := hrestA
                            exact ⟨hobsA, hcbA, Or.inr (by simp at hpotA; rcases hpotA with rfl | hle3 <;> omega)⟩
                        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hpeel hnfA ⊢
                          cases hcr : chargeCellRead cfg defs.size orig est1 with
                          | none =>
                            simp only [hcr] at hpeel ⊢
                            exact ⟨RawOutcome.noConfusion, kPre + 1, 0, est1,
                              by simpa using (hpreA.trans hpeel).toReturn_of_halt (out := .outOfWork) (fun _ h => nomatch h),
                              fun h => absurd rfl h, Nat.le_refl _, Or.inl rfl⟩
                          | some est2 =>
                            simp only [hcr] at hpeel hnfA ⊢
                            obtain ⟨hcf2, hpot2⟩ := transPot_chargeCellRead hcf1 hcr
                            have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
                              (s :: restSlots) (armTy :: restTys) (inner :: restVals) [] retTy fa stP (σ.set s inner) est2 est2
                              hf hextA htopP0 hlbP hfsP hchkA henvF (by rw [hvarsP, hvarsA]; exact hfnMatch_set)
                              (htodo_set armTy fa hvA) rfl hcb hcf2 (fun h => nomatch h) hnfA
                            rcases hevA : evalFnAux cfg .leftToRight defs rFuel' env (inner :: restVals) fa est2 with ⟨ra, estRef'⟩
                            simp only [hevA] at hih ⊢
                            obtain ⟨hneT, kA, tA, estIr', hretA, hrestA⟩ := hih
                            refine ⟨hneT, (kPre + 1) + kA, tA, estIr',
                              by simpa using (hpreA.trans hpeel).transReturn hretA, ?_⟩
                            cases ra with
                            | val _ => obtain ⟨heqA, hcfA, hpotA⟩ := hrestA; exact ⟨heqA, hcfA, by simp at hpotA ⊢; omega⟩
                            | noArm | outOfWork | typeErr | fuelExhausted =>
                              obtain ⟨hobsA, hcbA, hpotA⟩ := hrestA
                              exact ⟨hobsA, hcbA, Or.inr (by simp at hpotA; rcases hpotA with rfl | hle3 <;> omega)⟩
                    cases side with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hvIn hnf ⊢
                      have hstep_br : IrExecPc cfg (lowerFileCore tbl defs) funIdx (st.ops.size + 1) stBranch.ops.size
                          σ est1 1 0 (.inl (σ, est1)) := by
                        simpa [stBranch] using exec_matBranch_fall (cfg := cfg) (est := est1) hf hop_br hσs
                      exact harm_plain false A lOpt stBranch 2 htop0 hlbB hfs rfl
                        (by simpa using hstep_pay.trans hstep_br) hσs hvIn hchkL
                        ((OpsExtends.push _ _).trans hextAtR_F) hnf
                    | true =>
                      simp only [↓reduceIte] at hvIn hnf ⊢
                      have hlbl_else' : fFun.labelPc? elseLbl = some stAfterL.ops.size := hlbl_else
                      have hop_else' : fFun.ops[stAfterL.ops.size]? = some (.label elseLbl) := hop_else
                      have hstep_br := exec_matBranch_jump (cfg := cfg) (est := est1) hf hop_br hσs hlbl_else'
                      have hstep_lbl : IrExecPc cfg (lowerFileCore tbl defs) funIdx stAfterL.ops.size stAtR.ops.size
                          σ est1 1 0 (.inl (σ, est1)) := by
                        simpa [stAtR] using exec_label (cfg := cfg) (σ := σ) (est := est1) hf hop_else'
                      rw [lowerFn] at hextF; simp only [hs] at hextF
                      exact harm_plain true B rOpt stAtR 3
                        (Nat.le_trans htop0 (Nat.le_max_right _ _)) hlbR
                        (fnSlotInv_mono hfs (Nat.le_max_right _ _)) rfl
                        (by simpa using (hstep_pay.trans hstep_br).trans hstep_lbl) hσs hvIn hchkR hextF hnf
      | afterLeft hsL_ne0 hsL_lt hlt hlenO hvL hvS hσL hdep hsp hleaves =>
        rename_i sL j k L R leftVal curSpine leaves
        cases lOpt with
        | none => simp only [spineDepthAfterLeft] at hdep; omega
        | some fl =>
          cases rOpt with
          | none => simp only [spineDepthAfterLeft] at hdep; omega
          | some fr =>
            simp only [spineDepthAfterLeft] at hdep
            cases hs : shapeForm tbl L with
            | none => simp only [hs] at hdep; omega
            | some u =>
              cases u with
              | top | u64 | bot | ref _ | and _ _ => simp only [hs] at hdep; omega
              | sum A B =>
                simp only [hs] at hdep
                by_cases htop : shapeForm tbl A == some .top && shapeForm tbl B == some .top
                · simp only [htop, ↓reduceIte] at hdep
                  simp only [Bool.and_eq_true, beq_iff_eq] at htop
                  simp only [checkFn, hs, Bool.and_eq_true] at hchk
                  obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
                  obtain ⟨origI, side, inner, rfl, hvIn⟩ := valOk_elim_sum hs hvL
                  have hinnerOne : inner = .one := by
                    cases side
                    · exact valOk_elim_top htop.1 hvIn
                    · exact valOk_elim_top htop.2 hvIn
                  subst hinnerOne
                  have hnoCell : injHasCell .one = false := rfl
                  let restSlots := spineInitTodoFrom j k
                  obtain ⟨hextBL, hextAtR_F, hlbB, hlbR, hlbl_else, hop_else⟩ :=
                    lowerFn_mat_else_label tbl defs funIdx sL restSlots L [R] (some fl) (some fr) st fFun htop0 hlb hfs hextF
                  simp only [hs] at hextBL hextAtR_F hlbB hlbR hlbl_else hop_else
                  let elseLbl := st.nextLabel
                  let stBranch : LowerSt := { (st.emit (.pay 1)).emit (.matBranch sL true elseLbl) with nextLabel := elseLbl + 1 }
                  let stAfterL := lowerFn tbl defs funIdx (sL :: restSlots) [A, R] fl (emitMatArmPeel tbl sL A fl stBranch)
                  let stAtR : LowerSt :=
                    { ops := stAfterL.ops.push (.label elseLbl), nextLabel := stAfterL.nextLabel,
                      top := Nat.max stAfterL.top stBranch.top, vars := stBranch.vars }
                  have hextB_F : OpsExtends stBranch.ops fFun.ops := (hextBL.trans (OpsExtends.push _ _)).trans hextAtR_F
                  obtain ⟨_, hop_pay, hop_br⟩ := opsExtends_emit2 (show OpsExtends ((st.emit (.pay 1)).emit (.matBranch sL true elseLbl)).ops fFun.ops from hextB_F)
                  simp only [evalFnAux] at hnf ⊢
                  have hcomm := chargeWork_applySpineReads_comm cfg defs.size 1 Nat.zero_lt_one origs estRef
                  rw [hap] at hcomm
                  cases hcwIr : chargeWork defs.size 1 estIr with
                  | none =>
                    simp only [hcwIr, Bind.bind, Option.bind] at hcomm
                    have hhalt := ret_pay_none (cfg := cfg) (σ := σ) hf hop_pay hcwIr
                    cases hcwRef : chargeWork defs.size 1 estRef with
                    | none =>
                      exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h, Nat.le_of_eq hcb_ir, Or.inl rfl⟩
                    | some estRef1 =>
                      simp only [hcwRef] at hcomm hnf ⊢
                      have hcb1 : estRef1.cellsBorn = estRef.cellsBorn := chargeWork_cellsBorn_eq hcwRef
                      cases side with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, hnoCell, Bool.not_false, Bool.or_true] at hvIn hnf ⊢
                        have hoow : (evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fl estRef1).1 = .outOfWork :=
                          spinePrefix_outOfWork_of_reads_none tbl cfg defs fl rFuel' cb ctx env [.one, curSpine] [A, R] retTy
                            origs estRef1 (by intro h; simp [h] at hlenO; omega) hchkL hcomm hnf
                            (Or.inr ⟨A, R, .one, curSpine, leaves, rfl, rfl, hvIn, hvS, Nat.le_trans hdep (Nat.min_le_left _ _), hsp⟩)
                        have hrb := evalFnAux_resourceBound cfg .leftToRight defs rFuel' env [.one, curSpine] fl estRef1
                        rcases hevL : evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fl estRef1 with ⟨rl, estRef'⟩
                        simp only [hevL] at hoow hrb ⊢; subst hoow
                        exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h,
                          by rw [hcb_ir, ← hcb1]; exact hrb.born_ge, Or.inl rfl⟩
                      | true =>
                        simp only [↓reduceIte, hnoCell, Bool.not_false, Bool.or_true] at hvIn hnf ⊢
                        have hoow : (evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fr estRef1).1 = .outOfWork :=
                          spinePrefix_outOfWork_of_reads_none tbl cfg defs fr rFuel' cb ctx env [.one, curSpine] [B, R] retTy
                            origs estRef1 (by intro h; simp [h] at hlenO; omega) hchkR hcomm hnf
                            (Or.inr ⟨B, R, .one, curSpine, leaves, rfl, rfl, hvIn, hvS, Nat.le_trans hdep (Nat.min_le_right _ _), hsp⟩)
                        have hrb := evalFnAux_resourceBound cfg .leftToRight defs rFuel' env [.one, curSpine] fr estRef1
                        rcases hevR : evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fr estRef1 with ⟨rr, estRef'⟩
                        simp only [hevR] at hoow hrb ⊢; subst hoow
                        exact ⟨RawOutcome.noConfusion, 1, 0, estIr, hhalt, fun h => absurd rfl h,
                          by rw [hcb_ir, ← hcb1]; exact hrb.born_ge, Or.inl rfl⟩
                  | some estIr1 =>
                    simp only [hcwIr, Bind.bind, Option.bind] at hcomm
                    cases hcwRef : chargeWork defs.size 1 estRef with
                    | none => rw [hcwRef] at hcomm; simp at hcomm
                    | some estRef1 =>
                      simp only [hcwRef] at hcomm hnf ⊢
                      obtain ⟨hcf1, hpot1⟩ := transPot_chargeWork Nat.zero_lt_one hcwRef
                      have hstep_pay := exec_pay_some (cfg := cfg) (σ := σ) hf hop_pay hcwIr
                      have hfnMatch_set : FnEnvSlotMatch st.vars env (σ.set sL .one) :=
                        fnEnvSlotMatch_set_disjoint hfnMatch fun m hm => hfs.2.2.2.2 0 m (by simp) hm hsL_ne0
                      have hleaves_set : ∀ i (hi : i ≤ origs.length),
                          (σ.set sL .one) (spineLeafSlot k (j + i)) = some (leaves[i]'(by
                            have := (spineUnpack_lengths origs.length curSpine leaves origs hsp).1; omega)) := by
                        intro i hi
                        have hne : spineLeafSlot k (j + i) ≠ sL := by
                          unfold spineLeafSlot; split <;> exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hsL_lt (by omega))
                        rw [SlotEnv.set_ne _ _ hne]; exact hleaves i hi
                      have harm_spine : ∀ (armSide : Bool) (armTy : Ty) (fa : Fn) (stArm : LowerSt) (kPre : Nat),
                          1 ≤ stArm.top → LabelsBelow stArm.ops stArm.nextLabel →
                          FnSlotInv stArm.top (sL :: restSlots) stArm.vars → stArm.vars = st.vars →
                          IrExecPc cfg (lowerFileCore tbl defs) funIdx st.ops.size stArm.ops.size σ estIr kPre 0 (.inl (σ, estIr1)) →
                          σ sL = some (.inj origI armSide .one) → ValOk tbl .one armTy →
                          origs.length ≤ spineDepthAfterLeft tbl armTy R fa →
                          checkFn tbl defs cb ctx [armTy, R] retTy fa = true →
                          OpsExtends (lowerFn tbl defs funIdx (sL :: restSlots) [armTy, R] fa (emitMatArmPeel tbl sL armTy fa stArm)).ops fFun.ops →
                          (evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fa estRef1).1 ≠ .fuelExhausted →
                          let (res, estRef') := evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fa estRef1
                          res ≠ .typeErr ∧ ∃ steps t estIr',
                            IrExecRet cfg (lowerFileCore tbl defs) funIdx st.ops.size σ estIr steps t res estIr' ∧
                            (match res with
                             | .val _ =>
                               estIr' = estRef' ∧ estRef'.constFuel ≤ defs.size ∧
                               t + transPot defs.size estRef' + (if [State.PVal.inj origI armSide .one, curSpine].isEmpty then 0 else 3) ≤
                                 transPot defs.size estRef + (if [State.PVal.inj origI armSide .one, curSpine].isEmpty then 1 else 0)
                             | other =>
                               (other ≠ .outOfWork → SameObs estIr' estRef') ∧ estIr'.cellsBorn ≤ estRef'.cellsBorn ∧
                               (if [State.PVal.inj origI armSide .one, curSpine].isEmpty then t ≤ transPot defs.size estRef + 1
                                else (t = 0 ∨ t + 3 ≤ transPot defs.size estRef))) := by
                        intro armSide armTy fa stArm kPre htopA hlbA hfsA hvarsA hpreA hσA hvA hdepA hchkA hextA hnfA
                        let stP := emitMatArmPeel tbl sL armTy fa stArm
                        obtain ⟨hextP, hstrP, hnlP, htopP, hvarsP, _⟩ := emitMatArmPeel_struct tbl sL armTy fa stArm
                        have hlbP : LabelsBelow stP.ops stP.nextLabel := by
                          rw [hnlP]; exact labelsBelow_of_straightExt hextP hstrP hlbA
                        have hfsP : FnSlotInv stP.top (sL :: restSlots) stP.vars := by rw [htopP, hvarsP]; exact hfsA
                        have htopP0 : 1 ≤ stP.top := by rw [htopP]; exact htopA
                        have hextP_F : OpsExtends stP.ops fFun.ops :=
                          (lowerFn_struct tbl defs funIdx fa (sL :: restSlots) [armTy, R] stP htopP0 hlbP hfsP).1.trans hextA
                        have hpeel := exec_mat_arm_peel (cfg := cfg) (est := estIr1) hf hextP_F hσA hvA
                        simp only [hnoCell, Bool.not_false, Bool.or_true, ↓reduceIte] at hpeel
                        have htodoA : TodoSpineMatch tbl (sL :: restSlots) [armTy, R] [.one, curSpine] origs fa (σ.set sL .one) :=
                          TodoSpineMatch.afterLeft hsL_ne0 hsL_lt hlt hlenO hvA hvS (SlotEnv.set_self _ _ _) hdepA hsp hleaves_set
                        have hih := (hIH rFuel' (Nat.lt_succ_self _)).2.2.2 funIdx cb fFun ctx env
                          (sL :: restSlots) [armTy, R] [.one, curSpine] origs retTy fa stP (σ.set sL .one) estRef1 estIr1
                          hf hextA htopP0 hlbP hfsP hchkA henvF (by rw [hvarsP, hvarsA]; exact hfnMatch_set)
                          htodoA hcomm hcb hcf1 (fun h => nomatch h) hnfA
                        rcases hevA : evalFnAux cfg .leftToRight defs rFuel' env [.one, curSpine] fa estRef1 with ⟨ra, estRef'⟩
                        simp only [hevA] at hih ⊢
                        obtain ⟨hneT, kA, tA, estIr', hretA, hrestA⟩ := hih
                        refine ⟨hneT, (kPre + 1) + kA, tA, estIr',
                          by simpa using (hpreA.trans hpeel).transReturn hretA, ?_⟩
                        cases ra with
                        | val _ => obtain ⟨heqA, hcfA, hpotA⟩ := hrestA; exact ⟨heqA, hcfA, by simp at hpotA ⊢; omega⟩
                        | noArm | outOfWork | typeErr | fuelExhausted =>
                          obtain ⟨hobsA, hcbA, hpotA⟩ := hrestA
                          exact ⟨hobsA, hcbA, Or.inr (by simp at hpotA; rcases hpotA with rfl | hle3 <;> omega)⟩
                      cases side with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte, hnoCell, Bool.not_false, Bool.or_true] at hvIn hnf ⊢
                        have hstep_br : IrExecPc cfg (lowerFileCore tbl defs) funIdx (st.ops.size + 1) stBranch.ops.size
                            σ estIr1 1 0 (.inl (σ, estIr1)) := by
                          simpa [stBranch] using exec_matBranch_fall (cfg := cfg) (est := estIr1) hf hop_br hσL
                        exact harm_spine false A fl stBranch 2 htop0 hlbB hfs rfl
                          (by simpa using hstep_pay.trans hstep_br) hσL hvIn
                          (Nat.le_trans hdep (Nat.min_le_left _ _)) hchkL
                          ((OpsExtends.push _ _).trans hextAtR_F) hnf
                      | true =>
                        simp only [↓reduceIte, hnoCell, Bool.not_false, Bool.or_true] at hvIn hnf ⊢
                        have hlbl_else' : fFun.labelPc? elseLbl = some stAfterL.ops.size := hlbl_else
                        have hop_else' : fFun.ops[stAfterL.ops.size]? = some (.label elseLbl) := hop_else
                        have hstep_br := exec_matBranch_jump (cfg := cfg) (est := estIr1) hf hop_br hσL hlbl_else'
                        have hstep_lbl : IrExecPc cfg (lowerFileCore tbl defs) funIdx stAfterL.ops.size stAtR.ops.size
                            σ estIr1 1 0 (.inl (σ, estIr1)) := by
                          simpa [stAtR] using exec_label (cfg := cfg) (σ := σ) (est := estIr1) hf hop_else'
                        rw [lowerFn] at hextF; simp only [hs] at hextF
                        exact harm_spine true B fr stAtR 3
                          (Nat.le_trans htop0 (Nat.le_max_right _ _)) hlbR
                          (fnSlotInv_mono hfs (Nat.le_max_right _ _)) rfl
                          (by simpa using (hstep_pay.trans hstep_br).trans hstep_lbl) hσL hvIn
                          (Nat.le_trans hdep (Nat.min_le_right _ _)) hchkR hextF hnf
                · simp only [htop, Bool.false_eq_true, ↓reduceIte] at hdep; omega

private theorem lower_sim_all (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (hdefs : checkDefs tbl defs = true)
    (hwin : ∀ d ∈ defs.toList, rightSpineDepth tbl d < cfg.window) :
    ∀ rFuel, AllSimProp tbl cfg defs rFuel := fun rFuel =>
  Nat.strongRecOn rFuel fun n ih =>
    let hE := lowerExp_sim_step tbl cfg defs hdefs hwin n ih
    ⟨hE,
     lowerExpList_sim_step tbl cfg defs hdefs hwin n ih hE,
     lowerBody_sim_step tbl cfg defs hdefs hwin n ih hE,
     lowerFn_sim_step tbl cfg defs hdefs hwin n ih⟩

/-! ### 6D. Top-Level Compiler Soundness (`evalIr_lowerFile_eq_evalDefFromFar`) -/

/-- Entry-point argument typing predicate matching `d.arg` against `arg?`. -/
def ArgValOk (tbl : TyTable) (d : Def) (arg? : Option State.PVal) : Prop :=
  match d.arg, arg? with
  | some A, some pv => ValOk tbl pv A
  | none, none => True
  | _, _ => False

private theorem foldl_max_fnRank_ge (defs : Array Def) (init : Nat) :
    init ≤ defs.foldl (fun acc d => Nat.max acc (fnRank d.tree)) init ∧
    ∀ d ∈ defs.toList, fnRank d.tree ≤ defs.foldl (fun acc d => Nat.max acc (fnRank d.tree)) init := by
  rw [← Array.foldl_toList]
  induction defs.toList generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (Nat.max init (fnRank hd.tree))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun d hd_mem => ?_⟩
    rcases List.mem_cons.mp hd_mem with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 d htl

private theorem rankStepBound_spec_local (defs : Array Def) (rootFn : Fn) :
    2 ≤ rankStepBound defs rootFn ∧
    fnRank rootFn + 1 ≤ rankStepBound defs rootFn ∧
    ∀ d ∈ defs.toList, fnRank d.tree + 1 ≤ rankStepBound defs rootFn := by
  have hfold := (foldl_max_fnRank_ge defs 0).2
  unfold rankStepBound; dsimp only
  refine ⟨by omega, ?_, fun d hd => ?_⟩
  · have h := Nat.le_max_right (defs.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0) (fnRank rootFn)
    exact Nat.le_trans (Nat.add_le_add_right h 1) (Nat.le_succ _)
  · have h1 := hfold d hd
    have h2 := Nat.le_max_left (defs.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0) (fnRank rootFn)
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans h1 h2) 1) (Nat.le_succ _)

private theorem irExecRet_to_fused_initialFuel {cfg : FarConfig} {tbl : TyTable} {defs : Array Def}
    {fIdx w steps T : Nat} {d : Def} {σ0 : SlotEnv} {far : FarState}
    {res : RawOutcome} {estIr' : EvalState}
    (hdf : defs[fIdx]? = some d)
    (hret : IrExecRet cfg (lowerFileCore tbl defs) fIdx 0 σ0 (EvalState.initFromFar defs.size w far) steps T res estIr')
    (hne : res ≠ .fuelExhausted)
    (hT : T ≤ 2 * ((defs.size + 2) * w + defs.size) + 1) :
    let file := lowerFile tbl defs
    let r := evalIrSteps cfg file (irInitialFuel file w) fIdx 0 σ0 (IrState.initFromFar file.funs.size w far)
    r.1 = res ∧ r.2.toEvalState = estIr' := by
  let coreFile := lowerFileCore tbl defs
  let fusedFile := lowerFile tbl defs
  have hfused_sz : fusedFile.funs.size = defs.size := by
    simp [fusedFile, lowerFile, fuseCmpBranchFile, lowerFileCore_size]
  let est0 := EvalState.initFromFar defs.size w far
  have hcore_run : (evalIrSteps cfg coreFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).1 = res ∧
      (evalIrSteps cfg coreFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).2.toEvalState = estIr' ∧
      irTransCount cfg coreFile steps fIdx 0 σ0 (IrState.ofEvalState est0 []) = T := by
    have hr := hret steps [] (Nat.le_refl _)
    cases res with
    | val pv =>
      obtain ⟨he, ht⟩ := hr
      exact ⟨by rw [he], by rw [he]; rfl, ht⟩
    | noArm | outOfWork | typeErr | fuelExhausted =>
      obtain ⟨fr', he, ht⟩ := hr
      exact ⟨by rw [he], by rw [he]; rfl, ht⟩
  have hcore_ne : (evalIrSteps cfg coreFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).1 ≠ .fuelExhausted := by
    rw [hcore_run.1]; exact hne
  have hfuse := (fuseCmpBranchFile_refines (cfg := cfg) (lowerFileCore_forwardOnly tbl defs)).2
    steps fIdx σ0 est0 hcore_ne
  change (evalIrSteps cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).1 = _ ∧
    (evalIrSteps cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).2.toEvalState = _ ∧
    irTransCount cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 []) = _ at hfuse
  have hf_fst : (evalIrSteps cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).1 = res :=
    hfuse.1.trans hcore_run.1
  have hf_st : (evalIrSteps cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).2.toEvalState = estIr' :=
    hfuse.2.1.trans hcore_run.2.1
  have hf_T : irTransCount cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 []) = T :=
    hfuse.2.2.trans hcore_run.2.2
  have hf_ne : (evalIrSteps cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 [])).1 ≠ .fuelExhausted := by
    rw [hf_fst]; exact hne
  have hterm := forwardOnly_terminates_within_trans (cfg := cfg) (lowerFile_forwardOnly tbl defs)
    steps fIdx 0 σ0 (IrState.ofEvalState est0 []) hf_ne
  dsimp only at hterm
  rw [hf_T] at hterm
  have hf_get : fusedFile.funs[fIdx]? = some (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)) := by
    have hc := lowerFileCore_getElem? tbl defs hdf
    obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hc
    simp only [fusedFile, lowerFile, fuseCmpBranchFile]
    rw [Array.getElem?_eq_getElem (by simpa using hlt), Array.getElem_map, hget]
  let maxOps := fusedFile.funs.foldl (fun acc f => Nat.max acc f.ops.size) 0 + 2
  have hlt_f : fIdx < fusedFile.funs.size := (Array.getElem?_eq_some_iff.mp hf_get).1
  have hf_ops_le : (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)).ops.size + 2 ≤ maxOps := by
    have hge := (foldl_max_ops_ge fusedFile.funs 0).2 fIdx hlt_f
    have hget' : fusedFile.funs[fIdx] = tryFuseCmpBranch (lowerDefCore tbl defs fIdx d) := by
      have := hf_get; rw [Array.getElem?_eq_getElem hlt_f] at this; injection this
    rw [← hget']; dsimp only [maxOps]; omega
  have hbud_le : maxOps * T + ((match fusedFile.funs[fIdx]? with | some f => f.ops.size | none => 0) - 0) + 1 ≤
      irInitialFuel fusedFile w := by
    rw [hf_get, Nat.sub_zero]
    unfold irInitialFuel
    change maxOps * T + (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)).ops.size + 1 ≤
      maxOps * (2 * ((fusedFile.funs.size + 2) * w + fusedFile.funs.size) + 3)
    rw [hfused_sz]
    have h1 : maxOps * T + (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)).ops.size + 1 ≤ maxOps * (T + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : maxOps * (T + 1) ≤ maxOps * (2 * ((defs.size + 2) * w + defs.size) + 3) :=
      Nat.mul_le_mul_left maxOps (by omega)
    exact Nat.le_trans h1 h2
  rcases hrun_s : evalIrSteps cfg fusedFile steps fIdx 0 σ0 (IrState.ofEvalState est0 []) with ⟨outS, stS⟩
  rw [hrun_s] at hf_fst hf_st hterm
  dsimp only at hf_fst hf_st
  subst hf_fst
  have hmono := evalIrSteps_fuel_mono hterm hne hbud_le
  have hst0_eq : IrState.initFromFar fusedFile.funs.size w far = IrState.ofEvalState est0 [] := by
    rw [hfused_sz]; rfl
  dsimp only
  rw [hst0_eq, hmono]
  exact ⟨rfl, hf_st⟩

/-- **Core Soundness Theorem 3 (`evalIr_lowerFile_eq_evalDefFromFar`):**
Executing the 1-pass lowered + D6-unboxed + `CmpBranch`-fused `IrFile := lowerFile tbl defs`
via `evalIrFar` on any well-typed definition `defs[fIdx]? = some d` with matching well-typed
argument `ArgValOk tbl d arg?` produces the **exact** same `RawOutcome`, 4-way `StepOutcome`
(`.done`, `.noArm`, `.outOfWork`, `.typeErr`), `PVal`, `workLeft`, `FarState` (`coldLeft`,
`cellsBorn`, `hotFifo`, `coldCharges`), and `peakStack` as `NanoBend.evalDefFromFar` (and
`cellsBorn ≤` on `.outOfWork`)! -/
theorem evalIr_lowerFile_eq_evalDefFromFar (tbl : TyTable) (cfg : FarConfig) (defs : Array Def)
    (hdefs : checkDefs tbl defs = true)
    (hwin : ∀ d ∈ defs.toList, rightSpineDepth tbl d < cfg.window)
    (fIdx : Nat) (d : Def) (hdf : defs[fIdx]? = some d)
    (arg? : Option State.PVal) (hargOk : ArgValOk tbl d arg?)
    (w : Nat) (far : FarState) :
    let repIr := evalIrFar cfg (lowerFile tbl defs) fIdx arg? w far
    let repRef := evalDefFromFar cfg .leftToRight defs d arg? w far
    repIr.rawOutcome = repRef.rawOutcome ∧
    repIr.outcome = repRef.outcome ∧
    repIr.pval = repRef.pval ∧
    (repRef.outcome ≠ .outOfWork →
      repIr.workLeft = repRef.rawWorkLeft ∧
      repIr.far = repRef.far ∧
      repIr.peakStack = repRef.peakStack) ∧
    repIr.far.cellsBorn ≤ repRef.far.cellsBorn := by
  have hlt_d : fIdx < defs.size := (Array.getElem?_eq_some_iff.mp hdf).1
  have hdefAt : checkDefAt tbl defs fIdx d = true := by
    have h := (checkDefs_iff tbl defs).mp hdefs fIdx hlt_d
    have hget : defs[fIdx] = d := by
      have := hdf; rw [Array.getElem?_eq_getElem hlt_d] at this; injection this
    rwa [hget] at h
  obtain ⟨hM2, hrootM, hDefsM⟩ := rankStepBound_spec_local defs d.tree
  let est0 := EvalState.initFromFar defs.size w far
  let rFuel := initialFuel defs d.tree w
  have hfile_get : (lowerFile tbl defs).funs[fIdx]? = some (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)) := by
    have hc := lowerFileCore_getElem? tbl defs hdf
    obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hc
    simp only [lowerFile, fuseCmpBranchFile]
    rw [Array.getElem?_eq_getElem (by simpa using hlt), Array.getElem_map, hget]
  have hsim := lower_sim_all tbl cfg defs hdefs hwin rFuel
  cases hda : d.arg with
  | some A =>
    cases arg? with
    | none => simp [ArgValOk, hda] at hargOk
    | some pv =>
      simp only [ArgValOk, hda] at hargOk
      simp only [checkDefAt, hda] at hdefAt
      have hpot_lt : fnPotential (rankStepBound defs d.tree) defs.size est0 [pv] d.tree < rFuel := by
        dsimp only [fnPotential, rFuel, initialFuel, est0, EvalState.initFromFar]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        omega
      have hnf : (evalFnAux cfg .leftToRight defs rFuel [] [pv] d.tree est0).1 ≠ .fuelExhausted :=
        (evalFnAux_fuel_irrel cfg .leftToRight defs (rankStepBound defs d.tree) hM2 hDefsM
          rFuel rFuel [] [pv] d.tree est0 (Nat.le_refl _) hrootM hpot_lt hpot_lt).1
      have hcal_core : (lowerFileCore tbl defs).funs[fIdx]? = some (lowerDefCore tbl defs fIdx d) :=
        lowerFileCore_getElem? tbl defs hdf
      obtain ⟨htop0C, hlb0C, hfs0C, hextC, _⟩ := boxedCall_callee_init tbl defs fIdx hda
      have hbox := boxedEntry_to_fnSim tbl cfg defs hdf hda hdefAt hargOk hnf
        fun origs σK estK htodoK hapK =>
          hsim.2.2.2 fIdx defs.size (lowerDefCore tbl defs fIdx d)
            [] [] (spineInitTodo (rightSpineDepth tbl d)) [A] [pv] origs d.ret d.tree _ σK est0 estK
            hcal_core hextC htop0C hlb0C hfs0C
            hdefAt ⟨rfl, fun _ h => nomatch h⟩ (fnEnvSlotMatch_nil σK) htodoK hapK
            (Nat.le_refl _) (Nat.le_refl _) (fun h => nomatch h) hnf
      rcases hev : evalFnAux cfg .leftToRight defs rFuel [] [pv] d.tree est0 with ⟨raw, stRef⟩
      rw [hev] at hnf hbox; dsimp only at hnf hbox
      obtain ⟨hneT, steps, T, estIr', hret, hrest⟩ := hbox
      have hT_le : T ≤ 2 * ((defs.size + 2) * w + defs.size) + 1 := by
        cases raw with
        | val _ =>
          have hp := hrest.2.2
          dsimp only [transPot, est0, EvalState.initFromFar] at hp; omega
        | noArm | outOfWork | typeErr | fuelExhausted =>
          rcases hrest.2.2 with rfl | hp
          · omega
          · dsimp only [transPot, est0, EvalState.initFromFar] at hp; omega
      have hrun := irExecRet_to_fused_initialFuel (cfg := cfg) (tbl := tbl) hdf hret hnf hT_le
      have hisC : (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)).isConst = false := by
        simp [tryFuseCmpBranch, lowerDefCore, hda]
      dsimp only [evalIrFar, evalDefFromFar, evalDefAt]
      simp only [hfile_get, hisC, hda]
      rcases hrunIr : evalIrSteps cfg (lowerFile tbl defs) (irInitialFuel (lowerFile tbl defs) w)
          fIdx 0 (SlotEnv.empty.set 1 pv) (IrState.initFromFar (lowerFile tbl defs).funs.size w far) with ⟨rawIr, stFIr⟩
      dsimp only at hrun; rw [hrunIr] at hrun; dsimp only at hrun
      obtain ⟨hraw_eq, hst_eq⟩ := hrun
      dsimp only [rFuel, est0] at hev
      rw [hraw_eq, hev]; dsimp only
      have hw_eq : stFIr.workLeft = estIr'.workLeft := congrArg EvalState.workLeft hst_eq
      have hfar_eq : stFIr.toFarState = estIr'.toFarState := congrArg EvalState.toFarState hst_eq
      have hpk_eq : stFIr.peakStack = estIr'.peakStack := congrArg EvalState.peakStack hst_eq
      rw [hst_eq, hw_eq, hfar_eq, hpk_eq]
      cases raw with
      | val pvOut =>
        obtain ⟨rfl, _, _⟩ := hrest
        exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, Nat.le_refl _⟩
      | noArm =>
        obtain ⟨hobs, hcb, _⟩ := hrest
        obtain ⟨h1, h2, h3⟩ := hobs (by decide)
        exact ⟨rfl, rfl, rfl, fun _ => ⟨h1, h2, h3⟩, hcb⟩
      | outOfWork =>
        obtain ⟨_, hcb, _⟩ := hrest
        exact ⟨rfl, rfl, rfl, fun h => absurd rfl h, hcb⟩
      | typeErr => exact absurd rfl hneT
      | fuelExhausted => exact absurd rfl hnf
  | none =>
    cases arg? with
    | some _ => simp [ArgValOk, hda] at hargOk
    | none =>
      simp only [checkDefAt, hda] at hdefAt
      cases hdt : d.tree with
      | lam _ _ | uni _ | get _ | mat _ _ => simp [hdt] at hdefAt
      | body e =>
        simp only [hdt] at hdefAt
        have heM : expRank e + 1 ≤ rankStepBound defs d.tree := by
          have hr := hrootM; rw [hdt] at hr ⊢; simp only [fnRank] at hr; omega
        have hpot_lt : expPotential (rankStepBound defs d.tree) defs.size est0 e < rFuel := by
          dsimp only [expPotential, rFuel, initialFuel, est0, EvalState.initFromFar]
          omega
        have hnf : (evalExpAux cfg .leftToRight defs rFuel [] true e est0).1 ≠ .fuelExhausted :=
          (evalExpAux_fuel_irrel cfg .leftToRight defs (rankStepBound defs d.tree) hM2 hDefsM
            rFuel rFuel [] true e est0 (Nat.le_refl _) heM hpot_lt hpot_lt).1
        have hcal_core : (lowerFileCore tbl defs).funs[fIdx]? = some (lowerDefCore tbl defs fIdx d) :=
          lowerFileCore_getElem? tbl defs hdf
        have hcal_st0 : lowerDefCore tbl defs fIdx d =
            let st0 : LowerSt := { ops := #[], nextLabel := 0, top := 1, vars := [] }
            let stF := lowerFn tbl defs fIdx [] [] (.body e) st0
            { funId := fIdx, isConst := true, shapePairs := 0, unboxedOpIdx := 0,
              maxSlot := stF.top, maxUnpaidCells := 0, ops := stF.ops } := by
          unfold lowerDefCore; rw [hda, hdt]
        have hext_cal : OpsExtends (match e with
            | .call _ _ | .const _ => (lowerExp tbl defs true e { ops := #[], nextLabel := 0, top := 1, vars := [] }).2
            | .one => ({ ops := #[], nextLabel := 0, top := 1, vars := [] } : LowerSt).emit (.retOne [] 0)
            | _ => let (sRes, st1) := lowerExp tbl defs false e { ops := #[], nextLabel := 0, top := 1, vars := [] }; st1.emit (.ret sRes 0)).ops
            (lowerDefCore tbl defs fIdx d).ops := by
          rw [hcal_st0]; dsimp only; rw [lowerFn_body_eq]; exact OpsExtends.refl _
        have hbody := hsim.2.2.1 fIdx fIdx (lowerDefCore tbl defs fIdx d)
          [] [] e d.ret { ops := #[], nextLabel := 0, top := 1, vars := [] } SlotEnv.empty est0
          hcal_core hext_cal (Nat.le_refl 1)
          ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (by omega) (Nat.le_refl _) (by dsimp only [est0, EvalState.initFromFar]; omega)
          hdefAt ⟨rfl, fun _ h => nomatch h⟩ ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ hnf
        rcases hev : evalExpAux cfg .leftToRight defs rFuel [] true e est0 with ⟨raw, envRef, stRef⟩
        rw [hev] at hnf hbody; dsimp only at hnf hbody
        obtain ⟨hneT, steps, T, estIr', hret, hrest⟩ := hbody
        have hT_le : T ≤ 2 * ((defs.size + 2) * w + defs.size) + 1 := by
          cases raw with
          | val _ =>
            have hp := hrest.2.2
            dsimp only [transPot, est0, EvalState.initFromFar] at hp; omega
          | noArm | outOfWork | typeErr | fuelExhausted =>
            have hp := hrest.2.2
            dsimp only [transPot, est0, EvalState.initFromFar] at hp; omega
        have hrun := irExecRet_to_fused_initialFuel (cfg := cfg) (tbl := tbl) hdf hret hnf hT_le
        have hisC : (tryFuseCmpBranch (lowerDefCore tbl defs fIdx d)).isConst = true := by
          simp [tryFuseCmpBranch, hcal_st0]
        dsimp only [evalIrFar, evalDefFromFar, evalDefAt]
        simp only [hfile_get, hisC, hda, hdt]
        rcases hrunIr : evalIrSteps cfg (lowerFile tbl defs) (irInitialFuel (lowerFile tbl defs) w)
            fIdx 0 SlotEnv.empty (IrState.initFromFar (lowerFile tbl defs).funs.size w far) with ⟨rawIr, stFIr⟩
        dsimp only at hrun; rw [hrunIr] at hrun; dsimp only at hrun
        obtain ⟨hraw_eq, hst_eq⟩ := hrun
        dsimp only [rFuel, est0] at hev
        rw [hdt] at hev
        rw [hraw_eq, hev]; dsimp only
        have hw_eq : stFIr.workLeft = estIr'.workLeft := congrArg EvalState.workLeft hst_eq
        have hfar_eq : stFIr.toFarState = estIr'.toFarState := congrArg EvalState.toFarState hst_eq
        have hpk_eq : stFIr.peakStack = estIr'.peakStack := congrArg EvalState.peakStack hst_eq
        rw [hst_eq, hw_eq, hfar_eq, hpk_eq]
        cases raw with
        | val pvOut =>
          obtain ⟨rfl, _, _⟩ := hrest
          exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, Nat.le_refl _⟩
        | noArm =>
          obtain ⟨hobs, hcb, _⟩ := hrest
          obtain ⟨h1, h2, h3⟩ := hobs (by decide)
          exact ⟨rfl, rfl, rfl, fun _ => ⟨h1, h2, h3⟩, hcb⟩
        | outOfWork =>
          obtain ⟨_, hcb, _⟩ := hrest
          exact ⟨rfl, rfl, rfl, fun h => absurd rfl h, hcb⟩
        | typeErr => exact absurd rfl hneT
        | fuelExhausted => exact absurd rfl hnf

/-- Default-`FarConfig` corollary discharging the D6 window precondition automatically via
`rightSpineDepth_lt_defaultWindow` (`2^16 < 2^18 = FarConfig.default.window`). -/
theorem evalIr_lowerFile_eq_evalDefFromFar_default (tbl : TyTable) (defs : Array Def)
    (hdefs : checkDefs tbl defs = true)
    (fIdx : Nat) (d : Def) (hdf : defs[fIdx]? = some d)
    (arg? : Option State.PVal) (hargOk : ArgValOk tbl d arg?)
    (w : Nat) (far : FarState) :
    let repIr := evalIrFar FarConfig.default (lowerFile tbl defs) fIdx arg? w far
    let repRef := evalDefFromFar FarConfig.default .leftToRight defs d arg? w far
    repIr.rawOutcome = repRef.rawOutcome ∧
    repIr.outcome = repRef.outcome ∧
    repIr.pval = repRef.pval ∧
    (repRef.outcome ≠ .outOfWork →
      repIr.workLeft = repRef.rawWorkLeft ∧
      repIr.far = repRef.far ∧
      repIr.peakStack = repRef.peakStack) ∧
    repIr.far.cellsBorn ≤ repRef.far.cellsBorn :=
  evalIr_lowerFile_eq_evalDefFromFar tbl FarConfig.default defs hdefs
    (fun d _ => rightSpineDepth_lt_defaultWindow tbl d) fIdx d hdf arg? hargOk w far

end Kindliad.Machine


