import Kindliad.NanoBend.TypeEq
import Kindliad.NanoBend.Check
import Kindliad.NanoBend.Eval

/-!
# NanoBend Metatheory: Progress, Preservation, Cost Determinism, Space Bounds, Linearity & Order

Proves the five core metatheoretic theorems for NanoBend:
1. **Progress & Type Preservation (`typed_never_typeErr`, `preservation`)**:
   Every well-typed `Def` (`checkDefs tbl defs = true`, `checkDef tbl defs d = true`) applied to a
   well-typed value (`HasTy tbl v argTy`) never hits `.typeErr`, and whenever it finishes with
   `.done v' left`, `HasTy tbl v' d.ret` (and `State.PVal.KeptClosed` is preserved). Paired with
   mutation-sensitivity witnesses (`illTyped_rejected_and_returns_typeErr`, `missingArm_returns_noArm`).
2. **Exact Cost Determinism (`oneCost`, `oneArm`, `oneTypeErr`)**:
   Every terminating evaluation has a unique threshold cost `c ≤ w` (`c = w - left` for `.done`)
   such that all budgets `w' ≥ c` yield the identical outcome (with `w' - c` remaining on `.done`)
   and all budgets `w' < c` yield `.outOfWork`.
3. **Unconditional Stack & Cell Space Bounds from Work (`stack_and_cells_bounded_by_work`)**:
   Universally across all NanoBend programs (recursive or non-recursive, typed or untyped),
   `peakStack ≤ w - left + 1` and `cellsBorn ≤ w - left` whenever `.done v' left` is returned
   (and `peakStack ≤ w + 1`, `cellsBorn ≤ w` unconditionally on all runs), closing Kindelia Gap 2.
4. **Linear Handle Conservation (`linear_use_conserved`, `valMass_conserved`)**:
   On every `λ+`-free, `λ-`-free pure linear program (`IsPureLinearDef`, checked by `checkDef`),
   additive resource mass (`linearMass` and arbitrary `UInt64 → Nat` handle valuations) is
   strictly conserved from input to output across arbitrary recursion.
5. **Order-Dependence of Birth-Order `Far` Pricing (`birthOrder_refutes_orderIndependence`)**:
   Exhibits a well-typed linear pair program `(e1, e2)` where `EvalOrder.leftToRight` and
   `EvalOrder.rightToLeft` both succeed on the same input value and budget yet incur different
   `Far` cold-read charges (`0` vs `256`), proved both by kernel reduction on a small window and
   symbolically at `FarConfig.default` (`window = 2^18`).
-/

namespace Kindliad.NanoBend

/-! ## Custom Local Tactics & Operational Sequencing Combinators -/

/-- Unpack an expression evaluation triple `(r, e, s)` and simplify in the goal (or a hypothesis). -/
local macro "unpack_exp " h:ident " : " t:term " => "
    r:Lean.Parser.Tactic.rcasesPatLo ", " e:Lean.Parser.Tactic.rcasesPatLo ", "
    s:Lean.Parser.Tactic.rcasesPatLo : tactic =>
  `(tactic| (rcases $h:ident : $t with ⟨$r, $e, $s⟩; simp only [$h:ident]))
local macro "unpack_exp " h:ident " : " t:term " => "
    r:Lean.Parser.Tactic.rcasesPatLo ", " e:Lean.Parser.Tactic.rcasesPatLo ", "
    s:Lean.Parser.Tactic.rcasesPatLo " at " hyp:ident : tactic =>
  `(tactic| (rcases $h:ident : $t with ⟨$r, $e, $s⟩; simp only [$h:ident] at $hyp:ident ⊢))

/-- Unpack a function evaluation pair `(r, s)` and simplify in the goal (or a hypothesis). -/
local macro "unpack_fn " h:ident " : " t:term " => "
    r:Lean.Parser.Tactic.rcasesPatLo ", " s:Lean.Parser.Tactic.rcasesPatLo : tactic =>
  `(tactic| (rcases $h:ident : $t with ⟨$r, $s⟩; simp only [$h:ident]))
local macro "unpack_fn " h:ident " : " t:term " => "
    r:Lean.Parser.Tactic.rcasesPatLo ", " s:Lean.Parser.Tactic.rcasesPatLo " at " hyp:ident : tactic =>
  `(tactic| (rcases $h:ident : $t with ⟨$r, $s⟩; simp only [$h:ident] at $hyp:ident ⊢))

/-- Split an `Option EvalState` charge whose `none` branch yields `.outOfWork`, refuting `none`
against `hno : ... ≠ .outOfWork`. -/
local macro "must_charge " hcw:ident " : " c:term " => " st1:ident " by " hno:ident : tactic =>
  `(tactic| (cases $hcw:ident : $c; case none => simp [$hcw:ident] at $hno:ident
             rename_i $st1:ident; simp only [$hcw:ident] at $hno:ident ⊢))

/-- Discharge `res ≠ .typeErr ∧ ∀ pv, res = .val pv → _` on non-`.typeErr`, non-`.val` outcomes. -/
local macro "no_typeErr_no_val" : tactic =>
  `(tactic| exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩)

/-- Split an `Option EvalState` charge in type-soundness goals where `none` yields `.outOfWork`. -/
local macro "charge_ts " c:Lean.Parser.Tactic.elimTarget " => " st1:ident : tactic =>
  `(tactic| (cases $c; case none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
             rename_i $st1:ident; try dsimp only))

/-- Eliminate a `match shapeForm tbl T with | some (.and/.sum A B) => ... | _ => false` guard. -/
local macro "elim_shape " hs:ident ", " A:ident ", " B:ident " in " h:ident : tactic =>
  `(tactic| (split at $h:ident; case h_2 => nomatch $h:ident
             rename_i $A:ident $B:ident $hs:ident))

/-- Pop the head type `T :: restTys` of `todoTys`, refuting `[]` via `checkFn`. -/
local macro "pop_todo_ty " todoTys:ident " => " T:ident ", " restTys:ident " by " hchk:ident : tactic =>
  `(tactic| (cases $todoTys:ident; case nil => simp [checkFn] at $hchk:ident
             rename_i $T:ident $restTys:ident))

private abbrev ExpRunner := List EnvEntry → EvalState → RawOutcome × List EnvEntry × EvalState
private abbrev FnCont := EvalState → RawOutcome × EvalState

private def liftFn (g : FnCont) : ExpRunner := fun env st => let (r, st') := g st; (r, env, st')
private def dropEnv (f : ExpRunner) (env : List EnvEntry) : FnCont := fun st =>
  let (r, _, st') := f env st; (r, st')

@[simp] private theorem liftFn_fst {g : FnCont} {env st} : (liftFn g env st).1 = (g st).1 := rfl
@[simp] private theorem liftFn_env {g : FnCont} {env st} : (liftFn g env st).2.1 = env := rfl
@[simp] private theorem liftFn_snd {g : FnCont} {env st} : (liftFn g env st).2.2 = (g st).2 := rfl
@[simp] private theorem dropEnv_fst {f : ExpRunner} {env st} : (dropEnv f env st).1 = (f env st).1 := rfl
@[simp] private theorem dropEnv_snd {f : ExpRunner} {env st} : (dropEnv f env st).2 = (f env st).2.2 := rfl

private def pushFrame (st : EvalState) : EvalState :=
  { st with stackDepth := st.stackDepth + 1, peakStack := Nat.max st.peakStack (st.stackDepth + 1) }
private def popFrame (saved st : EvalState) : EvalState := { st with stackDepth := saved.stackDepth }

private def evalVarStep (D : Nat) (i : Nat) : ExpRunner := fun env st =>
  match env[i]? with
  | none => (.typeErr, env, st)
  | some entry =>
    match entry.use with
    | .never => (.typeErr, env, st)
    | .once =>
      if entry.used then (.typeErr, env, st)
      else (.val entry.val, env.set i { entry with used := true }, st)
    | .many =>
      if entry.used then
        match chargeWork D 1 st with
        | none => (.outOfWork, env, st)
        | some st' => (.val entry.val, env, st')
      else (.val entry.val, env.set i { entry with used := true }, st)

private def evalBindExp (runSub : ExpRunner) (k : State.PVal → ExpRunner) : ExpRunner := fun env st =>
  let (res, env1, st1) := runSub env st
  match res with | .val pv => k pv env1 st1 | other => (other, env1, st1)

private def evalUnaryStep (D : Nat) (runSub : ExpRunner) (post : State.PVal → FnCont) : ExpRunner :=
  evalBindExp runSub fun pv env1 st1 =>
    match chargeWork D 1 st1 with
    | none => (.outOfWork, env1, st1)
    | some st2 => liftFn (post pv) env1 st2

/-- Order-parametric binary expression sequencing combinator shared by `Exp.tup` and `Exp.opr`. -/
private def evalBinStep (D : Nat) (order : EvalOrder) (runA runB : ExpRunner)
    (post : State.PVal → State.PVal → FnCont) : ExpRunner :=
  match order with
  | .leftToRight => evalBindExp runA fun pva => evalUnaryStep D runB (post pva)
  | .rightToLeft => evalBindExp runB fun pvb => evalUnaryStep D runA (fun pva => post pva pvb)

private theorem evalBinStep_rightToLeft (D : Nat) (runA runB : ExpRunner)
    (post : State.PVal → State.PVal → FnCont) (env : List EnvEntry) (st : EvalState) :
    evalBinStep D .rightToLeft runA runB post env st =
      evalBinStep D .leftToRight runB runA (fun pvb pva => post pva pvb) env st := rfl

private def injPost (side : Bool) : State.PVal → FnCont := fun pv st2 =>
  let (pv', st3) := allocInj side pv st2; (.val pv', st3)
private def tupPost : State.PVal → State.PVal → FnCont := fun pva pvb st3 =>
  let (pvt, st4) := allocTup pva pvb st3; (.val pvt, st4)
private def oprPost (op : Op) : State.PVal → State.PVal → FnCont := fun pva pvb st3 =>
  match pva, pvb with
  | .num x, .num y => (.val (opValToPVal (op.apply x y)), st3)
  | _, _ => (.typeErr, st3)

private def lookupCall (defs : Array Def) (f : Nat) : Option Def :=
  match defs[f]? with | some df => if df.arg.isSome then some df else none | none => none
private def lookupConst (defs : Array Def) (c : Nat) : Option (Def × Exp) :=
  match defs[c]? with
  | some dc => match dc.arg, dc.tree with | none, .body ec => some (dc, ec) | _, _ => none
  | none => none

private def evalNonTailInvoke {α : Type} (D : Nat) (target? : Option α) (run : α → FnCont) : FnCont :=
  fun st => match chargeWork D 1 st with
    | none => (.outOfWork, st)
    | some st1 => match target? with
      | some x => let (r, st2) := run x (pushFrame st1); (r, popFrame st1 st2)
      | none => (.typeErr, st1)

private def evalInvoke {α : Type} (checkCF : Bool) (D : Nat) (isTail : Bool)
    (target? : Option α) (run : α → FnCont) : FnCont := fun st =>
  if isTail then
    if checkCF && (st.constFuel == 0) then (.typeErr, st)
    else
      let st' := if checkCF then { st with constFuel := st.constFuel - 1 } else st
      match target? with | some x => run x st' | none => (.typeErr, st)
  else evalNonTailInvoke D target? run st

private def evalFnPopStep (D : Nat) (todo : List State.PVal)
    (k : State.PVal → List State.PVal → FnCont) : FnCont := fun st =>
  match todo with
  | [] => (.typeErr, st)
  | pv :: rest => match chargeWork D 1 st with | none => (.outOfWork, st) | some st1 => k pv rest st1

private def evalCellReadStep (skip : Bool) (cfg : FarConfig) (D : Nat)
    (orig : State.Origin) (k : FnCont) : FnCont := fun st1 =>
  if skip then k st1
  else match chargeCellRead cfg D orig st1 with | none => (.outOfWork, st1) | some st2 => k st2

private theorem evalExpAux_var_eq {cfg order defs fuel env isTail i st} :
    evalExpAux cfg order defs (fuel + 1) env isTail (.var i) st = evalVarStep defs.size i env st := rfl
private theorem evalExpAux_tup_eq {cfg order defs fuel env isTail a b st} :
    evalExpAux cfg order defs (fuel + 1) env isTail (.tup a b) st =
      evalBinStep defs.size order (evalExpAux cfg order defs fuel · false a ·)
        (evalExpAux cfg order defs fuel · false b ·) tupPost env st := by cases order <;> rfl
private theorem evalExpAux_opr_eq {cfg order defs fuel env isTail op a b st} :
    evalExpAux cfg order defs (fuel + 1) env isTail (.opr op a b) st =
      evalBinStep defs.size order (evalExpAux cfg order defs fuel · false a ·)
        (evalExpAux cfg order defs fuel · false b ·) (oprPost op) env st := by
  cases order <;> (
    simp only [evalExpAux, evalBinStep, evalBindExp, evalUnaryStep]
    rcases evalExpAux cfg _ defs fuel env false _ st with ⟨r1, e1, s1⟩; cases r1 <;> try rfl
    rcases evalExpAux cfg _ defs fuel e1 false _ s1 with ⟨r2, e2, s2⟩; cases r2 <;> try rfl
    rename_i v1 v2; cases chargeWork defs.size 1 s2 with
    | none => rfl | some _ => dsimp only [liftFn, oprPost]; cases v1 <;> cases v2 <;> rfl)

private theorem evalExpAux_call_eq {cfg order defs fuel env isTail f arg st} :
    evalExpAux cfg order defs (fuel + 1) env isTail (.call f arg) st =
      evalBindExp (evalExpAux cfg order defs fuel · false arg ·)
        (fun pv => liftFn (evalInvoke false defs.size isTail (lookupCall defs f)
          (fun df => evalFnAux cfg order defs fuel [] [pv] df.tree))) env st := by
  simp only [evalExpAux, evalBindExp]
  rcases evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩; cases rarg <;> try rfl
  cases isTail <;> simp only [liftFn, evalInvoke, evalNonTailInvoke, lookupCall, pushFrame,
    popFrame, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · cases chargeWork defs.size 1 st1 with
    | none => rfl | some _ => cases defs[f]? with | none => rfl | some df => cases h : df.arg.isSome <;> simp [h]
  · cases defs[f]? with | none => rfl | some df => cases h : df.arg.isSome <;> simp [h]

private theorem evalExpAux_const_eq {cfg order defs fuel env isTail c st} :
    evalExpAux cfg order defs (fuel + 1) env isTail (.const c) st =
      liftFn (evalInvoke true defs.size isTail (lookupConst defs c)
        (fun p => dropEnv (evalExpAux cfg order defs fuel · true p.2 ·) [])) env st := by
  cases isTail <;> simp only [evalExpAux, liftFn, dropEnv, evalInvoke, evalNonTailInvoke,
    lookupConst, pushFrame, popFrame, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · cases chargeWork defs.size 1 st with
    | none => rfl
    | some _ => cases defs[c]? with | none => rfl | some dc => cases ha : dc.arg <;> cases ht : dc.tree <;> simp [ha, ht]
  · cases st.constFuel == 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases defs[c]? with | none => rfl | some dc => cases ha : dc.arg <;> cases ht : dc.tree <;> simp [ha, ht]
    · rfl

private theorem lookupCall_mem {defs : Array Def} {f : Nat} {df : Def}
    (h : lookupCall defs f = some df) :
    defs[f]? = some df ∧ df ∈ defs.toList ∧ df.arg.isSome = true := by
  unfold lookupCall at h; cases hdf : defs[f]? with
  | none => simp [hdf] at h
  | some d =>
    simp only [hdf] at h; cases harg : d.arg.isSome
    · simp [harg] at h
    · simp only [harg, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨rfl, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdf), harg⟩

private theorem lookupConst_mem {defs : Array Def} {c : Nat} {dc : Def} {ec : Exp}
    (h : lookupConst defs c = some (dc, ec)) :
    defs[c]? = some dc ∧ dc ∈ defs.toList ∧ dc.arg = none ∧ dc.tree = .body ec := by
  unfold lookupConst at h; cases hdc : defs[c]? with
  | none => simp [hdc] at h
  | some d =>
    simp only [hdc] at h; cases harg : d.arg with
    | some _ => simp [harg] at h
    | none => cases htr : d.tree with
      | body e0 =>
        simp only [harg, htr, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdc), harg, htr⟩
      | _ => simp [harg, htr] at h

private theorem evalVarStep_cases (D i : Nat) (env : List EnvEntry) :
    (∃ r e', r ≠ .outOfWork ∧ r ≠ .fuelExhausted ∧ ∀ s, evalVarStep D i env s = (r, e', s)) ∨
    (∃ v, ∀ s, evalVarStep D i env s =
      match chargeWork D 1 s with | none => (.outOfWork, env, s) | some s' => (.val v, env, s')) := by
  cases h : env[i]? with
  | none => exact .inl ⟨.typeErr, env, RawOutcome.noConfusion, RawOutcome.noConfusion, fun _ => by simp [evalVarStep, h]⟩
  | some entry => cases hu : entry.use with
    | never => exact .inl ⟨.typeErr, env, RawOutcome.noConfusion, RawOutcome.noConfusion, fun _ => by simp [evalVarStep, h, hu]⟩
    | once =>
      cases hd : entry.used
      · exact .inl ⟨.val entry.val, _, RawOutcome.noConfusion, RawOutcome.noConfusion, fun _ => by simp [evalVarStep, h, hu, hd]; rfl⟩
      · exact .inl ⟨.typeErr, env, RawOutcome.noConfusion, RawOutcome.noConfusion, fun _ => by simp [evalVarStep, h, hu, hd]⟩
    | many =>
      cases hd : entry.used
      · exact .inl ⟨.val entry.val, _, RawOutcome.noConfusion, RawOutcome.noConfusion, fun _ => by simp [evalVarStep, h, hu, hd]; rfl⟩
      · exact .inr ⟨entry.val, fun _ => by simp [evalVarStep, h, hu, hd]⟩

/-! ### Generic Preorder Step-Relation Framework (Unifying `StateStep` & `ResourceBound`) -/

private structure StepRel (D : Nat) (cfg : FarConfig) (R : EvalState → EvalState → Prop) : Prop where
  refl : ∀ st, R st st
  trans : ∀ {s1 s2 s3}, R s1 s2 → R s2 s3 → R s1 s3
  charge1 : ∀ {st st'}, chargeWork D 1 st = some st' → R st st'
  cellRead : ∀ {orig st st'}, chargeCellRead cfg D orig st = some st' → R st st'
  chargeInj : ∀ {side pv st1 st2}, chargeWork D 1 st1 = some st2 → R st1 (allocInj side pv st2).2
  chargeTup : ∀ {a b st2 st3}, chargeWork D 1 st2 = some st3 → R st2 (allocTup a b st3).2
  framed : ∀ {st st1 st2}, chargeWork D 1 st = some st1 → R (pushFrame st1) st2 → R st (popFrame st1 st2)
  decCF : ∀ st, R st { st with constFuel := st.constFuel - 1 }

private theorem StepRel.bindExp {D cfg R} (hR : StepRel D cfg R) {runSub : ExpRunner}
    {k : State.PVal → ExpRunner} {env st}
    (hsub : R st (runSub env st).2.2) (hk : ∀ pv env1 st1, R st1 (k pv env1 st1).2.2) :
    R st (evalBindExp runSub k env st).2.2 := by
  unfold evalBindExp; unpack_exp h1 : runSub env st => res, env1, st1 at hsub
  cases res with | val pv => exact hR.trans hsub (hk pv env1 st1) | _ => exact hsub

private theorem StepRel.unaryStep {D cfg R} (hR : StepRel D cfg R) {runSub : ExpRunner}
    {post : State.PVal → FnCont} {env st} (hsub : R st (runSub env st).2.2)
    (hpost : ∀ pv st1 st2, chargeWork D 1 st1 = some st2 → R st1 (post pv st2).2) :
    R st (evalUnaryStep D runSub post env st).2.2 :=
  hR.bindExp hsub fun pv _ st1 => by
    cases hcw : chargeWork D 1 st1 with | none => exact hR.refl st1 | some st2 => exact hpost pv st1 st2 hcw

private theorem StepRel.binStep {D cfg R} (hR : StepRel D cfg R) {order runA runB post env st}
    (ha : ∀ e s, R s (runA e s).2.2) (hb : ∀ e s, R s (runB e s).2.2)
    (hpost : ∀ pva pvb s2 s3, chargeWork D 1 s2 = some s3 → R s2 (post pva pvb s3).2) :
    R st (evalBinStep D order runA runB post env st).2.2 := by
  cases order with
  | leftToRight => exact hR.bindExp (ha env st) fun pva e1 s1 => hR.unaryStep (hb e1 s1) (hpost pva)
  | rightToLeft =>
    rw [evalBinStep_rightToLeft]
    exact hR.bindExp (hb env st) fun pvb e1 s1 => hR.unaryStep (ha e1 s1) (fun pva => hpost pva pvb)

private theorem StepRel.invoke {α D cfg R} (hR : StepRel D cfg R)
    {checkCF isTail : Bool} {target? : Option α} {run : α → FnCont} {st}
    (hrun : ∀ x stC, R stC (run x stC).2) : R st (evalInvoke checkCF D isTail target? run st).2 := by
  unfold evalInvoke evalNonTailInvoke; cases isTail <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases hcw : chargeWork D 1 st with
    | none => exact hR.refl st
    | some st1 => cases target? with
      | none => exact hR.charge1 hcw | some x => exact hR.framed hcw (hrun x (pushFrame st1))
  · cases checkCF && (st.constFuel == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hst' : R st (if checkCF then { st with constFuel := st.constFuel - 1 } else st) := by
        cases checkCF; exact hR.refl st; exact hR.decCF st
      cases target? with | none => exact hR.refl st | some x => exact hR.trans hst' (hrun x _)
    · exact hR.refl st

private theorem StepRel.fnPopStep {D cfg R} (hR : StepRel D cfg R) {todo k st}
    (hk : ∀ pv rest st1, R st1 (k pv rest st1).2) : R st (evalFnPopStep D todo k st).2 := by
  unfold evalFnPopStep; cases todo with
  | nil => exact hR.refl st
  | cons pv rest =>
    dsimp only; cases hcw : chargeWork D 1 st with
    | none => exact hR.refl st | some st1 => exact hR.trans (hR.charge1 hcw) (hk pv rest st1)

private theorem StepRel.cellReadStep {D cfg R} (hR : StepRel D cfg R) {skip orig k st1}
    (hk : ∀ st2, R st2 (k st2).2) : R st1 (evalCellReadStep skip cfg D orig k st1).2 := by
  unfold evalCellReadStep; cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases hcc : chargeCellRead cfg D orig st1 with
    | none => exact hR.refl st1 | some st2 => exact hR.trans (hR.cellRead hcc) (hk st2)
  · exact hk st1

mutual

private theorem evalExpAux_rel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    {R : EvalState → EvalState → Prop} (hR : StepRel defs.size cfg R) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      R st (evalExpAux cfg order defs fuel env isTail e st).2.2
  | 0, _, _, _, st => hR.refl st
  | fuel + 1, env, isTail, e, st => by
    cases e with
    | one => exact hR.refl st
    | num n =>
      dsimp only [evalExpAux]
      cases hcw : chargeWork defs.size 1 st with | none => exact hR.refl st | some _ => exact hR.charge1 hcw
    | var i =>
      rw [evalExpAux_var_eq]; rcases evalVarStep_cases defs.size i env with ⟨_, _, _, _, h⟩ | ⟨_, h⟩
      · rw [h]; exact hR.refl st
      · rw [h]; cases hcw : chargeWork defs.size 1 st with | none => exact hR.refl st | some _ => exact hR.charge1 hcw
    | inj side sub =>
      exact hR.unaryStep (runSub := (evalExpAux cfg order defs fuel · false sub ·)) (post := injPost side)
        (evalExpAux_rel cfg order defs hR fuel env false sub st) fun _ _ _ => hR.chargeInj
    | tup a b =>
      rw [evalExpAux_tup_eq]
      exact hR.binStep (evalExpAux_rel cfg order defs hR fuel · false a ·)
        (evalExpAux_rel cfg order defs hR fuel · false b ·)
        fun _ _ _ _ hcw => by dsimp only [tupPost]; exact hR.chargeTup hcw
    | opr op a b =>
      rw [evalExpAux_opr_eq]
      exact hR.binStep (evalExpAux_rel cfg order defs hR fuel · false a ·)
        (evalExpAux_rel cfg order defs hR fuel · false b ·)
        fun pva pvb _ _ hcw => by unfold oprPost; cases pva <;> cases pvb <;> exact hR.charge1 hcw
    | call f arg =>
      rw [evalExpAux_call_eq]
      exact hR.bindExp (evalExpAux_rel cfg order defs hR fuel env false arg st) fun pv _ _ =>
        hR.invoke fun df => evalFnAux_rel cfg order defs hR fuel [] [pv] df.tree
    | const c =>
      rw [evalExpAux_const_eq, liftFn_snd]
      exact hR.invoke fun p => evalExpAux_rel cfg order defs hR fuel [] true p.2

private theorem evalFnAux_rel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    {R : EvalState → EvalState → Prop} (hR : StepRel defs.size cfg R) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      R st (evalFnAux cfg order defs fuel env todo fn st).2
  | 0, _, _, _, st => hR.refl st
  | fuel + 1, env, todo, fn, st => by
    cases fn with
    | body e =>
      simp only [evalFnAux]; cases todo with
      | nil => exact evalExpAux_rel cfg order defs hR fuel env true e st | cons _ _ => exact hR.refl st
    | lam use body =>
      exact hR.fnPopStep fun pv rest =>
        evalFnAux_rel cfg order defs hR fuel ({ val := pv, use := use, used := false } :: env) rest body
    | uni body =>
      exact hR.fnPopStep fun pv rest st1 => by
        cases pv with | one => exact evalFnAux_rel cfg order defs hR fuel env rest body st1 | _ => exact hR.refl st1
    | get body =>
      exact hR.fnPopStep fun pv rest st1 => by
        cases pv with
        | tup orig a b =>
          dsimp only; exact hR.cellReadStep (skip := false) (orig := orig)
            (evalFnAux_rel cfg order defs hR fuel env (a :: b :: rest) body)
        | _ => exact hR.refl st1
    | mat l r =>
      exact hR.fnPopStep fun pv rest st1 => by
        cases pv with
        | inj _ side inner =>
          dsimp only; cases (if side then r else l) with
          | none => exact hR.refl st1
          | some armFn => exact hR.cellReadStep (evalFnAux_rel cfg order defs hR fuel env (inner :: rest) armFn)
        | _ => exact hR.refl st1

end

/-! ## Section 0: State Monotonicity, Potential Drop, and Fuel Irrelevance -/

private theorem nat_max_spec (a b : Nat) :
    a ≤ Nat.max a b ∧ b ≤ Nat.max a b ∧ (Nat.max a b = a ∨ Nat.max a b = b) := by
  by_cases h : a ≤ b
  · exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, .inr (Nat.max_eq_right h)⟩
  · exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, .inl (Nat.max_eq_left (Nat.le_of_not_le h))⟩

private theorem nat_min_spec (a b : Nat) :
    Nat.min a b ≤ a ∧ Nat.min a b ≤ b ∧ (Nat.min a b = a ∨ Nat.min a b = b) := by
  by_cases h : a ≤ b
  · exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, .inl (Nat.min_eq_left h)⟩
  · exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, .inr (Nat.min_eq_right (Nat.le_of_not_le h))⟩

private def freshPage (cfg : FarConfig) (cid : Nat) : Nat :=
  if cfg.pageCells == 0 then cid else cid / cfg.pageCells

private theorem readFreshCell_eq (cfg : FarConfig) (cid : Nat) (st : EvalState) :
    readFreshCell cfg cid st =
      if decide (cid + cfg.window > st.cellsBorn) || st.hotFifo.contains (freshPage cfg cid) then some st
      else if cfg.coldWork ≤ st.coldLeft then
        some { st with coldLeft := st.coldLeft - cfg.coldWork
                       hotFifo := fifoPush cfg.hotPages st.hotFifo (freshPage cfg cid)
                       coldCharges := st.coldCharges + cfg.coldWork }
      else none := by
  unfold readFreshCell freshPage; by_cases h : cid + cfg.window > st.cellsBorn <;> simp [h]

/-- Monotonicity relation on `EvalState` budgets across evaluation steps. -/
structure StateStep (defsSize : Nat) (st st' : EvalState) : Prop where
  work_le : st'.workLeft ≤ st.workLeft
  cold_le : st'.coldLeft ≤ st.coldLeft
  cf_bound : st'.constFuel ≤ Nat.max st.constFuel defsSize
  cf_on_eq : st'.workLeft = st.workLeft → st'.constFuel ≤ st.constFuel

private theorem StateStep.refl (D : Nat) (st : EvalState) : StateStep D st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, fun _ => Nat.le_refl _⟩
private theorem StateStep.of_budgets_eq {D : Nat} {st st' : EvalState}
    (hw : st'.workLeft = st.workLeft) (hc : st'.coldLeft = st.coldLeft)
    (hcf : st'.constFuel = st.constFuel) : StateStep D st st' :=
  ⟨by omega, by omega, hcf ▸ Nat.le_max_left _ _, fun _ => by omega⟩

private theorem StateStep.trans {D : Nat} {s1 s2 s3 : EvalState}
    (h12 : StateStep D s1 s2) (h23 : StateStep D s2 s3) : StateStep D s1 s3 where
  work_le := Nat.le_trans h23.work_le h12.work_le
  cold_le := Nat.le_trans h23.cold_le h12.cold_le
  cf_bound := by
    have := h12.cf_bound; have := h23.cf_bound
    have := nat_max_spec s1.constFuel D; have := nat_max_spec s2.constFuel D; omega
  cf_on_eq heq := by
    have hw12 : s2.workLeft = s1.workLeft := by have := h12.work_le; have := h23.work_le; omega
    exact Nat.le_trans (h23.cf_on_eq (by omega)) (h12.cf_on_eq hw12)

private theorem chargeWork_step {D k : Nat} {st st' : EvalState} (h : chargeWork D k st = some st') :
    StateStep D st st' ∧ st'.workLeft + k = st.workLeft ∧ (k > 0 → st'.constFuel = D) := by
  unfold chargeWork at h; split at h
  · injection h with hst; subst hst
    refine ⟨⟨Nat.sub_le _ _, Nat.le_refl _, ?_, ?_⟩, by dsimp only; omega, fun hk => by simp [hk]⟩
    · dsimp only; split; exact Nat.le_max_right _ _; exact Nat.le_max_left _ _
    · intro heq; dsimp only at heq ⊢; have hk0 : k = 0 := by omega
      subst hk0; exact Nat.le_refl _
  · nomatch h

private theorem readFreshCell_cases {cfg : FarConfig} {cid : Nat} {st st' : EvalState}
    (h : readFreshCell cfg cid st = some st') :
    st' = st ∨ (cfg.coldWork ≤ st.coldLeft ∧
      st' = { st with coldLeft := st.coldLeft - cfg.coldWork,
                      hotFifo := fifoPush cfg.hotPages st.hotFifo (freshPage cfg cid),
                      coldCharges := st.coldCharges + cfg.coldWork }) := by
  rw [readFreshCell_eq] at h; split at h
  · injection h with h; exact .inl h.symm
  · split at h; (rename_i hc; injection h with h; exact .inr ⟨hc, h.symm⟩); nomatch h

private theorem chargeCellRead_step {cfg : FarConfig} {D : Nat} {orig : State.Origin}
    {st st' : EvalState} (h : chargeCellRead cfg D orig st = some st') : StateStep D st st' := by
  cases orig with
  | kept => exact (chargeWork_step h).1
  | fresh _ =>
    rcases readFreshCell_cases h with rfl | ⟨_, rfl⟩
    · exact StateStep.refl D _
    · exact ⟨Nat.le_refl _, Nat.sub_le _ _, Nat.le_max_left _ _, fun _ => Nat.le_refl _⟩

private theorem stateStep_stepRel (D : Nat) (cfg : FarConfig) : StepRel D cfg (StateStep D) where
  refl := StateStep.refl D
  trans := StateStep.trans
  charge1 h := (chargeWork_step h).1
  cellRead := chargeCellRead_step
  chargeInj {_ pv _ _} h := (chargeWork_step h).1.trans (by
    unfold allocInj; cases injHasCell pv <;> exact StateStep.of_budgets_eq rfl rfl rfl)
  chargeTup h := (chargeWork_step h).1.trans (StateStep.of_budgets_eq rfl rfl rfl)
  framed {_ st1 st2} h hb :=
    let hp : StateStep D st1 (pushFrame st1) := StateStep.of_budgets_eq rfl rfl rfl
    let hq : StateStep D st2 (popFrame st1 st2) := StateStep.of_budgets_eq rfl rfl rfl
    (((chargeWork_step h).1.trans hp).trans hb).trans hq
  decCF _ := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_trans (Nat.sub_le _ _) (Nat.le_max_left _ _), fun _ => Nat.sub_le _ _⟩

theorem evalExpAux_stateStep (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      StateStep defs.size st (evalExpAux cfg order defs fuel env isTail e st).2.2 :=
  evalExpAux_rel cfg order defs (stateStep_stepRel defs.size cfg)

theorem evalFnAux_stateStep (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      StateStep defs.size st (evalFnAux cfg order defs fuel env todo fn st).2 :=
  evalFnAux_rel cfg order defs (stateStep_stepRel defs.size cfg)

private theorem expRank_pos : ∀ e : Exp, 1 ≤ expRank e
  | .var _ | .one | .num _ | .const _ | .inj _ _ | .tup _ _ | .opr _ _ _ | .call _ _ => by simp [expRank]

private theorem pot_drop_work {M D : Nat} {st st' : EvalState} {r : Nat}
    (hw : st'.workLeft + 1 ≤ st.workLeft) (hcf' : st'.constFuel ≤ D) (hr : r ≤ M) :
    M * (D + 2) * st'.workLeft + M * st'.constFuel + r <
      M * (D + 2) * st.workLeft + M * st.constFuel + 1 := by
  have hmul : M * (D + 2) * st'.workLeft + M * (D + 2) ≤ M * (D + 2) * st.workLeft :=
    (Nat.mul_succ (M * (D + 2)) st'.workLeft).symm ▸ Nat.mul_le_mul_left (M * (D + 2)) hw
  have hmd : M * (D + 2) = M * D + 2 * M := by rw [Nat.mul_add, Nat.mul_comm M 2]
  have := Nat.mul_le_mul_left M hcf'; omega

private theorem pot_mono_step {M D : Nat} {st st' : EvalState}
    (hst : StateStep D st st') (hcf : st.constFuel ≤ D) :
    st'.constFuel ≤ D ∧
      M * (D + 2) * st'.workLeft + M * st'.constFuel ≤ M * (D + 2) * st.workLeft + M * st.constFuel := by
  have hcf' : st'.constFuel ≤ D := by have := hst.cf_bound; have := nat_max_spec st.constFuel D; omega
  refine ⟨hcf', ?_⟩; by_cases hw : st'.workLeft = st.workLeft
  · rw [hw]; exact Nat.add_le_add_left (Nat.mul_le_mul_left M (hst.cf_on_eq hw)) _
  · have := pot_drop_work (M := M) (D := D) (st := st) (st' := st') (r := 0)
      (by have := hst.work_le; omega) hcf' (Nat.zero_le _); omega

private theorem pot_drop_cf {M D : Nat} {st : EvalState} {r : Nat} (hpos : 0 < st.constFuel) (hr : r < M) :
    M * (D + 2) * st.workLeft + M * (st.constFuel - 1) + r < M * (D + 2) * st.workLeft + M * st.constFuel + 2 := by
  have hsub : st.constFuel = (st.constFuel - 1) + 1 := by omega
  have hmul : M * st.constFuel = M * (st.constFuel - 1) + M := by conv => lhs; rw [hsub, Nat.mul_add, Nat.mul_one]
  omega

private theorem foldl_max_ge (f : Def → Nat) (l : List Def) (init : Nat) :
    init ≤ l.foldl (fun acc d => Nat.max acc (f d)) init ∧
      ∀ d ∈ l, f d ≤ l.foldl (fun acc d => Nat.max acc (f d)) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]; obtain ⟨hinit, hall⟩ := ih (Nat.max init (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hinit, fun d hd => ?_⟩
    rcases hd with rfl | hxs; exact Nat.le_trans (Nat.le_max_right _ _) hinit; exact hall d hxs

private theorem rankStepBound_spec (defs : Array Def) (rootFn : Fn) :
    2 ≤ rankStepBound defs rootFn ∧ fnRank rootFn + 1 ≤ rankStepBound defs rootFn ∧
      ∀ d, d ∈ defs.toList → fnRank d.tree + 1 ≤ rankStepBound defs rootFn := by
  unfold rankStepBound; dsimp only; rw [← Array.foldl_toList]
  obtain ⟨_, hall⟩ := foldl_max_ge (fun d => fnRank d.tree) defs.toList 0
  have := nat_max_spec (defs.toList.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0) (fnRank rootFn)
  exact ⟨by omega, by omega, fun d hd => by have := hall d hd; omega⟩

private def FuelEq {β : Type} (x y : RawOutcome × β) : Prop := x.1 ≠ .fuelExhausted ∧ x = y

private theorem liftFn_fuel_irrel {g1 g2 : FnCont} {env st} (h : FuelEq (g1 st) (g2 st)) :
    FuelEq (liftFn g1 env st) (liftFn g2 env st) := by
  obtain ⟨hne, heq⟩ := h; exact ⟨hne, by unfold liftFn; rw [heq]⟩
private theorem dropEnv_fuel_irrel {f1 f2 : ExpRunner} {env st} (h : FuelEq (f1 env st) (f2 env st)) :
    FuelEq (dropEnv f1 env st) (dropEnv f2 env st) := by
  obtain ⟨hne, heq⟩ := h; exact ⟨hne, by unfold dropEnv; rw [heq]⟩

private theorem evalBindExp_fuel_irrel {run1 run2 : ExpRunner} {k1 k2 : State.PVal → ExpRunner}
    {env st} (hsub : FuelEq (run1 env st) (run2 env st))
    (hk : ∀ pv env1 st1, run1 env st = (.val pv, env1, st1) → FuelEq (k1 pv env1 st1) (k2 pv env1 st1)) :
    FuelEq (evalBindExp run1 k1 env st) (evalBindExp run2 k2 env st) := by
  unfold evalBindExp; obtain ⟨hne, heq⟩ := hsub; rw [← heq]
  rcases h1 : run1 env st with ⟨res, env1, st1⟩; simp only [h1] at hne ⊢
  cases res with
  | val pv => exact hk pv env1 st1 h1 | fuelExhausted => exact absurd rfl hne | _ => exact ⟨RawOutcome.noConfusion, rfl⟩

private theorem evalUnaryStep_fuel_irrel {D : Nat} {run1 run2 : ExpRunner}
    {post : State.PVal → FnCont} {env st} (hsub : FuelEq (run1 env st) (run2 env st))
    (hpost : ∀ pv st2, (post pv st2).1 ≠ .fuelExhausted) :
    FuelEq (evalUnaryStep D run1 post env st) (evalUnaryStep D run2 post env st) :=
  evalBindExp_fuel_irrel hsub fun pv _ st1 _ => by
    cases chargeWork D 1 st1 with | none => exact ⟨RawOutcome.noConfusion, rfl⟩ | some st2 => exact ⟨hpost pv st2, rfl⟩

private theorem evalBinStep_fuel_irrel {M D f1 f2 : Nat} {order : EvalOrder} {a b : Exp}
    {runA1 runA2 runB1 runB2 : ExpRunner} {post : State.PVal → State.PVal → FnCont} {env st}
    (hcf : st.constFuel ≤ D) (heM : Nat.max (expRank a) (expRank b) + 1 + 1 ≤ M)
    (hf1 : M * (D + 2) * st.workLeft + M * st.constFuel + (Nat.max (expRank a) (expRank b) + 1) < f1 + 1)
    (hf2 : M * (D + 2) * st.workLeft + M * st.constFuel + (Nat.max (expRank a) (expRank b) + 1) < f2 + 1)
    (ha_step : ∀ e s, StateStep D s (runA1 e s).2.2) (hb_step : ∀ e s, StateStep D s (runB1 e s).2.2)
    (ha : ∀ e s, s.constFuel ≤ D → expRank a + 1 ≤ M → expPotential M D s a < f1 → expPotential M D s a < f2 → FuelEq (runA1 e s) (runA2 e s))
    (hb : ∀ e s, s.constFuel ≤ D → expRank b + 1 ≤ M → expPotential M D s b < f1 → expPotential M D s b < f2 → FuelEq (runB1 e s) (runB2 e s))
    (hpost : ∀ pva pvb st3, (post pva pvb st3).1 ≠ .fuelExhausted) :
    FuelEq (evalBinStep D order runA1 runB1 post env st) (evalBinStep D order runA2 runB2 post env st) := by
  have hlr : ∀ {x y : Exp} {rX1 rX2 rY1 rY2 : ExpRunner} {p : State.PVal → State.PVal → FnCont},
      M * (D + 2) * st.workLeft + M * st.constFuel + Nat.max (expRank x) (expRank y) < f1 →
      M * (D + 2) * st.workLeft + M * st.constFuel + Nat.max (expRank x) (expRank y) < f2 →
      StateStep D st (rX1 env st).2.2 →
      (expPotential M D st x < f1 → expPotential M D st x < f2 → FuelEq (rX1 env st) (rX2 env st)) →
      (∀ e1 s1, s1.constFuel ≤ D → expPotential M D s1 y < f1 → expPotential M D s1 y < f2 → FuelEq (rY1 e1 s1) (rY2 e1 s1)) →
      (∀ vx vy s3, (p vx vy s3).1 ≠ .fuelExhausted) →
      FuelEq (evalBinStep D .leftToRight rX1 rY1 p env st) (evalBinStep D .leftToRight rX2 rY2 p env st) := by
    intro x y rX1 rX2 rY1 rY2 p hp1 hp2 hx_s hx hy hp; have := nat_max_spec (expRank x) (expRank y)
    refine evalBindExp_fuel_irrel (hx (by simp [expPotential]; omega) (by simp [expPotential]; omega)) fun vx e1 s1 heqX => ?_
    simp only [heqX] at hx_s; obtain ⟨hcf1, _⟩ := pot_mono_step (M := M) hx_s hcf
    exact evalUnaryStep_fuel_irrel (hy e1 s1 hcf1 (by simp [expPotential]; omega) (by simp [expPotential]; omega)) (hp vx)
  have := nat_max_spec (expRank a) (expRank b)
  cases order with
  | leftToRight =>
    exact hlr (by omega) (by omega) (ha_step env st) (ha env st hcf (by omega)) (fun e1 s1 hc1 => hb e1 s1 hc1 (by omega)) hpost
  | rightToLeft =>
    rw [evalBinStep_rightToLeft, evalBinStep_rightToLeft]; have := nat_max_spec (expRank b) (expRank a)
    exact hlr (by omega) (by omega) (hb_step env st) (hb env st hcf (by omega))
      (fun e1 s1 hc1 => ha e1 s1 hc1 (by omega)) (fun pvb pva => hpost pva pvb)

private theorem mat_arm_rank {l r : Option Fn} {side : Bool} {armFn : Fn} {M : Nat}
    (hfnM : fnRank (.mat l r) + 1 ≤ M) (harm : (if side then r else l) = some armFn) : fnRank armFn + 1 ≤ M := by
  cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at harm <;> subst harm
  · cases r with
    | none => simp only [fnRank] at hfnM; have := nat_max_spec (fnRank armFn) 0; omega
    | some fr => simp only [fnRank] at hfnM; have := nat_max_spec (fnRank armFn) (fnRank fr); omega
  · cases l with
    | none => simp only [fnRank] at hfnM; have := nat_max_spec 0 (fnRank armFn); omega
    | some fl => simp only [fnRank] at hfnM; have := nat_max_spec (fnRank fl) (fnRank armFn); omega

private structure FnChildReady (M D f1 f2 : Nat) (st' : EvalState) : Prop where
  cf : st'.constFuel ≤ D
  pot : ∀ {rest' : List State.PVal} {child : Fn}, fnRank child + 1 ≤ M →
    fnPotential M D st' rest' child < f1 ∧ fnPotential M D st' rest' child < f2

private theorem FnChildReady.step {M D f1 f2 : Nat} {s1 s2 : EvalState}
    (hs : FnChildReady M D f1 f2 s1) (hst : StateStep D s1 s2) : FnChildReady M D f1 f2 s2 := by
  obtain ⟨hcf2, hbase⟩ := pot_mono_step (M := M) hst hs.cf
  refine ⟨hcf2, fun {rest' child} hchildM => ?_⟩
  obtain ⟨hp1, hp2⟩ := hs.pot (rest' := rest') hchildM; simp only [fnPotential] at hp1 hp2 ⊢; exact ⟨by omega, by omega⟩

private theorem evalFnPopStep_fuel_irrel {M D f1 f2 : Nat} {todo : List State.PVal} {fn : Fn}
    {k1 k2 : State.PVal → List State.PVal → FnCont} {st : EvalState} (hM2 : 2 ≤ M)
    (hf1 : fnPotential M D st todo fn < f1 + 1) (hf2 : fnPotential M D st todo fn < f2 + 1)
    (hk : ∀ pv rest st1, FnChildReady M D f1 f2 st1 → FuelEq (k1 pv rest st1) (k2 pv rest st1)) :
    FuelEq (evalFnPopStep D todo k1 st) (evalFnPopStep D todo k2 st) := by
  unfold evalFnPopStep; cases todo with
  | nil => exact ⟨RawOutcome.noConfusion, rfl⟩
  | cons pv rest =>
    dsimp only; cases hcw : chargeWork D 1 st with
    | none => exact ⟨RawOutcome.noConfusion, rfl⟩
    | some st1 =>
      obtain ⟨_, hw1, hcf1⟩ := chargeWork_step hcw
      have hcf' : st1.constFuel ≤ D := by have := hcf1 (by decide); omega
      refine hk pv rest st1 ⟨hcf', fun {rest' child} hchildM => ?_⟩
      have := pot_drop_work (M := M) (D := D) (st := st) (st' := st1)
        (r := if rest'.isEmpty then fnRank child else 1) (by omega) hcf' (by split <;> omega)
      simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf1 hf2 ⊢; exact ⟨by omega, by omega⟩

private theorem evalCellReadStep_fuel_irrel {M D f1 f2 skip cfg orig k1 k2 st1} (hs1 : FnChildReady M D f1 f2 st1)
    (hk : ∀ st2, FnChildReady M D f1 f2 st2 → FuelEq (k1 st2) (k2 st2)) :
    FuelEq (evalCellReadStep skip cfg D orig k1 st1) (evalCellReadStep skip cfg D orig k2 st1) := by
  unfold evalCellReadStep; cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases hcc : chargeCellRead cfg D orig st1 with
    | none => exact ⟨RawOutcome.noConfusion, rfl⟩ | some st2 => exact hk st2 (hs1.step (chargeCellRead_step hcc))
  · exact hk st1 hs1

private theorem evalInvoke_fuel_irrel {α checkCF M D isTail} {target? : Option α}
    {run1 run2 : α → FnCont} {st : EvalState} (r : α → Nat)
    (hcf : st.constFuel ≤ D) (hr : ∀ x, target? = some x → r x < M)
    (hrun : ∀ x stC, target? = some x → stC.constFuel ≤ D →
      M * (D + 2) * stC.workLeft + M * stC.constFuel + r x <
        M * (D + 2) * st.workLeft + M * st.constFuel + (if checkCF then 2 else r x + 1) →
      FuelEq (run1 x stC) (run2 x stC)) :
    FuelEq (evalInvoke checkCF D isTail target? run1 st)
      (evalInvoke checkCF D isTail target? run2 st) := by
  unfold evalInvoke evalNonTailInvoke; cases isTail <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases hcw : chargeWork D 1 st with
    | none => exact ⟨RawOutcome.noConfusion, rfl⟩
    | some st1 =>
      obtain ⟨_, hw1, hcf1⟩ := chargeWork_step hcw; cases hlk : target? with
      | none => exact ⟨RawOutcome.noConfusion, rfl⟩
      | some x =>
        dsimp only; have hrx := hr x hlk
        have hcfC : (pushFrame st1).constFuel ≤ D := by have := hcf1 (by decide); dsimp [pushFrame]; omega
        have hdrop := pot_drop_work (M := M) (D := D) (st := st) (st' := pushFrame st1) (r := r x)
          (by dsimp [pushFrame]; omega) hcfC (by omega)
        obtain ⟨hne, heq⟩ := hrun x (pushFrame st1) hlk hcfC (by cases checkCF <;> simp <;> omega)
        rw [← heq]; rcases hx : run1 x (pushFrame st1) with ⟨_, _⟩; simp only [hx] at hne; exact ⟨hne, rfl⟩
  · cases hcond : (checkCF && (st.constFuel == 0))
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases hlk : target? with
      | none => exact ⟨RawOutcome.noConfusion, rfl⟩
      | some x =>
        cases checkCF
        · exact hrun x st hlk hcf (by simp)
        · simp only [Bool.true_and, beq_eq_false_iff_ne] at hcond; simp only [↓reduceIte]
          exact hrun x _ hlk (by dsimp only; omega) (by dsimp only; exact pot_drop_cf (by omega) (hr x hlk))
    · exact ⟨RawOutcome.noConfusion, rfl⟩

mutual

/-- Fuel irrelevance & non-exhaustion for `evalExpAux`: any two fuels exceeding `expPotential`
produce identical outcomes and never return `.fuelExhausted`. -/
theorem evalExpAux_fuel_irrel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (M : Nat)
    (hM2 : 2 ≤ M) (hDefs : ∀ d ∈ defs.toList, fnRank d.tree + 1 ≤ M) :
    ∀ (fuel1 fuel2 : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      st.constFuel ≤ defs.size → expRank e + 1 ≤ M →
      expPotential M defs.size st e < fuel1 → expPotential M defs.size st e < fuel2 →
      (evalExpAux cfg order defs fuel1 env isTail e st).1 ≠ .fuelExhausted ∧
        evalExpAux cfg order defs fuel1 env isTail e st = evalExpAux cfg order defs fuel2 env isTail e st
  | 0, _, _, _, _, _, _, _, hf1, _ => absurd hf1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, hf2 => absurd hf2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, env, isTail, e, st, hcf, heM, hf1, hf2 => by
    cases e with
    | one => exact ⟨RawOutcome.noConfusion, rfl⟩
    | num n => dsimp only [evalExpAux]; cases chargeWork defs.size 1 st <;> exact ⟨RawOutcome.noConfusion, rfl⟩
    | var i =>
      rw [evalExpAux_var_eq, evalExpAux_var_eq]
      rcases evalVarStep_cases defs.size i env with ⟨_, _, _, hnf, h⟩ | ⟨_, h⟩
      · rw [h]; exact ⟨hnf, rfl⟩
      · rw [h]; cases chargeWork defs.size 1 st <;> exact ⟨RawOutcome.noConfusion, rfl⟩
    | inj side sub =>
      simp only [expPotential, expRank] at heM hf1 hf2
      exact evalUnaryStep_fuel_irrel
        (run1 := (evalExpAux cfg order defs f1 · false sub ·))
        (run2 := (evalExpAux cfg order defs f2 · false sub ·)) (post := injPost side)
        (evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env false sub st hcf
          (by omega) (by simp [expPotential]; omega) (by simp [expPotential]; omega))
        (fun _ _ => RawOutcome.noConfusion)
    | tup a b =>
      rw [evalExpAux_tup_eq, evalExpAux_tup_eq]
      exact evalBinStep_fuel_irrel hcf heM hf1 hf2
        (evalExpAux_stateStep cfg order defs f1 · false a ·) (evalExpAux_stateStep cfg order defs f1 · false b ·)
        (fun e0 s0 => evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 e0 false a s0)
        (fun e0 s0 => evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 e0 false b s0)
        (fun _ _ _ => RawOutcome.noConfusion)
    | opr op a b =>
      rw [evalExpAux_opr_eq, evalExpAux_opr_eq]
      exact evalBinStep_fuel_irrel hcf heM hf1 hf2
        (evalExpAux_stateStep cfg order defs f1 · false a ·) (evalExpAux_stateStep cfg order defs f1 · false b ·)
        (fun e0 s0 => evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 e0 false a s0)
        (fun e0 s0 => evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 e0 false b s0)
        (fun pva pvb _ => by unfold oprPost; cases pva <;> cases pvb <;> exact RawOutcome.noConfusion)
    | call f arg =>
      rw [evalExpAux_call_eq, evalExpAux_call_eq]
      have := expRank_pos arg; simp only [expPotential, expRank] at heM hf1 hf2
      have hstep_a := evalExpAux_stateStep cfg order defs f1 env false arg st
      refine evalBindExp_fuel_irrel
        (evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env false arg st hcf
          (by omega) (by simp [expPotential]; omega) (by simp [expPotential]; omega))
        fun pv env1 st1 harg_eq => ?_
      simp only [harg_eq] at hstep_a; obtain ⟨hcf1, hbase1⟩ := pot_mono_step (M := M) hstep_a hcf
      exact liftFn_fuel_irrel <| evalInvoke_fuel_irrel (M := M) (fun _ => 1) hcf1 (fun _ _ => by omega)
        fun df stC hlk hcfC hpotC => evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 [] [pv] df.tree stC
          hcfC (hDefs df (lookupCall_mem hlk).2.1) (by simp [fnPotential] at *; omega) (by simp [fnPotential] at *; omega)
    | const c =>
      rw [evalExpAux_const_eq, evalExpAux_const_eq]; simp only [expPotential, expRank] at hf1 hf2
      refine liftFn_fuel_irrel <| evalInvoke_fuel_irrel (M := M) (fun p => expRank p.2) hcf
        (fun ⟨dc, ec⟩ hlk => by
          dsimp only; obtain ⟨_, hm, _, htr⟩ := lookupConst_mem hlk
          have := hDefs dc hm; rw [htr] at this; simp [fnRank] at this; omega)
        fun ⟨dc, ec⟩ stC hlk hcfC hpotC => ?_
      dsimp only at hpotC ⊢; obtain ⟨_, hm, _, htr⟩ := lookupConst_mem hlk
      have hecM : expRank ec + 1 ≤ M := by have := hDefs dc hm; rw [htr] at this; simp [fnRank] at this; omega
      exact dropEnv_fuel_irrel (evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 [] true ec stC
        hcfC hecM (by simp [expPotential] at *; omega) (by simp [expPotential] at *; omega))

theorem evalFnAux_fuel_irrel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (M : Nat)
    (hM2 : 2 ≤ M) (hDefs : ∀ d ∈ defs.toList, fnRank d.tree + 1 ≤ M) :
    ∀ (fuel1 fuel2 : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      st.constFuel ≤ defs.size → fnRank fn + 1 ≤ M →
      fnPotential M defs.size st todo fn < fuel1 → fnPotential M defs.size st todo fn < fuel2 →
      (evalFnAux cfg order defs fuel1 env todo fn st).1 ≠ .fuelExhausted ∧
        evalFnAux cfg order defs fuel1 env todo fn st = evalFnAux cfg order defs fuel2 env todo fn st
  | 0, _, _, _, _, _, _, _, hf1, _ => absurd hf1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, hf2 => absurd hf2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, env, todo, fn, st, hcf, hfnM, hf1, hf2 => by
    cases fn with
    | body e =>
      simp only [evalFnAux]; cases todo with
      | nil =>
        have heM : expRank e + 1 ≤ M := by simp [fnRank] at hfnM; omega
        simp only [fnPotential, List.isEmpty_nil, ↓reduceIte, fnRank] at hf1 hf2
        exact dropEnv_fuel_irrel (f1 := fun e0 s0 => evalExpAux cfg order defs f1 e0 true e s0)
          (f2 := fun e0 s0 => evalExpAux cfg order defs f2 e0 true e s0)
          (evalExpAux_fuel_irrel cfg order defs M hM2 hDefs
            f1 f2 env true e st hcf heM (by simp [expPotential]; omega) (by simp [expPotential]; omega))
      | cons _ _ => exact ⟨RawOutcome.noConfusion, rfl⟩
    | lam use body =>
      have hbM : fnRank body + 1 ≤ M := by simp [fnRank] at hfnM; omega
      exact evalFnPopStep_fuel_irrel hM2 hf1 hf2 fun pv rest st1 hs =>
        evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 _ rest body st1 hs.cf hbM (hs.pot hbM).1 (hs.pot hbM).2
    | uni body =>
      have hbM : fnRank body + 1 ≤ M := by simp [fnRank] at hfnM; omega
      refine evalFnPopStep_fuel_irrel hM2 hf1 hf2 fun pv rest st1 hs => ?_
      cases pv with
      | one => exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env rest body st1 hs.cf hbM (hs.pot hbM).1 (hs.pot hbM).2
      | _ => exact ⟨RawOutcome.noConfusion, rfl⟩
    | get body =>
      have hbM : fnRank body + 1 ≤ M := by simp [fnRank] at hfnM; omega
      refine evalFnPopStep_fuel_irrel hM2 hf1 hf2 fun pv rest _ hs => ?_
      cases pv with
      | tup orig a b =>
        dsimp only; exact evalCellReadStep_fuel_irrel (skip := false) (cfg := cfg) (orig := orig) hs fun st2 hs2 =>
          evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env (a :: b :: rest) body st2 hs2.cf hbM (hs2.pot hbM).1 (hs2.pot hbM).2
      | _ => exact ⟨RawOutcome.noConfusion, rfl⟩
    | mat l r =>
      refine evalFnPopStep_fuel_irrel hM2 hf1 hf2 fun pv rest _ hs => ?_
      cases pv with
      | inj _ side inner =>
        dsimp only; cases harm : (if side then r else l) with
        | none => exact ⟨RawOutcome.noConfusion, rfl⟩
        | some armFn =>
          have harmM := mat_arm_rank hfnM harm
          exact evalCellReadStep_fuel_irrel hs fun st2 hs2 =>
            evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env (inner :: rest) armFn st2 hs2.cf harmM (hs2.pot harmM).1 (hs2.pot harmM).2
      | _ => exact ⟨RawOutcome.noConfusion, rfl⟩

end

/-! ## Section 1: Unconditional Stack & Space Bounds from Work (Kindelia Gap 2) -/

/-- Exact step-level stack and cell accounting invariant (holds for ALL programs, typed or untyped). -/
structure ResourceBound (st st' : EvalState) : Prop where
  work_le : st'.workLeft ≤ st.workLeft
  cold_le : st'.coldLeft ≤ st.coldLeft
  depth_eq : st'.stackDepth = st.stackDepth
  peak_ge : st.peakStack ≤ st'.peakStack
  peak_bound : st'.peakStack ≤ Nat.max st.peakStack (st.stackDepth + (st.workLeft - st'.workLeft))
  born_ge : st.cellsBorn ≤ st'.cellsBorn
  born_bound : st'.cellsBorn - st.cellsBorn ≤ st.workLeft - st'.workLeft

private theorem ResourceBound.refl (st : EvalState) : ResourceBound st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, by omega⟩

private theorem ResourceBound.trans {s1 s2 s3 : EvalState}
    (h12 : ResourceBound s1 s2) (h23 : ResourceBound s2 s3) : ResourceBound s1 s3 where
  work_le := Nat.le_trans h23.work_le h12.work_le
  cold_le := Nat.le_trans h23.cold_le h12.cold_le
  depth_eq := h23.depth_eq.trans h12.depth_eq
  peak_ge := Nat.le_trans h12.peak_ge h23.peak_ge
  peak_bound := by
    have := h12.peak_bound; have := h23.peak_bound
    have := h12.depth_eq; have := h12.work_le; have := h23.work_le
    have := nat_max_spec s1.peakStack (s1.stackDepth + (s1.workLeft - s2.workLeft))
    have := nat_max_spec s2.peakStack (s2.stackDepth + (s2.workLeft - s3.workLeft))
    have := nat_max_spec s1.peakStack (s1.stackDepth + (s1.workLeft - s3.workLeft))
    omega
  born_ge := Nat.le_trans h12.born_ge h23.born_ge
  born_bound := by
    have := h12.born_bound; have := h23.born_bound
    have := h12.born_ge; have := h23.born_ge
    have := h12.work_le; have := h23.work_le; omega

private theorem chargeWork_rb {D k : Nat} {st st' : EvalState} (h : chargeWork D k st = some st') :
    ResourceBound st st' := by
  unfold chargeWork at h; split at h
  · injection h with hst; subst hst
    exact ⟨Nat.sub_le _ _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, by dsimp only; omega⟩
  · nomatch h

private theorem charge1_birth_rb {D : Nat} {st st1 : EvalState} (hcw : chargeWork D 1 st = some st1) :
    ResourceBound st { st1 with cellsBorn := st1.cellsBorn + 1 } := by
  unfold chargeWork at hcw; split at hcw
  · injection hcw with hst; subst hst
    exact ⟨Nat.sub_le _ _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _, by dsimp only; omega, by dsimp only; omega⟩
  · nomatch hcw

private theorem resourceBound_stepRel (D : Nat) (cfg : FarConfig) : StepRel D cfg ResourceBound where
  refl := ResourceBound.refl
  trans := ResourceBound.trans
  charge1 := chargeWork_rb
  cellRead {orig _ _} h := by
    cases orig with
    | kept => exact chargeWork_rb h
    | fresh _ =>
      rcases readFreshCell_cases h with rfl | ⟨_, rfl⟩
      · exact ResourceBound.refl _
      · exact ⟨Nat.le_refl _, Nat.sub_le _ _, rfl, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, by dsimp only; omega⟩
  chargeInj {_ pv _ _} hcw := by unfold allocInj; cases injHasCell pv; exact chargeWork_rb hcw; exact charge1_birth_rb hcw
  chargeTup := charge1_birth_rb
  framed {st st1 st2} hcw hbody := by
    unfold chargeWork at hcw; split at hcw
    · injection hcw with hst; subst hst
      have hw := hbody.work_le; have hc := hbody.cold_le
      have hpg := hbody.peak_ge; have hpb := hbody.peak_bound
      have hbg := hbody.born_ge; have hbb := hbody.born_bound
      dsimp only [pushFrame] at hw hc hpg hpb hbg hbb
      have := nat_max_spec st.peakStack (st.stackDepth + 1)
      have := nat_max_spec (Nat.max st.peakStack (st.stackDepth + 1)) (st.stackDepth + 1 + (st.workLeft - 1 - st2.workLeft))
      have := nat_max_spec st.peakStack (st.stackDepth + (st.workLeft - st2.workLeft))
      exact ⟨by dsimp only [popFrame]; omega, hc, rfl,
             by dsimp only [popFrame]; omega, by dsimp only [popFrame]; omega, hbg, by dsimp only [popFrame]; omega⟩
    · nomatch hcw
  decCF _ := ⟨Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, by dsimp only; omega⟩

theorem evalExpAux_resourceBound (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      ResourceBound st (evalExpAux cfg order defs fuel env isTail e st).2.2 :=
  evalExpAux_rel cfg order defs (resourceBound_stepRel defs.size cfg)

theorem evalFnAux_resourceBound (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      ResourceBound st (evalFnAux cfg order defs fuel env todo fn st).2 :=
  evalFnAux_rel cfg order defs (resourceBound_stepRel defs.size cfg)

/-- Entry-level raw execution helper at arbitrary `fuel` and budget `w`. -/
private def evalDefRaw (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (fuel w : Nat) : RawOutcome × EvalState :=
  let st0 := EvalState.init defs.size w
  match d.arg, arg? with
  | some _, some pv => evalFnAux cfg order defs fuel [] [pv] d.tree st0
  | none, none =>
    match d.tree with
    | .body e => let (re, _, st1) := evalExpAux cfg order defs fuel [] true e st0; (re, st1)
    | _ => (.typeErr, st0)
  | _, _ => (.typeErr, st0)

private theorem evalDefWith_eq_raw_full (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat) :
    evalDefWith cfg order defs d arg? w =
      let (raw, stF) := evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w
      let (out, pv?) := raw.toStepOutcome stF
      { outcome := out, pval := pv?, peakStack := stF.peakStack,
        cellsBorn := stF.cellsBorn, coldCharges := stF.coldCharges } := rfl

private theorem evalWith_of_arg_some (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (argTy : Ty) (harg : d.arg = some argTy) (pv : State.PVal) (w : Nat)
    {raw : RawOutcome} {stF : EvalState}
    (heval : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree (EvalState.init defs.size w) = (raw, stF)) :
    evalWith cfg order defs d pv w =
      { outcome := (raw.toStepOutcome stF).1, pval := (raw.toStepOutcome stF).2,
        peakStack := stF.peakStack, cellsBorn := stF.cellsBorn, coldCharges := stF.coldCharges } := by
  unfold evalWith evalDefWith; rw [harg]; dsimp only; rw [heval]

private theorem evalDefRaw_rel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    {R : EvalState → EvalState → Prop} (hR : StepRel defs.size cfg R)
    (d : Def) (arg? : Option State.PVal) (fuel w : Nat) :
    R (EvalState.init defs.size w) (evalDefRaw cfg order defs d arg? fuel w).2 := by
  unfold evalDefRaw; cases d.arg <;> cases arg?
  · cases d.tree <;> first | exact hR.refl _ | exact evalExpAux_rel cfg order defs hR fuel [] true _ _
  · exact hR.refl _
  · exact hR.refl _
  · rename_i _ pv; exact evalFnAux_rel cfg order defs hR fuel [] [pv] d.tree _

/-- **Unconditional Stack & Cell Space Bounds from Work (`evalDefWith` form)**:
Universally across all NanoBend programs (recursive or non-recursive, typed or untyped),
whenever `evalDefWith` returns `.done v' left`, `left ≤ w`, `peakStack ≤ w - left + 1`, and
`cellsBorn ≤ w - left`. -/
theorem evalDefWith_stack_and_cells_bounded (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat) {v' : Val} {left : Nat}
    (hdone : (evalDefWith cfg order defs d arg? w).outcome = .done v' left) :
    left ≤ w ∧ (evalDefWith cfg order defs d arg? w).peakStack ≤ w - left + 1 ∧
      (evalDefWith cfg order defs d arg? w).cellsBorn ≤ w - left := by
  rw [evalDefWith_eq_raw_full] at hdone ⊢
  have hrb := evalDefRaw_rel cfg order defs (resourceBound_stepRel defs.size cfg) d arg? (initialFuel defs d.tree w) w
  unpack_fn hrun : evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w => raw, stF at hrb
  simp only [hrun] at hdone; cases raw <;> simp [RawOutcome.toStepOutcome] at hdone
  obtain ⟨_, rfl⟩ := hdone
  have hw := hrb.work_le; have hc := hrb.cold_le; have hp := hrb.peak_bound; have hb := hrb.born_bound
  dsimp only [EvalState.init, EvalState.remWork] at hw hc hp hb ⊢
  have := nat_min_spec stF.workLeft stF.coldLeft; have := nat_max_spec 1 (1 + (w - stF.workLeft)); omega

/-- **Crown Jewel #3 (`stack_and_cells_bounded_by_work`)**:
Universal stack and fresh-cell bound from work for all NanoBend definitions (recursive included),
closing Kindelia Gap 2 by unconditional theorem. -/
theorem stack_and_cells_bounded_by_work (defs : Array Def) (d : Def) (v : Val) (w : Nat)
    {v' : Val} {left : Nat} (hdone : (eval defs d v w).outcome = .done v' left) :
    left ≤ w ∧ (eval defs d v w).peakStack ≤ w - left + 1 ∧ (eval defs d v w).cellsBorn ≤ w - left :=
  evalDefWith_stack_and_cells_bounded FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v)) w hdone

/-- **Outcome-Unconditional Space Bounds (`evalDefWith_always_spaceBounded`)**:
Across ALL four evaluation outcomes (`.done`, `.noArm`, `.outOfWork`, and `.typeErr`), peak call-stack
depth never exceeds `w + 1` and fresh heap cells allocated never exceed `w`. -/
theorem evalDefWith_always_spaceBounded (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat) :
    (evalDefWith cfg order defs d arg? w).peakStack ≤ w + 1 ∧ (evalDefWith cfg order defs d arg? w).cellsBorn ≤ w := by
  rw [evalDefWith_eq_raw_full]
  have hrb := evalDefRaw_rel cfg order defs (resourceBound_stepRel defs.size cfg) d arg? (initialFuel defs d.tree w) w
  unpack_fn hrun : evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w => raw, stF at hrb
  have hw := hrb.work_le; have hp := hrb.peak_bound; have hb := hrb.born_bound
  dsimp only [EvalState.init] at hw hp hb ⊢; have := nat_max_spec 1 (1 + (w - stF.workLeft)); omega

theorem always_stack_and_cells_bounded_by_work (defs : Array Def) (d : Def) (v : Val) (w : Nat) :
    (eval defs d v w).peakStack ≤ w + 1 ∧ (eval defs d v w).cellsBorn ≤ w :=
  evalDefWith_always_spaceBounded FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v)) w

/-! ## Section 2: Exact Cost Determinism (`oneCost`, `oneArm`, `oneTypeErr`) -/

/-- Agreement of all non-budget machine fields between two `EvalState`s. -/
structure SameCore (a b : EvalState) : Prop where
  cf : a.constFuel = b.constFuel
  sd : a.stackDepth = b.stackDepth
  ps : a.peakStack = b.peakStack
  cb : a.cellsBorn = b.cellsBorn
  hf : a.hotFifo = b.hotFifo
  cc : a.coldCharges = b.coldCharges

/-- `stB` equals `stA` with `dw` more `workLeft` and `dc` more `coldLeft`. -/
def ShiftedBy (dw dc : Nat) (stA stB : EvalState) : Prop :=
  SameCore stA stB ∧ stB.workLeft = stA.workLeft + dw ∧ stB.coldLeft = stA.coldLeft + dc

private theorem ShiftedBy.remWork_eq {dw : Nat} {sA sB : EvalState} (h : ShiftedBy dw dw sA sB) :
    sB.remWork = sA.remWork + dw := by
  dsimp only [EvalState.remWork]; rw [h.2.1, h.2.2]
  have := nat_min_spec sA.workLeft sA.coldLeft
  have := nat_min_spec (sA.workLeft + dw) (sA.coldLeft + dw); omega

private theorem pushFrame_shifted {dw dc : Nat} {a b : EvalState}
    (h : ShiftedBy dw dc a b) : ShiftedBy dw dc (pushFrame a) (pushFrame b) :=
  ⟨⟨h.1.cf, by simp [pushFrame, h.1.sd], by simp [pushFrame, h.1.ps, h.1.sd],
    h.1.cb, h.1.hf, h.1.cc⟩, h.2.1, h.2.2⟩

private theorem popFrame_shifted {dw dc : Nat} {sA sB a b : EvalState}
    (hs : SameCore sA sB) (h : ShiftedBy dw dc a b) : ShiftedBy dw dc (popFrame sA a) (popFrame sB b) :=
  ⟨⟨h.1.cf, hs.sd, h.1.ps, h.1.cb, h.1.hf, h.1.cc⟩, h.2.1, h.2.2⟩

private def ChargeLockstep (dw dc : Nat) (c : EvalState → Option EvalState) : Prop :=
  ∀ {sL sH}, ShiftedBy dw dc sL sH →
    (∀ sL', c sL = some sL' → ∃ sH', c sH = some sH' ∧ ShiftedBy dw dc sL' sH') ∧
    (∀ sH', c sH = some sH' → dw ≤ sH'.workLeft → dc ≤ sH'.coldLeft →
      ∃ sL', c sL = some sL' ∧ ShiftedBy dw dc sL' sH')

private theorem guardedCharge_lockstep (dw dc : Nat) (p : EvalState → Prop) [DecidablePred p]
    (upd : EvalState → EvalState)
    (hup : ∀ {sL sH}, ShiftedBy dw dc sL sH → p sL → p sH ∧ ShiftedBy dw dc (upd sL) (upd sH))
    (hdown : ∀ {sL sH}, ShiftedBy dw dc sL sH → p sH → dw ≤ (upd sH).workLeft → dc ≤ (upd sH).coldLeft → p sL) :
    ChargeLockstep dw dc (fun s => if p s then some (upd s) else none) := by
  intro sL sH hsh; refine ⟨fun _ h => ?_, fun _ h hdw hdc => ?_⟩
  · dsimp only at h ⊢; split at h
    · rename_i hp; injection h with h; subst h; obtain ⟨hpH, hsh'⟩ := hup hsh hp; simp [hpH, hsh']
    · nomatch h
  · dsimp only at h ⊢; split at h
    · rename_i hp; injection h with h; subst h; have hpL := hdown hsh hp hdw hdc; simp [hpL, (hup hsh hpL).2]
    · nomatch h

private theorem chargeWork_lockstep (D k dw dc : Nat) : ChargeLockstep dw dc (chargeWork D k) :=
  guardedCharge_lockstep dw dc (fun s => k ≤ s.workLeft)
    (fun s => { s with workLeft := s.workLeft - k, constFuel := if k > 0 then D else s.constFuel })
    (fun ⟨hc, hw, hcl⟩ hp => ⟨by omega, ⟨by simp [hc.cf], hc.sd, hc.ps, hc.cb, hc.hf, hc.cc⟩, by dsimp only; omega, hcl⟩)
    (fun ⟨_, hw, _⟩ _ hdw _ => by dsimp only at hdw; omega)

private theorem readFreshCell_lockstep (cfg : FarConfig) (dw dc cid : Nat) :
    ChargeLockstep dw dc (readFreshCell cfg cid) := by
  intro sL sH hsh; rw [readFreshCell_eq cfg cid sL, readFreshCell_eq cfg cid sH, ← hsh.1.cb, ← hsh.1.hf]
  cases decide (cid + cfg.window > sL.cellsBorn) || sL.hotFifo.contains (freshPage cfg cid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact guardedCharge_lockstep dw dc (fun s => cfg.coldWork ≤ s.coldLeft)
      (fun s => { s with coldLeft := s.coldLeft - cfg.coldWork, cellsBorn := sL.cellsBorn,
                         hotFifo := fifoPush cfg.hotPages sL.hotFifo (freshPage cfg cid),
                         coldCharges := s.coldCharges + cfg.coldWork })
      (fun ⟨hc, hw, hcl⟩ hp => ⟨by omega, ⟨hc.cf, hc.sd, hc.ps, rfl, rfl, congrArg (· + cfg.coldWork) hc.cc⟩,
        hw, by dsimp only; omega⟩)
      (fun ⟨_, _, hcl⟩ _ _ hdc => by dsimp only at hdc; omega) hsh
  · simp only [↓reduceIte]
    exact ⟨fun _ h => by injection h with h; subst h; exact ⟨sH, rfl, hsh⟩,
           fun _ h _ _ => by injection h with h; subst h; exact ⟨sL, rfl, hsh⟩⟩

private def WorkColdDec (s s' : EvalState) : Prop := s'.workLeft ≤ s.workLeft ∧ s'.coldLeft ≤ s.coldLeft
private theorem WorkColdDec.refl (s : EvalState) : WorkColdDec s s := ⟨Nat.le_refl _, Nat.le_refl _⟩
private theorem WorkColdDec.trans {s1 s2 s3} (h1 : WorkColdDec s1 s2) (h2 : WorkColdDec s2 s3) :
    WorkColdDec s1 s3 := ⟨Nat.le_trans h2.1 h1.1, Nat.le_trans h2.2 h1.2⟩

private def ExpShifted (dw dc : Nat) (oL oH : RawOutcome × List EnvEntry × EvalState) : Prop :=
  oL.1 = oH.1 ∧ oL.2.1 = oH.2.1 ∧ ShiftedBy dw dc oL.2.2 oH.2.2
private def FnShifted (dw dc : Nat) (oL oH : RawOutcome × EvalState) : Prop :=
  oL.1 = oH.1 ∧ ShiftedBy dw dc oL.2 oH.2

/-- Bidirectional budget guard unifying upward transfer (`rL ≠ .outOfWork`) and tight slack
trimming (`rH ≠ .outOfWork ∧ dw ≤ sH'.workLeft ∧ dc ≤ sH'.coldLeft`). -/
private def BudgetGuard (dw dc : Nat) (rL rH : RawOutcome) (sH' : EvalState) : Prop :=
  rL ≠ .outOfWork ∨ (rH ≠ .outOfWork ∧ dw ≤ sH'.workLeft ∧ dc ≤ sH'.coldLeft)

private def ExpLockstep (dw dc : Nat) (f : ExpRunner) : Prop :=
  (∀ env s, WorkColdDec s (f env s).2.2) ∧
  ∀ env sL sH, ShiftedBy dw dc sL sH →
    BudgetGuard dw dc (f env sL).1 (f env sH).1 (f env sH).2.2 → ExpShifted dw dc (f env sL) (f env sH)

private def FnLockstep (dw dc : Nat) (g : FnCont) : Prop :=
  (∀ s, WorkColdDec s (g s).2) ∧
  ∀ sL sH, ShiftedBy dw dc sL sH →
    BudgetGuard dw dc (g sL).1 (g sH).1 (g sH).2 → FnShifted dw dc (g sL) (g sH)

private theorem expLockstep_const {dw dc} (f : List EnvEntry → RawOutcome × List EnvEntry) :
    ExpLockstep dw dc (fun e s => ((f e).1, (f e).2, s)) :=
  ⟨fun _ s => WorkColdDec.refl s, fun _ _ _ hsh _ => ⟨rfl, rfl, hsh⟩⟩
private theorem fnLockstep_const {dw dc} (r : RawOutcome) : FnLockstep dw dc (fun s => (r, s)) :=
  ⟨WorkColdDec.refl, fun _ _ hsh _ => ⟨rfl, hsh⟩⟩

private theorem ExpLockstep.congr {dw dc} {f g : ExpRunner}
    (heq : ∀ e s, f e s = g e s) (hg : ExpLockstep dw dc g) : ExpLockstep dw dc f :=
  ⟨fun e s => by rw [heq]; exact hg.1 e s,
   fun e sL sH hsh h => by rw [heq, heq] at h ⊢; exact hg.2 e sL sH hsh h⟩

private theorem optChargeFn_lockstep {dw dc : Nat} {c : EvalState → Option EvalState} {k : FnCont}
    (hc_dec : ∀ {s s'}, c s = some s' → WorkColdDec s s')
    (hc : ChargeLockstep dw dc c) (hk : FnLockstep dw dc k) :
    FnLockstep dw dc (fun s => match c s with | none => (.outOfWork, s) | some s1 => k s1) := by
  refine ⟨fun s => ?_, fun sL sH hsh hg => ?_⟩
  · dsimp only; cases hc1 : c s with | none => exact WorkColdDec.refl s | some s1 => exact (hc_dec hc1).trans (hk.1 s1)
  · dsimp only at hg ⊢; rcases hg with hnoL | ⟨hnoH, hdw, hdc⟩
    · must_charge hcL : c sL => sL1 by hnoL
      obtain ⟨sH1, hcH, hsh1⟩ := (hc hsh).1 sL1 hcL; rw [hcH]; exact hk.2 sL1 sH1 hsh1 (.inl hnoL)
    · must_charge hcH : c sH => sH1 by hnoH; simp only [hcH] at hdw hdc
      obtain ⟨hw1, hc1⟩ := hk.1 sH1
      obtain ⟨sL1, hcL, hsh1⟩ := (hc hsh).2 sH1 hcH (Nat.le_trans hdw hw1) (Nat.le_trans hdc hc1)
      rw [hcL]; exact hk.2 sL1 sH1 hsh1 (.inr ⟨hnoH, hdw, hdc⟩)

private theorem liftFn_lockstep {dw dc g} (hg : FnLockstep dw dc g) : ExpLockstep dw dc (liftFn g) :=
  ⟨fun _ s => hg.1 s, fun _ sL sH hsh h => let ⟨h1, h2⟩ := hg.2 sL sH hsh h; ⟨h1, rfl, h2⟩⟩
private theorem dropEnv_lockstep {dw dc f env} (hf : ExpLockstep dw dc f) : FnLockstep dw dc (dropEnv f env) :=
  ⟨fun s => hf.1 env s, fun sL sH hsh h => let ⟨h1, _, h3⟩ := hf.2 env sL sH hsh h; ⟨h1, h3⟩⟩

private theorem chargeWork_dec {D k : Nat} {s s' : EvalState} (h : chargeWork D k s = some s') :
    WorkColdDec s s' := ⟨(chargeWork_step h).1.work_le, (chargeWork_step h).1.cold_le⟩

private theorem liftChargeFn_lockstep {D dw dc} (k : FnCont) (hk : FnLockstep dw dc k) :
    ExpLockstep dw dc (fun env s =>
      match chargeWork D 1 s with | none => (.outOfWork, env, s) | some s1 => liftFn k env s1) :=
  ExpLockstep.congr (fun _ s => by simp only [liftFn]; cases chargeWork D 1 s <;> rfl)
    (liftFn_lockstep (optChargeFn_lockstep chargeWork_dec (chargeWork_lockstep D 1 dw dc) hk))

private theorem evalVarStep_lockstep {D dw dc i} : ExpLockstep dw dc (evalVarStep D i) := by
  refine ⟨fun env s => ?_, fun env sL sH hsh hg => ?_⟩
  · rcases evalVarStep_cases D i env with ⟨_, _, _, _, h⟩ | ⟨_, h⟩
    · rw [h]; exact WorkColdDec.refl s
    · rw [h]; cases hcw : chargeWork D 1 s with | none => exact WorkColdDec.refl s | some _ => exact chargeWork_dec hcw
  · rcases evalVarStep_cases D i env with ⟨_, _, _, _, h⟩ | ⟨v, h⟩
    · rw [h, h]; exact ⟨rfl, rfl, hsh⟩
    · rw [h sL, h sH] at hg ⊢
      exact (liftChargeFn_lockstep (fun s' => (.val v, s')) (fnLockstep_const (.val v))).2 env sL sH hsh hg

private theorem evalBindExp_lockstep {dw dc runSub k}
    (hsub : ExpLockstep dw dc runSub) (hk : ∀ pv, ExpLockstep dw dc (k pv)) :
    ExpLockstep dw dc (evalBindExp runSub k) := by
  refine ⟨fun env s => ?_, fun env sL sH hsh hg => ?_⟩
  · unfold evalBindExp; have hs := hsub.1 env s
    unpack_exp h1 : runSub env s => r1, e1, s1 at hs
    cases r1 with | val pv => exact hs.trans ((hk pv).1 e1 s1) | _ => exact hs
  · unfold evalBindExp at hg ⊢
    rcases hL1 : runSub env sL with ⟨rL1, eL1, sL1⟩
    rcases hH1 : runSub env sH with ⟨rH1, eH1, sH1⟩
    simp only [hL1, hH1] at hg ⊢
    have hg1 : BudgetGuard dw dc (runSub env sL).1 (runSub env sH).1 (runSub env sH).2.2 := by
      rw [hL1, hH1]; dsimp only; rcases hg with hnoL | ⟨hnoH, hdw, hdc⟩
      · exact .inl fun ho => by subst ho; exact hnoL rfl
      · refine .inr ⟨fun ho => by subst ho; exact hnoH rfl, ?_⟩
        cases rH1 with
        | val pv => obtain ⟨hw, hc⟩ := (hk pv).1 eH1 sH1; exact ⟨Nat.le_trans hdw hw, Nat.le_trans hdc hc⟩
        | _ => exact ⟨hdw, hdc⟩
    have ih1 := hsub.2 env sL sH hsh hg1; simp only [hL1, hH1] at ih1; obtain ⟨rfl, rfl, hsh1⟩ := ih1
    cases rL1 with | val pv => exact (hk pv).2 eL1 sL1 sH1 hsh1 hg | _ => exact ⟨rfl, rfl, hsh1⟩

private theorem evalUnaryStep_lockstep {D dw dc runSub post}
    (hp : ∀ pv, FnLockstep dw dc (post pv)) (hsub : ExpLockstep dw dc runSub) :
    ExpLockstep dw dc (evalUnaryStep D runSub post) :=
  evalBindExp_lockstep hsub fun pv => liftChargeFn_lockstep (post pv) (hp pv)

private theorem evalBinStep_lockstep {D dw dc order runA runB post}
    (hp : ∀ pva pvb, FnLockstep dw dc (post pva pvb))
    (ha : ExpLockstep dw dc runA) (hb : ExpLockstep dw dc runB) :
    ExpLockstep dw dc (evalBinStep D order runA runB post) := by
  cases order with
  | leftToRight => exact evalBindExp_lockstep ha fun pva => evalUnaryStep_lockstep (hp pva) hb
  | rightToLeft =>
    exact ExpLockstep.congr (fun _ _ => evalBinStep_rightToLeft D runA runB post _ _)
      (evalBindExp_lockstep hb fun pvb => evalUnaryStep_lockstep (fun pva => hp pva pvb) ha)

private theorem injPost_lockstep {dw dc} (side : Bool) (pv : State.PVal) : FnLockstep dw dc (injPost side pv) :=
  ⟨fun _ => by unfold injPost allocInj; cases injHasCell pv <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩,
   fun _ _ hsh _ => by
     unfold injPost allocInj; cases injHasCell pv <;> simp only [Bool.false_eq_true, ↓reduceIte]
     · exact ⟨rfl, hsh⟩
     · exact ⟨by dsimp only [FnShifted]; rw [hsh.1.cb],
         ⟨hsh.1.cf, hsh.1.sd, hsh.1.ps, by dsimp only; rw [hsh.1.cb], hsh.1.hf, hsh.1.cc⟩, hsh.2.1, hsh.2.2⟩⟩

private theorem tupPost_lockstep {dw dc} (pva pvb : State.PVal) : FnLockstep dw dc (tupPost pva pvb) :=
  ⟨fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩,
   fun _ _ hsh _ => ⟨by dsimp only [tupPost, allocTup]; rw [hsh.1.cb],
     ⟨hsh.1.cf, hsh.1.sd, hsh.1.ps, by dsimp only [tupPost, allocTup]; rw [hsh.1.cb],
      hsh.1.hf, hsh.1.cc⟩, hsh.2.1, hsh.2.2⟩⟩

private theorem evalInvoke_lockstep {α checkCF D dw dc isTail} {target? : Option α} {run : α → FnCont}
    (hrun : ∀ x, FnLockstep dw dc (run x)) : FnLockstep dw dc (evalInvoke checkCF D isTail target? run) := by
  unfold evalInvoke; cases isTail
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold evalNonTailInvoke
    refine optChargeFn_lockstep chargeWork_dec (chargeWork_lockstep D 1 dw dc) ⟨fun s1 => ?_, fun sL1 sH1 hsh1 hg1 => ?_⟩
    · cases target? with | none => exact WorkColdDec.refl s1 | some x => exact (hrun x).1 (pushFrame s1)
    · cases target? with
      | none => exact ⟨rfl, hsh1⟩
      | some x =>
        dsimp only at hg1 ⊢
        have ihx := (hrun x).2 (pushFrame sL1) (pushFrame sH1) (pushFrame_shifted hsh1) hg1
        exact ⟨ihx.1, popFrame_shifted hsh1.1 ihx.2⟩
  · refine ⟨fun s => ?_, fun sL sH hsh hg => ?_⟩
    · simp only [↓reduceIte]; cases checkCF && (s.constFuel == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases target? with | none => exact WorkColdDec.refl s | some x => cases checkCF <;> exact (hrun x).1 _
      · exact WorkColdDec.refl s
    · simp only [↓reduceIte] at hg ⊢
      have hcf_eq : (checkCF && (sH.constFuel == 0)) = (checkCF && (sL.constFuel == 0)) := by rw [hsh.1.cf]
      rw [hcf_eq] at hg ⊢; cases hcond : (checkCF && (sL.constFuel == 0))
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hg ⊢
        cases target? with
        | none => exact ⟨rfl, hsh⟩
        | some x =>
          dsimp only at hg ⊢
          have hsh' : ShiftedBy dw dc (if checkCF then { sL with constFuel := sL.constFuel - 1 } else sL)
              (if checkCF then { sH with constFuel := sH.constFuel - 1 } else sH) := by
            cases checkCF
            · exact hsh
            · exact ⟨⟨by simp [hsh.1.cf], hsh.1.sd, hsh.1.ps, hsh.1.cb, hsh.1.hf, hsh.1.cc⟩, hsh.2.1, hsh.2.2⟩
          exact (hrun x).2 _ _ hsh' hg
      · exact ⟨rfl, hsh⟩

private theorem evalFnPopStep_lockstep {D dw dc todo k}
    (hk : ∀ pv rest, FnLockstep dw dc (k pv rest)) : FnLockstep dw dc (evalFnPopStep D todo k) := by
  unfold evalFnPopStep; cases todo with
  | nil => exact fnLockstep_const .typeErr
  | cons pv rest => exact optChargeFn_lockstep chargeWork_dec (chargeWork_lockstep D 1 dw dc) (hk pv rest)

private theorem evalCellReadStep_lockstep {skip cfg D dw dc orig k}
    (hk : FnLockstep dw dc k) : FnLockstep dw dc (evalCellReadStep skip cfg D orig k) := by
  unfold evalCellReadStep; cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact optChargeFn_lockstep (fun h => ⟨(chargeCellRead_step h).work_le, (chargeCellRead_step h).cold_le⟩)
      (match orig with | .kept => chargeWork_lockstep D cfg.keptReadWork dw dc | .fresh cid => readFreshCell_lockstep cfg dw dc cid) hk
  · exact hk

mutual

private theorem evalExpAux_lockstep (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (isTail : Bool) (e : Exp) (dw dc : Nat),
      ExpLockstep dw dc (fun env0 st0 => evalExpAux cfg order defs fuel env0 isTail e st0)
  | 0, _, _, _, _ => expLockstep_const (fun e => (.fuelExhausted, e))
  | fuel + 1, isTail, e, dw, dc => by
    cases e with
    | one => exact expLockstep_const (fun env => (.val .one, env))
    | num n => exact liftChargeFn_lockstep (fun s' => (.val (.num n), s')) (fnLockstep_const (.val (.num n)))
    | var i => exact evalVarStep_lockstep
    | inj side sub =>
      exact evalUnaryStep_lockstep (injPost_lockstep side) (evalExpAux_lockstep cfg order defs fuel false sub dw dc)
    | tup a b =>
      exact ExpLockstep.congr (fun _ _ => evalExpAux_tup_eq) <| evalBinStep_lockstep tupPost_lockstep
        (evalExpAux_lockstep cfg order defs fuel false a dw dc) (evalExpAux_lockstep cfg order defs fuel false b dw dc)
    | opr op a b =>
      exact ExpLockstep.congr (fun _ _ => evalExpAux_opr_eq) <|
        evalBinStep_lockstep (fun pva pvb => by unfold oprPost; cases pva <;> cases pvb <;> exact fnLockstep_const _)
          (evalExpAux_lockstep cfg order defs fuel false a dw dc) (evalExpAux_lockstep cfg order defs fuel false b dw dc)
    | call f arg =>
      exact ExpLockstep.congr (fun _ _ => evalExpAux_call_eq) <|
        evalBindExp_lockstep (evalExpAux_lockstep cfg order defs fuel false arg dw dc) fun pv =>
          liftFn_lockstep <| evalInvoke_lockstep fun df => evalFnAux_lockstep cfg order defs fuel [] [pv] df.tree dw dc
    | const c =>
      exact ExpLockstep.congr (fun _ _ => evalExpAux_const_eq) <|
        liftFn_lockstep <| evalInvoke_lockstep fun p =>
          dropEnv_lockstep (evalExpAux_lockstep cfg order defs fuel true p.2 dw dc)

private theorem evalFnAux_lockstep (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (dw dc : Nat),
      FnLockstep dw dc (evalFnAux cfg order defs fuel env todo fn)
  | 0, _, _, _, _, _ => fnLockstep_const .fuelExhausted
  | fuel + 1, env, todo, fn, dw, dc => by
    cases fn with
    | body e =>
      cases todo with
      | nil => exact dropEnv_lockstep (evalExpAux_lockstep cfg order defs fuel true e dw dc)
      | cons _ _ => exact fnLockstep_const .typeErr
    | lam use body =>
      exact evalFnPopStep_lockstep fun pv rest =>
        evalFnAux_lockstep cfg order defs fuel ({ val := pv, use := use, used := false } :: env) rest body dw dc
    | uni body =>
      exact evalFnPopStep_lockstep fun pv rest => by
        cases pv with
        | one => exact evalFnAux_lockstep cfg order defs fuel env rest body dw dc
        | _ => exact fnLockstep_const .typeErr
    | get body =>
      refine evalFnPopStep_lockstep fun pv rest => ?_
      cases pv with
      | tup orig a b =>
        exact evalCellReadStep_lockstep (skip := false) (cfg := cfg) (D := defs.size) (orig := orig)
          (evalFnAux_lockstep cfg order defs fuel env (a :: b :: rest) body dw dc)
      | _ => exact fnLockstep_const .typeErr
    | mat l r =>
      refine evalFnPopStep_lockstep fun pv rest => ?_
      cases pv with
      | inj _ side inner =>
        dsimp only; cases (if side then r else l) with
        | none => exact fnLockstep_const .noArm
        | some armFn => exact evalCellReadStep_lockstep (evalFnAux_lockstep cfg order defs fuel env (inner :: rest) armFn dw dc)
      | _ => exact fnLockstep_const .typeErr

end

/-- Upward budget transfer: adding `(dw, dc)` to `(workLeft, coldLeft)` preserves every
non-`outOfWork` evaluation result and shifts remaining `(workLeft, coldLeft)` by `(dw, dc)`. -/
theorem evalExpAux_upward (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) {dw dc : Nat} {stA stB : EvalState},
      ShiftedBy dw dc stA stB → (evalExpAux cfg order defs fuel env isTail e stA).1 ≠ .outOfWork →
      let (resA, envA, stA') := evalExpAux cfg order defs fuel env isTail e stA
      let (resB, envB, stB') := evalExpAux cfg order defs fuel env isTail e stB
      resB = resA ∧ envB = envA ∧ ShiftedBy dw dc stA' stB' := by
  intro fuel env isTail e dw dc stA stB hsh hno
  obtain ⟨h1, h2, h3⟩ := (evalExpAux_lockstep cfg order defs fuel isTail e dw dc).2 env stA stB hsh (.inl hno)
  exact ⟨h1.symm, h2.symm, h3⟩

theorem evalFnAux_upward (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) {dw dc : Nat} {stA stB : EvalState},
      ShiftedBy dw dc stA stB → (evalFnAux cfg order defs fuel env todo fn stA).1 ≠ .outOfWork →
      let (resA, stA') := evalFnAux cfg order defs fuel env todo fn stA
      let (resB, stB') := evalFnAux cfg order defs fuel env todo fn stB
      resB = resA ∧ ShiftedBy dw dc stA' stB' := by
  intro fuel env todo fn dw dc stA stB hsh hno
  obtain ⟨h1, h2⟩ := (evalFnAux_lockstep cfg order defs fuel env todo fn dw dc).2 stA stB hsh (.inl hno)
  exact ⟨h1.symm, h2⟩

/-- Tight slack trimming: subtracting unused slack `(uW, uC)` (`uW ≤ st'.workLeft`,
`uC ≤ st'.coldLeft`) from the initial state of any non-`outOfWork` evaluation preserves the
exact outcome and subtracts `(uW, uC)` from the final state. -/
theorem evalExpAux_trim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) {uW uC : Nat} {stT st : EvalState},
      ShiftedBy uW uC stT st → (evalExpAux cfg order defs fuel env isTail e st).1 ≠ .outOfWork →
      uW ≤ (evalExpAux cfg order defs fuel env isTail e st).2.2.workLeft →
      uC ≤ (evalExpAux cfg order defs fuel env isTail e st).2.2.coldLeft →
      let (res, env', st') := evalExpAux cfg order defs fuel env isTail e st
      let (resT, envT', stT') := evalExpAux cfg order defs fuel env isTail e stT
      resT = res ∧ envT' = env' ∧ ShiftedBy uW uC stT' st' :=
  fun fuel env isTail e uW uC stT st hT hno huW huC =>
    (evalExpAux_lockstep cfg order defs fuel isTail e uW uC).2 env stT st hT (.inr ⟨hno, huW, huC⟩)

theorem evalFnAux_trim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) {uW uC : Nat} {stT st : EvalState},
      ShiftedBy uW uC stT st → (evalFnAux cfg order defs fuel env todo fn st).1 ≠ .outOfWork →
      uW ≤ (evalFnAux cfg order defs fuel env todo fn st).2.workLeft →
      uC ≤ (evalFnAux cfg order defs fuel env todo fn st).2.coldLeft →
      let (res, st') := evalFnAux cfg order defs fuel env todo fn st
      let (resT, stT') := evalFnAux cfg order defs fuel env todo fn stT
      resT = res ∧ ShiftedBy uW uC stT' st' :=
  fun fuel env todo fn uW uC stT st hT hno huW huC =>
    (evalFnAux_lockstep cfg order defs fuel env todo fn uW uC).2 stT st hT (.inr ⟨hno, huW, huC⟩)

private theorem evalDefRaw_fuel_irrel (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w fuel : Nat)
    (hfuel : initialFuel defs d.tree w ≤ fuel) :
    (evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w).1 ≠ .fuelExhausted ∧
      evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w = evalDefRaw cfg order defs d arg? fuel w := by
  unfold evalDefRaw; let st0 := EvalState.init defs.size w
  cases d.arg <;> cases arg?
  · cases htree : d.tree; all_goals try exact ⟨RawOutcome.noConfusion, rfl⟩
    rename_i e; simp only [htree] at hfuel ⊢
    let M := rankStepBound defs (.body e)
    obtain ⟨hM2, hrootM, hDefsM⟩ := rankStepBound_spec defs (.body e)
    have heM : expRank e + 1 ≤ M := by simp [fnRank] at hrootM; omega
    have hpot : expPotential M defs.size st0 e < initialFuel defs (.body e) w := by
      unfold expPotential initialFuel; simp only [st0, EvalState.init]
      change M * (defs.size + 2) * w + M * defs.size + expRank e < M * (defs.size + 2) * w + M * defs.size + M + 2
      omega
    obtain ⟨hne, heq⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefsM
      (initialFuel defs (.body e) w) fuel [] true e st0 (Nat.le_refl _) heM hpot (Nat.lt_of_lt_of_le hpot hfuel)
    rw [← heq]
    rcases he : evalExpAux cfg order defs (initialFuel defs (.body e) w) [] true e st0 with ⟨re, _, st1⟩
    simp only [he] at hne; exact ⟨hne, rfl⟩
  · exact ⟨RawOutcome.noConfusion, rfl⟩
  · exact ⟨RawOutcome.noConfusion, rfl⟩
  · rename_i _ pv; dsimp only; let M := rankStepBound defs d.tree
    obtain ⟨hM2, hrootM, hDefsM⟩ := rankStepBound_spec defs d.tree
    have hpot : fnPotential M defs.size st0 [pv] d.tree < initialFuel defs d.tree w := by
      unfold fnPotential initialFuel
      simp only [st0, EvalState.init, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      change M * (defs.size + 2) * w + M * defs.size + 1 < M * (defs.size + 2) * w + M * defs.size + M + 2
      omega
    exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefsM _ fuel [] [pv] d.tree st0
      (Nat.le_refl _) hrootM hpot (Nat.lt_of_lt_of_le hpot hfuel)

private theorem evalDefRaw_lockstep (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (fuel wL wH : Nat) (hle : wL ≤ wH)
    (hg : BudgetGuard (wH - wL) (wH - wL) (evalDefRaw cfg order defs d arg? fuel wL).1
      (evalDefRaw cfg order defs d arg? fuel wH).1 (evalDefRaw cfg order defs d arg? fuel wH).2) :
    FnShifted (wH - wL) (wH - wL) (evalDefRaw cfg order defs d arg? fuel wL)
      (evalDefRaw cfg order defs d arg? fuel wH) := by
  unfold evalDefRaw at hg ⊢
  have hsh0 : ShiftedBy (wH - wL) (wH - wL) (EvalState.init defs.size wL) (EvalState.init defs.size wH) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [EvalState.init]; omega, by simp [EvalState.init]; omega⟩
  cases harg : d.arg <;> cases arg?
  · cases htree : d.tree; all_goals try exact ⟨rfl, hsh0⟩
    rename_i e; simp only [harg, htree] at hg ⊢
    have ihe := (evalExpAux_lockstep cfg order defs fuel true e (wH - wL) (wH - wL)).2 [] _ _ hsh0 hg
    exact ⟨ihe.1, ihe.2.2⟩
  · exact ⟨rfl, hsh0⟩
  · exact ⟨rfl, hsh0⟩
  · rename_i _ pv; simp only [harg] at hg ⊢
    exact (evalFnAux_lockstep cfg order defs fuel [] [pv] d.tree (wH - wL) (wH - wL)).2 _ _ hsh0 hg

/-- Unified budget-threshold theorem for `evalDefWith`: any run that does not end in `.outOfWork`
has exact threshold cost `c = w - stF.remWork ≤ w`. -/
theorem evalDefWith_budget_threshold (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat)
    (hno_oow : (evalDefWith cfg order defs d arg? w).outcome ≠ .outOfWork) :
    let (raw, stF) := evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w
    let left := stF.remWork; let c := w - left
    left ≤ w ∧ c ≤ w ∧
      (∀ w' ≥ c, (evalDefWith cfg order defs d arg? w').outcome =
        (match raw with
         | .val pv => .done pv.toVal (w' - c) | .noArm => .noArm
         | .outOfWork => .outOfWork | .typeErr | .fuelExhausted => .typeErr)) ∧
      (∀ w' < c, (evalDefWith cfg order defs d arg? w').outcome = .outOfWork) := by
  obtain ⟨hne_w, _⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w (initialFuel defs d.tree w) (Nat.le_refl _)
  have hs_w := evalDefRaw_rel cfg order defs (stateStep_stepRel defs.size cfg) d arg? (initialFuel defs d.tree w) w
  rcases hrun : evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hne_w hs_w ⊢
  have hraw_no : raw ≠ .outOfWork := fun ho => by
    subst ho; rw [evalDefWith_eq_raw_full, hrun] at hno_oow; exact hno_oow rfl
  let left := stF.remWork
  have hleft_w : left ≤ w := Nat.le_trans (Nat.min_le_left _ _) hs_w.work_le
  let c := w - left; have hwc_sub : w - c = left := by omega
  have hPair : ∀ w', ∃ F stC, evalDefRaw cfg order defs d arg? F c = (raw, stC) ∧ stC.remWork = 0 ∧
      evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w') w' = evalDefRaw cfg order defs d arg? F w' := by
    intro w'; let F := Nat.max (initialFuel defs d.tree w) (initialFuel defs d.tree w')
    obtain ⟨_, heq_wF⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w F (Nat.le_max_left _ _)
    obtain ⟨_, heq_w'F⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w' F (Nat.le_max_right _ _)
    have hrunF : evalDefRaw cfg order defs d arg? F w = (raw, stF) := heq_wF.symm.trans hrun
    have htr := evalDefRaw_lockstep cfg order defs d arg? F c w (by omega)
      (.inr ⟨by rw [hrunF]; exact hraw_no,
             by rw [hrunF, hwc_sub]; exact Nat.min_le_left _ _, by rw [hrunF, hwc_sub]; exact Nat.min_le_right _ _⟩)
    rcases hrunC : evalDefRaw cfg order defs d arg? F c with ⟨rawC, stC⟩
    simp only [FnShifted, hrunF, hwc_sub, hrunC] at htr
    have hremC : stC.remWork = 0 := by have := htr.2.remWork_eq; change left = stC.remWork + left at this; omega
    exact ⟨F, stC, htr.1 ▸ hrunC, hremC, heq_w'F⟩
  refine ⟨hleft_w, by omega, fun w' hw' => ?_, fun w' hw'_lt => ?_⟩
  · obtain ⟨F, stC, hrunC, hremC, heq_w'F⟩ := hPair w'
    have hup := evalDefRaw_lockstep cfg order defs d arg? F c w' hw' (.inl (by rw [hrunC]; exact hraw_no))
    rcases hrunW' : evalDefRaw cfg order defs d arg? F w' with ⟨rawW', stW'⟩
    simp only [FnShifted, hrunC, hrunW'] at hup; obtain ⟨hraw_eq, hshW'⟩ := hup
    rw [evalDefWith_eq_raw_full, heq_w'F, hrunW', ← hraw_eq]
    cases raw with
    | val pv => simp only [RawOutcome.toStepOutcome, StepOutcome.done.injEq, true_and]; rw [hshW'.remWork_eq, hremC, Nat.zero_add]
    | noArm | typeErr => rfl | outOfWork => exact absurd rfl hraw_no | fuelExhausted => exact absurd rfl hne_w
  · by_cases h_oow : (evalDefWith cfg order defs d arg? w').outcome = .outOfWork
    · exact h_oow
    · exfalso; obtain ⟨F, stC, hrunC, hremC, heq_w'F⟩ := hPair w'
      rcases hrunW'_i : evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w') w' with ⟨rawW', stW'_i⟩
      have hrawW'_no : rawW' ≠ .outOfWork := fun ho => by
        subst ho; rw [evalDefWith_eq_raw_full, hrunW'_i] at h_oow; exact h_oow rfl
      have hrunW' : evalDefRaw cfg order defs d arg? F w' = (rawW', stW'_i) := heq_w'F.symm.trans hrunW'_i
      have hup := evalDefRaw_lockstep cfg order defs d arg? F w' c (by omega) (.inl (by rw [hrunW']; exact hrawW'_no))
      simp only [FnShifted, hrunW', hrunC] at hup; have := hup.2.remWork_eq; omega

/-- **Crown Jewel #2a (`oneCost`)**: Exact cost determinism on `.done v' left`. -/
theorem oneCost (defs : Array Def) (d : Def) (v : Val) (w : Nat) {v' : Val} {left : Nat}
    (hdone : (eval defs d v w).outcome = .done v' left) :
    left ≤ w ∧ (∀ w' ≥ w - left, (eval defs d v w').outcome = .done v' (w' - (w - left))) ∧
      (∀ w' < w - left, (eval defs d v w').outcome = .outOfWork) := by
  have hth := evalDefWith_budget_threshold FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w (hdone ▸ StepOutcome.noConfusion)
  have hout : (eval defs d v w).outcome = _ := congrArg RunReport.outcome (evalDefWith_eq_raw_full _ _ defs d _ w)
  rcases hrun : evalDefRaw FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hth hout; rw [hdone] at hout; cases raw with
  | val _ => obtain ⟨rfl, rfl⟩ := StepOutcome.done.inj hout.symm; exact ⟨hth.1, hth.2.2.1, hth.2.2.2⟩
  | _ => nomatch hout

private theorem oneNonVal (defs : Array Def) (d : Def) (v : Val) (w : Nat) (out : StepOutcome)
    (hno_oow : out ≠ .outOfWork) (hnot_done : ∀ v' l, out ≠ .done v' l) (heq : (eval defs d v w).outcome = out) :
    ∃ c ≤ w, (∀ w' ≥ c, (eval defs d v w').outcome = out) ∧ (∀ w' < c, (eval defs d v w').outcome = .outOfWork) := by
  have hth := evalDefWith_budget_threshold FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w (heq ▸ hno_oow)
  have hout : (eval defs d v w).outcome = _ := congrArg RunReport.outcome (evalDefWith_eq_raw_full _ _ defs d _ w)
  rcases hrun : evalDefRaw FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hth hout; rw [heq] at hout; cases raw with
  | val _ => exact absurd hout (hnot_done _ _) | outOfWork => exact absurd hout hno_oow
  | noArm | typeErr | fuelExhausted => subst hout; exact ⟨w - stF.remWork, hth.2.1, hth.2.2.1, hth.2.2.2⟩

/-- **Crown Jewel #2b (`oneArm`)**: Exact cost determinism on `.noArm`. -/
theorem oneArm (defs : Array Def) (d : Def) (v : Val) (w : Nat) (hnoArm : (eval defs d v w).outcome = .noArm) :
    ∃ c ≤ w, (∀ w' ≥ c, (eval defs d v w').outcome = .noArm) ∧ (∀ w' < c, (eval defs d v w').outcome = .outOfWork) :=
  oneNonVal defs d v w .noArm StepOutcome.noConfusion (fun _ _ => StepOutcome.noConfusion) hnoArm

/-- **Crown Jewel #2c (`oneTypeErr`)**: Exact cost determinism on `.typeErr` (for untyped ASTs). -/
theorem oneTypeErr (defs : Array Def) (d : Def) (v : Val) (w : Nat) (hterr : (eval defs d v w).outcome = .typeErr) :
    ∃ c ≤ w, (∀ w' ≥ c, (eval defs d v w').outcome = .typeErr) ∧ (∀ w' < c, (eval defs d v w').outcome = .outOfWork) :=
  oneNonVal defs d v w .typeErr StepOutcome.noConfusion (fun _ _ => StepOutcome.noConfusion) hterr

/-! ## Section 3: Progress & Type Preservation (`typed_never_typeErr` & `preservation`) -/

/-- Well-typed + provenance-closed runtime value invariant. -/
def ValOk (tbl : TyTable) (pv : State.PVal) (T : Ty) : Prop :=
  HasTy tbl pv.toVal T ∧ State.PVal.KeptClosed pv

private theorem valOk_of_tyEq (tbl : TyTable) {pv : State.PVal} {T1 T2 : Ty}
    (heq : tyEq tbl T1 T2 = true) (hv : ValOk tbl pv T1) : ValOk tbl pv T2 := ⟨hasTy_of_tyEq tbl heq hv.1, hv.2⟩

private theorem keptClosed_tup_parts {orig a b} (h : State.PVal.KeptClosed (.tup orig a b)) :
    State.PVal.KeptClosed a ∧ State.PVal.KeptClosed b := by
  cases orig with | kept => exact ⟨h.1.keptClosed, h.2.keptClosed⟩ | fresh _ => exact h

private theorem keptClosed_inj_inner {orig side a} (h : State.PVal.KeptClosed (.inj orig side a)) :
    State.PVal.KeptClosed a := by cases orig with | kept => exact h.keptClosed | fresh _ => exact h

private theorem keptClosed_allocInj (side : Bool) {a : State.PVal} (st : EvalState)
    (ha : State.PVal.KeptClosed a) : State.PVal.KeptClosed (allocInj side a st).1 := by
  unfold allocInj; cases injHasCell a <;> exact ha

private theorem toVal_allocInj (side : Bool) (a : State.PVal) (st : EvalState) :
    (allocInj side a st).1.toVal = .inj side a.toVal := by unfold allocInj; cases injHasCell a <;> rfl

/-- Environment typing invariant without expression-specific linearity counts (used in `Fn` nodes,
where every bound entry starts with `used = false`). -/
structure EnvFreshOk (tbl : TyTable) (ctx : List (Ty × Use)) (env : List EnvEntry) : Prop where
  len_eq : env.length = ctx.length
  entry_ok : ∀ i (hi : i < env.length),
    let ct := ctx[i]'(by omega)
    (env[i]'hi).use = ct.2 ∧ (env[i]'hi).used = false ∧ ValOk tbl (env[i]'hi).val ct.1

/-- Expression-scoped environment typing + remaining linear capability budget. -/
structure EnvExpOk (tbl : TyTable) (ctx : List (Ty × Use)) (env : List EnvEntry) (e : Exp) : Prop where
  len_eq : env.length = ctx.length
  entry_ok : ∀ i (hi : i < env.length),
    let ct := ctx[i]'(by omega)
    (env[i]'hi).use = ct.2 ∧ ValOk tbl (env[i]'hi).val ct.1 ∧
      (ct.2 = .never → countVar i e = 0) ∧
      (ct.2 = .once → countVar i e ≤ (if (env[i]'hi).used then 0 else 1))

/-- Postcondition relating `env` to `env'` across successful evaluation of `e`. -/
structure EnvPreserved (env env' : List EnvEntry) (e : Exp) : Prop where
  len_eq : env'.length = env.length
  entry_ok : ∀ i (hi : i < env.length),
    (env'[i]'(by omega)).val = (env[i]'hi).val ∧ (env'[i]'(by omega)).use = (env[i]'hi).use ∧
    (countVar i e = 0 → (env'[i]'(by omega)).used = (env[i]'hi).used)

private theorem EnvPreserved.refl (env : List EnvEntry) (e : Exp) : EnvPreserved env env e :=
  ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

private theorem envExpOk_of_fresh (tbl : TyTable) {ctx env e}
    (hf : EnvFreshOk tbl ctx env) (hlin : checkLinear ctx e = true) : EnvExpOk tbl ctx env e := by
  have hiff := (checkLinear_iff ctx e).mp hlin
  refine ⟨hf.1, fun i hi => ?_⟩
  have hfi := hf.2 i hi; have hli := hiff i (by have := hf.1; omega)
  refine ⟨hfi.1, hfi.2.2, fun hnev => by rw [hnev] at hli; simpa [Use.allows] using hli, fun honce => ?_⟩
  rw [honce] at hli; have hc1 : countVar i e = 1 := by simpa [Use.allows] using hli
  rw [hfi.2.1, hc1]; decide

private theorem envExpOk_split {tbl ctx env e1 e2 e}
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

private theorem envPreserved_seq {env env1 env2 e1 e2 e}
    (h12 : ∀ i, countVar i e1 + countVar i e2 = countVar i e)
    (hp1 : EnvPreserved env env1 e1) (hp2 : EnvPreserved env1 env2 e2) : EnvPreserved env env2 e := by
  refine ⟨hp2.1.trans hp1.1, fun i hi => ?_⟩
  obtain ⟨v1, u1, z1⟩ := hp1.2 i hi; obtain ⟨v2, u2, z2⟩ := hp2.2 i (by have := hp1.1; omega)
  exact ⟨v2.trans v1, u2.trans u1, fun hz => by have := h12 i; exact (z2 (by omega)).trans (z1 (by omega))⟩

private theorem hasTy_shape_eq {tbl : TyTable} {pv : State.PVal} {T : Ty} (hv : HasTy tbl pv.toVal T) :
    match pv with
    | .one => shapeForm tbl T = some .top
    | .num _ => shapeForm tbl T = some .u64
    | .tup _ a b => ∃ A B, shapeForm tbl T = some (.and A B) ∧ HasTy tbl a.toVal A ∧ HasTy tbl b.toVal B
    | .inj _ side a => ∃ A B, shapeForm tbl T = some (.sum A B) ∧ HasTy tbl a.toVal (if side then B else A) := by
  cases pv with | one | num _ | tup _ _ _ => exact hv | inj _ side _ => cases side <;> exact hv

private theorem pval_u64_is_num {tbl : TyTable} {pv : State.PVal}
    (h : HasTy tbl pv.toVal .u64) : ∃ x : UInt64, pv = .num x := by
  have hsh := hasTy_shape_eq h; cases pv with
  | num x => exact ⟨x, rfl⟩ | one => nomatch hsh | tup _ _ _ | inj _ _ _ => obtain ⟨_, _, hs, _⟩ := hsh; nomatch hs

private theorem envFreshOk_nil {tbl} : EnvFreshOk tbl [] [] := ⟨rfl, fun _ h => nomatch h⟩
private theorem envExpOk_nil {tbl e} : EnvExpOk tbl [] [] e := ⟨rfl, fun _ h => nomatch h⟩

private theorem opt_arm_prop {P : Bool → Fn → Bool} {l r : Option Fn} {side : Bool} {arm : Fn}
    (hl : (match l with | some f => P false f | none => true) = true)
    (hr : (match r with | some f => P true f | none => true) = true)
    (harm : (if side then r else l) = some arm) : P side arm = true := by
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at harm ⊢; simpa [harm] using hl; simpa [harm] using hr

private def ExpSound (tbl : TyTable) (expected : Ty) (env : List EnvEntry) (e : Exp)
    (out : RawOutcome × List EnvEntry × EvalState) : Prop :=
  let (res, env', _) := out
  res ≠ .typeErr ∧ (∀ pv, res = .val pv → ValOk tbl pv expected ∧ EnvPreserved env env' e)

private theorem expSound_val {tbl expected env env' e pv}
    (hv : ValOk tbl pv expected) (hp : EnvPreserved env env' e) :
    RawOutcome.val pv ≠ .typeErr ∧ ∀ pvr, RawOutcome.val pv = .val pvr → ValOk tbl pvr expected ∧ EnvPreserved env env' e :=
  ⟨RawOutcome.noConfusion, fun _ h => by injection h with h; subst h; exact ⟨hv, hp⟩⟩

private theorem evalBindExp_type_sound {tbl A expected e1 e2 e} (runSub : ExpRunner)
    (k : State.PVal → ExpRunner) {env st} (hcnt : ∀ i, countVar i e1 + countVar i e2 = countVar i e)
    (hsub : ExpSound tbl A env e1 (runSub env st))
    (hk : ∀ pv env1 st1, ValOk tbl pv A → EnvPreserved env env1 e1 → ExpSound tbl expected env1 e2 (k pv env1 st1)) :
    ExpSound tbl expected env e (evalBindExp runSub k env st) := by
  unfold evalBindExp ExpSound; dsimp only; unpack_exp h1 : runSub env st => res, env1, st1 at hsub
  cases res with
  | val pv =>
    obtain ⟨hva, hpa⟩ := hsub.2 pv rfl; have ihk := hk pv env1 st1 hva hpa
    exact ⟨ihk.1, fun pvr hpvr => let ⟨hvr, hpb⟩ := ihk.2 pvr hpvr; ⟨hvr, envPreserved_seq hcnt hpa hpb⟩⟩
  | typeErr => exact absurd rfl hsub.1
  | noArm | outOfWork | fuelExhausted => no_typeErr_no_val

private inductive ValListOk (tbl : TyTable) : List State.PVal → List Ty → Prop where
  | nil : ValListOk tbl [] []
  | cons {v T vs Ts} : ValOk tbl v T → ValListOk tbl vs Ts → ValListOk tbl (v :: vs) (T :: Ts)

private def FnSound (tbl : TyTable) (retTy : Ty) (out : RawOutcome × EvalState) : Prop :=
  out.1 ≠ .typeErr ∧ (∀ pv, out.1 = .val pv → ValOk tbl pv retTy)

private theorem fnSound_val {tbl retTy pv st} (hv : ValOk tbl pv retTy) : FnSound tbl retTy (.val pv, st) :=
  ⟨RawOutcome.noConfusion, fun _ h => by injection h with h; subst h; exact hv⟩
private theorem liftFn_type_sound {tbl expected env0 env e} {g : FnCont} {st}
    (hpres : EnvPreserved env0 env e) (hg : FnSound tbl expected (g st)) :
    ExpSound tbl expected env0 e (liftFn g env st) := ⟨hg.1, fun pv hpv => ⟨hg.2 pv hpv, hpres⟩⟩
private theorem dropEnv_type_sound {tbl expected env e} {f : ExpRunner} {st}
    (hf : ExpSound tbl expected env e (f env st)) : FnSound tbl expected (dropEnv f env st) :=
  ⟨hf.1, fun pv hpv => (hf.2 pv hpv).1⟩

private theorem evalUnaryStep_type_sound {tbl D A expected sub e} (runSub : ExpRunner)
    (post : State.PVal → FnCont) {env st}
    (hc : ∀ i, countVar i sub = countVar i e) (ih : ExpSound tbl A env sub (runSub env st))
    (hpost : ∀ pv s2, ValOk tbl pv A → FnSound tbl expected (post pv s2)) :
    ExpSound tbl expected env e (evalUnaryStep D runSub post env st) :=
  evalBindExp_type_sound (e2 := .one) runSub _ (fun i => by simp [countVar, hc i]) ih fun pv env1 st1 hva _ => by
    cases chargeWork D 1 st1 with
    | none => no_typeErr_no_val | some st2 => exact liftFn_type_sound (EnvPreserved.refl env1 .one) (hpost pv st2 hva)

private theorem evalBinStep_type_sound {tbl D order ctx a b e A B expected runA runB post env st}
    (hcnt : ∀ i, countVar i a + countVar i b = countVar i e) (henv : EnvExpOk tbl ctx env e)
    (ha : ∀ e0 s0, EnvExpOk tbl ctx e0 a → ExpSound tbl A e0 a (runA e0 s0))
    (hb : ∀ e0 s0, EnvExpOk tbl ctx e0 b → ExpSound tbl B e0 b (runB e0 s0))
    (hpost : ∀ pva pvb s3, ValOk tbl pva A → ValOk tbl pvb B → FnSound tbl expected (post pva pvb s3)) :
    ExpSound tbl expected env e (evalBinStep D order runA runB post env st) := by
  have hlr : ∀ {x y X Y} {rX rY : ExpRunner} {p : State.PVal → State.PVal → FnCont},
      (∀ i, countVar i x + countVar i y = countVar i e) →
      (∀ e0 s0, EnvExpOk tbl ctx e0 x → ExpSound tbl X e0 x (rX e0 s0)) →
      (∀ e0 s0, EnvExpOk tbl ctx e0 y → ExpSound tbl Y e0 y (rY e0 s0)) →
      (∀ vx vy s3, ValOk tbl vx X → ValOk tbl vy Y → FnSound tbl expected (p vx vy s3)) →
      ExpSound tbl expected env e (evalBinStep D .leftToRight rX rY p env st) := by
    intro x y X Y rX rY p hc hx hy hp
    obtain ⟨henvX, hnextY⟩ := envExpOk_split hc henv
    exact evalBindExp_type_sound rX _ hc (hx env st henvX) fun vx env1 st1 hvx hpx =>
      evalUnaryStep_type_sound rY (p vx) (fun _ => rfl) (hy env1 st1 (hnextY hpx)) (fun vy s3 => hp vx vy s3 hvx)
  cases order with
  | leftToRight => exact hlr hcnt ha hb hpost
  | rightToLeft =>
    rw [evalBinStep_rightToLeft]
    exact hlr (fun i => by have := hcnt i; omega) hb ha (fun pvb pva s3 hvb hva => hpost pva pvb s3 hva hvb)

private theorem opr_res_valOk {tbl : TyTable} {op : Op} {expected : Ty}
    (hresOk : (if op.isCmp then
      match shapeForm tbl expected with
      | some (.sum l r) => (shapeForm tbl l == some .top) && (shapeForm tbl r == some .top)
      | _ => false
    else shapeForm tbl expected == some .u64) = true)
    (x y : UInt64) : ValOk tbl (opValToPVal (op.apply x y)) expected := by
  refine ⟨?_, keptClosed_opValToPVal _⟩; rw [toVal_opValToPVal]
  rcases Op.apply_shape op x y with ⟨hcmp, bval, hbval⟩ | ⟨hncmp, nval, hnval⟩
  · rw [hbval]; simp only [hcmp, ↓reduceIte] at hresOk; elim_shape hs, A, B in hresOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hresOk; exact hasTy_ofBool tbl bval hs hresOk.1 hresOk.2
  · rw [hnval]; simp only [hncmp, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hresOk; exact hresOk

private theorem evalNonTailInvoke_type_sound {α tbl D expected} {x : α} {run : α → FnCont} {st}
    (hrun : ∀ stC, stC.constFuel = D → FnSound tbl expected (run x stC)) :
    FnSound tbl expected (evalNonTailInvoke D (some x) run st) := by
  unfold evalNonTailInvoke; cases hcw : chargeWork D 1 st with
  | none => no_typeErr_no_val
  | some st1 => exact hrun (pushFrame st1) ((chargeWork_step hcw).2.2 (by decide))

private theorem evalInvoke_call_type_sound {α tbl D isTail expected} {x : α} {run : α → FnCont} {st}
    (hrun : ∀ stC, FnSound tbl expected (run x stC)) :
    FnSound tbl expected (evalInvoke false D isTail (some x) run st) := by
  unfold evalInvoke; cases isTail
  · exact evalNonTailInvoke_type_sound fun stC _ => hrun stC
  · exact hrun st

private theorem evalInvoke_const_type_sound {α tbl D c cb isTail expected} {x : α} {run : α → FnCont} {st}
    (hcb : cb ≤ D) (hc_lt : c < cb) (htail_cf : isTail = true → cb ≤ st.constFuel)
    (hrun : ∀ stC, c ≤ stC.constFuel → FnSound tbl expected (run x stC)) :
    FnSound tbl expected (evalInvoke true D isTail (some x) run st) := by
  unfold evalInvoke; cases isTail
  · exact evalNonTailInvoke_type_sound fun _ hcf => hrun _ (by omega)
  · simp only [↓reduceIte, Bool.true_and]; have := htail_cf rfl
    simp only [beq_eq_false_iff_ne.mpr (by omega : st.constFuel ≠ 0), Bool.false_eq_true, ↓reduceIte]
    exact hrun _ (by dsimp only; omega)

private theorem evalFnPopStep_type_sound {tbl D T restTys retTy todo k st}
    (htodo : ValListOk tbl todo (T :: restTys))
    (hk : ∀ pv rest st1, ValOk tbl pv T → ValListOk tbl rest restTys →
      st1.constFuel = D → FnSound tbl retTy (k pv rest st1)) :
    FnSound tbl retTy (evalFnPopStep D todo k st) := by
  cases htodo with
  | cons hv hrest =>
    rename_i pv rest; unfold evalFnPopStep; dsimp only; cases hcw : chargeWork D 1 st with
    | none => no_typeErr_no_val | some st1 => exact hk pv rest st1 hv hrest ((chargeWork_step hcw).2.2 (by decide))

private theorem evalCellReadStep_type_sound {tbl skip cfg D orig retTy k st1}
    (hk : ∀ st2, FnSound tbl retTy (k st2)) :
    FnSound tbl retTy (evalCellReadStep skip cfg D orig k st1) := by
  unfold evalCellReadStep; cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]; charge_ts chargeCellRead cfg D orig st1 => st2; exact hk st2
  · exact hk st1

private theorem valOk_elim_top {tbl pv T} (hs : shapeForm tbl T = some .top) (hv : ValOk tbl pv T) : pv = .one := by
  have hsh := hasTy_shape_eq hv.1; cases pv with
  | one => rfl | num _ => rw [hs] at hsh; nomatch hsh
  | tup _ _ _ | inj _ _ _ => obtain ⟨_, _, h, _⟩ := hsh; rw [hs] at h; nomatch h

private theorem valOk_elim_and {tbl pv T A B} (hs : shapeForm tbl T = some (.and A B)) (hv : ValOk tbl pv T) :
    ∃ orig a b, pv = .tup orig a b ∧ ValOk tbl a A ∧ ValOk tbl b B := by
  have hsh := hasTy_shape_eq hv.1; cases pv with
  | one | num _ => rw [hs] at hsh; nomatch hsh
  | inj _ _ _ => obtain ⟨_, _, h, _⟩ := hsh; rw [hs] at h; nomatch h
  | tup orig a b =>
    obtain ⟨_, _, hs', haT, hbT⟩ := hsh; rw [hs] at hs'
    injection hs' with hp; injection hp with hA hB; subst hA hB
    obtain ⟨hka, hkb⟩ := keptClosed_tup_parts hv.2; exact ⟨orig, a, b, rfl, ⟨haT, hka⟩, ⟨hbT, hkb⟩⟩

private theorem valOk_elim_sum {tbl pv T A B} (hs : shapeForm tbl T = some (.sum A B)) (hv : ValOk tbl pv T) :
    ∃ orig side inner, pv = .inj orig side inner ∧ ValOk tbl inner (if side then B else A) := by
  have hsh := hasTy_shape_eq hv.1; cases pv with
  | one | num _ => rw [hs] at hsh; nomatch hsh
  | tup _ _ _ => obtain ⟨_, _, h, _⟩ := hsh; rw [hs] at h; nomatch h
  | inj orig side inner =>
    obtain ⟨_, _, hs', hin⟩ := hsh; rw [hs] at hs'
    injection hs' with hp; injection hp with hA hB; subst hA hB
    exact ⟨orig, side, inner, rfl, hin, keptClosed_inj_inner hv.2⟩

private theorem checkExp_call_inv {tbl defs cb ctx f arg expected}
    (hdefs : checkDefs tbl defs = true) (hchk : checkExp tbl defs cb ctx (.call f arg) expected = true) :
    ∃ df argTy, lookupCall defs f = some df ∧ tyEq tbl df.ret expected = true ∧
      checkExp tbl defs cb ctx arg argTy = true ∧ checkFn tbl defs defs.size [] [argTy] df.ret df.tree = true := by
  simp only [checkExp] at hchk; cases hdf : defs[f]? with
  | none => simp [hdf] at hchk
  | some df =>
    simp only [hdf] at hchk; cases hargTy : df.arg with
    | none => simp [hargTy] at hchk
    | some argTy =>
      simp only [hargTy, Bool.and_eq_true] at hchk
      obtain ⟨hf_lt, hdf_eq⟩ := Array.getElem?_eq_some_iff.mp hdf
      have hd : checkDefAt tbl defs f df = true := hdf_eq ▸ (checkDefs_iff tbl defs).mp hdefs f hf_lt
      exact ⟨df, argTy, by simp [lookupCall, hdf, hargTy], hchk.1, hchk.2, by simpa [checkDefAt, hargTy] using hd⟩

private theorem checkExp_const_inv {tbl defs cb ctx c expected}
    (hdefs : checkDefs tbl defs = true) (hchk : checkExp tbl defs cb ctx (.const c) expected = true) :
    ∃ dc ec, c < cb ∧ lookupConst defs c = some (dc, ec) ∧ tyEq tbl dc.ret expected = true ∧
      checkExp tbl defs c [] ec dc.ret = true := by
  simp only [checkExp, Bool.and_eq_true, decide_eq_true_eq] at hchk; obtain ⟨hc_lt_cb, hchk_dc⟩ := hchk
  cases hdc : defs[c]? with
  | none => simp [hdc] at hchk_dc
  | some dc =>
    rcases dc with ⟨arg, ret, tree⟩; simp only [hdc] at hchk_dc
    obtain ⟨hc_lt, hdc_eq⟩ := Array.getElem?_eq_some_iff.mp hdc
    have hdc_def := hdc_eq ▸ (checkDefs_iff tbl defs).mp hdefs c hc_lt
    cases arg with
    | some _ => simp at hchk_dc
    | none =>
      simp only [checkDefAt] at hdc_def; cases tree with
      | body ec =>
        simp only at hchk_dc hdc_def
        exact ⟨{ arg := none, ret := ret, tree := .body ec }, ec, hc_lt_cb, by simp [lookupConst, hdc], hchk_dc, hdc_def⟩
      | _ => simp at hdc_def

mutual

/-- Structural type safety (`res ≠ .typeErr` and `ValOk` preservation) for `evalExpAux`. -/
theorem evalExpAux_type_sound (tbl : TyTable) (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (hdefs : checkDefs tbl defs = true) :
    ∀ (fuel constBound : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
      (isTail : Bool) (e : Exp) (expected : Ty) (st : EvalState),
      constBound ≤ defs.size → (isTail = true → constBound ≤ st.constFuel) →
      checkExp tbl defs constBound ctx e expected = true → EnvExpOk tbl ctx env e →
      let (res, env', _) := evalExpAux cfg order defs fuel env isTail e st
      res ≠ .typeErr ∧ (∀ pv, res = .val pv → ValOk tbl pv expected ∧ EnvPreserved env env' e)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by no_typeErr_no_val
  | fuel + 1, cb, ctx, env, isTail, e, expected, st, hcb, htail_cf, hchk, henv => by
    cases e with
    | one =>
      simp only [checkExp, beq_iff_eq] at hchk; simp only [evalExpAux]
      exact expSound_val ⟨hchk, trivial⟩ (EnvPreserved.refl env .one)
    | num n =>
      simp only [checkExp, beq_iff_eq] at hchk; dsimp only [evalExpAux]
      charge_ts chargeWork defs.size 1 st => st'; exact expSound_val ⟨hchk, trivial⟩ (EnvPreserved.refl env (.num n))
    | var i =>
      simp only [checkExp] at hchk; cases hci : ctx[i]? with
      | none => simp [hci] at hchk
      | some pair =>
        rcases pair with ⟨varTy, u⟩; simp only [hci] at hchk
        obtain ⟨_, hct_eq⟩ := List.getElem?_eq_some_iff.mp hci
        have hi : i < env.length := by have := henv.1; omega
        obtain ⟨huse, hvalOk, hnev, honce⟩ := henv.2 i hi; simp only [hct_eq] at huse hvalOk hnev honce
        have hvalExp := valOk_of_tyEq tbl hchk hvalOk
        have hset : ∀ u0, (env[i]'hi).use = u0 → ExpSound tbl expected env (.var i)
            (.val (env[i]'hi).val, env.set i { val := (env[i]'hi).val, use := u0, used := true }, st) :=
          fun u0 hu0 => expSound_val hvalExp ⟨by simp, fun j hj => by
            by_cases hji : j = i; (subst hji; simp [countVar, hu0]); (rw [List.getElem_set_ne (Ne.symm hji)]; exact ⟨rfl, rfl, fun _ => rfl⟩)⟩
        rw [evalExpAux_var_eq]; simp only [evalVarStep, List.getElem?_eq_getElem hi, huse]
        cases u with
        | never => exfalso; have := hnev rfl; simp [countVar] at this
        | once =>
          have hc1 := honce rfl; simp only [countVar, beq_self_eq_true, ↓reduceIte] at hc1
          cases hused : (env[i]'hi).used
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hset .once huse
          · rw [hused] at hc1; simp at hc1
        | many =>
          cases hused : (env[i]'hi).used
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hset .many huse
          · simp only [↓reduceIte]; charge_ts chargeWork defs.size 1 st => st'
            exact expSound_val hvalExp (EnvPreserved.refl env (.var i))
    | inj side sub =>
      simp only [checkExp] at hchk; elim_shape hs, A, B in hchk
      exact evalUnaryStep_type_sound (sub := sub) (evalExpAux cfg order defs fuel · false sub ·) (injPost side) (fun _ => rfl)
        (evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx env false sub (if side then B else A) st hcb (fun h => nomatch h) hchk ⟨henv.1, henv.2⟩)
        fun pv s2 hv => fnSound_val (pv := (allocInj side pv s2).1) (st := (allocInj side pv s2).2)
          ⟨by rw [toVal_allocInj]; cases side <;> exact ⟨A, B, hs, hv.1⟩, keptClosed_allocInj side s2 hv.2⟩
    | tup a b =>
      simp only [checkExp] at hchk; elim_shape hs, A, B in hchk
      simp only [Bool.and_eq_true] at hchk; rw [evalExpAux_tup_eq]
      exact evalBinStep_type_sound (fun _ => rfl) henv
        (fun e0 s0 => evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx e0 false a A s0 hcb (fun h => nomatch h) hchk.1)
        (fun e0 s0 => evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx e0 false b B s0 hcb (fun h => nomatch h) hchk.2)
        fun pva pvb _ hva hvb => fnSound_val ⟨⟨A, B, hs, hva.1, hvb.1⟩, ⟨hva.2, hvb.2⟩⟩
    | opr op a b =>
      simp only [checkExp, Bool.and_eq_true] at hchk; obtain ⟨⟨hresOk, hchkA⟩, hchkB⟩ := hchk; rw [evalExpAux_opr_eq]
      exact evalBinStep_type_sound (fun _ => rfl) henv
        (fun e0 s0 => evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx e0 false a .u64 s0 hcb (fun h => nomatch h) hchkA)
        (fun e0 s0 => evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx e0 false b .u64 s0 hcb (fun h => nomatch h) hchkB)
        fun pva pvb _ hva hvb => by
          obtain ⟨xa, rfl⟩ := pval_u64_is_num hva.1; obtain ⟨xb, rfl⟩ := pval_u64_is_num hvb.1
          exact fnSound_val (opr_res_valOk hresOk xa xb)
    | call f arg =>
      obtain ⟨df, argTy, hlk, hretEq, hchkArg, hdf_chk⟩ := checkExp_call_inv hdefs hchk; rw [evalExpAux_call_eq, hlk]
      exact evalBindExp_type_sound (e1 := arg) (e2 := .one) (evalExpAux cfg order defs fuel · false arg ·) _ (fun _ => rfl)
        (evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx env false arg argTy st hcb (fun h => nomatch h) hchkArg ⟨henv.1, henv.2⟩)
        fun pv env1 _ hvpv _ => liftFn_type_sound (EnvPreserved.refl env1 .one) <|
          evalInvoke_call_type_sound fun stC =>
            let ihf := evalFnAux_type_sound tbl cfg order defs hdefs fuel defs.size [] [] [pv] [argTy]
              df.ret df.tree stC (Nat.le_refl _) (fun h => nomatch h) hdf_chk envFreshOk_nil (.cons hvpv .nil)
            ⟨ihf.1, fun pvr hpvr => valOk_of_tyEq tbl hretEq (ihf.2 pvr hpvr)⟩
    | const c =>
      obtain ⟨dc, ec, hc_lt_cb, hlk, hretEq, hdc_def⟩ := checkExp_const_inv hdefs hchk; rw [evalExpAux_const_eq, hlk]
      exact liftFn_type_sound (EnvPreserved.refl env (.const c)) <|
        evalInvoke_const_type_sound hcb hc_lt_cb htail_cf fun stC hcf_c => by
          dsimp only
          have ihe := dropEnv_type_sound (f := fun e0 s0 => evalExpAux cfg order defs fuel e0 true ec s0)
            (evalExpAux_type_sound tbl cfg order defs hdefs fuel c [] [] true ec dc.ret stC (by omega) (fun _ => hcf_c) hdc_def envExpOk_nil)
          exact ⟨ihe.1, fun pvr hpvr => valOk_of_tyEq tbl hretEq (ihe.2 pvr hpvr)⟩

/-- Structural type safety (`res ≠ .typeErr` and `ValOk` preservation) for `evalFnAux`. -/
theorem evalFnAux_type_sound (tbl : TyTable) (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (hdefs : checkDefs tbl defs = true) :
    ∀ (fuel constBound : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
      (todo : List State.PVal) (todoTys : List Ty) (retTy : Ty) (fn : Fn) (st : EvalState),
      constBound ≤ defs.size → (todo = [] → constBound ≤ st.constFuel) →
      checkFn tbl defs constBound ctx todoTys retTy fn = true → EnvFreshOk tbl ctx env → ValListOk tbl todo todoTys →
      let (res, _) := evalFnAux cfg order defs fuel env todo fn st
      res ≠ .typeErr ∧ (∀ pv, res = .val pv → ValOk tbl pv retTy)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by no_typeErr_no_val
  | fuel + 1, cb, ctx, env, todo, todoTys, retTy, fn, st, hcb, hcf_empty, hchk, henv, htodo => by
    cases fn with
    | body e =>
      simp only [checkFn, Bool.and_eq_true] at hchk; obtain ⟨⟨hemp, hchkE⟩, hlin⟩ := hchk
      cases htodo with
      | cons _ _ => simp at hemp
      | nil =>
        exact dropEnv_type_sound (f := fun e0 s0 => evalExpAux cfg order defs fuel e0 true e s0)
          (evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
            true e retTy st hcb (fun _ => hcf_empty rfl) hchkE (envExpOk_of_fresh tbl henv hlin))
    | lam use body =>
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn] at hchk
      exact evalFnPopStep_type_sound htodo fun pv rest st1 hv hrest hcf1 =>
        evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ((T, use) :: ctx)
          ({ val := pv, use := use, used := false } :: env) rest restTys retTy body st1 hcb (fun _ => hcf1 ▸ hcb) hchk
          ⟨by simp [henv.1], fun i hi => by
            cases i with | zero => exact ⟨rfl, rfl, hv⟩ | succ j => exact henv.2 j (by simp at hi; omega)⟩ hrest
    | uni body =>
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn, Bool.and_eq_true, beq_iff_eq] at hchk
      refine evalFnPopStep_type_sound htodo fun pv rest st1 hv hrest hcf1 => ?_
      obtain rfl := valOk_elim_top hchk.1 hv
      exact evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env rest restTys
        retTy body st1 hcb (fun _ => hcf1 ▸ hcb) hchk.2 henv hrest
    | get body =>
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn] at hchk; elim_shape hs, A, B in hchk
      refine evalFnPopStep_type_sound htodo fun pv rest _ hv hrest _ => ?_
      obtain ⟨orig, a, b, rfl, hva, hvb⟩ := valOk_elim_and hs hv; dsimp only
      exact evalCellReadStep_type_sound (skip := false) (cfg := cfg) (D := defs.size) (orig := orig) fun st2 =>
        evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
          (a :: b :: rest) (A :: B :: restTys) retTy body st2 hcb (fun h => nomatch h) hchk henv (.cons hva (.cons hvb hrest))
    | mat l r =>
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn] at hchk; elim_shape hs, A, B in hchk
      simp only [Bool.and_eq_true] at hchk; obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
      refine evalFnPopStep_type_sound htodo fun pv rest _ hv hrest _ => ?_
      obtain ⟨_, side, inner, rfl, hv_in⟩ := valOk_elim_sum hs hv; dsimp only
      cases harm : (if side then r else l) with
      | none => no_typeErr_no_val
      | some armFn =>
        exact evalCellReadStep_type_sound fun st2 =>
          evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
            (inner :: rest) ((if side then B else A) :: restTys) retTy armFn st2 hcb (fun h => nomatch h)
            (opt_arm_prop (P := fun s f => checkFn tbl defs cb ctx ((if s then B else A) :: restTys) retTy f) hchkL hchkR harm)
            henv (.cons hv_in hrest)

end

/-- Unified Progress & Preservation for `evalWith` (arbitrary `FarConfig`, `EvalOrder`, and
`State.PVal.KeptClosed` input). -/
theorem evalWith_type_sound (tbl : TyTable) (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) {argTy : Ty} (pv : State.PVal) (w : Nat)
    (hdefs : checkDefs tbl defs = true) (hd : checkDef tbl defs d = true)
    (harg : d.arg = some argTy) (hpv : ValOk tbl pv argTy) :
    (evalWith cfg order defs d pv w).outcome ≠ .typeErr ∧
      (∀ v' left, (evalWith cfg order defs d pv w).outcome = .done v' left → HasTy tbl v' d.ret) ∧
      (∀ pv', (evalWith cfg order defs d pv w).pval = some pv' → ValOk tbl pv' d.ret) := by
  obtain ⟨hne_fuel, _⟩ := evalDefRaw_fuel_irrel cfg order defs d (some pv) w (initialFuel defs d.tree w) (Nat.le_refl _)
  have hchkFn : checkFn tbl defs defs.size [] [argTy] d.ret d.tree = true := by simpa [checkDef, checkDefAt, harg] using hd
  have hts := evalFnAux_type_sound tbl cfg order defs hdefs (initialFuel defs d.tree w)
    defs.size [] [] [pv] [argTy] d.ret d.tree (EvalState.init defs.size w)
    (Nat.le_refl _) (fun h => nomatch h) hchkFn envFreshOk_nil (.cons hpv .nil)
  unfold evalDefRaw at hne_fuel; simp only [harg] at hne_fuel
  rcases hrun : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree (EvalState.init defs.size w) with ⟨raw, stF⟩
  simp only [hrun] at hts hne_fuel; rw [evalWith_of_arg_some cfg order defs d argTy harg pv w hrun]
  cases raw with
  | val pvr =>
    have hvr := hts.2 pvr rfl; simp only [RawOutcome.toStepOutcome]
    exact ⟨StepOutcome.noConfusion, fun _ _ hd_eq => by injection hd_eq with hv_eq _; exact hv_eq ▸ hvr.1,
      fun _ hp_eq => by injection hp_eq with hp_eq; exact hp_eq ▸ hvr⟩
  | noArm | outOfWork => simp [RawOutcome.toStepOutcome]
  | typeErr => exact absurd rfl hts.1 | fuelExhausted => exact absurd rfl hne_fuel

/-- **Crown Jewel #1a (`typed_never_typeErr`)**:
A well-typed `Def` applied to a well-typed `Val` NEVER returns `.typeErr`. -/
theorem typed_never_typeErr (tbl : TyTable) (defs : Array Def) (d : Def) {argTy : Ty} (v : Val) (w : Nat)
    (hdefs : checkDefs tbl defs = true) (hd : checkDef tbl defs d = true)
    (harg : d.arg = some argTy) (hv : HasTy tbl v argTy) : (eval defs d v w).outcome ≠ .typeErr :=
  (evalWith_type_sound tbl FarConfig.default .leftToRight defs d _ w hdefs hd harg
    ⟨by simpa using hv, State.PVal.keptClosed_ofKept v⟩).1

/-- **Crown Jewel #1b (`preservation`)**:
Whenever a well-typed `Def` applied to a well-typed `Val` returns `.done v' left`,
`HasTy tbl v' d.ret` holds. -/
theorem preservation (tbl : TyTable) (defs : Array Def) (d : Def) {argTy : Ty} (v : Val) (w : Nat) {v' : Val} {left : Nat}
    (hdefs : checkDefs tbl defs = true) (hd : checkDef tbl defs d = true)
    (harg : d.arg = some argTy) (hv : HasTy tbl v argTy) (hdone : (eval defs d v w).outcome = .done v' left) :
    HasTy tbl v' d.ret :=
  (evalWith_type_sound tbl FarConfig.default .leftToRight defs d _ w hdefs hd harg
    ⟨by simpa using hv, State.PVal.keptClosed_ofKept v⟩).2.1 v' left hdone

/-! ### Mutation-Sensitivity & Inhabitedness Witnesses (`#tooth`) -/

/-- Witness 1: `.typeErr` IS inhabited on ill-typed ASTs (adding `$` and `1`), while `checkDef`
rejects the AST (`false`), confirming `typed_never_typeErr` is non-vacuous. -/
def illTypedAddDef : Def :=
  { arg := some .top, ret := .u64, tree := .uni (.body (.opr .add .one (.num 1))) }

theorem illTyped_rejected_and_returns_typeErr :
    checkDef #[] #[] illTypedAddDef = false ∧
      (eval #[] illTypedAddDef .one 100).outcome = .typeErr := by decide +kernel

/-- Witness 2: Partial `Fn.mat` (`λ{ -: $ }`) passes `checkDef = true` (`SPEC.md` §6 allows
omitting one arm), succeeds on `-$`, and returns `.noArm` (NOT `.typeErr`) on `+$`. -/
def partialMatDef : Def :=
  { arg := some (.sum .top .top), ret := .top, tree := .mat (some (.uni (.body .one))) none }

theorem missingArm_returns_noArm :
    checkDef #[] #[] partialMatDef = true ∧
      (eval #[] partialMatDef (.inj false .one) 100).outcome = .done .one 98 ∧
      (eval #[] partialMatDef (.inj true .one) 100).outcome = .noArm := by decide +kernel

/-! ## Section 4: Linear Handle Conservation (`linear_use_conserved`) -/

/-- Parameterized additive resource valuation on `Val` leaves (`UInt64 → Nat`). -/
def valMass (weight : UInt64 → Nat) : Val → Nat
  | .one => 0
  | .num n => weight n
  | .inj _ a => valMass weight a
  | .tup a b => valMass weight a + valMass weight b

/-- Canonical resource mass counting every scalar handle (`UInt64`) with weight `1`. -/
def linearMass (v : Val) : Nat := valMass (fun _ => 1) v

@[simp] theorem linearMass_one : linearMass .one = 0 := rfl
@[simp] theorem linearMass_num (n : UInt64) : linearMass (.num n) = 1 := rfl
@[simp] theorem linearMass_inj (s : Bool) (a : Val) : linearMass (.inj s a) = linearMass a := rfl
@[simp] theorem linearMass_tup (a b : Val) : linearMass (.tup a b) = linearMass a + linearMass b := rfl

/-- Syntactic predicate for a pure linear handle expression: rearranges bound variables, `$`,
signs, pairs, and calls to pure linear definitions without minting/destroying raw `U64` literals. -/
def IsPureLinearExp : Exp → Bool
  | .var _ | .one => true
  | .inj _ e | .call _ e => IsPureLinearExp e
  | .tup a b => IsPureLinearExp a && IsPureLinearExp b
  | .num _ | .opr _ _ _ | .const _ => false

/-- Syntactic predicate for a `λ+`-free, `λ-`-free pure linear `Fn` tree (`Use.once` only). -/
def IsPureLinearFn : Fn → Bool
  | .body e => IsPureLinearExp e
  | .lam .once b | .uni b | .get b => IsPureLinearFn b
  | .lam _ _ => false
  | .mat l r =>
    (match l with | some fl => IsPureLinearFn fl | none => true) &&
    (match r with | some fr => IsPureLinearFn fr | none => true)

/-- A 1-argument `Def` whose `Fn` tree is `λ+`-free, `λ-`-free, and pure linear. -/
def IsPureLinearDef (d : Def) : Bool := d.arg.isSome && IsPureLinearFn d.tree

/-- All definitions in `defs` are pure linear. -/
def IsPureLinearDefs (defs : Array Def) : Bool :=
  (List.range defs.size).all fun i => match defs[i]? with | some d => IsPureLinearDef d | none => true

private def weightedEnvMass (w : UInt64 → Nat) (e : Exp) (base : Nat) : List EnvEntry → Nat
  | [] => 0
  | entry :: rest => countVar base e * valMass w entry.val.toVal + weightedEnvMass w e (base + 1) rest

private def listMass (w : UInt64 → Nat) : List State.PVal → Nat
  | [] => 0
  | pv :: rest => valMass w pv.toVal + listMass w rest

private def envTotalMass (w : UInt64 → Nat) : List EnvEntry → Nat
  | [] => 0
  | entry :: rest => valMass w entry.val.toVal + envTotalMass w rest

private theorem weightedEnvMass_val_preserved (w : UInt64 → Nat) (e : Exp) :
    ∀ (base : Nat) (env1 env2 : List EnvEntry),
      env1.map EnvEntry.val = env2.map EnvEntry.val →
      weightedEnvMass w e base env1 = weightedEnvMass w e base env2
  | _, [], [], _ => rfl
  | _, [], _ :: _, h | _, _ :: _, [], h => nomatch h
  | base, _ :: xs, _ :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [weightedEnvMass, h.1, weightedEnvMass_val_preserved w e (base + 1) xs ys h.2]

private theorem map_val_set :
    ∀ (env : List EnvEntry) (i : Nat) (entry eNew : EnvEntry),
      env[i]? = some entry → eNew.val = entry.val →
      (env.set i eNew).map EnvEntry.val = env.map EnvEntry.val
  | [], _, _, _, h, _ => nomatch h
  | _ :: _, 0, _, _, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [List.set, hv]
  | _ :: xs, i + 1, entry, eNew, h, hv => by
    simp only [List.getElem?_cons_succ] at h; simp [List.set, map_val_set xs i entry eNew h hv]

private theorem weightedEnvMass_eq_zero (w : UInt64 → Nat) {e : Exp} :
    ∀ (base : Nat) (env : List EnvEntry), (∀ j ≥ base, countVar j e = 0) → weightedEnvMass w e base env = 0
  | _, [], _ => rfl
  | base, _ :: rest, hz => by
    simp [weightedEnvMass, hz base (Nat.le_refl _),
      weightedEnvMass_eq_zero w (base + 1) rest fun j hj => hz j (by omega)]

private theorem weightedEnvMass_var_some (w : UInt64 → Nat) :
    ∀ (base i : Nat) (env : List EnvEntry) (entry : EnvEntry),
      env[i]? = some entry → weightedEnvMass w (.var (base + i)) base env = valMass w entry.val.toVal
  | _, _, [], _, h => nomatch h
  | base, 0, _ :: rest, entry, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    have hz := weightedEnvMass_eq_zero w (e := .var base) (base + 1) rest
      fun j hj => by simp [countVar, show base ≠ j from by omega]
    simp [weightedEnvMass, countVar, hz]
  | base, i + 1, _ :: rest, entry, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [weightedEnvMass, countVar, show base + (i + 1) = (base + 1) + i from by omega,
      show base + 1 + i ≠ base from by omega, weightedEnvMass_var_some w (base + 1) i rest entry h]

private theorem weightedEnvMass_congr {w : UInt64 → Nat} {e1 e2 : Exp}
    (hc : ∀ i, countVar i e1 = countVar i e2) :
    ∀ (base : Nat) (env : List EnvEntry), weightedEnvMass w e1 base env = weightedEnvMass w e2 base env
  | _, [] => rfl
  | base, _ :: rest => by simp [weightedEnvMass, hc base, weightedEnvMass_congr hc (base + 1) rest]

private theorem weightedEnvMass_tup (w : UInt64 → Nat) (a b : Exp) :
    ∀ (base : Nat) (env : List EnvEntry),
      weightedEnvMass w (.tup a b) base env = weightedEnvMass w a base env + weightedEnvMass w b base env
  | _, [] => rfl
  | base, _ :: rest => by
    simp only [weightedEnvMass, countVar, Nat.add_mul, weightedEnvMass_tup w a b (base + 1) rest]; omega

private theorem weightedEnvMass_eq_total_of_all_once (w : UInt64 → Nat) (e : Exp) :
    ∀ (base : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry),
      env.length = ctx.length → (∀ p ∈ ctx, p.2 = .once) → checkLinearAux e base ctx = true →
      weightedEnvMass w e base env = envTotalMass w env
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hlen, _, _ | _, _ :: _, [], hlen, _, _ => nomatch hlen
  | base, (T, u) :: cRest, _ :: eRest, hlen, honce, hlin => by
    have hu : u = .once := honce (T, u) (.head _); subst hu
    simp only [checkLinearAux, Use.allows, Bool.and_eq_true, beq_iff_eq] at hlin
    simp [weightedEnvMass, envTotalMass, hlin.1,
      weightedEnvMass_eq_total_of_all_once w e (base + 1) cRest eRest
        (by simp at hlen; exact hlen) (fun p hp => honce p (.tail _ hp)) hlin.2]

private theorem isPureLinearDefs_get {defs : Array Def} (h : IsPureLinearDefs defs = true)
    {i : Nat} (hi : i < defs.size) : IsPureLinearDef defs[i] = true := by
  unfold IsPureLinearDefs at h; rw [List.all_eq_true] at h
  simpa [Array.getElem?_eq_getElem hi] using h i (List.mem_range.mpr hi)

private def ExpMassAt (w : UInt64 → Nat) (mTarget : Nat) (env : List EnvEntry)
    (out : RawOutcome × List EnvEntry × EvalState) : Prop :=
  ∀ pv, out.1 = .val pv → valMass w pv.toVal = mTarget ∧ out.2.1.map EnvEntry.val = env.map EnvEntry.val

private abbrev ExpMass (w : UInt64 → Nat) (e : Exp) (env : List EnvEntry) :=
  ExpMassAt w (weightedEnvMass w e 0 env) env

private theorem evalBindExp_mass {w : UInt64 → Nat} {mTarget : Nat} {e1 : Exp}
    (runSub : ExpRunner) (k : State.PVal → ExpRunner) {env st}
    (hsub : ExpMass w e1 env (runSub env st))
    (hk : ∀ pv env1 st1, valMass w pv.toVal = weightedEnvMass w e1 0 env →
      env1.map EnvEntry.val = env.map EnvEntry.val → ExpMassAt w mTarget env1 (k pv env1 st1)) :
    ExpMassAt w mTarget env (evalBindExp runSub k env st) := by
  unfold evalBindExp ExpMass ExpMassAt at *
  unpack_exp h1 : runSub env st => ra, env1, st1 at hsub
  cases ra with
  | val pv =>
    obtain ⟨hma, hvals1⟩ := hsub pv rfl
    exact fun pvr hpvr => let ⟨hmr, hvals2⟩ := hk pv env1 st1 hma hvals1 pvr hpvr; ⟨hmr, hvals2.trans hvals1⟩
  | _ => intro _ h; nomatch h

private theorem evalUnaryStep_mass {w : UInt64 → Nat} {D mTarget : Nat} {e1 : Exp}
    (runSub : ExpRunner) (post : State.PVal → FnCont) {env st}
    (hsub : ExpMass w e1 env (runSub env st))
    (hpost : ∀ pv s2 pvr, valMass w pv.toVal = weightedEnvMass w e1 0 env →
      (post pv s2).1 = .val pvr → valMass w pvr.toVal = mTarget) :
    ExpMassAt w mTarget env (evalUnaryStep D runSub post env st) :=
  evalBindExp_mass runSub _ hsub fun pv _ st1 hma _ => by
    cases chargeWork D 1 st1 with
    | none => intro _ h; nomatch h | some st2 => exact fun pvr hpvr => ⟨hpost pv st2 pvr hma hpvr, rfl⟩

private theorem evalBinStep_tup_mass {w D order a b runA runB env st}
    (ha : ∀ e0 s0, ExpMass w a e0 (runA e0 s0)) (hb : ∀ e0 s0, ExpMass w b e0 (runB e0 s0)) :
    ExpMass w (.tup a b) env (evalBinStep D order runA runB tupPost env st) := by
  have hlr : ∀ {x y : Exp} {rX rY : ExpRunner} {p : State.PVal → State.PVal → FnCont},
      (∀ e0 s0, ExpMass w x e0 (rX e0 s0)) → (∀ e0 s0, ExpMass w y e0 (rY e0 s0)) →
      (∀ vx vy s3 vt, (p vx vy s3).1 = .val vt → valMass w vt.toVal = valMass w vx.toVal + valMass w vy.toVal) →
      ExpMassAt w (weightedEnvMass w x 0 env + weightedEnvMass w y 0 env) env
        (evalBinStep D .leftToRight rX rY p env st) :=
    fun {_ y _ _ _} hx hy hp => evalBindExp_mass _ _ (hx env st) fun vx env1 st1 hmx hvals1 =>
      evalUnaryStep_mass _ _ (hy env1 st1) fun vy st3 vt hmy hpvt => by
        have := hp vx vy st3 vt hpvt; have := weightedEnvMass_val_preserved w y 0 env1 env hvals1; omega
  unfold ExpMass; rw [weightedEnvMass_tup]
  cases order with
  | leftToRight =>
    exact hlr ha hb fun _ _ _ _ hp => by dsimp only [tupPost, allocTup] at hp; injection hp with hp; subst hp; rfl
  | rightToLeft =>
    rw [evalBinStep_rightToLeft, Nat.add_comm]
    exact hlr hb ha fun _ _ _ _ hp => by
      dsimp only [tupPost, allocTup] at hp; injection hp with hp; subst hp; exact Nat.add_comm _ _

private theorem evalInvoke_call_mass {α} {w : UInt64 → Nat} {D mTarget : Nat} {isTail : Bool}
    {target? : Option α} {run : α → FnCont} {env1 : List EnvEntry} {st1 : EvalState}
    (hrun : ∀ x stC pvr, target? = some x → (run x stC).1 = .val pvr → valMass w pvr.toVal = mTarget) :
    ExpMassAt w mTarget env1 (liftFn (evalInvoke false D isTail target? run) env1 st1) := by
  unfold ExpMassAt; rw [liftFn_fst, liftFn_env]
  cases isTail <;> dsimp only [evalInvoke, evalNonTailInvoke]
  · cases chargeWork D 1 st1 with
    | none => intro _ h; nomatch h
    | some st2 => cases hlk : target? with
      | none => intro _ h; nomatch h | some x => exact fun pvr hpvr => ⟨hrun x (pushFrame st2) pvr hlk hpvr, rfl⟩
  · cases hlk : target? with
    | none => intro _ h; nomatch h | some x => exact fun pvr hpvr => ⟨hrun x st1 pvr hlk hpvr, rfl⟩

private theorem evalFnPopStep_mass {w D env} {T : Ty} {restTys : List Ty} {todo k st}
    (htodo_len : todo.length = (T :: restTys).length)
    (hk : ∀ pv rest st1, rest.length = restTys.length → ∀ pvr, (k pv rest st1).1 = .val pvr →
      valMass w pvr.toVal = envTotalMass w env + listMass w (pv :: rest)) :
    ∀ pvr, (evalFnPopStep D todo k st).1 = .val pvr →
      valMass w pvr.toVal = envTotalMass w env + listMass w todo := by
  cases todo with
  | nil => nomatch htodo_len
  | cons pv rest =>
    unfold evalFnPopStep; dsimp only; cases chargeWork D 1 st with
    | none => intro _ h; nomatch h | some st1 => exact hk pv rest st1 (by simp at htodo_len; exact htodo_len)

private theorem evalCellReadStep_mass {P : State.PVal → Prop} {skip cfg D orig k st1}
    (hk : ∀ st2 pvr, (k st2).1 = .val pvr → P pvr) :
    ∀ pvr, (evalCellReadStep skip cfg D orig k st1).1 = .val pvr → P pvr := by
  unfold evalCellReadStep; cases skip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases chargeCellRead cfg D orig st1 with | none => intro _ h; nomatch h | some st2 => exact hk st2
  · exact hk st1

mutual

/-- Structural mass conservation for `evalExpAux` on pure linear expressions. -/
theorem evalExpAux_mass_conserved (w : UInt64 → Nat) (tbl : TyTable) (cfg : FarConfig)
    (order : EvalOrder) (defs : Array Def)
    (hdefs_ty : checkDefs tbl defs = true) (hdefs_lin : IsPureLinearDefs defs = true) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      IsPureLinearExp e = true →
      let (res, env', _) := evalExpAux cfg order defs fuel env isTail e st
      ∀ pv, res = .val pv →
        valMass w pv.toVal = weightedEnvMass w e 0 env ∧ env'.map EnvEntry.val = env.map EnvEntry.val
  | 0, _, _, _, _, _ => fun _ h => nomatch h
  | fuel + 1, env, isTail, e, st, hlin => by
    cases e with
    | num _ | opr _ _ _ | const _ => simp [IsPureLinearExp] at hlin
    | one =>
      dsimp only [evalExpAux]; intro pv hpv; injection hpv with hpv; subst hpv
      exact ⟨(weightedEnvMass_eq_zero w 0 env fun _ _ => rfl).symm, rfl⟩
    | var i =>
      rw [evalExpAux_var_eq]; dsimp only [evalVarStep]; cases hget : env[i]? with
      | none => intro _ h; nomatch h
      | some entry =>
        have hw_var : weightedEnvMass w (.var i) 0 env = valMass w entry.val.toVal := by
          simpa using weightedEnvMass_var_some w 0 i env entry hget
        have hfresh : ∀ u0, ExpMass w (.var i) env
            (.val entry.val, env.set i { val := entry.val, use := u0, used := true }, st) :=
          fun _ pv hpv => by injection hpv with hpv; subst hpv; exact ⟨hw_var.symm, map_val_set env i entry _ hget rfl⟩
        dsimp only; cases entry.use with
        | never => intro _ h; nomatch h
        | once => cases entry.used; exact hfresh .once; exact fun _ h => nomatch h
        | many =>
          cases entry.used
          · exact hfresh .many
          · simp only [↓reduceIte]; cases chargeWork defs.size 1 st with
            | none => intro _ h; nomatch h
            | some _ => dsimp only; intro pv hpv; injection hpv with hpv; subst hpv; exact ⟨hw_var.symm, rfl⟩
    | inj side sub =>
      simp only [IsPureLinearExp] at hlin
      exact evalUnaryStep_mass (evalExpAux cfg order defs fuel · false sub ·) (injPost side)
        (evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin fuel env false sub st hlin)
        fun pv0 _ pv hm0 hpv => by
          dsimp only [injPost] at hpv; injection hpv with hpv; subst hpv
          rw [toVal_allocInj, valMass, hm0, weightedEnvMass_congr (e1 := .inj side sub) (e2 := sub) (fun _ => rfl)]
    | tup a b =>
      simp only [IsPureLinearExp, Bool.and_eq_true] at hlin; rw [evalExpAux_tup_eq]
      exact evalBinStep_tup_mass
        (fun e0 s0 => evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin fuel e0 false a s0 hlin.1)
        (fun e0 s0 => evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin fuel e0 false b s0 hlin.2)
    | call f arg =>
      simp only [IsPureLinearExp] at hlin; rw [evalExpAux_call_eq]
      refine evalBindExp_mass (evalExpAux cfg order defs fuel · false arg ·) _
        (evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin fuel env false arg st hlin)
        fun pv env1 st1 hma _ => evalInvoke_call_mass fun df stC pvr hlk hres => ?_
      rw [weightedEnvMass_congr (e1 := .call f arg) (e2 := arg) (fun _ => rfl), ← hma]
      obtain ⟨hdf, _, hsome⟩ := lookupCall_mem hlk; obtain ⟨hf_lt, hdf_eq⟩ := Array.getElem?_eq_some_iff.mp hdf
      have hdf_lin := hdf_eq ▸ isPureLinearDefs_get hdefs_lin hf_lt
      have hdf_chk := hdf_eq ▸ (checkDefs_iff tbl defs).mp hdefs_ty f hf_lt
      cases hargTy : df.arg with
      | none => simp [hargTy] at hsome
      | some argTy =>
        simp only [IsPureLinearDef, hargTy, Option.isSome_some, Bool.true_and] at hdf_lin
        simp only [checkDefAt, hargTy] at hdf_chk
        simpa [listMass, envTotalMass] using evalFnAux_mass_conserved w tbl cfg order defs
          hdefs_ty hdefs_lin fuel defs.size [] [] [pv] [argTy] df.ret df.tree stC hdf_lin hdf_chk rfl (fun _ h => nomatch h) rfl pvr hres

/-- Structural mass conservation for `evalFnAux` on `λ+`-free, `λ-`-free checked `Fn` trees. -/
theorem evalFnAux_mass_conserved (w : UInt64 → Nat) (tbl : TyTable) (cfg : FarConfig)
    (order : EvalOrder) (defs : Array Def)
    (hdefs_ty : checkDefs tbl defs = true) (hdefs_lin : IsPureLinearDefs defs = true) :
    ∀ (fuel cb : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
      (todo : List State.PVal) (todoTys : List Ty) (retTy : Ty) (fn : Fn) (st : EvalState),
      IsPureLinearFn fn = true → checkFn tbl defs cb ctx todoTys retTy fn = true →
      env.length = ctx.length → (∀ p ∈ ctx, p.2 = .once) → todo.length = todoTys.length →
      ∀ pvr, (evalFnAux cfg order defs fuel env todo fn st).1 = .val pvr →
        valMass w pvr.toVal = envTotalMass w env + listMass w todo
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | fuel + 1, cb, ctx, env, todo, todoTys, retTy, fn, st, hfn_lin, hchk, hlen, honce, htodo_len => by
    cases fn with
    | body e =>
      simp only [IsPureLinearFn] at hfn_lin; simp only [checkFn, Bool.and_eq_true] at hchk
      cases todoTys with
      | cons _ _ => simp at hchk
      | nil =>
        cases todo with
        | cons _ _ => nomatch htodo_len
        | nil =>
          simp only [evalFnAux, listMass, Nat.add_zero]; intro pvr hpvr
          have ihe := evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin fuel env true e st hfn_lin
          exact ((ihe pvr hpvr).1).trans (weightedEnvMass_eq_total_of_all_once w e 0 ctx env hlen honce hchk.2)
    | lam use body =>
      cases use with
      | never | many => simp [IsPureLinearFn] at hfn_lin
      | once =>
        pop_todo_ty todoTys => T, restTys by hchk
        refine evalFnPopStep_mass htodo_len fun pv rest st1 hrlen pvr hpvr => ?_
        have ih := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
          fuel cb ((T, .once) :: ctx) ({ val := pv, use := .once, used := false } :: env)
          rest restTys retTy body st1 hfn_lin hchk (by simp [hlen])
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; rfl; exact honce p hp') hrlen pvr hpvr
        simpa [envTotalMass, listMass, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
    | uni body =>
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn, Bool.and_eq_true] at hchk
      refine evalFnPopStep_mass htodo_len fun pv rest st1 hrlen => ?_
      cases pv with
      | one =>
        intro pvr hpvr; simpa [listMass, State.PVal.toVal, valMass] using
          evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
            fuel cb ctx env rest restTys retTy body st1 hfn_lin hchk.2 hlen honce hrlen pvr hpvr
      | _ => intro _ h; nomatch h
    | get body =>
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn] at hchk; elim_shape _hs, A, B in hchk
      refine evalFnPopStep_mass htodo_len fun pv rest _ hrlen => ?_
      cases pv with
      | tup orig a b =>
        dsimp only; exact evalCellReadStep_mass (skip := false) (cfg := cfg) (D := defs.size) (orig := orig) fun st2 pvr hpvr => by
          simpa [listMass, State.PVal.toVal, valMass, Nat.add_assoc] using
            evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
              fuel cb ctx env (a :: b :: rest) (A :: B :: restTys) retTy body st2 hfn_lin hchk hlen honce (by simp [hrlen]) pvr hpvr
      | _ => intro _ h; nomatch h
    | mat l r =>
      unfold IsPureLinearFn at hfn_lin; simp only [Bool.and_eq_true] at hfn_lin
      pop_todo_ty todoTys => T, restTys by hchk; simp only [checkFn] at hchk; elim_shape _hs, A, B in hchk
      simp only [Bool.and_eq_true] at hchk; obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
      refine evalFnPopStep_mass htodo_len fun pv rest _ hrlen => ?_
      cases pv with
      | inj _ side inner =>
        dsimp only; cases harm : (if side then r else l) with
        | none => intro _ h; nomatch h
        | some armFn =>
          exact evalCellReadStep_mass fun st2 pvr hpvr => by
            simpa [listMass, State.PVal.toVal, valMass] using
              evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                fuel cb ctx env (inner :: rest) ((if side then B else A) :: restTys) retTy armFn st2
                (opt_arm_prop (P := fun _ f => IsPureLinearFn f) hfn_lin.1 hfn_lin.2 harm)
                (opt_arm_prop (P := fun s f => checkFn tbl defs cb ctx ((if s then B else A) :: restTys) retTy f) hchkL hchkR harm)
                hlen honce (by simp [hrlen]) pvr hpvr
      | _ => intro _ h; nomatch h

end

/-- Parameterized resource-mass conservation across any pure linear `Def` (`evalWith` form). -/
theorem valMass_conserved (weight : UInt64 → Nat) (tbl : TyTable) (cfg : FarConfig)
    (order : EvalOrder) (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) {v' : Val} {left : Nat}
    (hdefs_ty : checkDefs tbl defs = true) (hdefs_lin : IsPureLinearDefs defs = true)
    (hd_ty : checkDef tbl defs d = true) (hd_lin : IsPureLinearDef d = true)
    (hdone : (evalWith cfg order defs d pv w).outcome = .done v' left) :
    valMass weight v' = valMass weight pv.toVal := by
  simp only [IsPureLinearDef, Bool.and_eq_true] at hd_lin; cases harg : d.arg with
  | none => simp [harg] at hd_lin
  | some argTy =>
    have hchkFn : checkFn tbl defs defs.size [] [argTy] d.ret d.tree = true := by simpa [checkDef, checkDefAt, harg] using hd_ty
    have hm := evalFnAux_mass_conserved weight tbl cfg order defs hdefs_ty hdefs_lin
      (initialFuel defs d.tree w) defs.size [] [] [pv] [argTy] d.ret d.tree
      (EvalState.init defs.size w) hd_lin.2 hchkFn rfl (fun _ h => nomatch h) rfl
    rcases hrun : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree (EvalState.init defs.size w) with ⟨raw, stF⟩
    rw [evalWith_of_arg_some cfg order defs d argTy harg pv w hrun] at hdone
    cases raw <;> simp [RawOutcome.toStepOutcome] at hdone
    rename_i pvr; obtain ⟨rfl, _⟩ := hdone; simpa [envTotalMass, listMass, hrun] using hm pvr (by rw [hrun])

/-- **Crown Jewel #4 (`linear_use_conserved`)**:
On every `λ+`-free, `λ-`-free pure linear `Def` (checked by `checkDef`), `linearMass` of the
output equals `linearMass` of the input. -/
theorem linear_use_conserved (tbl : TyTable) (defs : Array Def) (d : Def) (v : Val) (w : Nat) {v' : Val} {left : Nat}
    (hdefs_ty : checkDefs tbl defs = true) (hdefs_lin : IsPureLinearDefs defs = true)
    (hd_ty : checkDef tbl defs d = true) (hd_lin : IsPureLinearDef d = true)
    (hdone : (eval defs d v w).outcome = .done v' left) : linearMass v' = linearMass v := by
  simpa [linearMass] using valMass_conserved (fun _ => 1) tbl FarConfig.default .leftToRight
    defs d (State.PVal.ofKept v) w hdefs_ty hdefs_lin hd_ty hd_lin hdone

/-! ## Section 5: Order-Dependence of Birth-Order `Far`-Read Pricing (`birthOrder_refutes_orderIndependence`) -/

/-! ### Part 5a: Small-Window Kernel-Reduced Witness (`window = 2`) -/

/-- `openPair : (⊤ & ⊤) → ⊤` (`λ! λ$ λ$ $`). -/
def openPairDef : Def := { arg := some (.and .top .top), ret := .top, tree := .get (.uni (.uni (.body .one))) }

/-- Concrete pair expression `(openPair(x), ($, $))` witnessing evaluation-order sensitivity. -/
def smallOrderPairExp : Exp := .tup (.call 0 (.var 0)) (.tup .one .one)

/-- `pairBodySmall : (⊤ & ⊤) → (⊤ & (⊤ & ⊤))` (`λx. (openPair(x), ($, $))`). -/
def pairBodySmallDef : Def :=
  { arg := some (.and .top .top), ret := .and .top (.and .top .top), tree := .lam .once (.body smallOrderPairExp) }

def smallOrderDefs : Array Def := #[openPairDef, pairBodySmallDef]

/-- `driverSmall : ⊤ → (⊤ & (⊤ & ⊤))` (`λ$ pairBodySmall(($, $))`). -/
def driverSmallDef : Def :=
  { arg := some .top, ret := .and .top (.and .top .top), tree := .uni (.body (.call 1 (.tup .one .one))) }

def smallFarCfg : FarConfig :=
  { window := 2, pageCells := 4, hotPages := 2, coldWork := 256, keptReadWork := 128 }

/-- Kernel-checked small-window witness: `smallOrderDefs` and `driverSmallDef` are well-typed and
path-linear; on budget `300`, `.leftToRight` and `.rightToLeft` BOTH succeed with the same value
`($, ($, $))`, yet `.leftToRight` incurs `0` cold charges (`left = 291`) while `.rightToLeft`
incurs `256` cold charges (`left = 44`), and on budget `100`, `.leftToRight` succeeds while
`.rightToLeft` fails with `.outOfWork`. -/
theorem birthOrder_refutes_orderIndependence_small :
    checkDefs #[] smallOrderDefs = true ∧
    checkDef #[] smallOrderDefs driverSmallDef = true ∧
    (evalWith smallFarCfg .leftToRight smallOrderDefs driverSmallDef .one 300).outcome =
      .done (.tup .one (.tup .one .one)) 291 ∧
    (evalWith smallFarCfg .leftToRight smallOrderDefs driverSmallDef .one 300).coldCharges = 0 ∧
    (evalWith smallFarCfg .rightToLeft smallOrderDefs driverSmallDef .one 300).outcome =
      .done (.tup .one (.tup .one .one)) 44 ∧
    (evalWith smallFarCfg .rightToLeft smallOrderDefs driverSmallDef .one 300).coldCharges = 256 ∧
    (evalWith smallFarCfg .leftToRight smallOrderDefs driverSmallDef .one 100).outcome =
      .done (.tup .one (.tup .one .one)) 91 ∧
    (evalWith smallFarCfg .rightToLeft smallOrderDefs driverSmallDef .one 100).outcome =
      .outOfWork := by decide +kernel

/-! ### Part 5b: Full `FarConfig.default` (`window = 2^18`) Symbolic Proof -/

/-- `allocPairs : U64 → ⊤` (`defs[1]`): `λ+n. stepAlloc(([n == 0], n))`. -/
def allocPairsDef : Def :=
  { arg := some .u64, ret := .top
    tree := .lam .many (.body (.call 2 (.tup (.opr .eq (.var 0) (.num 0)) (.var 0)))) }

/-- `stepAlloc : ((⊤ | ⊤) & U64) → ⊤` (`defs[2]`):
`λ! λ{ -: λ$ λn. allocPairs([n - 1]); +: λ$ λ-n. $ }`. -/
def stepAllocDef : Def :=
  { arg := some (.and (.sum .top .top) .u64), ret := .top
    tree := .get (.mat
      (some (.uni (.lam .once (.body (.call 1 (.opr .sub (.var 0) (.num 1)))))))
      (some (.uni (.lam .never (.body .one))))) }

/-- Normative pair expression `(openPair(x), allocPairs(2^18))` witnessing `Far` order dependence
under `FarConfig.default` (`window = 2^18`). -/
def defaultOrderPairExp : Exp := .tup (.call 0 (.var 0)) (.call 1 (.num (2 ^ 18)))

/-- `pairBodyDefault : (⊤ & ⊤) → (⊤ & ⊤)` (`defs[3]`): `λx. (openPair(x), allocPairs(2^18))`. -/
def pairBodyDefaultDef : Def :=
  { arg := some (.and .top .top), ret := .and .top .top, tree := .lam .once (.body defaultOrderPairExp) }

def defaultOrderDefs : Array Def := #[openPairDef, allocPairsDef, stepAllocDef, pairBodyDefaultDef]

/-- `driverDefault : ⊤ → (⊤ & ⊤)`: `λ$ pairBodyDefault(($, $))`. -/
def driverDefaultDef : Def :=
  { arg := some .top, ret := .and .top .top, tree := .uni (.body (.call 3 (.tup .one .one))) }

theorem defaultOrderDefs_wellTyped :
    checkDefs #[] defaultOrderDefs = true ∧
      checkDef #[] defaultOrderDefs driverDefaultDef = true := by decide +kernel

private theorem eval_sub_one (cfg : FarConfig) (order : EvalOrder) (fR : Nat) (hf : 2 ≤ fR)
    (m : Nat) (hm : m + 1 < 2 ^ 64) (st : EvalState) (hw : 2 ≤ st.workLeft) :
    evalExpAux cfg order defaultOrderDefs fR
        [{ val := .num (UInt64.ofNat (m + 1)), use := .once, used := false }] false
        (.opr .sub (.var 0) (.num 1)) st =
      (.val (.num (UInt64.ofNat m)),
        [{ val := .num (UInt64.ofNat (m + 1)), use := .once, used := true }],
        { st with workLeft := st.workLeft - 1 - 1, constFuel := defaultOrderDefs.size }) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fR = f0 + 2 := ⟨fR - 2, by omega⟩
  have hsub1 : UInt64.ofNat (m + 1) - 1 = UInt64.ofNat m :=
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]))
  have hgt0 : (1 > 0) := by decide
  cases order <;> simp only [evalExpAux, List.getElem?_cons_zero, List.set,
    Bool.false_eq_true, ↓reduceIte, chargeWork, hgt0,
    show 1 ≤ st.workLeft from by omega, show 1 ≤ st.workLeft - 1 from by omega,
    Op.apply, hsub1, opValToPVal]

local macro "unroll_alloc_prefix " st:ident ", " hcmp:ident ", " hwinf:ident : tactic =>
  `(tactic| simp only [allocPairsDef, evalFnAux, evalExpAux, chargeWork,
    show 1 ≤ ($st:ident).workLeft from by omega, show 1 ≤ ($st:ident).workLeft - 1 from by omega,
    show 1 ≤ ($st:ident).workLeft - 1 - 1 from by omega, show 1 ≤ ($st:ident).workLeft - 1 - 1 - 1 from by omega,
    show 1 ≤ ($st:ident).workLeft - 1 - 1 - 1 - 1 from by omega, show 1 ≤ ($st:ident).workLeft - 1 - 1 - 1 - 1 - 1 from by omega,
    show 1 ≤ ($st:ident).workLeft - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
    show 1 ≤ ($st:ident).workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
    show 1 ≤ ($st:ident).workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
    show (1 > 0) from by decide, ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero, List.set,
    Op.apply, $hcmp:ident, Val.ofBool, opValToPVal, allocTup,
    show defaultOrderDefs[2]? = some stepAllocDef from rfl, stepAllocDef, Option.isSome_some,
    chargeCellRead, readFreshCell, $hwinf:ident, startsWithErase,
    show (false || !injHasCell State.PVal.one) = true from rfl])

private theorem allocPairs_symbolic (cfg : FarConfig) (order : EvalOrder) (hwin : 2 ≤ cfg.window) :
    ∀ (k : Nat) (_hk : k < 2 ^ 64) (fuel : Nat) (st : EvalState),
      11 * k + 9 ≤ st.workLeft → 12 * k + 12 ≤ fuel →
      evalFnAux cfg order defaultOrderDefs fuel [] [.num (UInt64.ofNat k)] allocPairsDef.tree st =
        (.val .one, { st with workLeft := st.workLeft - (11 * k + 9),
                              constFuel := defaultOrderDefs.size, cellsBorn := st.cellsBorn + (k + 1) }) := by
  intro k; induction k with
  | zero =>
    intro _ fuel st hw hfuel; obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 12 := ⟨fuel - 12, by omega⟩
    have hz0 : (UInt64.ofNat 0 == 0) = true := rfl
    have hwin_free : st.cellsBorn + cfg.window > st.cellsBorn + 1 := by omega
    cases order <;> (unroll_alloc_prefix st, hz0, hwin_free; congr 2 <;> omega)
  | succ m ih =>
    intro hm fuel st hw hfuel; obtain ⟨fR, rfl⟩ : ∃ fR, fuel = fR + 9 := ⟨fuel - 9, by omega⟩
    have hne0 : (UInt64.ofNat (m + 1) == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => by
      have h1 := congrArg UInt64.toNat h0; simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm] at h1
    have hwin_free : st.cellsBorn + cfg.window > st.cellsBorn + 1 := by omega
    let stNext : EvalState :=
      { st with workLeft := st.workLeft - 11, constFuel := defaultOrderDefs.size, cellsBorn := st.cellsBorn + 1 }
    have ihm := ih (by omega) fR stNext (by simp [stNext]; omega) (by omega)
    cases order <;> (
      unroll_alloc_prefix st, hne0, hwin_free
      first
      | rw [eval_sub_one cfg .leftToRight fR (by omega) m hm _ (by dsimp only; omega)]
      | rw [eval_sub_one cfg .rightToLeft fR (by omega) m hm _ (by dsimp only; omega)]
      dsimp only; simp only [show defaultOrderDefs[1]? = some allocPairsDef from rfl,
        show allocPairsDef.arg = some .u64 from rfl, Option.isSome_some, ↓reduceIte]
      have hst_eq : { st with workLeft := st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1,
                              constFuel := defaultOrderDefs.size, cellsBorn := st.cellsBorn + 1 } = stNext := by
        simp only [stNext]; congr 1 <;> omega
      rw [hst_eq, ihm]; simp only [stNext]; congr 2 <;> omega)

private theorem eval_tup_ones (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    (f : Nat) (env : List EnvEntry) (st : EvalState) (hw : 1 ≤ st.workLeft) :
    evalExpAux cfg order defs (f + 2) env false (.tup .one .one) st =
      (.val (.tup (.fresh st.cellsBorn) .one .one), env,
        { st with workLeft := st.workLeft - 1, constFuel := defs.size, cellsBorn := st.cellsBorn + 1 }) := by
  cases order <;> simp [evalExpAux, chargeWork, hw, allocTup]

private theorem eval_driver_enter (order : EvalOrder) (F w : Nat) (hF : 6 ≤ F) (hw : 3 ≤ w) :
    evalFnAux FarConfig.default order defaultOrderDefs F [] [.one]
      driverDefaultDef.tree (EvalState.init defaultOrderDefs.size w) =
      (let (res, _, stF) := evalExpAux FarConfig.default order defaultOrderDefs ((F - 6) + 1)
         [{ val := .tup (.fresh 0) .one .one, use := .once, used := false }] true defaultOrderPairExp
         { workLeft := w - 3, coldLeft := w, constFuel := 4, stackDepth := 1, peakStack := 1,
           cellsBorn := 1, hotFifo := [], coldCharges := 0 }
       (res, stF)) := by
  have hd3 : defaultOrderDefs[3]? = some pairBodyDefaultDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [show F = (F - 6) + 6 from by omega, driverDefaultDef, evalFnAux]
  simp only [chargeWork, EvalState.init, hsz, show 1 ≤ w from by omega, ↓reduceIte]
  rw [evalFnAux, evalExpAux, eval_tup_ones _ _ _ ((F - 6) + 1) [] _ (by dsimp only; omega)]
  dsimp only; simp only [hd3, pairBodyDefaultDef, Option.isSome_some, ↓reduceIte]
  rw [evalFnAux]; simp only [chargeWork, hsz, show 1 ≤ w - 1 - 1 from by omega, ↓reduceIte]
  rw [evalFnAux, show w - 1 - 1 - 1 = w - 3 from by omega]; rfl

private theorem eval_call_alloc (order : EvalOrder) (f : Nat) (hf : 12 * k + 14 ≤ f)
    (env : List EnvEntry) (hk_lt : k < 2 ^ 64) (hk_val : (2 ^ 18 : UInt64) = UInt64.ofNat k)
    (st : EvalState) (hw : 11 * k + 11 ≤ st.workLeft) :
    evalExpAux FarConfig.default order defaultOrderDefs f env false (.call 1 (.num (2 ^ 18))) st =
      (.val .one, env,
        { st with workLeft := st.workLeft - (11 * k + 11), constFuel := 4,
                  peakStack := Nat.max st.peakStack (st.stackDepth + 1), cellsBorn := st.cellsBorn + (k + 1) }) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 2 := ⟨f - 2, by omega⟩
  have hd1 : defaultOrderDefs[1]? = some allocPairsDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [evalExpAux, evalExpAux]; simp only [chargeWork, hsz, show (1 > 0) from by decide,
    show 1 ≤ st.workLeft from by omega, show 1 ≤ st.workLeft - 1 from by omega,
    ↓reduceIte, Bool.false_eq_true, hd1, show allocPairsDef.arg.isSome = true from rfl, hk_val]
  rw [allocPairs_symbolic FarConfig.default order (by decide) k hk_lt (f0 + 1) _ (by dsimp only; omega) (by omega)]
  dsimp only; rw [hsz, show st.workLeft - 1 - 1 - (11 * k + 9) = st.workLeft - (11 * k + 11) from by omega]

private theorem eval_call_openPair (order : EvalOrder) (f : Nat) (hf : 6 ≤ f) (st : EvalState)
    {stR : EvalState} (hw : 2 ≤ st.workLeft)
    (hread : readFreshCell FarConfig.default 0
      { st with workLeft := st.workLeft - 1 - 1, constFuel := 4, stackDepth := st.stackDepth + 1,
                peakStack := Nat.max st.peakStack (st.stackDepth + 1) } = some stR) (hwR : 2 ≤ stR.workLeft) :
    evalExpAux FarConfig.default order defaultOrderDefs f
        [{ val := .tup (.fresh 0) .one .one, use := .once, used := false }] false (.call 0 (.var 0)) st =
      (.val .one, [{ val := .tup (.fresh 0) .one .one, use := .once, used := true }],
        { stR with workLeft := stR.workLeft - 2, constFuel := 4, stackDepth := st.stackDepth }) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, f = f0 + 6 := ⟨f - 6, by omega⟩
  have hd0 : defaultOrderDefs[0]? = some openPairDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [evalExpAux, evalExpAux]; simp only [List.getElem?_cons_zero, List.set, Bool.false_eq_true, ↓reduceIte,
    chargeWork, hsz, show (1 > 0) from by decide, show 1 ≤ st.workLeft from by omega,
    show 1 ≤ st.workLeft - 1 from by omega, hd0, openPairDef, Option.isSome_some,
    evalFnAux, evalExpAux, chargeCellRead, hread, show 1 ≤ stR.workLeft from by omega,
    show 1 ≤ stR.workLeft - 1 from by omega]
  rw [show stR.workLeft - 1 - 1 = stR.workLeft - 2 from by omega]

/-- **Crown Jewel #5 (`birthOrder_refutes_orderIndependence`)**:
Under `SPEC.md` §6's `FarConfig.default` (`window = 2^18`, `pageCells = 2^10`, `hotPages = 2^8`,
`coldWork = 2^8`), the well-typed linear program `driverDefaultDef` (`defaultOrderPairExp =
(openPair(x), allocPairs(2^18))`) succeeds with `.done (.tup .one .one) _` under BOTH
`EvalOrder.leftToRight` and `EvalOrder.rightToLeft` at budget `w = 4000000`, yet incurs
`coldCharges = 0` under `leftToRight` and `coldCharges = 256` under `rightToLeft` — refuting
evaluation-order independence of birth-order `Far` pricing and justifying `kindliad`'s normative
`leftToRight` evaluation order. -/
theorem birthOrder_refutes_orderIndependence :
    let w := 4000000
    let rLR := evalWith FarConfig.default .leftToRight defaultOrderDefs driverDefaultDef .one w
    let rRL := evalWith FarConfig.default .rightToLeft defaultOrderDefs driverDefaultDef .one w
    checkDefs #[] defaultOrderDefs = true ∧ checkDef #[] defaultOrderDefs driverDefaultDef = true ∧
      (∃ leftLR, rLR.outcome = .done (.tup .one .one) leftLR) ∧
      (∃ leftRL, rRL.outcome = .done (.tup .one .one) leftRL) ∧
      rLR.coldCharges = 0 ∧ rRL.coldCharges = 256 ∧ rLR.coldCharges ≠ rRL.coldCharges := by
  intro w0 rLR rRL
  have hwt := defaultOrderDefs_wellTyped
  have hsz : defaultOrderDefs.size = 4 := rfl
  have hgen : ∀ (order : EvalOrder) (w k : Nat),
      (2 ^ 18 : UInt64) = UInt64.ofNat k → k = 262144 → 3000000 ≤ w →
      evalFnAux FarConfig.default order defaultOrderDefs
          (initialFuel defaultOrderDefs driverDefaultDef.tree w) [] [.one]
          driverDefaultDef.tree (EvalState.init defaultOrderDefs.size w) =
        (.val (.tup (.fresh (1 + (k + 1))) .one .one),
          { workLeft := w - (11 * k + 19)
            coldLeft := match order with | .leftToRight => w | .rightToLeft => w - 256
            constFuel := 4, stackDepth := 1, peakStack := 2, cellsBorn := 1 + (k + 1) + 1
            hotFifo := match order with | .leftToRight => [] | .rightToLeft => [0]
            coldCharges := match order with | .leftToRight => 0 | .rightToLeft => 256 }) := by
    intro order w k hk_val hk_eq hw
    have hF : 12 * k + 20 ≤ initialFuel defaultOrderDefs driverDefaultDef.tree w := by
      unfold initialFuel; dsimp only
      have hr := (rankStepBound_spec defaultOrderDefs driverDefaultDef.tree).1
      rw [hsz]; have := Nat.mul_le_mul (Nat.mul_le_mul_right (4 + 2) hr) hw; omega
    cases order <;> rw [eval_driver_enter _ _ w (by omega) (by omega), defaultOrderPairExp, evalExpAux]
    · dsimp only
      rw [eval_call_openPair .leftToRight _ (by omega) _ (by dsimp only; omega)
        (by simp only [readFreshCell, FarConfig.default, show 0 + 262144 > 1 from by decide, ↓reduceIte]; rfl)
        (by dsimp only; omega)]
      dsimp only; rw [eval_call_alloc .leftToRight _ (by omega) _ (by omega) hk_val _ (by dsimp only; omega)]
      dsimp only [chargeWork, allocTup]
      simp only [hsz, show 1 ≤ w - 3 - 1 - 1 - 2 - (11 * k + 11) from by omega, ↓reduceIte]
      rw [show w - 3 - 1 - 1 - 2 - (11 * k + 11) - 1 = w - (11 * k + 19) from by omega]; rfl
    · dsimp only; rw [eval_call_alloc .rightToLeft _ (by omega) _ (by omega) hk_val _ (by dsimp only; omega)]
      dsimp only
      rw [eval_call_openPair .rightToLeft _ (by omega) _ (by dsimp only; omega)
        (by simp only [readFreshCell, FarConfig.default, show ¬(0 + 262144 > 1 + (k + 1)) from by omega,
              show 256 ≤ w from by omega, ↓reduceIte, fifoPush]; rfl) (by dsimp only; omega)]
      dsimp only [chargeWork, allocTup]
      simp only [hsz, show 1 ≤ w - 3 - (11 * k + 11) - 1 - 1 - 2 from by omega, ↓reduceIte]
      rw [show w - 3 - (11 * k + 11) - 1 - 1 - 2 - 1 = w - (11 * k + 19) from by omega]; rfl
  have eLR : rLR = _ := evalWith_of_arg_some _ _ _ _ .top rfl _ w0 (hgen .leftToRight w0 262144 rfl rfl (by omega))
  have eRL : rRL = _ := evalWith_of_arg_some _ _ _ _ .top rfl _ w0 (hgen .rightToLeft w0 262144 rfl rfl (by omega))
  exact ⟨hwt.1, hwt.2, by rw [eLR]; exact ⟨_, rfl⟩, by rw [eRL]; exact ⟨_, rfl⟩,
    by rw [eLR], by rw [eRL], by rw [eLR, eRL]; decide⟩

end Kindliad.NanoBend
