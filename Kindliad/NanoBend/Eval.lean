import Kindliad.NanoBend.Syntax
import Kindliad.State.Value

/-!
# NanoBend Metered Strict Evaluator & `@[csimp]` Array-Backed Fast Runner

Implements the dynamic operational semantics of NanoBend (`SPEC.md` §6, `clang/vm.c`):
- 4-way consensus/safety result `StepOutcome`: `.done v left | .noArm | .outOfWork | .typeErr`
  (keeping `.typeErr` distinct from `.noArm` so static type soundness is non-vacuous).
- Exact `SPEC.md` §6 work accounting:
  - `1` work per `λ` (`λx.`, `λ-x.`, `λ+x.`, `λ$`, `λ!`, `λ{}`),
  - `1` work per numeric operation (`Exp.opr`), pair (`Exp.tup`), sign (`Exp.inj`), or literal (`Exp.num`),
  - `1` work per extra dynamic use of a `λ+x.` variable beyond its first on the path run,
  - `1` work per non-tail `call`/`const` (`0` when tail), `0` for `$`,
  - `2^7` work per old (`Origin.kept`) cell read (`λ!`, or `λ{}` on a cell-owning sign whose arm does
    not start with `λ-`),
  - Birth-order `Far` working-set pricing on new (`Origin.fresh cid`) cell reads (`2^18 - 1` fresh
    window, `2^10`-cell birth pages, `2^8`-page FIFO hot set, `2^8` cold-read work charged against
    declared work via `Nat.min workLeft coldLeft`).
- Explicit call-stack high-water mark (`peakStack`), fresh cell birth counter (`cellsBorn`), and
  cross-invocation `FarState` threading (`evalDefFromFar`, unified with standalone `evalDefWith`
  at `FarState.init w`).
- Unboxed `Array`-backed fast runner (`evalDefFromFarFast`, `evalDefWithFast`, `evalFast`) following
  the pre-push `Array.size` / pre-check `RC = 1` linear update discipline, linked to the reference
  evaluator by proved `@[csimp]` theorems (`evalDefFromFar_eq_evalDefFromFarFast`,
  `evalDefWith_eq_evalDefWithFast`, `eval_eq_evalFast`).
-/

namespace Kindliad.NanoBend

/-! ## Evaluation Order, `Far` Configuration, `FarState`, and Outcomes -/

/-- Evaluation order for binary subexpressions (`Exp.tup`, `Exp.opr`). -/
inductive EvalOrder where | leftToRight | rightToLeft
  deriving DecidableEq, Repr, Inhabited

/-- Parameters of `SPEC.md` §6 kept-memory and `Far` working-set pricing. -/
structure FarConfig where
  window : Nat := 2 ^ 18
  pageCells : Nat := 2 ^ 10
  hotPages : Nat := 2 ^ 8
  coldWork : Nat := 2 ^ 8
  keptReadWork : Nat := 2 ^ 7
  deriving DecidableEq, Repr, Inhabited

def FarConfig.default : FarConfig := {}

/-- 4-way semantic evaluation result. `.typeErr` is strictly separated from `.noArm`. -/
inductive StepOutcome where
  | done (v : Val) (left : Nat) | noArm | outOfWork | typeErr
  deriving DecidableEq, Repr, Inhabited

/-- Complete telemetry and outcome report for a standalone NanoBend evaluation. -/
structure RunReport where
  outcome : StepOutcome
  pval : Option State.PVal
  peakStack : Nat
  cellsBorn : Nat
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Per-transaction `Far` working-set state threaded across all VM runs and node allocations in a `Tx`. -/
structure FarState where
  coldLeft : Nat
  cellsBorn : Nat
  hotFifo : List Nat
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

def FarState.init (w : Nat) : FarState := { coldLeft := w, cellsBorn := 0, hotFifo := [], coldCharges := 0 }
def FarState.bump (far : FarState) (k : Nat) : FarState := { far with cellsBorn := far.cellsBorn + k }

/-! ## Machine State, Environment, and Exact Work / `Far` Helpers -/

structure EnvEntry where
  val : State.PVal
  use : Use
  used : Bool
  deriving DecidableEq, Repr, Inhabited

structure EvalState where
  workLeft : Nat
  coldLeft : Nat
  constFuel : Nat
  stackDepth : Nat
  peakStack : Nat
  cellsBorn : Nat
  hotFifo : List Nat
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

def EvalState.remWork (st : EvalState) : Nat := Nat.min st.workLeft st.coldLeft

def EvalState.toFarState (st : EvalState) : FarState :=
  { coldLeft := st.coldLeft, cellsBorn := st.cellsBorn,
    hotFifo := st.hotFifo, coldCharges := st.coldCharges }

def EvalState.initFromFar (defsSize w : Nat) (far : FarState) : EvalState :=
  { workLeft := w, coldLeft := far.coldLeft, constFuel := defsSize,
    stackDepth := 1, peakStack := 1, cellsBorn := far.cellsBorn,
    hotFifo := far.hotFifo, coldCharges := far.coldCharges }

def EvalState.init (defsSize w : Nat) : EvalState :=
  { workLeft := w, coldLeft := w, constFuel := defsSize,
    stackDepth := 1, peakStack := 1, cellsBorn := 0, hotFifo := [], coldCharges := 0 }

@[simp] theorem EvalState.initFromFar_init (defsSize w : Nat) :
    EvalState.initFromFar defsSize w (FarState.init w) = EvalState.init defsSize w := rfl

/-- Charge `k` units of step/kept-read work; resets `constFuel` to `defsSize` when `k > 0`. -/
def chargeWork (defsSize k : Nat) (st : EvalState) : Option EvalState :=
  if k ≤ st.workLeft then
    some { st with workLeft := st.workLeft - k, constFuel := if k > 0 then defsSize else st.constFuel }
  else none

/-- Push `page` onto a FIFO list capped at `cap` entries (evicting head when full). -/
def fifoPush (cap : Nat) (fifo : List Nat) (page : Nat) : List Nat :=
  if cap == 0 then []
  else if fifo.length < cap then fifo ++ [page]
  else fifo.drop 1 ++ [page]

/-- Price a read of fresh cell `cid` under `FarConfig` (`SPEC.md` §6 L311-318). -/
def readFreshCell (cfg : FarConfig) (cid : Nat) (st : EvalState) : Option EvalState :=
  if cid + cfg.window > st.cellsBorn then some st
  else
    let page := if cfg.pageCells == 0 then cid else cid / cfg.pageCells
    if st.hotFifo.contains page then some st
    else if cfg.coldWork ≤ st.coldLeft then
      some { st with
        coldLeft := st.coldLeft - cfg.coldWork
        hotFifo := fifoPush cfg.hotPages st.hotFifo page
        coldCharges := st.coldCharges + cfg.coldWork }
    else none

/-- Price a cell read of provenance `orig` (`2^7` for `Origin.kept`, `Far` rule for `Origin.fresh`). -/
def chargeCellRead (cfg : FarConfig) (defsSize : Nat) (orig : State.Origin)
    (st : EvalState) : Option EvalState :=
  match orig with
  | .kept => chargeWork defsSize cfg.keptReadWork st
  | .fresh cid => readFreshCell cfg cid st

/-- Whether `.inj orig side inner` owns a heap cell (`SPEC.md` §5 & §6 L297-300). -/
def injHasCell (inner : State.PVal) : Bool :=
  let (_, d, kind) := State.newCellsInfo inner
  State.injOwnsCell (d + 1) kind

/-- `O(sign-depth)` sign-prefix scanner stopping in `O(1)` at `.tup` without traversing pair DAGs. -/
def injSignInfo : State.PVal → Nat × State.CoreKind
  | .one => (0, .one)
  | .num _ => (0, .num)
  | .tup _ _ _ => (0, .tup)
  | .inj _ _ a => let (d, k) := injSignInfo a; (d + 1, k)

def injHasCellFast (inner : State.PVal) : Bool :=
  let (d, kind) := injSignInfo inner
  State.injOwnsCell (d + 1) kind

theorem injSignInfo_eq : ∀ v : State.PVal,
    injSignInfo v = ((State.newCellsInfo v).2.1, (State.newCellsInfo v).2.2)
  | .one => rfl
  | .num _ => rfl
  | .tup orig _ _ => by cases orig <;> rfl
  | .inj orig _ a => by cases orig <;> simp only [injSignInfo, State.newCellsInfo, injSignInfo_eq a]

theorem injHasCellFast_eq (inner : State.PVal) : injHasCellFast inner = injHasCell inner := by
  unfold injHasCellFast injHasCell; rw [injSignInfo_eq inner]

@[csimp] theorem injHasCell_eq_injHasCellFast : @injHasCell = @injHasCellFast := by
  funext inner; exact (injHasCellFast_eq inner).symm

/-- Whether a `Fn` arm starts immediately with an erasing `λ-` (`SPEC.md` §6 L307-308). -/
def startsWithErase : Fn → Bool
  | .lam .never _ => true
  | _ => false

/-- Allocate a fresh pair cell `.tup (.fresh cid) a b`. -/
def allocTup (a b : State.PVal) (st : EvalState) : State.PVal × EvalState :=
  let cid := st.cellsBorn
  (.tup (.fresh cid) a b, { st with cellsBorn := cid + 1 })

/-- Allocate `.inj` over `a` (minting a fresh cell iff `injHasCell a = true`). -/
def allocInj (side : Bool) (a : State.PVal) (st : EvalState) : State.PVal × EvalState :=
  if injHasCell a then
    let cid := st.cellsBorn
    (.inj (.fresh cid) side a, { st with cellsBorn := cid + 1 })
  else
    (.inj (.fresh 0) side a, st)

/-- Convert a pure `Val` returned by `Op.apply` (`num` or `ofBool`) into a fresh `PVal`. -/
def opValToPVal : Val → State.PVal
  | .one => .one
  | .num n => .num n
  | .inj side a => .inj (.fresh 0) side (opValToPVal a)
  | .tup a b => .tup (.fresh 0) (opValToPVal a) (opValToPVal b)

@[simp] theorem toVal_opValToPVal : ∀ v : Val, (opValToPVal v).toVal = v
  | .one => rfl
  | .num _ => rfl
  | .inj _ a => by simp [opValToPVal, State.PVal.toVal, toVal_opValToPVal a]
  | .tup a b => by simp [opValToPVal, State.PVal.toVal, toVal_opValToPVal a, toVal_opValToPVal b]

theorem keptClosed_opValToPVal : ∀ v : Val, State.PVal.KeptClosed (opValToPVal v)
  | .one => trivial
  | .num _ => trivial
  | .inj _ a => keptClosed_opValToPVal a
  | .tup a b => ⟨keptClosed_opValToPVal a, keptClosed_opValToPVal b⟩

/-! ## Structural Termination Fuel Bound (`0` `WellFounded.fix`) -/

def expRank : Exp → Nat
  | .var _ | .one | .num _ => 1
  | .const _ => 2
  | .inj _ e => expRank e + 1
  | .tup a b => Nat.max (expRank a) (expRank b) + 1
  | .opr _ a b => Nat.max (expRank a) (expRank b) + 1
  | .call _ e => expRank e + 2

def fnRank : Fn → Nat
  | .body e => expRank e + 1
  | .lam _ b | .uni b | .get b => fnRank b + 1
  | .mat l r =>
    let rl := match l with | some fl => fnRank fl | none => 0
    let rr := match r with | some fr => fnRank fr | none => 0
    Nat.max rl rr + 1

def rankStepBound (defs : Array Def) (rootFn : Fn) : Nat :=
  let defsMax := defs.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0
  Nat.max defsMax (fnRank rootFn) + 2

def expPotential (M defsSize : Nat) (st : EvalState) (e : Exp) : Nat :=
  M * (defsSize + 2) * st.workLeft + M * st.constFuel + expRank e

def fnPotential (M defsSize : Nat) (st : EvalState) (todo : List α) (fn : Fn) : Nat :=
  M * (defsSize + 2) * st.workLeft + M * st.constFuel +
    (if todo.isEmpty then fnRank fn else 1)

def initialFuel (defs : Array Def) (rootFn : Fn) (w : Nat) : Nat :=
  let M := rankStepBound defs rootFn
  M * (defs.size + 2) * w + M * defs.size + M + 2

/-! ## Reference Evaluator (`List` Scope & `List` Hot-Page FIFO) -/

inductive RawOutcome where
  | val (pv : State.PVal) | noArm | outOfWork | typeErr | fuelExhausted
  deriving DecidableEq, Repr, Inhabited

def RawOutcome.toStepOutcome (out : RawOutcome) (st : EvalState) : StepOutcome × Option State.PVal :=
  match out with
  | .val pv => (.done pv.toVal st.remWork, some pv)
  | .noArm => (.noArm, none)
  | .outOfWork => (.outOfWork, none)
  | .typeErr | .fuelExhausted => (.typeErr, none)

structure FarRunReport where
  rawOutcome  : RawOutcome
  outcome     : StepOutcome
  pval        : Option State.PVal
  rawWorkLeft : Nat
  far         : FarState
  peakStack   : Nat
  deriving DecidableEq, Repr, Inhabited

def FarRunReport.toRunReport (r : FarRunReport) : RunReport :=
  { outcome := r.outcome, pval := r.pval, peakStack := r.peakStack,
    cellsBorn := r.far.cellsBorn, coldCharges := r.far.coldCharges }

mutual

/-- Evaluate expression `e` under `env` (`isTail = true` iff `e`'s value is the enclosing body's). -/
def evalExpAux (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    Nat → List EnvEntry → Bool → Exp → EvalState → RawOutcome × List EnvEntry × EvalState
  | 0, env, _, _, st => (.fuelExhausted, env, st)
  | fuel + 1, env, isTail, e, st =>
    match e with
    | .var i =>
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
            match chargeWork defs.size 1 st with
            | none => (.outOfWork, env, st)
            | some st' => (.val entry.val, env, st')
          else (.val entry.val, env.set i { entry with used := true }, st)
    | .one => (.val .one, env, st)
    | .num n =>
      match chargeWork defs.size 1 st with
      | none => (.outOfWork, env, st)
      | some st' => (.val (.num n), env, st')
    | .inj side sub =>
      let (res, env1, st1) := evalExpAux cfg order defs fuel env false sub st
      match res with
      | .val pv =>
        match chargeWork defs.size 1 st1 with
        | none => (.outOfWork, env1, st1)
        | some st2 => let (pv', st3) := allocInj side pv st2; (.val pv', env1, st3)
      | other => (other, env1, st1)
    | .tup a b =>
      match order with
      | .leftToRight =>
        let (ra, env1, st1) := evalExpAux cfg order defs fuel env false a st
        match ra with
        | .val pva =>
          let (rb, env2, st2) := evalExpAux cfg order defs fuel env1 false b st1
          match rb with
          | .val pvb =>
            match chargeWork defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 => let (pvt, st4) := allocTup pva pvb st3; (.val pvt, env2, st4)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
      | .rightToLeft =>
        let (rb, env1, st1) := evalExpAux cfg order defs fuel env false b st
        match rb with
        | .val pvb =>
          let (ra, env2, st2) := evalExpAux cfg order defs fuel env1 false a st1
          match ra with
          | .val pva =>
            match chargeWork defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 => let (pvt, st4) := allocTup pva pvb st3; (.val pvt, env2, st4)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
    | .opr op a b =>
      match order with
      | .leftToRight =>
        let (ra, env1, st1) := evalExpAux cfg order defs fuel env false a st
        match ra with
        | .val pva =>
          let (rb, env2, st2) := evalExpAux cfg order defs fuel env1 false b st1
          match rb with
          | .val pvb =>
            match chargeWork defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 =>
              match pva, pvb with
              | .num x, .num y => (.val (opValToPVal (op.apply x y)), env2, st3)
              | _, _ => (.typeErr, env2, st3)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
      | .rightToLeft =>
        let (rb, env1, st1) := evalExpAux cfg order defs fuel env false b st
        match rb with
        | .val pvb =>
          let (ra, env2, st2) := evalExpAux cfg order defs fuel env1 false a st1
          match ra with
          | .val pva =>
            match chargeWork defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 =>
              match pva, pvb with
              | .num x, .num y => (.val (opValToPVal (op.apply x y)), env2, st3)
              | _, _ => (.typeErr, env2, st3)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
    | .call f arg =>
      let (rarg, env1, st1) := evalExpAux cfg order defs fuel env false arg st
      match rarg with
      | .val pv =>
        if isTail then
          match defs[f]? with
          | some df =>
            if df.arg.isSome then
              let (rf, st2) := evalFnAux cfg order defs fuel [] [pv] df.tree st1
              (rf, env1, st2)
            else (.typeErr, env1, st1)
          | none => (.typeErr, env1, st1)
        else
          match chargeWork defs.size 1 st1 with
          | none => (.outOfWork, env1, st1)
          | some st2 =>
            match defs[f]? with
            | some df =>
              if df.arg.isSome then
                let newDepth := st2.stackDepth + 1
                let stCall := { st2 with stackDepth := newDepth, peakStack := Nat.max st2.peakStack newDepth }
                let (rf, st3) := evalFnAux cfg order defs fuel [] [pv] df.tree stCall
                (rf, env1, { st3 with stackDepth := st2.stackDepth })
              else (.typeErr, env1, st2)
            | none => (.typeErr, env1, st2)
      | other => (other, env1, st1)
    | .const c =>
      if isTail then
        if st.constFuel == 0 then (.typeErr, env, st)
        else
          match defs[c]? with
          | some dc =>
            match dc.arg, dc.tree with
            | none, .body ec =>
              let st1 := { st with constFuel := st.constFuel - 1 }
              let (rc, _, st2) := evalExpAux cfg order defs fuel [] true ec st1
              (rc, env, st2)
            | _, _ => (.typeErr, env, st)
          | none => (.typeErr, env, st)
      else
        match chargeWork defs.size 1 st with
        | none => (.outOfWork, env, st)
        | some st1 =>
          match defs[c]? with
          | some dc =>
            match dc.arg, dc.tree with
            | none, .body ec =>
              let newDepth := st1.stackDepth + 1
              let stCall := { st1 with stackDepth := newDepth, peakStack := Nat.max st1.peakStack newDepth }
              let (rc, _, st2) := evalExpAux cfg order defs fuel [] true ec stCall
              (rc, env, { st2 with stackDepth := st1.stackDepth })
            | _, _ => (.typeErr, env, st1)
          | none => (.typeErr, env, st1)

/-- Evaluate function tree `fn` consuming `todo` values into `env`. -/
def evalFnAux (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    Nat → List EnvEntry → List State.PVal → Fn → EvalState → RawOutcome × EvalState
  | 0, _, _, _, st => (.fuelExhausted, st)
  | fuel + 1, env, todo, fn, st =>
    match fn with
    | .body e =>
      match todo with
      | [] => let (re, _, st1) := evalExpAux cfg order defs fuel env true e st; (re, st1)
      | _ :: _ => (.typeErr, st)
    | .lam use body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWork defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          evalFnAux cfg order defs fuel ({ val := pv, use := use, used := false } :: env) rest body st1
    | .uni body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWork defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          match pv with
          | .one => evalFnAux cfg order defs fuel env rest body st1
          | _ => (.typeErr, st1)
    | .get body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWork defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          match pv with
          | .tup orig a b =>
            match chargeCellRead cfg defs.size orig st1 with
            | none => (.outOfWork, st1)
            | some st2 => evalFnAux cfg order defs fuel env (a :: b :: rest) body st2
          | _ => (.typeErr, st1)
    | .mat l r =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWork defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          match pv with
          | .inj orig side inner =>
            match (if side then r else l) with
            | none => (.noArm, st1)
            | some armFn =>
              if startsWithErase armFn || !(injHasCell inner) then
                evalFnAux cfg order defs fuel env (inner :: rest) armFn st1
              else
                match chargeCellRead cfg defs.size orig st1 with
                | none => (.outOfWork, st1)
                | some st2 => evalFnAux cfg order defs fuel env (inner :: rest) armFn st2
          | _ => (.typeErr, st1)

end

/-- Shared entry-point dispatcher running `tree` (`argTy?.isSome` vs constant) from `st0`. -/
abbrev evalDefAt (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    (argTy? : Option Ty) (tree : Fn) (arg? : Option State.PVal) (w : Nat) (st0 : EvalState) :
    RawOutcome × EvalState :=
  let fuel := initialFuel defs tree w
  match argTy?, arg? with
  | some _, some pv => evalFnAux cfg order defs fuel [] [pv] tree st0
  | none, none =>
    match tree with
    | .body e => let (re, _, st1) := evalExpAux cfg order defs fuel [] true e st0; (re, st1)
    | _ => (.typeErr, st0)
  | _, _ => (.typeErr, st0)

/-- Run a `Def` starting from per-Tx `far : FarState` and step-work budget `w`. -/
def evalDefFromFar (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) : FarRunReport :=
  let (raw, stF) := evalDefAt cfg order defs d.arg d.tree arg? w (EvalState.initFromFar defs.size w far)
  let (out, pv?) := raw.toStepOutcome stF
  { rawOutcome := raw, outcome := out, pval := pv?,
    rawWorkLeft := stF.workLeft, far := stF.toFarState, peakStack := stF.peakStack }

/-- Normative NanoBend evaluator (`FarConfig.default`, `EvalOrder.leftToRight`) threading `FarState`. -/
def evalPValFromFar (defs : Array Def) (d : Def) (pv : State.PVal)
    (w : Nat) (far : FarState) : FarRunReport :=
  evalDefFromFar FarConfig.default .leftToRight defs d (some pv) w far

/-- Run a `Def` (either a 1-arg function given `some pv`, or a constant given `none`) under `cfg`
and `order` from fresh `FarState.init w`. -/
def evalDefWith (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) : RunReport :=
  let (raw, stF) := evalDefAt cfg order defs d.arg d.tree arg? w (EvalState.init defs.size w)
  let (out, pv?) := raw.toStepOutcome stF
  { outcome := out, pval := pv?, peakStack := stF.peakStack,
    cellsBorn := stF.cellsBorn, coldCharges := stF.coldCharges }

theorem evalDefWith_eq_fromFar (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) :
    evalDefWith cfg order defs d arg? w =
      (evalDefFromFar cfg order defs d arg? w (FarState.init w)).toRunReport := by
  unfold evalDefWith evalDefFromFar FarRunReport.toRunReport EvalState.toFarState
  rw [EvalState.initFromFar_init]

def evalWith (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (pv : State.PVal) (w : Nat) : RunReport :=
  evalDefWith cfg order defs d (some pv) w

def evalPVal (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) : RunReport :=
  evalWith FarConfig.default .leftToRight defs d pv w

def eval (defs : Array Def) (d : Def) (v : Val) (w : Nat) : RunReport :=
  evalPVal defs d (State.PVal.ofKept v) w

/-! ## `Array`-Backed Fast Runner (`RC = 1` Linear Updates + `@[csimp]`) -/

structure FastState where
  workLeft : Nat
  coldLeft : Nat
  constFuel : Nat
  stackDepth : Nat
  peakStack : Nat
  cellsBorn : Nat
  hotArr : Array Nat
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

def FastState.toEvalState (st : FastState) : EvalState :=
  { workLeft := st.workLeft, coldLeft := st.coldLeft, constFuel := st.constFuel,
    stackDepth := st.stackDepth, peakStack := st.peakStack, cellsBorn := st.cellsBorn,
    hotFifo := st.hotArr.toList, coldCharges := st.coldCharges }

def FastState.initFromFar (defsSize w : Nat) (far : FarState) : FastState :=
  { workLeft := w, coldLeft := far.coldLeft, constFuel := defsSize,
    stackDepth := 1, peakStack := 1, cellsBorn := far.cellsBorn,
    hotArr := far.hotFifo.toArray, coldCharges := far.coldCharges }

def FastState.init (defsSize w : Nat) : FastState :=
  FastState.initFromFar defsSize w (FarState.init w)

@[simp] theorem FastState.toEvalState_initFromFar (defsSize w : Nat) (far : FarState) :
    (FastState.initFromFar defsSize w far).toEvalState = EvalState.initFromFar defsSize w far := by
  simp [FastState.initFromFar, FastState.toEvalState, EvalState.initFromFar]

def chargeWorkFast (defsSize k : Nat) (st : FastState) : Option FastState :=
  if k ≤ st.workLeft then
    some { st with workLeft := st.workLeft - k, constFuel := if k > 0 then defsSize else st.constFuel }
  else none

def fifoPushFast (cap : Nat) (arr : Array Nat) (page : Nat) : Array Nat :=
  if cap == 0 then #[]
  else let sz := arr.size; if sz < cap then arr.push page else (arr.extract 1 sz).push page

def readFreshCellFast (cfg : FarConfig) (cid : Nat) (st : FastState) : Option FastState :=
  if cid + cfg.window > st.cellsBorn then some st
  else
    let page := if cfg.pageCells == 0 then cid else cid / cfg.pageCells
    if st.hotArr.contains page then some st
    else if cfg.coldWork ≤ st.coldLeft then
      some { st with
        coldLeft := st.coldLeft - cfg.coldWork
        hotArr := fifoPushFast cfg.hotPages st.hotArr page
        coldCharges := st.coldCharges + cfg.coldWork }
    else none

def chargeCellReadFast (cfg : FarConfig) (defsSize : Nat) (orig : State.Origin)
    (st : FastState) : Option FastState :=
  match orig with
  | .kept => chargeWorkFast defsSize cfg.keptReadWork st
  | .fresh cid => readFreshCellFast cfg cid st

def allocTupFast (a b : State.PVal) (st : FastState) : State.PVal × FastState :=
  let cid := st.cellsBorn; (.tup (.fresh cid) a b, { st with cellsBorn := cid + 1 })

def allocInjFast (side : Bool) (a : State.PVal) (st : FastState) : State.PVal × FastState :=
  if injHasCellFast a then let cid := st.cellsBorn; (.inj (.fresh cid) side a, { st with cellsBorn := cid + 1 })
  else (.inj (.fresh 0) side a, st)

@[inline] private def stepBinFast (defsSize : Nat)
    (r1 : RawOutcome × Array EnvEntry × FastState)
    (f2 : Array EnvEntry → FastState → RawOutcome × Array EnvEntry × FastState)
    (post : State.PVal → State.PVal → Array EnvEntry → FastState →
      RawOutcome × Array EnvEntry × FastState) :
    RawOutcome × Array EnvEntry × FastState :=
  let (ra, env1, st1) := r1
  match ra with
  | .val pv1 =>
    let (rb, env2, st2) := f2 env1 st1
    match rb with
    | .val pv2 =>
      match chargeWorkFast defsSize 1 st2 with
      | none => (.outOfWork, env2, st2)
      | some st3 => post pv1 pv2 env2 st3
    | other => (other, env2, st2)
  | other => (other, env1, st1)

mutual

/-- Fast expression evaluator: `env` is an `Array EnvEntry` in push order (`env[env.size - 1 - i]`
is de Bruijn index `i`), pre-checking bounds and work before `Array.set` so `RC = 1` stays unique. -/
def evalExpFastAux (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    Nat → Array EnvEntry → Bool → Exp → FastState → RawOutcome × Array EnvEntry × FastState
  | 0, env, _, _, st => (.fuelExhausted, env, st)
  | fuel + 1, env, isTail, e, st =>
    match e with
    | .var i =>
      let sz := env.size
      if hi : i < sz then
        let pos := sz - 1 - i
        have hpos : pos < env.size := by omega
        let entry := env[pos]
        match entry.use with
        | .never => (.typeErr, env, st)
        | .once =>
          if entry.used then (.typeErr, env, st)
          else (.val entry.val, env.set pos { entry with used := true }, st)
        | .many =>
          if entry.used then
            match chargeWorkFast defs.size 1 st with
            | none => (.outOfWork, env, st)
            | some st' => (.val entry.val, env, st')
          else (.val entry.val, env.set pos { entry with used := true }, st)
      else (.typeErr, env, st)
    | .one => (.val .one, env, st)
    | .num n =>
      match chargeWorkFast defs.size 1 st with
      | none => (.outOfWork, env, st)
      | some st' => (.val (.num n), env, st')
    | .inj side sub =>
      let (res, env1, st1) := evalExpFastAux cfg order defs fuel env false sub st
      match res with
      | .val pv =>
        match chargeWorkFast defs.size 1 st1 with
        | none => (.outOfWork, env1, st1)
        | some st2 => let (pv', st3) := allocInjFast side pv st2; (.val pv', env1, st3)
      | other => (other, env1, st1)
    | .tup a b =>
      match order with
      | .leftToRight =>
        stepBinFast defs.size (evalExpFastAux cfg order defs fuel env false a st)
          (fun env1 st1 => evalExpFastAux cfg order defs fuel env1 false b st1)
          (fun pva pvb env2 st3 => let (pvt, st4) := allocTupFast pva pvb st3; (.val pvt, env2, st4))
      | .rightToLeft =>
        stepBinFast defs.size (evalExpFastAux cfg order defs fuel env false b st)
          (fun env1 st1 => evalExpFastAux cfg order defs fuel env1 false a st1)
          (fun pvb pva env2 st3 => let (pvt, st4) := allocTupFast pva pvb st3; (.val pvt, env2, st4))
    | .opr op a b =>
      match order with
      | .leftToRight =>
        stepBinFast defs.size (evalExpFastAux cfg order defs fuel env false a st)
          (fun env1 st1 => evalExpFastAux cfg order defs fuel env1 false b st1)
          (fun pva pvb env2 st3 =>
            match pva, pvb with
            | .num x, .num y => (.val (opValToPVal (op.apply x y)), env2, st3)
            | _, _ => (.typeErr, env2, st3))
      | .rightToLeft =>
        stepBinFast defs.size (evalExpFastAux cfg order defs fuel env false b st)
          (fun env1 st1 => evalExpFastAux cfg order defs fuel env1 false a st1)
          (fun pvb pva env2 st3 =>
            match pva, pvb with
            | .num x, .num y => (.val (opValToPVal (op.apply x y)), env2, st3)
            | _, _ => (.typeErr, env2, st3))
    | .call f arg =>
      let (rarg, env1, st1) := evalExpFastAux cfg order defs fuel env false arg st
      match rarg with
      | .val pv =>
        if isTail then
          match defs[f]? with
          | some df =>
            if df.arg.isSome then
              let (rf, st2) := evalFnFastAux cfg order defs fuel #[] [pv] df.tree st1
              (rf, env1, st2)
            else (.typeErr, env1, st1)
          | none => (.typeErr, env1, st1)
        else
          match chargeWorkFast defs.size 1 st1 with
          | none => (.outOfWork, env1, st1)
          | some st2 =>
            match defs[f]? with
            | some df =>
              if df.arg.isSome then
                let newDepth := st2.stackDepth + 1
                let stCall := { st2 with stackDepth := newDepth, peakStack := Nat.max st2.peakStack newDepth }
                let (rf, st3) := evalFnFastAux cfg order defs fuel #[] [pv] df.tree stCall
                (rf, env1, { st3 with stackDepth := st2.stackDepth })
              else (.typeErr, env1, st2)
            | none => (.typeErr, env1, st2)
      | other => (other, env1, st1)
    | .const c =>
      if isTail then
        if st.constFuel == 0 then (.typeErr, env, st)
        else
          match defs[c]? with
          | some dc =>
            match dc.arg, dc.tree with
            | none, .body ec =>
              let st1 := { st with constFuel := st.constFuel - 1 }
              let (rc, _, st2) := evalExpFastAux cfg order defs fuel #[] true ec st1
              (rc, env, st2)
            | _, _ => (.typeErr, env, st)
          | none => (.typeErr, env, st)
      else
        match chargeWorkFast defs.size 1 st with
        | none => (.outOfWork, env, st)
        | some st1 =>
          match defs[c]? with
          | some dc =>
            match dc.arg, dc.tree with
            | none, .body ec =>
              let newDepth := st1.stackDepth + 1
              let stCall := { st1 with stackDepth := newDepth, peakStack := Nat.max st1.peakStack newDepth }
              let (rc, _, st2) := evalExpFastAux cfg order defs fuel #[] true ec stCall
              (rc, env, { st2 with stackDepth := st1.stackDepth })
            | _, _ => (.typeErr, env, st1)
          | none => (.typeErr, env, st1)

def evalFnFastAux (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    Nat → Array EnvEntry → List State.PVal → Fn → FastState → RawOutcome × FastState
  | 0, _, _, _, st => (.fuelExhausted, st)
  | fuel + 1, env, todo, fn, st =>
    match fn with
    | .body e =>
      match todo with
      | [] => let (re, _, st1) := evalExpFastAux cfg order defs fuel env true e st; (re, st1)
      | _ :: _ => (.typeErr, st)
    | .lam use body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWorkFast defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          evalFnFastAux cfg order defs fuel (env.push { val := pv, use := use, used := false }) rest body st1
    | .uni body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWorkFast defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          match pv with
          | .one => evalFnFastAux cfg order defs fuel env rest body st1
          | _ => (.typeErr, st1)
    | .get body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWorkFast defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          match pv with
          | .tup orig a b =>
            match chargeCellReadFast cfg defs.size orig st1 with
            | none => (.outOfWork, st1)
            | some st2 => evalFnFastAux cfg order defs fuel env (a :: b :: rest) body st2
          | _ => (.typeErr, st1)
    | .mat l r =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWorkFast defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          match pv with
          | .inj orig side inner =>
            match (if side then r else l) with
            | none => (.noArm, st1)
            | some armFn =>
              if startsWithErase armFn || !(injHasCellFast inner) then
                evalFnFastAux cfg order defs fuel env (inner :: rest) armFn st1
              else
                match chargeCellReadFast cfg defs.size orig st1 with
                | none => (.outOfWork, st1)
                | some st2 => evalFnFastAux cfg order defs fuel env (inner :: rest) armFn st2
          | _ => (.typeErr, st1)

end

/-- `Array`-backed fast runner for `evalDefFromFar`. -/
def evalDefFromFarFast (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) : FarRunReport :=
  let st0 := FastState.initFromFar defs.size w far
  let fuel := initialFuel defs d.tree w
  let (raw, stF) : RawOutcome × FastState :=
    match d.arg, arg? with
    | some _, some pv => evalFnFastAux cfg order defs fuel #[] [pv] d.tree st0
    | none, none =>
      match d.tree with
      | .body e => let (re, _, st1) := evalExpFastAux cfg order defs fuel #[] true e st0; (re, st1)
      | _ => (.typeErr, st0)
    | _, _ => (.typeErr, st0)
  let stE := stF.toEvalState
  let (out, pv?) := raw.toStepOutcome stE
  { rawOutcome := raw, outcome := out, pval := pv?,
    rawWorkLeft := stE.workLeft, far := stE.toFarState, peakStack := stE.peakStack }

def evalPValFromFarFast (defs : Array Def) (d : Def) (pv : State.PVal)
    (w : Nat) (far : FarState) : FarRunReport :=
  evalDefFromFarFast FarConfig.default .leftToRight defs d (some pv) w far

def evalDefWithFast (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) : RunReport :=
  (evalDefFromFarFast cfg order defs d arg? w (FarState.init w)).toRunReport

def evalWithFast (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (pv : State.PVal) (w : Nat) : RunReport :=
  evalDefWithFast cfg order defs d (some pv) w

def evalPValFast (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) : RunReport :=
  evalWithFast FarConfig.default .leftToRight defs d pv w

def evalFast (defs : Array Def) (d : Def) (v : Val) (w : Nat) : RunReport :=
  evalPValFast defs d (State.PVal.ofKept v) w

/-! ## Simulation Proofs & `@[csimp]` Equivalences -/

private theorem chargeWorkFast_sim (defsSize k : Nat) (st : FastState) :
    (chargeWorkFast defsSize k st).map FastState.toEvalState =
      chargeWork defsSize k st.toEvalState := by
  unfold chargeWorkFast chargeWork FastState.toEvalState; split <;> simp

private theorem fifoPushFast_toList (cap : Nat) (arr : Array Nat) (page : Nat) :
    (fifoPushFast cap arr page).toList = fifoPush cap arr.toList page := by
  unfold fifoPushFast fifoPush
  cases cap == 0
  · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Array.length_toList]
    split
    · simp
    · simp [Array.toList_extract, List.take_of_length_le]
  · simp

private theorem array_contains_eq_list_contains (arr : Array Nat) (p : Nat) :
    arr.contains p = arr.toList.contains p := by
  cases h : arr.toList.contains p
  · apply Bool.eq_false_iff.mpr; intro ha
    have hc : arr.toList.contains p = true :=
      List.contains_iff_mem.mpr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ha))
    rw [h] at hc; nomatch hc
  · exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (List.contains_iff_mem.mp h))

private theorem readFreshCellFast_sim (cfg : FarConfig) (cid : Nat) (st : FastState) :
    (readFreshCellFast cfg cid st).map FastState.toEvalState =
      readFreshCell cfg cid st.toEvalState := by
  unfold readFreshCellFast readFreshCell; dsimp only
  have hc := array_contains_eq_list_contains st.hotArr
    (if cfg.pageCells == 0 then cid else cid / cfg.pageCells)
  have hb : st.toEvalState.cellsBorn = st.cellsBorn := rfl
  have hl : st.toEvalState.coldLeft = st.coldLeft := rfl
  have hf : st.toEvalState.hotFifo = st.hotArr.toList := rfl
  rw [hb, hl, hf, ← hc]
  by_cases hw : cid + cfg.window > st.cellsBorn
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    cases st.hotArr.contains (if cfg.pageCells == 0 then cid else cid / cfg.pageCells)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcl : cfg.coldWork ≤ st.coldLeft <;> simp [hcl, FastState.toEvalState, fifoPushFast_toList]
    · simp

private theorem chargeCellReadFast_sim (cfg : FarConfig) (defsSize : Nat)
    (orig : State.Origin) (st : FastState) :
    (chargeCellReadFast cfg defsSize orig st).map FastState.toEvalState =
      chargeCellRead cfg defsSize orig st.toEvalState := by
  cases orig with
  | kept => exact chargeWorkFast_sim defsSize cfg.keptReadWork st
  | fresh cid => exact readFreshCellFast_sim cfg cid st

private theorem allocInjFast_sim (side : Bool) (a : State.PVal) (st : FastState) :
    let (pv, st') := allocInjFast side a st
    (pv, st'.toEvalState) = allocInj side a st.toEvalState := by
  unfold allocInjFast allocInj; rw [injHasCellFast_eq]; cases injHasCell a <;> rfl

private theorem stepChargeExp_sim (defsSize : Nat) (env : Array EnvEntry) (st : FastState)
    (kF : FastState → RawOutcome × Array EnvEntry × FastState)
    (kE : EvalState → RawOutcome × List EnvEntry × EvalState)
    (hk : ∀ s1, let (r, e', s') := kF s1; (r, e'.toList.reverse, s'.toEvalState) = kE s1.toEvalState) :
    (let (r, e', s') := match chargeWorkFast defsSize 1 st with
       | none => (RawOutcome.outOfWork, env, st) | some st1 => kF st1
     (r, e'.toList.reverse, s'.toEvalState)) =
    (match chargeWork defsSize 1 st.toEvalState with
     | none => (RawOutcome.outOfWork, env.toList.reverse, st.toEvalState) | some st1 => kE st1) := by
  have hch := chargeWorkFast_sim defsSize 1 st
  cases hcw : chargeWorkFast defsSize 1 st with
  | none => simp [hcw] at hch; rw [← hch]
  | some st1 => simp [hcw] at hch; rw [← hch]; exact hk st1

private theorem stepChargeFn_sim (defsSize : Nat) (st : FastState)
    (kF : FastState → RawOutcome × FastState)
    (kE : EvalState → RawOutcome × EvalState)
    (hk : ∀ s1, let (r, s') := kF s1; (r, s'.toEvalState) = kE s1.toEvalState) :
    (let (r, s') := match chargeWorkFast defsSize 1 st with
       | none => (RawOutcome.outOfWork, st) | some st1 => kF st1
     (r, s'.toEvalState)) =
    (match chargeWork defsSize 1 st.toEvalState with
     | none => (RawOutcome.outOfWork, st.toEvalState) | some st1 => kE st1) := by
  have hch := chargeWorkFast_sim defsSize 1 st
  cases hcw : chargeWorkFast defsSize 1 st with
  | none => simp [hcw] at hch; rw [← hch]
  | some st1 => simp [hcw] at hch; rw [← hch]; exact hk st1

private theorem stepCellReadFn_sim (cfg : FarConfig) (defsSize : Nat) (orig : State.Origin) (st : FastState)
    (kF : FastState → RawOutcome × FastState)
    (kE : EvalState → RawOutcome × EvalState)
    (hk : ∀ s1, let (r, s') := kF s1; (r, s'.toEvalState) = kE s1.toEvalState) :
    (let (r, s') := match chargeCellReadFast cfg defsSize orig st with
       | none => (RawOutcome.outOfWork, st) | some st1 => kF st1
     (r, s'.toEvalState)) =
    (match chargeCellRead cfg defsSize orig st.toEvalState with
     | none => (RawOutcome.outOfWork, st.toEvalState) | some st1 => kE st1) := by
  have hcr := chargeCellReadFast_sim cfg defsSize orig st
  cases hcc : chargeCellReadFast cfg defsSize orig st with
  | none => simp [hcc] at hcr; rw [← hcr]
  | some st1 => simp [hcc] at hcr; rw [← hcr]; exact hk st1

private theorem list_set_reverse (l : List EnvEntry) (i : Nat) (_hi : i < l.length) (x : EnvEntry) :
    (l.set (l.length - 1 - i) x).reverse = l.reverse.set i x := by
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  simp only [List.length_reverse, List.length_set] at hj1 hj2
  simp only [List.getElem_reverse, List.length_set]
  by_cases hji : j = i
  · subst hji; rw [List.getElem_set_self, List.getElem_set_self]
  · have hne : l.length - 1 - j ≠ l.length - 1 - i := by omega
    rw [List.getElem_set_ne hne.symm, List.getElem_set_ne (Ne.symm hji), List.getElem_reverse]

private theorem stepBinFast_sim (defsSize : Nat)
    (f1 : RawOutcome × Array EnvEntry × FastState)
    (e1 : RawOutcome × List EnvEntry × EvalState)
    (f2 : Array EnvEntry → FastState → RawOutcome × Array EnvEntry × FastState)
    (e2 : List EnvEntry → EvalState → RawOutcome × List EnvEntry × EvalState)
    (postF : State.PVal → State.PVal → Array EnvEntry → FastState →
      RawOutcome × Array EnvEntry × FastState)
    (postE : State.PVal → State.PVal → List EnvEntry → EvalState →
      RawOutcome × List EnvEntry × EvalState)
    (h1 : (f1.1, f1.2.1.toList.reverse, f1.2.2.toEvalState) = e1)
    (h2 : ∀ env1 st1,
      let (r2, env2, st2) := f2 env1 st1
      (r2, env2.toList.reverse, st2.toEvalState) = e2 env1.toList.reverse st1.toEvalState)
    (hp : ∀ p1 p2 env2 s3,
      let (ro, env3, s4) := postF p1 p2 env2 s3
      (ro, env3.toList.reverse, s4.toEvalState) = postE p1 p2 env2.toList.reverse s3.toEvalState) :
    (let (ro, envOut, stOut) := stepBinFast defsSize f1 f2 postF
     (ro, envOut.toList.reverse, stOut.toEvalState)) =
    (match e1.1 with
     | .val pv1 =>
       let (r2, env2, st2) := e2 e1.2.1 e1.2.2
       match r2 with
       | .val pv2 =>
         match chargeWork defsSize 1 st2 with
         | none => (RawOutcome.outOfWork, env2, st2)
         | some st3 => postE pv1 pv2 env2 st3
       | other => (other, env2, st2)
     | other => (other, e1.2.1, e1.2.2)) := by
  unfold stepBinFast
  rcases f1 with ⟨r1, env1, st1⟩; subst h1
  cases r1 with
  | val pv1 =>
    dsimp only
    have ih2 := h2 env1 st1
    rcases hf2 : f2 env1 st1 with ⟨r2, env2, st2⟩
    simp only [hf2] at ih2; rw [← ih2]
    cases r2 with
    | val pv2 =>
      dsimp only
      have hch := chargeWorkFast_sim defsSize 1 st2
      cases hcw : chargeWorkFast defsSize 1 st2 with
      | none => simp [hcw] at hch; rw [← hch]
      | some st3 =>
        simp [hcw] at hch; rw [← hch]; dsimp only
        have hps := hp pv1 pv2 env2 st3
        rcases hpF : postF pv1 pv2 env2 st3 with ⟨ro, env3, st4⟩
        simp only [hpF] at hps; rw [← hps]
    | _ => rfl
  | _ => rfl

mutual

theorem evalExpFastAux_sim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : Array EnvEntry) (isTail : Bool) (e : Exp) (st : FastState),
      let (res, env', st') := evalExpFastAux cfg order defs fuel env isTail e st
      (res, env'.toList.reverse, st'.toEvalState) =
        evalExpAux cfg order defs fuel env.toList.reverse isTail e st.toEvalState
  | 0, _, _, _, _ => rfl
  | fuel + 1, env, isTail, e, st => by
    have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
    cases e with
    | one => rfl
    | num n =>
      simp only [evalExpFastAux, evalExpAux]
      exact stepChargeExp_sim defs.size env st _ _ (fun _ => rfl)
    | var i =>
      simp only [evalExpFastAux, evalExpAux]
      by_cases hi : i < env.size
      · simp only [hi, ↓reduceDIte]
        have hlen : env.toList.length = env.size := Array.length_toList
        have hget : env.toList.reverse[i]? = some (env[env.size - 1 - i]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_reverse]; simp [hlen]
        rw [hget]; dsimp only
        have hset : ∀ x, (env.set (env.size - 1 - i) x).toList.reverse =
            env.toList.reverse.set i x := fun x => by
          rw [Array.toList_set]; simpa [hlen] using list_set_reverse env.toList i (by omega) x
        cases (env[env.size - 1 - i]'(by omega)).use with
        | never => rfl
        | once =>
          cases (env[env.size - 1 - i]'(by omega)).used
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hset]
          · rfl
        | many =>
          cases (env[env.size - 1 - i]'(by omega)).used
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hset]
          · simp only [↓reduceIte]; exact stepChargeExp_sim defs.size env st _ _ (fun _ => rfl)
      · simp only [hi, ↓reduceDIte]; rw [List.getElem?_eq_none (by simp; omega)]
    | inj side sub =>
      simp only [evalExpFastAux, evalExpAux]
      have ih := evalExpFastAux_sim cfg order defs fuel env false sub st
      rcases h1 : evalExpFastAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at ih; rw [← ih]
      cases res with
      | val pv =>
        dsimp only
        exact stepChargeExp_sim defs.size env1 st1 _ _ fun st2 => by
          have hal := allocInjFast_sim side pv st2
          rcases hai : allocInjFast side pv st2 with ⟨pv', st3⟩
          simp only [hai] at hal; rw [← hal]
      | _ => rfl
    | tup a b =>
      simp only [evalExpFastAux, evalExpAux]; cases order <;> dsimp only
      · exact stepBinFast_sim defs.size _ _ (fun e1 s1 => evalExpFastAux cfg .leftToRight defs fuel e1 false b s1)
          (fun e1 s1 => evalExpAux cfg .leftToRight defs fuel e1 false b s1)
          (fun p1 p2 e2 s3 => let (pvt, s4) := allocTupFast p1 p2 s3; (.val pvt, e2, s4))
          (fun p1 p2 e2 s3 => let (pvt, s4) := allocTup p1 p2 s3; (.val pvt, e2, s4))
          (evalExpFastAux_sim cfg .leftToRight defs fuel env false a st)
          (fun e1 s1 => evalExpFastAux_sim cfg .leftToRight defs fuel e1 false b s1) (fun _ _ _ _ => rfl)
      · exact stepBinFast_sim defs.size _ _ (fun e1 s1 => evalExpFastAux cfg .rightToLeft defs fuel e1 false a s1)
          (fun e1 s1 => evalExpAux cfg .rightToLeft defs fuel e1 false a s1)
          (fun p1 p2 e2 s3 => let (pvt, s4) := allocTupFast p2 p1 s3; (.val pvt, e2, s4))
          (fun p1 p2 e2 s3 => let (pvt, s4) := allocTup p2 p1 s3; (.val pvt, e2, s4))
          (evalExpFastAux_sim cfg .rightToLeft defs fuel env false b st)
          (fun e1 s1 => evalExpFastAux_sim cfg .rightToLeft defs fuel e1 false a s1) (fun _ _ _ _ => rfl)
    | opr op a b =>
      simp only [evalExpFastAux, evalExpAux]; cases order <;> dsimp only
      · exact stepBinFast_sim defs.size _ _ (fun e1 s1 => evalExpFastAux cfg .leftToRight defs fuel e1 false b s1)
          (fun e1 s1 => evalExpAux cfg .leftToRight defs fuel e1 false b s1)
          (fun p1 p2 e2 s3 => match p1, p2 with | .num x, .num y => (.val (opValToPVal (op.apply x y)), e2, s3) | _, _ => (.typeErr, e2, s3))
          (fun p1 p2 e2 s3 => match p1, p2 with | .num x, .num y => (.val (opValToPVal (op.apply x y)), e2, s3) | _, _ => (.typeErr, e2, s3))
          (evalExpFastAux_sim cfg .leftToRight defs fuel env false a st)
          (fun e1 s1 => evalExpFastAux_sim cfg .leftToRight defs fuel e1 false b s1) (fun p1 p2 _ _ => by cases p1 <;> cases p2 <;> rfl)
      · exact stepBinFast_sim defs.size _ _ (fun e1 s1 => evalExpFastAux cfg .rightToLeft defs fuel e1 false a s1)
          (fun e1 s1 => evalExpAux cfg .rightToLeft defs fuel e1 false a s1)
          (fun p1 p2 e2 s3 => match p2, p1 with | .num x, .num y => (.val (opValToPVal (op.apply x y)), e2, s3) | _, _ => (.typeErr, e2, s3))
          (fun p1 p2 e2 s3 => match p2, p1 with | .num x, .num y => (.val (opValToPVal (op.apply x y)), e2, s3) | _, _ => (.typeErr, e2, s3))
          (evalExpFastAux_sim cfg .rightToLeft defs fuel env false b st)
          (fun e1 s1 => evalExpFastAux_sim cfg .rightToLeft defs fuel e1 false a s1) (fun p1 p2 _ _ => by cases p2 <;> cases p1 <;> rfl)
    | call f arg =>
      simp only [evalExpFastAux, evalExpAux]
      have iha := evalExpFastAux_sim cfg order defs fuel env false arg st
      rcases ha : evalExpFastAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at iha; rw [← iha]
      cases rarg with
      | val pv =>
        dsimp only; cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact stepChargeExp_sim defs.size env1 st1 _ _ fun st2 => by
            cases defs[f]? with
            | none => rfl
            | some df =>
              dsimp only; cases df.arg.isSome
              · rfl
              · simp only [↓reduceIte]
                let stCall : FastState :=
                  { st2 with stackDepth := st2.stackDepth + 1, peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have hcall_eq : stCall.toEvalState = { st2.toEvalState with
                    stackDepth := st2.toEvalState.stackDepth + 1
                    peakStack := Nat.max st2.toEvalState.peakStack (st2.toEvalState.stackDepth + 1) } := rfl
                have ihf := evalFnFastAux_sim cfg order defs fuel #[] [pv] df.tree stCall
                rcases hf : evalFnFastAux cfg order defs fuel #[] [pv] df.tree stCall with ⟨rf, st3⟩
                simp only [hf, hcall_eq, hempty] at ihf; rw [← ihf]; rfl
        · simp only [↓reduceIte]
          cases defs[f]? with
          | none => rfl
          | some df =>
            dsimp only; cases df.arg.isSome
            · rfl
            · simp only [↓reduceIte]
              have ihf := evalFnFastAux_sim cfg order defs fuel #[] [pv] df.tree st1
              rcases hf : evalFnFastAux cfg order defs fuel #[] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf, hempty] at ihf; rw [← ihf]
      | _ => rfl
    | const c =>
      simp only [evalExpFastAux, evalExpAux]; cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact stepChargeExp_sim defs.size env st _ _ fun st1 => by
          cases defs[c]? with
          | none => rfl
          | some dc =>
            rcases dc with ⟨arg, ret, tree⟩; cases arg with
            | some _ => rfl
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let stCall : FastState :=
                  { st1 with stackDepth := st1.stackDepth + 1, peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have hcall_eq : stCall.toEvalState = { st1.toEvalState with
                    stackDepth := st1.toEvalState.stackDepth + 1
                    peakStack := Nat.max st1.toEvalState.peakStack (st1.toEvalState.stackDepth + 1) } := rfl
                have ihe := evalExpFastAux_sim cfg order defs fuel #[] true ec stCall
                rcases he : evalExpFastAux cfg order defs fuel #[] true ec stCall with ⟨rc, envc, st2⟩
                simp only [he, hcall_eq, hempty] at ihe; rw [← ihe]; rfl
              | _ => rfl
      · simp only [↓reduceIte]
        have hcf : (st.toEvalState.constFuel == 0) = (st.constFuel == 0) := rfl
        rw [hcf]; cases st.constFuel == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases defs[c]? with
          | none => rfl
          | some dc =>
            rcases dc with ⟨arg, ret, tree⟩; cases arg with
            | some _ => rfl
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let st1 : FastState := { st with constFuel := st.constFuel - 1 }
                have h1 : st1.toEvalState = { st.toEvalState with constFuel := st.toEvalState.constFuel - 1 } := rfl
                have ihe := evalExpFastAux_sim cfg order defs fuel #[] true ec st1
                rcases he : evalExpFastAux cfg order defs fuel #[] true ec st1 with ⟨rc, envc, st2⟩
                simp only [he, h1, hempty] at ihe; rw [← ihe]
              | _ => rfl
        · rfl

theorem evalFnFastAux_sim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : Array EnvEntry) (todo : List State.PVal) (fn : Fn) (st : FastState),
      let (res, st') := evalFnFastAux cfg order defs fuel env todo fn st
      (res, st'.toEvalState) =
        evalFnAux cfg order defs fuel env.toList.reverse todo fn st.toEvalState
  | 0, _, _, _, _ => rfl
  | fuel + 1, env, todo, fn, st => by
    cases fn with
    | body e =>
      simp only [evalFnFastAux, evalFnAux]; cases todo with
      | nil =>
        dsimp only
        have ihe := evalExpFastAux_sim cfg order defs fuel env true e st
        rcases he : evalExpFastAux cfg order defs fuel env true e st with ⟨re, env1, st1⟩
        simp only [he] at ihe; rw [← ihe]
      | cons _ _ => rfl
    | lam use body =>
      simp only [evalFnFastAux, evalFnAux]; cases todo with
      | nil => rfl
      | cons pv rest =>
        exact stepChargeFn_sim defs.size st _ _ fun st1 => by
          let entry : EnvEntry := { val := pv, use := use, used := false }
          have hpush : (env.push entry).toList.reverse = entry :: env.toList.reverse := by simp
          have ih := evalFnFastAux_sim cfg order defs fuel (env.push entry) rest body st1
          rw [hpush] at ih; exact ih
    | uni body =>
      simp only [evalFnFastAux, evalFnAux]; cases todo with
      | nil => rfl
      | cons pv rest =>
        exact stepChargeFn_sim defs.size st _ _ fun st1 => by
          cases pv with | one => exact evalFnFastAux_sim cfg order defs fuel env rest body st1 | _ => rfl
    | get body =>
      simp only [evalFnFastAux, evalFnAux]; cases todo with
      | nil => rfl
      | cons pv rest =>
        exact stepChargeFn_sim defs.size st _ _ fun st1 => by
          cases pv with
          | tup orig a b =>
            exact stepCellReadFn_sim cfg defs.size orig st1 _ _ fun st2 =>
              evalFnFastAux_sim cfg order defs fuel env (a :: b :: rest) body st2
          | _ => rfl
    | mat l r =>
      simp only [evalFnFastAux, evalFnAux]; cases todo with
      | nil => rfl
      | cons pv rest =>
        exact stepChargeFn_sim defs.size st _ _ fun st1 => by
          cases pv with
          | inj orig side inner =>
            dsimp only; cases (if side then r else l) with
            | none => rfl
            | some armFn =>
              dsimp only; rw [injHasCellFast_eq]
              cases startsWithErase armFn || !(injHasCell inner)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact stepCellReadFn_sim cfg defs.size orig st1 _ _ fun st2 =>
                  evalFnFastAux_sim cfg order defs fuel env (inner :: rest) armFn st2
              · exact evalFnFastAux_sim cfg order defs fuel env (inner :: rest) armFn st1
          | _ => rfl

end

/-- Exact behavioral equivalence between `evalDefFromFarFast` and `evalDefFromFar`. -/
theorem evalDefFromFarFast_eq (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) :
    evalDefFromFarFast cfg order defs d arg? w far = evalDefFromFar cfg order defs d arg? w far := by
  unfold evalDefFromFarFast evalDefFromFar
  have hinit : (FastState.initFromFar defs.size w far).toEvalState =
      EvalState.initFromFar defs.size w far := FastState.toEvalState_initFromFar defs.size w far
  have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
  cases d.arg <;> cases arg?
  · cases d.tree with
    | body e =>
      dsimp only
      have ihe := evalExpFastAux_sim cfg order defs (initialFuel defs (.body e) w) #[] true e
        (FastState.initFromFar defs.size w far)
      rcases he : evalExpFastAux cfg order defs (initialFuel defs (.body e) w) #[] true e
        (FastState.initFromFar defs.size w far) with ⟨re, env1, st1⟩
      simp only [he, hempty, hinit] at ihe; rw [← ihe]
    | _ => simp [hinit]
  · simp [hinit]
  · simp [hinit]
  · rename_i pv; dsimp only
    have ihf := evalFnFastAux_sim cfg order defs (initialFuel defs d.tree w) #[] [pv] d.tree
      (FastState.initFromFar defs.size w far)
    rcases hf : evalFnFastAux cfg order defs (initialFuel defs d.tree w) #[] [pv] d.tree
      (FastState.initFromFar defs.size w far) with ⟨rf, st1⟩
    simp only [hf, hempty, hinit] at ihf; rw [← ihf]

@[csimp] theorem evalDefFromFar_eq_evalDefFromFarFast : @evalDefFromFar = @evalDefFromFarFast := by
  funext cfg order defs d arg? w far; exact (evalDefFromFarFast_eq cfg order defs d arg? w far).symm

theorem evalPValFromFarFast_eq (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) (far : FarState) :
    evalPValFromFarFast defs d pv w far = evalPValFromFar defs d pv w far :=
  evalDefFromFarFast_eq FarConfig.default .leftToRight defs d (some pv) w far

@[csimp] theorem evalPValFromFar_eq_evalPValFromFarFast : @evalPValFromFar = @evalPValFromFarFast := by
  funext defs d pv w far; exact (evalPValFromFarFast_eq defs d pv w far).symm

/-- Exact behavioral equivalence between `evalDefWithFast` and `evalDefWith`
(corollary of `evalDefFromFarFast_eq` at `FarState.init w`). -/
theorem evalDefWithFast_eq (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) :
    evalDefWithFast cfg order defs d arg? w = evalDefWith cfg order defs d arg? w :=
  (congrArg FarRunReport.toRunReport
    (evalDefFromFarFast_eq cfg order defs d arg? w (FarState.init w))).trans
    (evalDefWith_eq_fromFar cfg order defs d arg? w).symm

@[csimp] theorem evalDefWith_eq_evalDefWithFast : @evalDefWith = @evalDefWithFast := by
  funext cfg order defs d arg? w; exact (evalDefWithFast_eq cfg order defs d arg? w).symm

theorem evalWithFast_eq (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (pv : State.PVal) (w : Nat) :
    evalWithFast cfg order defs d pv w = evalWith cfg order defs d pv w :=
  evalDefWithFast_eq cfg order defs d (some pv) w

@[csimp] theorem evalWith_eq_evalWithFast : @evalWith = @evalWithFast := by
  funext cfg order defs d pv w; exact (evalWithFast_eq cfg order defs d pv w).symm

theorem evalPValFast_eq (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) :
    evalPValFast defs d pv w = evalPVal defs d pv w :=
  evalWithFast_eq FarConfig.default .leftToRight defs d pv w

@[csimp] theorem evalPVal_eq_evalPValFast : @evalPVal = @evalPValFast := by
  funext defs d pv w; exact (evalPValFast_eq defs d pv w).symm

theorem evalFast_eq_eval (defs : Array Def) (d : Def) (v : Val) (w : Nat) :
    evalFast defs d v w = eval defs d v w :=
  evalPValFast_eq defs d (State.PVal.ofKept v) w

@[csimp] theorem eval_eq_evalFast : @eval = @evalFast := by
  funext defs d v w; exact (evalFast_eq_eval defs d v w).symm

/-! ## Budget Monotonicity (`evalDefFromFar_budgets_le`, `evalPValFromFar_work_le`) -/

private abbrev BudgetsLe (s0 s1 : EvalState) : Prop :=
  s1.workLeft ≤ s0.workLeft ∧ s1.coldLeft ≤ s0.coldLeft

private theorem BudgetsLe.refl (s : EvalState) : BudgetsLe s s := ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem BudgetsLe.trans {a b c : EvalState} (h1 : BudgetsLe a b) (h2 : BudgetsLe b c) :
    BudgetsLe a c := ⟨Nat.le_trans h2.1 h1.1, Nat.le_trans h2.2 h1.2⟩

private theorem chargeWork_budgets_le {defsSize k : Nat} {st st' : EvalState}
    (h : chargeWork defsSize k st = some st') : BudgetsLe st st' := by
  unfold chargeWork at h; split at h
  · cases h; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  · cases h

private theorem readFreshCell_budgets_le {cfg : FarConfig} {cid : Nat} {st st' : EvalState}
    (h : readFreshCell cfg cid st = some st') : BudgetsLe st st' := by
  unfold readFreshCell at h
  by_cases hw : cid + cfg.window > st.cellsBorn
  · simp [hw] at h; subst h; exact .refl _
  · simp only [hw, ↓reduceIte] at h
    cases hcont : st.hotFifo.contains (if cfg.pageCells == 0 then cid else cid / cfg.pageCells)
    · rw [hcont] at h
      by_cases hcl : cfg.coldWork ≤ st.coldLeft
      · simp [hcl] at h; subst h; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
      · simp [hcl] at h
    · rw [hcont] at h; simp at h; subst h; exact .refl _

private theorem chargeCellRead_budgets_le {cfg : FarConfig} {defsSize : Nat}
    {orig : State.Origin} {st st' : EvalState}
    (h : chargeCellRead cfg defsSize orig st = some st') : BudgetsLe st st' := by
  cases orig with
  | kept => exact chargeWork_budgets_le h
  | fresh cid => exact readFreshCell_budgets_le h

private theorem allocInj_budgets_le (side : Bool) (a : State.PVal) (st : EvalState) :
    BudgetsLe st (allocInj side a st).2 := by unfold allocInj; split <;> exact .refl _

private theorem bin_budgets_le (defsSize : Nat)
    (rA : RawOutcome × List EnvEntry × EvalState)
    (fB : List EnvEntry → EvalState → RawOutcome × List EnvEntry × EvalState)
    (post : State.PVal → State.PVal → List EnvEntry → EvalState →
      RawOutcome × List EnvEntry × EvalState)
    (st : EvalState) (hA : BudgetsLe st rA.2.2)
    (hB : ∀ e1 s1, BudgetsLe s1 (fB e1 s1).2.2)
    (hp : ∀ p1 p2 e2 s3, BudgetsLe s3 (post p1 p2 e2 s3).2.2) :
    BudgetsLe st
      (match rA.1 with
       | .val pv1 =>
         let (r2, env2, st2) := fB rA.2.1 rA.2.2
         match r2 with
         | .val pv2 =>
           match chargeWork defsSize 1 st2 with
           | none => (RawOutcome.outOfWork, env2, st2)
           | some st3 => post pv1 pv2 env2 st3
         | other => (other, env2, st2)
       | other => (other, rA.2.1, rA.2.2)).2.2 := by
  rcases rA with ⟨r1, env1, st1⟩
  cases r1 with
  | val pv1 =>
    dsimp only; have hb := hB env1 st1
    rcases h2 : fB env1 st1 with ⟨r2, env2, st2⟩; rw [h2] at hb
    cases r2 with
    | val pv2 =>
      dsimp only; cases hcw : chargeWork defsSize 1 st2 with
      | none => exact hA.trans hb
      | some st3 => exact hA.trans (hb.trans ((chargeWork_budgets_le hcw).trans (hp pv1 pv2 env2 st3)))
    | _ => exact hA.trans hb
  | _ => exact hA

mutual

private theorem evalExpAux_budgets_le_direct (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      BudgetsLe st (evalExpAux cfg order defs fuel env isTail e st).2.2
  | 0, _, _, _, st => .refl st
  | fuel + 1, env, isTail, e, st => by
    cases e with
    | one => exact .refl st
    | num n =>
      simp only [evalExpAux]; cases hcw : chargeWork defs.size 1 st with
      | none => exact .refl st | some _ => exact chargeWork_budgets_le hcw
    | var i =>
      simp only [evalExpAux]; cases env[i]? with
      | none => exact .refl st
      | some entry =>
        rcases entry with ⟨_, use, used⟩; cases use <;> cases used <;> try exact .refl st
        simp only [↓reduceIte]; cases hcw : chargeWork defs.size 1 st with
        | none => exact .refl st | some _ => exact chargeWork_budgets_le hcw
    | inj side sub =>
      simp only [evalExpAux]
      have ih := evalExpAux_budgets_le_direct cfg order defs fuel env false sub st
      rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨r1, env1, st1⟩; rw [h1] at ih
      cases r1 with
      | val pv =>
        dsimp only; cases hcw : chargeWork defs.size 1 st1 with
        | none => exact ih
        | some st2 => exact ih.trans ((chargeWork_budgets_le hcw).trans (allocInj_budgets_le side pv st2))
      | _ => exact ih
    | tup a b =>
      simp only [evalExpAux]; cases order <;> dsimp only
      · exact bin_budgets_le defs.size _ _ (fun p1 p2 e2 s3 => let (pvt, s4) := allocTup p1 p2 s3; (.val pvt, e2, s4)) st
          (evalExpAux_budgets_le_direct cfg .leftToRight defs fuel env false a st)
          (fun e1 s1 => evalExpAux_budgets_le_direct cfg .leftToRight defs fuel e1 false b s1) (fun _ _ _ s3 => .refl s3)
      · exact bin_budgets_le defs.size _ _ (fun p1 p2 e2 s3 => let (pvt, s4) := allocTup p2 p1 s3; (.val pvt, e2, s4)) st
          (evalExpAux_budgets_le_direct cfg .rightToLeft defs fuel env false b st)
          (fun e1 s1 => evalExpAux_budgets_le_direct cfg .rightToLeft defs fuel e1 false a s1) (fun _ _ _ s3 => .refl s3)
    | opr op a b =>
      simp only [evalExpAux]; cases order <;> dsimp only
      · exact bin_budgets_le defs.size _ _
          (fun p1 p2 e2 s3 => match p1, p2 with | .num x, .num y => (.val (opValToPVal (op.apply x y)), e2, s3) | _, _ => (.typeErr, e2, s3)) st
          (evalExpAux_budgets_le_direct cfg .leftToRight defs fuel env false a st)
          (fun e1 s1 => evalExpAux_budgets_le_direct cfg .leftToRight defs fuel e1 false b s1)
          (fun p1 p2 _ s3 => by cases p1 <;> cases p2 <;> exact .refl s3)
      · exact bin_budgets_le defs.size _ _
          (fun p1 p2 e2 s3 => match p2, p1 with | .num x, .num y => (.val (opValToPVal (op.apply x y)), e2, s3) | _, _ => (.typeErr, e2, s3)) st
          (evalExpAux_budgets_le_direct cfg .rightToLeft defs fuel env false b st)
          (fun e1 s1 => evalExpAux_budgets_le_direct cfg .rightToLeft defs fuel e1 false a s1)
          (fun p1 p2 _ s3 => by cases p2 <;> cases p1 <;> exact .refl s3)
    | call f arg =>
      simp only [evalExpAux]
      have iha := evalExpAux_budgets_le_direct cfg order defs fuel env false arg st
      rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩; rw [ha] at iha
      cases rarg with
      | val pv =>
        dsimp only; cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]; cases hcw : chargeWork defs.size 1 st1 with
          | none => exact iha
          | some st2 =>
            have h12 := iha.trans (chargeWork_budgets_le hcw); dsimp only; cases defs[f]? with
            | none => exact h12
            | some df =>
              dsimp only; cases df.arg.isSome
              · exact h12
              · simp only [↓reduceIte]
                let stCall := { st2 with stackDepth := st2.stackDepth + 1, peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have ihf := evalFnAux_budgets_le_direct cfg order defs fuel [] [pv] df.tree stCall
                rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree stCall with ⟨rf, st3⟩
                rw [hf] at ihf; exact h12.trans ihf
        · simp only [↓reduceIte]; cases defs[f]? with
          | none => exact iha
          | some df =>
            dsimp only; cases df.arg.isSome
            · exact iha
            · simp only [↓reduceIte]
              have ihf := evalFnAux_budgets_le_direct cfg order defs fuel [] [pv] df.tree st1
              rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree st1 with ⟨rf, st2⟩
              rw [hf] at ihf; exact iha.trans ihf
      | _ => exact iha
    | const c =>
      simp only [evalExpAux]; cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases hcw : chargeWork defs.size 1 st with
        | none => exact .refl st
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw; dsimp only; cases defs[c]? with
          | none => exact h1
          | some dc =>
            rcases dc with ⟨arg, _, tree⟩; cases arg with
            | some _ => exact h1
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let stCall := { st1 with stackDepth := st1.stackDepth + 1, peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have ihe := evalExpAux_budgets_le_direct cfg order defs fuel [] true ec stCall
                rcases he : evalExpAux cfg order defs fuel [] true ec stCall with ⟨_, _, st2⟩
                rw [he] at ihe; exact h1.trans ihe
              | _ => exact h1
      · simp only [↓reduceIte]; cases st.constFuel == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; cases defs[c]? with
          | none => exact .refl st
          | some dc =>
            rcases dc with ⟨arg, _, tree⟩; cases arg with
            | some _ => exact .refl st
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                have ihe := evalExpAux_budgets_le_direct cfg order defs fuel [] true ec { st with constFuel := st.constFuel - 1 }
                rcases he : evalExpAux cfg order defs fuel [] true ec { st with constFuel := st.constFuel - 1 } with ⟨_, _, st2⟩
                rw [he] at ihe; exact ihe
              | _ => exact .refl st
        · exact .refl st

private theorem evalFnAux_budgets_le_direct (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      BudgetsLe st (evalFnAux cfg order defs fuel env todo fn st).2
  | 0, _, _, _, st => .refl st
  | fuel + 1, env, todo, fn, st => by
    cases fn with
    | body e =>
      simp only [evalFnAux]; cases todo with
      | nil =>
        dsimp only; have ihe := evalExpAux_budgets_le_direct cfg order defs fuel env true e st
        rcases he : evalExpAux cfg order defs fuel env true e st with ⟨_, _, st1⟩; rw [he] at ihe; exact ihe
      | cons _ _ => exact .refl st
    | lam use body =>
      simp only [evalFnAux]; cases todo with
      | nil => exact .refl st
      | cons pv rest =>
        dsimp only; cases hcw : chargeWork defs.size 1 st with
        | none => exact .refl st
        | some st1 =>
          exact (chargeWork_budgets_le hcw).trans
            (evalFnAux_budgets_le_direct cfg order defs fuel ({ val := pv, use := use, used := false } :: env) rest body st1)
    | uni body =>
      simp only [evalFnAux]; cases todo with
      | nil => exact .refl st
      | cons pv rest =>
        dsimp only; cases hcw : chargeWork defs.size 1 st with
        | none => exact .refl st
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw
          cases pv with | one => exact h1.trans (evalFnAux_budgets_le_direct cfg order defs fuel env rest body st1) | _ => exact h1
    | get body =>
      simp only [evalFnAux]; cases todo with
      | nil => exact .refl st
      | cons pv rest =>
        dsimp only; cases hcw : chargeWork defs.size 1 st with
        | none => exact .refl st
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw; cases pv with
          | tup orig a b =>
            dsimp only; cases hcc : chargeCellRead cfg defs.size orig st1 with
            | none => exact h1
            | some st2 =>
              exact h1.trans ((chargeCellRead_budgets_le hcc).trans
                (evalFnAux_budgets_le_direct cfg order defs fuel env (a :: b :: rest) body st2))
          | _ => exact h1
    | mat l r =>
      simp only [evalFnAux]; cases todo with
      | nil => exact .refl st
      | cons pv rest =>
        dsimp only; cases hcw : chargeWork defs.size 1 st with
        | none => exact .refl st
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw; cases pv with
          | inj orig side inner =>
            dsimp only; cases (if side then r else l) with
            | none => exact h1
            | some armFn =>
              dsimp only; cases startsWithErase armFn || !(injHasCell inner)
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases hcc : chargeCellRead cfg defs.size orig st1 with
                | none => exact h1
                | some st2 =>
                  exact h1.trans ((chargeCellRead_budgets_le hcc).trans
                    (evalFnAux_budgets_le_direct cfg order defs fuel env (inner :: rest) armFn st2))
              · exact h1.trans (evalFnAux_budgets_le_direct cfg order defs fuel env (inner :: rest) armFn st1)
          | _ => exact h1

end

theorem evalExpAux_budgets_le (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    (fuel : Nat) (env env' : List EnvEntry) (isTail : Bool) (e : Exp)
    (st st' : EvalState) (res : RawOutcome)
    (h : evalExpAux cfg order defs fuel env isTail e st = (res, env', st')) :
    st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft := by
  have hd := evalExpAux_budgets_le_direct cfg order defs fuel env isTail e st; rw [h] at hd; exact hd

theorem evalFnAux_budgets_le (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn)
    (st st' : EvalState) (res : RawOutcome)
    (h : evalFnAux cfg order defs fuel env todo fn st = (res, st')) :
    st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft := by
  have hd := evalFnAux_budgets_le_direct cfg order defs fuel env todo fn st; rw [h] at hd; exact hd

theorem evalDefFromFar_budgets_le (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) :
    (evalDefFromFar cfg order defs d arg? w far).rawWorkLeft ≤ w ∧
    (evalDefFromFar cfg order defs d arg? w far).far.coldLeft ≤ far.coldLeft := by
  unfold evalDefFromFar
  cases d.arg <;> cases arg?
  · cases d.tree with
    | body e =>
      exact evalExpAux_budgets_le_direct cfg order defs (initialFuel defs (.body e) w) [] true e
        (EvalState.initFromFar defs.size w far)
    | _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rename_i pv
    exact evalFnAux_budgets_le_direct cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.initFromFar defs.size w far)

theorem evalDefFromFar_work_le {cfg : FarConfig} {order : EvalOrder} {defs : Array Def} {d : Def}
    {arg? : Option State.PVal} {w : Nat} {far : FarState} {pv : State.PVal}
    (_h : (evalDefFromFar cfg order defs d arg? w far).rawOutcome = .val pv) :
    (evalDefFromFar cfg order defs d arg? w far).rawWorkLeft ≤ w ∧
    (evalDefFromFar cfg order defs d arg? w far).far.coldLeft ≤ far.coldLeft :=
  evalDefFromFar_budgets_le cfg order defs d arg? w far

theorem evalPValFromFar_work_le {defs : Array Def} {d : Def} {pv pvOut : State.PVal}
    {w : Nat} {far : FarState}
    (h : (evalPValFromFar defs d pv w far).rawOutcome = .val pvOut) :
    (evalPValFromFar defs d pv w far).rawWorkLeft ≤ w ∧
    (evalPValFromFar defs d pv w far).far.coldLeft ≤ far.coldLeft :=
  evalDefFromFar_work_le h

end Kindliad.NanoBend
