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
- Explicit call-stack high-water mark (`peakStack`) and fresh cell birth counter (`cellsBorn`).
- Unboxed `Array`-backed fast runner (`evalDefWithFast`, `evalFast`) following the pre-push
  `Array.size` / pre-check `RC = 1` linear update discipline, linked to the reference evaluator by
  proved `@[csimp]` theorems (`evalDefWith_eq_evalDefWithFast`, `eval_eq_evalFast`).
-/

namespace Kindliad.NanoBend

/-! ## Evaluation Order, `Far` Configuration, and Outcomes -/

/-- Evaluation order for binary subexpressions (`Exp.tup`, `Exp.opr`).
`leftToRight` is `kindliad`'s normative deterministic order. -/
inductive EvalOrder where
  | leftToRight
  | rightToLeft
  deriving DecidableEq, Repr, Inhabited

/-- Parameters of `SPEC.md` §6 kept-memory and `Far` working-set pricing. -/
structure FarConfig where
  /-- Fresh birth window (`2^18`: last `window - 1` born cells read for free). -/
  window : Nat := 2 ^ 18
  /-- Cells per birth-order page (`2^10`). -/
  pageCells : Nat := 2 ^ 10
  /-- Capacity of the cold-entered FIFO hot-page set (`2^8`). -/
  hotPages : Nat := 2 ^ 8
  /-- Work counted against the declared budget per cold read (`2^8`). -/
  coldWork : Nat := 2 ^ 8
  /-- Work paid per read of an `Origin.kept` cell (`2^7`). -/
  keptReadWork : Nat := 2 ^ 7
  deriving DecidableEq, Repr, Inhabited

def FarConfig.default : FarConfig := {}

/-- 4-way semantic evaluation result. `.typeErr` is strictly separated from `.noArm`. -/
inductive StepOutcome where
  | done (v : Val) (left : Nat)
  | noArm
  | outOfWork
  | typeErr
  deriving DecidableEq, Repr, Inhabited

/-- Complete telemetry and outcome report for a NanoBend evaluation. -/
structure RunReport where
  outcome : StepOutcome
  pval : Option State.PVal
  peakStack : Nat
  cellsBorn : Nat
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## Machine State, Environment, and Exact Work / `Far` Helpers -/

/-- Scope binding for a `Fn.lam` parameter. -/
structure EnvEntry where
  val : State.PVal
  use : Use
  used : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Mutable machine state threaded through NanoBend evaluation. -/
structure EvalState where
  /-- Remaining step + kept-read work (`w - workSpent`). -/
  workLeft : Nat
  /-- Remaining cold-read budget (`w - coldCharges`, per `SPEC.md` §6 L315-318). -/
  coldLeft : Nat
  /-- Bound on consecutive zero-work tail `.const` hops (`defs.size`). -/
  constFuel : Nat
  /-- Current active call-stack depth (`≥ 1`). -/
  stackDepth : Nat
  /-- High-water mark of `stackDepth` observed during the run. -/
  peakStack : Nat
  /-- Total fresh heap cells allocated so far in this run (also next birth ID). -/
  cellsBorn : Nat
  /-- FIFO queue of hot birth-order page IDs entered by prior cold reads (oldest at head). -/
  hotFifo : List Nat
  /-- Cumulative `Far` cold-read work counted so far (`2^8` per cold read). -/
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Remaining work left after spending `max(workSpent, coldCharges)` (`SPEC.md` §6 L316-318). -/
def EvalState.remWork (st : EvalState) : Nat :=
  Nat.min st.workLeft st.coldLeft

def EvalState.init (defsSize w : Nat) : EvalState where
  workLeft := w
  coldLeft := w
  constFuel := defsSize
  stackDepth := 1
  peakStack := 1
  cellsBorn := 0
  hotFifo := []
  coldCharges := 0

/-- Charge `k` units of step/kept-read work; resets `constFuel` to `defsSize` when `k > 0`. -/
def chargeWork (defsSize k : Nat) (st : EvalState) : Option EvalState :=
  if k ≤ st.workLeft then
    some { st with
      workLeft := st.workLeft - k
      constFuel := if k > 0 then defsSize else st.constFuel }
  else
    none

/-- Push `page` onto a FIFO list capped at `cap` entries (evicting head when full). -/
def fifoPush (cap : Nat) (fifo : List Nat) (page : Nat) : List Nat :=
  if cap == 0 then
    []
  else if fifo.length < cap then
    fifo ++ [page]
  else
    fifo.drop 1 ++ [page]

/-- Price a read of fresh cell `cid` under `FarConfig` (`SPEC.md` §6 L311-318). -/
def readFreshCell (cfg : FarConfig) (cid : Nat) (st : EvalState) : Option EvalState :=
  if cid + cfg.window > st.cellsBorn then
    some st
  else
    let page := if cfg.pageCells == 0 then cid else cid / cfg.pageCells
    if st.hotFifo.contains page then
      some st
    else if cfg.coldWork ≤ st.coldLeft then
      some { st with
        coldLeft := st.coldLeft - cfg.coldWork
        hotFifo := fifoPush cfg.hotPages st.hotFifo page
        coldCharges := st.coldCharges + cfg.coldWork }
    else
      none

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

/-- Convert a pure `Val` returned by `Op.apply` (`num` or `ofBool`) into a fresh `PVal`
without extra cell birth (`num` and single sign over `$` occupy `0` cells). -/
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

/-- Structural rank of an `Exp` (`call` has `+ 2` to dominate `arg` and callee entry). -/
def expRank : Exp → Nat
  | .var _ | .one | .num _ => 1
  | .const _ => 2
  | .inj _ e => expRank e + 1
  | .tup a b => Nat.max (expRank a) (expRank b) + 1
  | .opr _ a b => Nat.max (expRank a) (expRank b) + 1
  | .call _ e => expRank e + 2

/-- Structural rank of a `Fn` tree. -/
def fnRank : Fn → Nat
  | .body e => expRank e + 1
  | .lam _ b | .uni b | .get b => fnRank b + 1
  | .mat l r =>
    let rl := match l with | some fl => fnRank fl | none => 0
    let rr := match r with | some fr => fnRank fr | none => 0
    Nat.max rl rr + 1

/-- Upper bound `M` strictly exceeding every `expRank` and `fnRank` in `defs` and `rootFn`. -/
def rankStepBound (defs : Array Def) (rootFn : Fn) : Nat :=
  let defsMax := defs.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0
  Nat.max defsMax (fnRank rootFn) + 2

/-- Exact lexicographic potential `Φ_exp` for `evalExp`. -/
def expPotential (M defsSize : Nat) (st : EvalState) (e : Exp) : Nat :=
  M * (defsSize + 2) * st.workLeft + M * st.constFuel + expRank e

/-- Exact lexicographic potential `Φ_fn` for `evalFn`. -/
def fnPotential (M defsSize : Nat) (st : EvalState) (todo : List α) (fn : Fn) : Nat :=
  M * (defsSize + 2) * st.workLeft + M * st.constFuel +
    (if todo.isEmpty then fnRank fn else 1)

/-- Closed-form structural fuel guaranteed to exceed `Φ` throughout evaluation. -/
def initialFuel (defs : Array Def) (rootFn : Fn) (w : Nat) : Nat :=
  let M := rankStepBound defs rootFn
  M * (defs.size + 2) * w + M * defs.size + M + 2

/-! ## Reference Evaluator (`List` Scope & `List` Hot-Page FIFO) -/

/-- Internal outcome distinguishing fuel exhaustion so `Proofs.lean` proves `.fuelExhausted`
is unreachable for all `fuel ≥ Φ`. -/
inductive RawOutcome where
  | val (pv : State.PVal)
  | noArm
  | outOfWork
  | typeErr
  | fuelExhausted
  deriving DecidableEq, Repr, Inhabited

def RawOutcome.toStepOutcome (out : RawOutcome) (st : EvalState) : StepOutcome × Option State.PVal :=
  match out with
  | .val pv => (.done pv.toVal st.remWork, some pv)
  | .noArm => (.noArm, none)
  | .outOfWork => (.outOfWork, none)
  | .typeErr => (.typeErr, none)
  | .fuelExhausted => (.typeErr, none)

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
          if entry.used then
            (.typeErr, env, st)
          else
            (.val entry.val, env.set i { entry with used := true }, st)
        | .many =>
          if entry.used then
            match chargeWork defs.size 1 st with
            | none => (.outOfWork, env, st)
            | some st' => (.val entry.val, env, st')
          else
            (.val entry.val, env.set i { entry with used := true }, st)
    | .one =>
      (.val .one, env, st)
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
        | some st2 =>
          let (pv', st3) := allocInj side pv st2
          (.val pv', env1, st3)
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
            | some st3 =>
              let (pvt, st4) := allocTup pva pvb st3
              (.val pvt, env2, st4)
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
              let (pvt, st4) := allocTup pva pvb st3
              (.val pvt, env2, st4)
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
            else
              (.typeErr, env1, st1)
          | none => (.typeErr, env1, st1)
        else
          match chargeWork defs.size 1 st1 with
          | none => (.outOfWork, env1, st1)
          | some st2 =>
            match defs[f]? with
            | some df =>
              if df.arg.isSome then
                let newDepth := st2.stackDepth + 1
                let stCall := { st2 with
                  stackDepth := newDepth
                  peakStack := Nat.max st2.peakStack newDepth }
                let (rf, st3) := evalFnAux cfg order defs fuel [] [pv] df.tree stCall
                (rf, env1, { st3 with stackDepth := st2.stackDepth })
              else
                (.typeErr, env1, st2)
            | none => (.typeErr, env1, st2)
      | other => (other, env1, st1)
    | .const c =>
      if isTail then
        if st.constFuel == 0 then
          (.typeErr, env, st)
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
              let stCall := { st1 with
                stackDepth := newDepth
                peakStack := Nat.max st1.peakStack newDepth }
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
      | [] =>
        let (re, _, st1) := evalExpAux cfg order defs fuel env true e st
        (re, st1)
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
            let arm? := if side then r else l
            match arm? with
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

/-- Run a `Def` (either a 1-arg function given `some pv`, or a constant given `none`) under `cfg` and `order`. -/
def evalDefWith (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) : RunReport :=
  let st0 := EvalState.init defs.size w
  let fuel := initialFuel defs d.tree w
  let (raw, stF) : RawOutcome × EvalState :=
    match d.arg, arg? with
    | some _, some pv => evalFnAux cfg order defs fuel [] [pv] d.tree st0
    | none, none =>
      match d.tree with
      | .body e =>
        let (re, _, st1) := evalExpAux cfg order defs fuel [] true e st0
        (re, st1)
      | _ => (.typeErr, st0)
    | _, _ => (.typeErr, st0)
  let (out, pv?) := raw.toStepOutcome stF
  { outcome := out
    pval := pv?
    peakStack := stF.peakStack
    cellsBorn := stF.cellsBorn
    coldCharges := stF.coldCharges }

/-- Run a 1-argument `Def` on provenance-annotated `pv` under `cfg` and `order`. -/
def evalWith (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (pv : State.PVal) (w : Nat) : RunReport :=
  evalDefWith cfg order defs d (some pv) w

/-- Normative NanoBend evaluator (`FarConfig.default`, `EvalOrder.leftToRight`) on `PVal`. -/
def evalPVal (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) : RunReport :=
  evalWith FarConfig.default .leftToRight defs d pv w

/-- Normative NanoBend evaluator (`FarConfig.default`, `EvalOrder.leftToRight`) on kept `Val`. -/
def eval (defs : Array Def) (d : Def) (v : Val) (w : Nat) : RunReport :=
  evalPVal defs d (State.PVal.ofKept v) w

/-! ## `Array`-Backed Fast Runner (`RC = 1` Linear Updates + `@[csimp]`) -/

/-- Fast machine state using `Array Nat` for the `Far` hot-page FIFO. -/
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

def FastState.toEvalState (st : FastState) : EvalState where
  workLeft := st.workLeft
  coldLeft := st.coldLeft
  constFuel := st.constFuel
  stackDepth := st.stackDepth
  peakStack := st.peakStack
  cellsBorn := st.cellsBorn
  hotFifo := st.hotArr.toList
  coldCharges := st.coldCharges

def FastState.init (defsSize w : Nat) : FastState where
  workLeft := w
  coldLeft := w
  constFuel := defsSize
  stackDepth := 1
  peakStack := 1
  cellsBorn := 0
  hotArr := #[]
  coldCharges := 0

def chargeWorkFast (defsSize k : Nat) (st : FastState) : Option FastState :=
  if k ≤ st.workLeft then
    some { st with
      workLeft := st.workLeft - k
      constFuel := if k > 0 then defsSize else st.constFuel }
  else
    none

def fifoPushFast (cap : Nat) (arr : Array Nat) (page : Nat) : Array Nat :=
  if cap == 0 then
    #[]
  else
    let sz := arr.size
    if sz < cap then
      arr.push page
    else
      (arr.extract 1 sz).push page

def readFreshCellFast (cfg : FarConfig) (cid : Nat) (st : FastState) : Option FastState :=
  if cid + cfg.window > st.cellsBorn then
    some st
  else
    let page := if cfg.pageCells == 0 then cid else cid / cfg.pageCells
    if st.hotArr.contains page then
      some st
    else if cfg.coldWork ≤ st.coldLeft then
      some { st with
        coldLeft := st.coldLeft - cfg.coldWork
        hotArr := fifoPushFast cfg.hotPages st.hotArr page
        coldCharges := st.coldCharges + cfg.coldWork }
    else
      none

def chargeCellReadFast (cfg : FarConfig) (defsSize : Nat) (orig : State.Origin)
    (st : FastState) : Option FastState :=
  match orig with
  | .kept => chargeWorkFast defsSize cfg.keptReadWork st
  | .fresh cid => readFreshCellFast cfg cid st

def allocTupFast (a b : State.PVal) (st : FastState) : State.PVal × FastState :=
  let cid := st.cellsBorn
  (.tup (.fresh cid) a b, { st with cellsBorn := cid + 1 })

def allocInjFast (side : Bool) (a : State.PVal) (st : FastState) : State.PVal × FastState :=
  if injHasCell a then
    let cid := st.cellsBorn
    (.inj (.fresh cid) side a, { st with cellsBorn := cid + 1 })
  else
    (.inj (.fresh 0) side a, st)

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
          if entry.used then
            (.typeErr, env, st)
          else
            let env' := env.set pos { entry with used := true }
            (.val entry.val, env', st)
        | .many =>
          if entry.used then
            match chargeWorkFast defs.size 1 st with
            | none => (.outOfWork, env, st)
            | some st' => (.val entry.val, env, st')
          else
            let env' := env.set pos { entry with used := true }
            (.val entry.val, env', st)
      else
        (.typeErr, env, st)
    | .one =>
      (.val .one, env, st)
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
        | some st2 =>
          let (pv', st3) := allocInjFast side pv st2
          (.val pv', env1, st3)
      | other => (other, env1, st1)
    | .tup a b =>
      match order with
      | .leftToRight =>
        let (ra, env1, st1) := evalExpFastAux cfg order defs fuel env false a st
        match ra with
        | .val pva =>
          let (rb, env2, st2) := evalExpFastAux cfg order defs fuel env1 false b st1
          match rb with
          | .val pvb =>
            match chargeWorkFast defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 =>
              let (pvt, st4) := allocTupFast pva pvb st3
              (.val pvt, env2, st4)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
      | .rightToLeft =>
        let (rb, env1, st1) := evalExpFastAux cfg order defs fuel env false b st
        match rb with
        | .val pvb =>
          let (ra, env2, st2) := evalExpFastAux cfg order defs fuel env1 false a st1
          match ra with
          | .val pva =>
            match chargeWorkFast defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 =>
              let (pvt, st4) := allocTupFast pva pvb st3
              (.val pvt, env2, st4)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
    | .opr op a b =>
      match order with
      | .leftToRight =>
        let (ra, env1, st1) := evalExpFastAux cfg order defs fuel env false a st
        match ra with
        | .val pva =>
          let (rb, env2, st2) := evalExpFastAux cfg order defs fuel env1 false b st1
          match rb with
          | .val pvb =>
            match chargeWorkFast defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 =>
              match pva, pvb with
              | .num x, .num y => (.val (opValToPVal (op.apply x y)), env2, st3)
              | _, _ => (.typeErr, env2, st3)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
      | .rightToLeft =>
        let (rb, env1, st1) := evalExpFastAux cfg order defs fuel env false b st
        match rb with
        | .val pvb =>
          let (ra, env2, st2) := evalExpFastAux cfg order defs fuel env1 false a st1
          match ra with
          | .val pva =>
            match chargeWorkFast defs.size 1 st2 with
            | none => (.outOfWork, env2, st2)
            | some st3 =>
              match pva, pvb with
              | .num x, .num y => (.val (opValToPVal (op.apply x y)), env2, st3)
              | _, _ => (.typeErr, env2, st3)
          | other => (other, env2, st2)
        | other => (other, env1, st1)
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
            else
              (.typeErr, env1, st1)
          | none => (.typeErr, env1, st1)
        else
          match chargeWorkFast defs.size 1 st1 with
          | none => (.outOfWork, env1, st1)
          | some st2 =>
            match defs[f]? with
            | some df =>
              if df.arg.isSome then
                let newDepth := st2.stackDepth + 1
                let stCall := { st2 with
                  stackDepth := newDepth
                  peakStack := Nat.max st2.peakStack newDepth }
                let (rf, st3) := evalFnFastAux cfg order defs fuel #[] [pv] df.tree stCall
                (rf, env1, { st3 with stackDepth := st2.stackDepth })
              else
                (.typeErr, env1, st2)
            | none => (.typeErr, env1, st2)
      | other => (other, env1, st1)
    | .const c =>
      if isTail then
        if st.constFuel == 0 then
          (.typeErr, env, st)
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
              let stCall := { st1 with
                stackDepth := newDepth
                peakStack := Nat.max st1.peakStack newDepth }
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
      | [] =>
        let (re, _, st1) := evalExpFastAux cfg order defs fuel env true e st
        (re, st1)
      | _ :: _ => (.typeErr, st)
    | .lam use body =>
      match todo with
      | [] => (.typeErr, st)
      | pv :: rest =>
        match chargeWorkFast defs.size 1 st with
        | none => (.outOfWork, st)
        | some st1 =>
          let env' := env.push { val := pv, use := use, used := false }
          evalFnFastAux cfg order defs fuel env' rest body st1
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
            let arm? := if side then r else l
            match arm? with
            | none => (.noArm, st1)
            | some armFn =>
              if startsWithErase armFn || !(injHasCell inner) then
                evalFnFastAux cfg order defs fuel env (inner :: rest) armFn st1
              else
                match chargeCellReadFast cfg defs.size orig st1 with
                | none => (.outOfWork, st1)
                | some st2 => evalFnFastAux cfg order defs fuel env (inner :: rest) armFn st2
          | _ => (.typeErr, st1)

end

def evalDefWithFast (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) : RunReport :=
  let st0 := FastState.init defs.size w
  let fuel := initialFuel defs d.tree w
  let (raw, stF) : RawOutcome × FastState :=
    match d.arg, arg? with
    | some _, some pv => evalFnFastAux cfg order defs fuel #[] [pv] d.tree st0
    | none, none =>
      match d.tree with
      | .body e =>
        let (re, _, st1) := evalExpFastAux cfg order defs fuel #[] true e st0
        (re, st1)
      | _ => (.typeErr, st0)
    | _, _ => (.typeErr, st0)
  let stE := stF.toEvalState
  let (out, pv?) := raw.toStepOutcome stE
  { outcome := out
    pval := pv?
    peakStack := stE.peakStack
    cellsBorn := stE.cellsBorn
    coldCharges := stE.coldCharges }

def evalWithFast (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (pv : State.PVal) (w : Nat) : RunReport :=
  evalDefWithFast cfg order defs d (some pv) w

def evalPValFast (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) : RunReport :=
  evalWithFast FarConfig.default .leftToRight defs d pv w

def evalFast (defs : Array Def) (d : Def) (v : Val) (w : Nat) : RunReport :=
  evalPValFast defs d (State.PVal.ofKept v) w

/-! ## Simulation Proofs & `@[csimp]` Equivalences (`evalFast_eq_eval`) -/

private theorem chargeWorkFast_sim (defsSize k : Nat) (st : FastState) :
    (chargeWorkFast defsSize k st).map FastState.toEvalState =
      chargeWork defsSize k st.toEvalState := by
  unfold chargeWorkFast chargeWork FastState.toEvalState
  split <;> simp

private theorem fifoPushFast_toList (cap : Nat) (arr : Array Nat) (page : Nat) :
    (fifoPushFast cap arr page).toList = fifoPush cap arr.toList page := by
  unfold fifoPushFast fifoPush
  cases h0 : cap == 0
  · dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Array.length_toList]
    split
    · simp
    · simp [Array.toList_extract, List.take_of_length_le]
  · simp

private theorem array_contains_eq_list_contains (arr : Array Nat) (p : Nat) :
    arr.contains p = arr.toList.contains p := by
  cases h : arr.toList.contains p
  · apply Bool.eq_false_iff.mpr
    intro ha
    have hm : p ∈ arr.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ha)
    have hc : arr.toList.contains p = true := List.contains_iff_mem.mpr hm
    rw [h] at hc; nomatch hc
  · apply Array.contains_iff_mem.mpr
    exact Array.mem_toList_iff.mp (List.contains_iff_mem.mp h)

private theorem readFreshCellFast_sim (cfg : FarConfig) (cid : Nat) (st : FastState) :
    (readFreshCellFast cfg cid st).map FastState.toEvalState =
      readFreshCell cfg cid st.toEvalState := by
  unfold readFreshCellFast readFreshCell
  dsimp only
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
      by_cases hcl : cfg.coldWork ≤ st.coldLeft
      · simp [hcl, FastState.toEvalState, fifoPushFast_toList]
      · simp [hcl]
    · simp

private theorem chargeCellReadFast_sim (cfg : FarConfig) (defsSize : Nat)
    (orig : State.Origin) (st : FastState) :
    (chargeCellReadFast cfg defsSize orig st).map FastState.toEvalState =
      chargeCellRead cfg defsSize orig st.toEvalState := by
  cases orig with
  | kept => exact chargeWorkFast_sim defsSize cfg.keptReadWork st
  | fresh cid => exact readFreshCellFast_sim cfg cid st

private theorem allocTupFast_sim (a b : State.PVal) (st : FastState) :
    let (pv, st') := allocTupFast a b st
    (pv, st'.toEvalState) = allocTup a b st.toEvalState := rfl

private theorem allocInjFast_sim (side : Bool) (a : State.PVal) (st : FastState) :
    let (pv, st') := allocInjFast side a st
    (pv, st'.toEvalState) = allocInj side a st.toEvalState := by
  unfold allocInjFast allocInj
  cases injHasCell a <;> rfl

private theorem list_set_reverse (l : List EnvEntry) (i : Nat) (hi : i < l.length) (x : EnvEntry) :
    (l.set (l.length - 1 - i) x).reverse = l.reverse.set i x := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [List.length_reverse, List.length_set] at hj1 hj2
    simp only [List.getElem_reverse, List.length_set]
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self, List.getElem_set_self]
    · have hne : l.length - 1 - j ≠ l.length - 1 - i := by omega
      rw [List.getElem_set_ne hne.symm, List.getElem_set_ne (Ne.symm hji), List.getElem_reverse]

mutual

theorem evalExpFastAux_sim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : Array EnvEntry) (isTail : Bool) (e : Exp) (st : FastState),
      let (res, env', st') := evalExpFastAux cfg order defs fuel env isTail e st
      (res, env'.toList.reverse, st'.toEvalState) =
        evalExpAux cfg order defs fuel env.toList.reverse isTail e st.toEvalState
  | 0, env, _, _, st => rfl
  | fuel + 1, env, isTail, e, st => by
    cases e with
    | one => rfl
    | num n =>
      simp only [evalExpFastAux, evalExpAux]
      have hch := chargeWorkFast_sim defs.size 1 st
      cases hcw : chargeWorkFast defs.size 1 st <;> simp [hcw] at hch ⊢ <;> rw [← hch] <;> rfl
    | var i =>
      simp only [evalExpFastAux, evalExpAux]
      by_cases hi : i < env.size
      · simp only [hi, ↓reduceDIte]
        have hlen : env.toList.length = env.size := Array.length_toList
        have hiL : i < env.toList.length := by omega
        have hget : env.toList.reverse[i]? = some (env[env.size - 1 - i]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem_reverse]
          simp [hlen]
        rw [hget]
        dsimp only
        have hset : ∀ x, (env.set (env.size - 1 - i) x).toList.reverse =
            env.toList.reverse.set i x := by
          intro x
          rw [Array.toList_set]
          simpa [hlen] using list_set_reverse env.toList i hiL x
        cases (env[env.size - 1 - i]'(by omega)).use with
        | never => rfl
        | once =>
          cases (env[env.size - 1 - i]'(by omega)).used
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hset]
          · rfl
        | many =>
          cases (env[env.size - 1 - i]'(by omega)).used
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hset]
          · simp only [↓reduceIte]
            have hch := chargeWorkFast_sim defs.size 1 st
            cases hcw : chargeWorkFast defs.size 1 st <;> simp [hcw] at hch ⊢ <;> rw [← hch] <;> rfl
      · simp only [hi, ↓reduceDIte]
        have hge : env.toList.reverse.length ≤ i := by simp; omega
        rw [List.getElem?_eq_none hge]
    | inj side sub =>
      simp only [evalExpFastAux, evalExpAux]
      have ih := evalExpFastAux_sim cfg order defs fuel env false sub st
      rcases h1 : evalExpFastAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at ih
      rw [← ih]
      cases res with
      | val pv =>
        dsimp only
        have hch := chargeWorkFast_sim defs.size 1 st1
        cases hcw : chargeWorkFast defs.size 1 st1 with
        | none => simp [hcw] at hch; rw [← hch]
        | some st2 =>
          simp [hcw] at hch; rw [← hch]; dsimp only
          have hal := allocInjFast_sim side pv st2
          rcases hai : allocInjFast side pv st2 with ⟨pv', st3⟩
          simp only [hai] at hal
          rw [← hal]
      | _ => rfl
    | tup a b =>
      simp only [evalExpFastAux, evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpFastAux_sim cfg .leftToRight defs fuel env false a st
        rcases ha : evalExpFastAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha; rw [← iha]
        cases ra with
        | val pva =>
          dsimp only
          have ihb := evalExpFastAux_sim cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpFastAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb; rw [← ihb]
          cases rb with
          | val pvb =>
            dsimp only
            have hch := chargeWorkFast_sim defs.size 1 st2
            cases hcw : chargeWorkFast defs.size 1 st2 with
            | none => simp [hcw] at hch; rw [← hch]
            | some st3 =>
              simp [hcw] at hch; rw [← hch]; rfl
          | _ => rfl
        | _ => rfl
      | rightToLeft =>
        have ihb := evalExpFastAux_sim cfg .rightToLeft defs fuel env false b st
        rcases hb : evalExpFastAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb; rw [← ihb]
        cases rb with
        | val pvb =>
          dsimp only
          have iha := evalExpFastAux_sim cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpFastAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha; rw [← iha]
          cases ra with
          | val pva =>
            dsimp only
            have hch := chargeWorkFast_sim defs.size 1 st2
            cases hcw : chargeWorkFast defs.size 1 st2 with
            | none => simp [hcw] at hch; rw [← hch]
            | some st3 =>
              simp [hcw] at hch; rw [← hch]; rfl
          | _ => rfl
        | _ => rfl
    | opr op a b =>
      simp only [evalExpFastAux, evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpFastAux_sim cfg .leftToRight defs fuel env false a st
        rcases ha : evalExpFastAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha; rw [← iha]
        cases ra with
        | val pva =>
          dsimp only
          have ihb := evalExpFastAux_sim cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpFastAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb; rw [← ihb]
          cases rb with
          | val pvb =>
            dsimp only
            have hch := chargeWorkFast_sim defs.size 1 st2
            cases hcw : chargeWorkFast defs.size 1 st2 with
            | none => simp [hcw] at hch; rw [← hch]
            | some st3 =>
              simp [hcw] at hch; rw [← hch]; dsimp only
              cases pva <;> cases pvb <;> rfl
          | _ => rfl
        | _ => rfl
      | rightToLeft =>
        have ihb := evalExpFastAux_sim cfg .rightToLeft defs fuel env false b st
        rcases hb : evalExpFastAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb; rw [← ihb]
        cases rb with
        | val pvb =>
          dsimp only
          have iha := evalExpFastAux_sim cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpFastAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha; rw [← iha]
          cases ra with
          | val pva =>
            dsimp only
            have hch := chargeWorkFast_sim defs.size 1 st2
            cases hcw : chargeWorkFast defs.size 1 st2 with
            | none => simp [hcw] at hch; rw [← hch]
            | some st3 =>
              simp [hcw] at hch; rw [← hch]; dsimp only
              cases pva <;> cases pvb <;> rfl
          | _ => rfl
        | _ => rfl
    | call f arg =>
      simp only [evalExpFastAux, evalExpAux]
      have iha := evalExpFastAux_sim cfg order defs fuel env false arg st
      rcases ha : evalExpFastAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at iha; rw [← iha]
      cases rarg with
      | val pv =>
        dsimp only
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hch := chargeWorkFast_sim defs.size 1 st1
          cases hcw : chargeWorkFast defs.size 1 st1 with
          | none => simp [hcw] at hch; rw [← hch]
          | some st2 =>
            simp [hcw] at hch; rw [← hch]; dsimp only
            cases defs[f]? with
            | none => rfl
            | some df =>
              dsimp only
              cases df.arg.isSome
              · rfl
              · simp only [↓reduceIte]
                let stCall : FastState := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have ihf := evalFnFastAux_sim cfg order defs fuel #[] [pv] df.tree stCall
                rcases hf : evalFnFastAux cfg order defs fuel #[] [pv] df.tree stCall with ⟨rf, st3⟩
                simp only [hf] at ihf
                have hcall_eq : stCall.toEvalState = { st2.toEvalState with
                    stackDepth := st2.toEvalState.stackDepth + 1
                    peakStack := Nat.max st2.toEvalState.peakStack (st2.toEvalState.stackDepth + 1) } := rfl
                have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
                rw [hcall_eq, hempty] at ihf
                rw [← ihf]
                rfl
        · simp only [↓reduceIte]
          cases defs[f]? with
          | none => rfl
          | some df =>
            dsimp only
            cases df.arg.isSome
            · rfl
            · simp only [↓reduceIte]
              have ihf := evalFnFastAux_sim cfg order defs fuel #[] [pv] df.tree st1
              rcases hf : evalFnFastAux cfg order defs fuel #[] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf] at ihf
              have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
              rw [hempty] at ihf
              rw [← ihf]
      | _ => rfl
    | const c =>
      simp only [evalExpFastAux, evalExpAux]
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hch := chargeWorkFast_sim defs.size 1 st
        cases hcw : chargeWorkFast defs.size 1 st with
        | none => simp [hcw] at hch; rw [← hch]
        | some st1 =>
          simp [hcw] at hch; rw [← hch]; dsimp only
          cases defs[c]? with
          | none => rfl
          | some dc =>
            dsimp only
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => rfl
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let stCall : FastState := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have ihe := evalExpFastAux_sim cfg order defs fuel #[] true ec stCall
                rcases he : evalExpFastAux cfg order defs fuel #[] true ec stCall with ⟨rc, envc, st2⟩
                simp only [he] at ihe
                have hcall_eq : stCall.toEvalState = { st1.toEvalState with
                    stackDepth := st1.toEvalState.stackDepth + 1
                    peakStack := Nat.max st1.toEvalState.peakStack (st1.toEvalState.stackDepth + 1) } := rfl
                have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
                rw [hcall_eq, hempty] at ihe
                rw [← ihe]
                rfl
              | _ => rfl
      · simp only [↓reduceIte]
        have hcf : (st.toEvalState.constFuel == 0) = (st.constFuel == 0) := rfl
        rw [hcf]
        cases st.constFuel == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases defs[c]? with
          | none => rfl
          | some dc =>
            dsimp only
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => rfl
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let st1 : FastState := { st with constFuel := st.constFuel - 1 }
                have ihe := evalExpFastAux_sim cfg order defs fuel #[] true ec st1
                rcases he : evalExpFastAux cfg order defs fuel #[] true ec st1 with ⟨rc, envc, st2⟩
                simp only [he] at ihe
                have h1 : st1.toEvalState = { st.toEvalState with constFuel := st.toEvalState.constFuel - 1 } := rfl
                have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
                rw [h1, hempty] at ihe
                rw [← ihe]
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
      simp only [evalFnFastAux, evalFnAux]
      cases todo with
      | nil =>
        dsimp only
        have ihe := evalExpFastAux_sim cfg order defs fuel env true e st
        rcases he : evalExpFastAux cfg order defs fuel env true e st with ⟨re, env1, st1⟩
        simp only [he] at ihe
        rw [← ihe]
      | cons _ _ => rfl
    | lam use body =>
      simp only [evalFnFastAux, evalFnAux]
      cases todo with
      | nil => rfl
      | cons pv rest =>
        dsimp only
        have hch := chargeWorkFast_sim defs.size 1 st
        cases hcw : chargeWorkFast defs.size 1 st with
        | none => simp [hcw] at hch; rw [← hch]
        | some st1 =>
          simp [hcw] at hch; rw [← hch]; dsimp only
          let entry : EnvEntry := { val := pv, use := use, used := false }
          have hpush : (env.push entry).toList.reverse = entry :: env.toList.reverse := by
            simp
          have ih := evalFnFastAux_sim cfg order defs fuel (env.push entry) rest body st1
          rw [hpush] at ih
          exact ih
    | uni body =>
      simp only [evalFnFastAux, evalFnAux]
      cases todo with
      | nil => rfl
      | cons pv rest =>
        dsimp only
        have hch := chargeWorkFast_sim defs.size 1 st
        cases hcw : chargeWorkFast defs.size 1 st with
        | none => simp [hcw] at hch; rw [← hch]
        | some st1 =>
          simp [hcw] at hch; rw [← hch]; dsimp only
          cases pv with
          | one => exact evalFnFastAux_sim cfg order defs fuel env rest body st1
          | _ => rfl
    | get body =>
      simp only [evalFnFastAux, evalFnAux]
      cases todo with
      | nil => rfl
      | cons pv rest =>
        dsimp only
        have hch := chargeWorkFast_sim defs.size 1 st
        cases hcw : chargeWorkFast defs.size 1 st with
        | none => simp [hcw] at hch; rw [← hch]
        | some st1 =>
          simp [hcw] at hch; rw [← hch]; dsimp only
          cases pv with
          | tup orig a b =>
            dsimp only
            have hcr := chargeCellReadFast_sim cfg defs.size orig st1
            cases hcc : chargeCellReadFast cfg defs.size orig st1 with
            | none => simp [hcc] at hcr; rw [← hcr]
            | some st2 =>
              simp [hcc] at hcr; rw [← hcr]; dsimp only
              exact evalFnFastAux_sim cfg order defs fuel env (a :: b :: rest) body st2
          | _ => rfl
    | mat l r =>
      simp only [evalFnFastAux, evalFnAux]
      cases todo with
      | nil => rfl
      | cons pv rest =>
        dsimp only
        have hch := chargeWorkFast_sim defs.size 1 st
        cases hcw : chargeWorkFast defs.size 1 st with
        | none => simp [hcw] at hch; rw [← hch]
        | some st1 =>
          simp [hcw] at hch; rw [← hch]; dsimp only
          cases pv with
          | inj orig side inner =>
            dsimp only
            cases (if side then r else l) with
            | none => rfl
            | some armFn =>
              dsimp only
              cases startsWithErase armFn || !(injHasCell inner)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hcr := chargeCellReadFast_sim cfg defs.size orig st1
                cases hcc : chargeCellReadFast cfg defs.size orig st1 with
                | none => simp [hcc] at hcr; rw [← hcr]
                | some st2 =>
                  simp [hcc] at hcr; rw [← hcr]; dsimp only
                  exact evalFnFastAux_sim cfg order defs fuel env (inner :: rest) armFn st2
              · exact evalFnFastAux_sim cfg order defs fuel env (inner :: rest) armFn st1
          | _ => rfl

end

/-- Exact behavioral equivalence between `evalDefWithFast` and `evalDefWith`. -/
theorem evalDefWithFast_eq (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) :
    evalDefWithFast cfg order defs d arg? w = evalDefWith cfg order defs d arg? w := by
  unfold evalDefWithFast evalDefWith
  have hinit : (FastState.init defs.size w).toEvalState = EvalState.init defs.size w := rfl
  have hempty : (#[] : Array EnvEntry).toList.reverse = [] := rfl
  cases d.arg <;> cases arg?
  · cases d.tree
    all_goals try rfl
    rename_i e
    dsimp only
    have ihe := evalExpFastAux_sim cfg order defs (initialFuel defs (.body e) w) #[] true e
      (FastState.init defs.size w)
    rcases he : evalExpFastAux cfg order defs (initialFuel defs (.body e) w) #[] true e
      (FastState.init defs.size w) with ⟨re, env1, st1⟩
    simp only [he, hempty, hinit] at ihe
    rw [← ihe]
  · rfl
  · rfl
  · rename_i pv
    dsimp only
    have ihf := evalFnFastAux_sim cfg order defs (initialFuel defs d.tree w) #[] [pv] d.tree
      (FastState.init defs.size w)
    rcases hf : evalFnFastAux cfg order defs (initialFuel defs d.tree w) #[] [pv] d.tree
      (FastState.init defs.size w) with ⟨rf, st1⟩
    simp only [hf, hempty, hinit] at ihf
    rw [← ihf]

@[csimp] theorem evalDefWith_eq_evalDefWithFast : @evalDefWith = @evalDefWithFast := by
  funext cfg order defs d arg? w
  exact (evalDefWithFast_eq cfg order defs d arg? w).symm

theorem evalWithFast_eq (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (pv : State.PVal) (w : Nat) :
    evalWithFast cfg order defs d pv w = evalWith cfg order defs d pv w :=
  evalDefWithFast_eq cfg order defs d (some pv) w

@[csimp] theorem evalWith_eq_evalWithFast : @evalWith = @evalWithFast := by
  funext cfg order defs d pv w
  exact (evalWithFast_eq cfg order defs d pv w).symm

theorem evalPValFast_eq (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat) :
    evalPValFast defs d pv w = evalPVal defs d pv w :=
  evalWithFast_eq FarConfig.default .leftToRight defs d pv w

@[csimp] theorem evalPVal_eq_evalPValFast : @evalPVal = @evalPValFast := by
  funext defs d pv w
  exact (evalPValFast_eq defs d pv w).symm

/-- Exact behavioral equivalence between `evalFast` and `eval`. -/
theorem evalFast_eq_eval (defs : Array Def) (d : Def) (v : Val) (w : Nat) :
    evalFast defs d v w = eval defs d v w :=
  evalPValFast_eq defs d (State.PVal.ofKept v) w

/-- Compiled-code replacement rule routing `eval` to the `Array`-backed `evalFast`. -/
@[csimp] theorem eval_eq_evalFast : @eval = @evalFast := by
  funext defs d v w
  exact (evalFast_eq_eval defs d v w).symm

/-! ## Per-Transaction `FarState` Threading (`evalDefFromFar`, `evalPValFromFar`) -/

/-- Per-transaction `Far` working-set state threaded across all VM runs and node allocations in a `Tx`
(`SPEC.md` §6 L311-318, `BUMP`/`LEFT`/`FLAGS`/`RING` in `clang/nanobend.c` & `clang/exec.c`). -/
structure FarState where
  coldLeft    : Nat
  cellsBorn   : Nat
  hotFifo     : List Nat
  coldCharges : Nat
  deriving DecidableEq, Repr, Inhabited

def FarState.init (w : Nat) : FarState :=
  { coldLeft := w, cellsBorn := 0, hotFifo := [], coldCharges := 0 }

def FarState.bump (far : FarState) (k : Nat) : FarState :=
  { far with cellsBorn := far.cellsBorn + k }

structure FarRunReport where
  rawOutcome  : RawOutcome
  outcome     : StepOutcome
  pval        : Option State.PVal
  rawWorkLeft : Nat
  far         : FarState
  peakStack   : Nat
  deriving DecidableEq, Repr, Inhabited

def EvalState.toFarState (st : EvalState) : FarState where
  coldLeft    := st.coldLeft
  cellsBorn   := st.cellsBorn
  hotFifo     := st.hotFifo
  coldCharges := st.coldCharges

def EvalState.initFromFar (defsSize w : Nat) (far : FarState) : EvalState where
  workLeft    := w
  coldLeft    := far.coldLeft
  constFuel   := defsSize
  stackDepth  := 1
  peakStack   := 1
  cellsBorn   := far.cellsBorn
  hotFifo     := far.hotFifo
  coldCharges := far.coldCharges

def FastState.initFromFar (defsSize w : Nat) (far : FarState) : FastState where
  workLeft    := w
  coldLeft    := far.coldLeft
  constFuel   := defsSize
  stackDepth  := 1
  peakStack   := 1
  cellsBorn   := far.cellsBorn
  hotArr      := far.hotFifo.toArray
  coldCharges := far.coldCharges

@[simp] theorem FastState.toEvalState_initFromFar (defsSize w : Nat) (far : FarState) :
    (FastState.initFromFar defsSize w far).toEvalState = EvalState.initFromFar defsSize w far := by
  simp [FastState.initFromFar, FastState.toEvalState, EvalState.initFromFar]

/-- Run a `Def` starting from per-Tx `far : FarState` and step-work budget `w`. -/
def evalDefFromFar (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) : FarRunReport :=
  let st0 := EvalState.initFromFar defs.size w far
  let fuel := initialFuel defs d.tree w
  let (raw, stF) : RawOutcome × EvalState :=
    match d.arg, arg? with
    | some _, some pv => evalFnAux cfg order defs fuel [] [pv] d.tree st0
    | none, none =>
      match d.tree with
      | .body e =>
        let (re, _, st1) := evalExpAux cfg order defs fuel [] true e st0
        (re, st1)
      | _ => (.typeErr, st0)
    | _, _ => (.typeErr, st0)
  let (out, pv?) := raw.toStepOutcome stF
  { rawOutcome  := raw
    outcome     := out
    pval        := pv?
    rawWorkLeft := stF.workLeft
    far         := stF.toFarState
    peakStack   := stF.peakStack }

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
      | .body e =>
        let (re, _, st1) := evalExpFastAux cfg order defs fuel #[] true e st0
        (re, st1)
      | _ => (.typeErr, st0)
    | _, _ => (.typeErr, st0)
  let stE := stF.toEvalState
  let (out, pv?) := raw.toStepOutcome stE
  { rawOutcome  := raw
    outcome     := out
    pval        := pv?
    rawWorkLeft := stE.workLeft
    far         := stE.toFarState
    peakStack   := stE.peakStack }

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
      simp only [he, hempty, hinit] at ihe
      rw [← ihe]
    | _ => simp [hinit]
  · simp [hinit]
  · simp [hinit]
  · rename_i pv
    dsimp only
    have ihf := evalFnFastAux_sim cfg order defs (initialFuel defs d.tree w) #[] [pv] d.tree
      (FastState.initFromFar defs.size w far)
    rcases hf : evalFnFastAux cfg order defs (initialFuel defs d.tree w) #[] [pv] d.tree
      (FastState.initFromFar defs.size w far) with ⟨rf, st1⟩
    simp only [hf, hempty, hinit] at ihf
    rw [← ihf]

@[csimp] theorem evalDefFromFar_eq_evalDefFromFarFast : @evalDefFromFar = @evalDefFromFarFast := by
  funext cfg order defs d arg? w far
  exact (evalDefFromFarFast_eq cfg order defs d arg? w far).symm

/-- Normative NanoBend evaluator (`FarConfig.default`, `EvalOrder.leftToRight`) threading `FarState`. -/
def evalPValFromFar (defs : Array Def) (d : Def) (pv : State.PVal)
    (w : Nat) (far : FarState) : FarRunReport :=
  evalDefFromFar FarConfig.default .leftToRight defs d (some pv) w far

def evalPValFromFarFast (defs : Array Def) (d : Def) (pv : State.PVal)
    (w : Nat) (far : FarState) : FarRunReport :=
  evalDefFromFarFast FarConfig.default .leftToRight defs d (some pv) w far

theorem evalPValFromFarFast_eq (defs : Array Def) (d : Def) (pv : State.PVal)
    (w : Nat) (far : FarState) :
    evalPValFromFarFast defs d pv w far = evalPValFromFar defs d pv w far :=
  evalDefFromFarFast_eq FarConfig.default .leftToRight defs d (some pv) w far

@[csimp] theorem evalPValFromFar_eq_evalPValFromFarFast : @evalPValFromFar = @evalPValFromFarFast := by
  funext defs d pv w far
  exact (evalPValFromFarFast_eq defs d pv w far).symm

private theorem chargeWork_budgets_le {defsSize k : Nat} {st st' : EvalState}
    (h : chargeWork defsSize k st = some st') :
    st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft := by
  unfold chargeWork at h
  split at h
  · cases h; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  · cases h

private theorem readFreshCell_budgets_le {cfg : FarConfig} {cid : Nat} {st st' : EvalState}
    (h : readFreshCell cfg cid st = some st') :
    st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft := by
  unfold readFreshCell at h
  by_cases hw : cid + cfg.window > st.cellsBorn
  · simp [hw] at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · simp only [hw, ↓reduceIte] at h
    cases hcont : st.hotFifo.contains (if cfg.pageCells == 0 then cid else cid / cfg.pageCells)
    · rw [hcont] at h
      by_cases hcl : cfg.coldWork ≤ st.coldLeft
      · simp [hcl] at h; subst h; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
      · simp [hcl] at h
    · rw [hcont] at h
      simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem chargeCellRead_budgets_le {cfg : FarConfig} {defsSize : Nat}
    {orig : State.Origin} {st st' : EvalState}
    (h : chargeCellRead cfg defsSize orig st = some st') :
    st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft := by
  cases orig with
  | kept => exact chargeWork_budgets_le h
  | fresh cid => exact readFreshCell_budgets_le h

private theorem allocInj_budgets_eq {side : Bool} {a pv' : State.PVal} {st st' : EvalState}
    (h : allocInj side a st = (pv', st')) :
    st'.workLeft = st.workLeft ∧ st'.coldLeft = st.coldLeft := by
  unfold allocInj at h
  split at h <;> cases h <;> exact ⟨rfl, rfl⟩

mutual

theorem evalExpAux_budgets_le (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env env' : List EnvEntry) (isTail : Bool) (e : Exp)
      (st st' : EvalState) (res : RawOutcome),
      evalExpAux cfg order defs fuel env isTail e st = (res, env', st') →
      st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft
  | 0, _, _, _, _, _, _, _, h => by
    simp [evalExpAux] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | fuel + 1, env, env', isTail, e, st, st', res, h => by
    cases e with
    | one =>
      simp [evalExpAux] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | num n =>
      simp only [evalExpAux] at h
      cases hcw : chargeWork defs.size 1 st with
      | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some st1 => rw [hcw] at h; cases h; exact chargeWork_budgets_le hcw
    | var i =>
      simp only [evalExpAux] at h
      cases henv : env[i]? with
      | none => rw [henv] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | some entry =>
        rw [henv] at h; dsimp only at h
        cases huse : entry.use with
        | never => rw [huse] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | once =>
          rw [huse] at h
          cases hused : entry.used <;> rw [hused] at h <;> simp at h <;> obtain ⟨_, _, rfl⟩ := h <;>
            exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | many =>
          rw [huse] at h
          cases hused : entry.used
          · rw [hused] at h; simp at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          · rw [hused] at h; simp only [↓reduceIte] at h
            cases hcw : chargeWork defs.size 1 st with
            | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            | some st1 => rw [hcw] at h; cases h; exact chargeWork_budgets_le hcw
    | inj side sub =>
      simp only [evalExpAux] at h
      rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨r1, env1, st1⟩
      have ih := evalExpAux_budgets_le cfg order defs fuel env env1 false sub st st1 r1 h1
      rw [h1] at h; dsimp only at h
      cases r1 with
      | val pv =>
        dsimp only at h
        cases hcw : chargeWork defs.size 1 st1 with
        | none => rw [hcw] at h; cases h; exact ih
        | some st2 =>
          have h2 := chargeWork_budgets_le hcw
          rw [hcw] at h; dsimp only at h
          rcases hai : allocInj side pv st2 with ⟨pv', st3⟩
          have h3 := allocInj_budgets_eq hai
          rw [hai] at h; dsimp only at h; cases h
          exact ⟨by omega, by omega⟩
      | _ => cases h; exact ih
    | tup a b =>
      simp only [evalExpAux] at h
      cases order with
      | leftToRight =>
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        have iha := evalExpAux_budgets_le cfg .leftToRight defs fuel env env1 false a st st1 ra ha
        rw [ha] at h; dsimp only at h
        cases ra with
        | val pva =>
          dsimp only at h
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          have ihb := evalExpAux_budgets_le cfg .leftToRight defs fuel env1 env2 false b st1 st2 rb hb
          rw [hb] at h; dsimp only at h
          cases rb with
          | val pvb =>
            dsimp only at h
            cases hcw : chargeWork defs.size 1 st2 with
            | none => rw [hcw] at h; cases h; exact ⟨by omega, by omega⟩
            | some st3 =>
              have h3 := chargeWork_budgets_le hcw
              rw [hcw] at h; dsimp only [allocTup] at h; cases h; dsimp only
              exact ⟨by omega, by omega⟩
          | _ => cases h; exact ⟨by omega, by omega⟩
        | _ => cases h; exact iha
      | rightToLeft =>
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        have ihb := evalExpAux_budgets_le cfg .rightToLeft defs fuel env env1 false b st st1 rb hb
        rw [hb] at h; dsimp only at h
        cases rb with
        | val pvb =>
          dsimp only at h
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          have iha := evalExpAux_budgets_le cfg .rightToLeft defs fuel env1 env2 false a st1 st2 ra ha
          rw [ha] at h; dsimp only at h
          cases ra with
          | val pva =>
            dsimp only at h
            cases hcw : chargeWork defs.size 1 st2 with
            | none => rw [hcw] at h; cases h; exact ⟨by omega, by omega⟩
            | some st3 =>
              have h3 := chargeWork_budgets_le hcw
              rw [hcw] at h; dsimp only [allocTup] at h; cases h; dsimp only
              exact ⟨by omega, by omega⟩
          | _ => cases h; exact ⟨by omega, by omega⟩
        | _ => cases h; exact ihb
    | opr op a b =>
      simp only [evalExpAux] at h
      cases order with
      | leftToRight =>
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        have iha := evalExpAux_budgets_le cfg .leftToRight defs fuel env env1 false a st st1 ra ha
        rw [ha] at h; dsimp only at h
        cases ra with
        | val pva =>
          dsimp only at h
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          have ihb := evalExpAux_budgets_le cfg .leftToRight defs fuel env1 env2 false b st1 st2 rb hb
          rw [hb] at h; dsimp only at h
          cases rb with
          | val pvb =>
            dsimp only at h
            cases hcw : chargeWork defs.size 1 st2 with
            | none => rw [hcw] at h; cases h; exact ⟨by omega, by omega⟩
            | some st3 =>
              have h3 := chargeWork_budgets_le hcw
              rw [hcw] at h; dsimp only at h
              cases pva <;> cases pvb <;> cases h <;> exact ⟨by omega, by omega⟩
          | _ => cases h; exact ⟨by omega, by omega⟩
        | _ => cases h; exact iha
      | rightToLeft =>
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        have ihb := evalExpAux_budgets_le cfg .rightToLeft defs fuel env env1 false b st st1 rb hb
        rw [hb] at h; dsimp only at h
        cases rb with
        | val pvb =>
          dsimp only at h
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          have iha := evalExpAux_budgets_le cfg .rightToLeft defs fuel env1 env2 false a st1 st2 ra ha
          rw [ha] at h; dsimp only at h
          cases ra with
          | val pva =>
            dsimp only at h
            cases hcw : chargeWork defs.size 1 st2 with
            | none => rw [hcw] at h; cases h; exact ⟨by omega, by omega⟩
            | some st3 =>
              have h3 := chargeWork_budgets_le hcw
              rw [hcw] at h; dsimp only at h
              cases pva <;> cases pvb <;> cases h <;> exact ⟨by omega, by omega⟩
          | _ => cases h; exact ⟨by omega, by omega⟩
        | _ => cases h; exact ihb
    | call f arg =>
      simp only [evalExpAux] at h
      rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      have iha := evalExpAux_budgets_le cfg order defs fuel env env1 false arg st st1 rarg ha
      rw [ha] at h; dsimp only at h
      cases rarg with
      | val pv =>
        dsimp only at h
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hcw : chargeWork defs.size 1 st1 with
          | none => rw [hcw] at h; cases h; exact iha
          | some st2 =>
            have h2 := chargeWork_budgets_le hcw
            rw [hcw] at h; dsimp only at h
            cases hdf : defs[f]? with
            | none => rw [hdf] at h; cases h; exact ⟨by omega, by omega⟩
            | some df =>
              rw [hdf] at h; dsimp only at h
              cases hdarg : df.arg.isSome
              · rw [hdarg] at h; simp at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨by omega, by omega⟩
              · rw [hdarg] at h; simp only [↓reduceIte] at h
                let stCall : EvalState := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree stCall with ⟨rf, st3⟩
                have ihf := evalFnAux_budgets_le cfg order defs fuel [] [pv] df.tree stCall st3 rf hf
                rw [hf] at h; dsimp only at h; cases h
                have hcall_b : stCall.workLeft = st2.workLeft ∧ stCall.coldLeft = st2.coldLeft :=
                  ⟨rfl, rfl⟩
                dsimp only
                exact ⟨by omega, by omega⟩
        · simp only [↓reduceIte] at h
          cases hdf : defs[f]? with
          | none => rw [hdf] at h; cases h; exact iha
          | some df =>
            rw [hdf] at h; dsimp only at h
            cases hdarg : df.arg.isSome
            · rw [hdarg] at h; simp at h; obtain ⟨_, _, rfl⟩ := h; exact iha
            · rw [hdarg] at h; simp only [↓reduceIte] at h
              rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree st1 with ⟨rf, st2⟩
              have ihf := evalFnAux_budgets_le cfg order defs fuel [] [pv] df.tree st1 st2 rf hf
              rw [hf] at h; dsimp only at h; cases h
              exact ⟨by omega, by omega⟩
      | _ => cases h; exact iha
    | const c =>
      simp only [evalExpAux] at h
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hcw : chargeWork defs.size 1 st with
        | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw
          rw [hcw] at h; dsimp only at h
          cases hdc : defs[c]? with
          | none => rw [hdc] at h; cases h; exact h1
          | some dc =>
            rw [hdc] at h; dsimp only at h
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => cases h; exact h1
            | none =>
              cases tree with
              | body ec =>
                dsimp only at h
                let stCall : EvalState := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                rcases he : evalExpAux cfg order defs fuel [] true ec stCall with ⟨rc, envc, st2⟩
                have ihe := evalExpAux_budgets_le cfg order defs fuel [] envc true ec stCall st2 rc he
                rw [he] at h; dsimp only at h; cases h
                have hcall_b : stCall.workLeft = st1.workLeft ∧ stCall.coldLeft = st1.coldLeft :=
                  ⟨rfl, rfl⟩
                dsimp only
                exact ⟨by omega, by omega⟩
              | _ => cases h; exact h1
      · simp only [↓reduceIte] at h
        cases hcf : st.constFuel == 0
        · rw [hcf] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hdc : defs[c]? with
          | none => rw [hdc] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
          | some dc =>
            rw [hdc] at h; dsimp only at h
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            | none =>
              cases tree with
              | body ec =>
                dsimp only at h
                let st1 : EvalState := { st with constFuel := st.constFuel - 1 }
                rcases he : evalExpAux cfg order defs fuel [] true ec st1 with ⟨rc, envc, st2⟩
                have ihe := evalExpAux_budgets_le cfg order defs fuel [] envc true ec st1 st2 rc he
                rw [he] at h; dsimp only at h; cases h
                exact ihe
              | _ => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · rw [hcf] at h; simp at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem evalFnAux_budgets_le (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn)
      (st st' : EvalState) (res : RawOutcome),
      evalFnAux cfg order defs fuel env todo fn st = (res, st') →
      st'.workLeft ≤ st.workLeft ∧ st'.coldLeft ≤ st.coldLeft
  | 0, _, _, _, _, _, _, h => by
    simp [evalFnAux] at h; obtain ⟨_, rfl⟩ := h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | fuel + 1, env, todo, fn, st, st', res, h => by
    cases fn with
    | body e =>
      simp only [evalFnAux] at h
      cases todo with
      | nil =>
        dsimp only at h
        rcases he : evalExpAux cfg order defs fuel env true e st with ⟨re, env1, st1⟩
        have ihe := evalExpAux_budgets_le cfg order defs fuel env env1 true e st st1 re he
        rw [he] at h; dsimp only at h; cases h
        exact ihe
      | cons _ _ => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | lam use body =>
      simp only [evalFnAux] at h
      cases todo with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons pv rest =>
        dsimp only at h
        cases hcw : chargeWork defs.size 1 st with
        | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw
          rw [hcw] at h; dsimp only at h
          have ih := evalFnAux_budgets_le cfg order defs fuel
            ({ val := pv, use := use, used := false } :: env) rest body st1 st' res h
          exact ⟨by omega, by omega⟩
    | uni body =>
      simp only [evalFnAux] at h
      cases todo with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons pv rest =>
        dsimp only at h
        cases hcw : chargeWork defs.size 1 st with
        | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw
          rw [hcw] at h; dsimp only at h
          cases pv with
          | one =>
            have ih := evalFnAux_budgets_le cfg order defs fuel env rest body st1 st' res h
            exact ⟨by omega, by omega⟩
          | _ => cases h; exact h1
    | get body =>
      simp only [evalFnAux] at h
      cases todo with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons pv rest =>
        dsimp only at h
        cases hcw : chargeWork defs.size 1 st with
        | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw
          rw [hcw] at h; dsimp only at h
          cases pv with
          | tup orig a b =>
            dsimp only at h
            cases hcc : chargeCellRead cfg defs.size orig st1 with
            | none => rw [hcc] at h; cases h; exact h1
            | some st2 =>
              have h2 := chargeCellRead_budgets_le hcc
              rw [hcc] at h; dsimp only at h
              have ih := evalFnAux_budgets_le cfg order defs fuel env (a :: b :: rest) body st2 st' res h
              exact ⟨by omega, by omega⟩
          | _ => cases h; exact h1
    | mat l r =>
      simp only [evalFnAux] at h
      cases todo with
      | nil => cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons pv rest =>
        dsimp only at h
        cases hcw : chargeWork defs.size 1 st with
        | none => rw [hcw] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | some st1 =>
          have h1 := chargeWork_budgets_le hcw
          rw [hcw] at h; dsimp only at h
          cases pv with
          | inj orig side inner =>
            dsimp only at h
            cases harm : (if side then r else l) with
            | none => rw [harm] at h; cases h; exact h1
            | some armFn =>
              rw [harm] at h; dsimp only at h
              cases her : (startsWithErase armFn || !(injHasCell inner))
              · rw [her] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                cases hcc : chargeCellRead cfg defs.size orig st1 with
                | none => rw [hcc] at h; cases h; exact h1
                | some st2 =>
                  have h2 := chargeCellRead_budgets_le hcc
                  rw [hcc] at h; dsimp only at h
                  have ih := evalFnAux_budgets_le cfg order defs fuel env (inner :: rest) armFn st2 st' res h
                  exact ⟨by omega, by omega⟩
              · rw [her] at h; simp only [↓reduceIte] at h
                have ih := evalFnAux_budgets_le cfg order defs fuel env (inner :: rest) armFn st1 st' res h
                exact ⟨by omega, by omega⟩
          | _ => cases h; exact h1

end

theorem evalDefFromFar_budgets_le (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (w : Nat) (far : FarState) :
    (evalDefFromFar cfg order defs d arg? w far).rawWorkLeft ≤ w ∧
    (evalDefFromFar cfg order defs d arg? w far).far.coldLeft ≤ far.coldLeft := by
  unfold evalDefFromFar
  cases d.arg <;> cases arg?
  · cases d.tree with
    | body e =>
      dsimp only
      rcases he : evalExpAux cfg order defs (initialFuel defs (.body e) w) [] true e
        (EvalState.initFromFar defs.size w far) with ⟨re, env1, st1⟩
      exact evalExpAux_budgets_le cfg order defs (initialFuel defs (.body e) w) [] env1 true e
        (EvalState.initFromFar defs.size w far) st1 re he
    | _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rename_i pv
    dsimp only
    rcases hf : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.initFromFar defs.size w far) with ⟨rf, st1⟩
    exact evalFnAux_budgets_le cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.initFromFar defs.size w far) st1 rf hf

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
