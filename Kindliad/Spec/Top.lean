import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.State.Value
import Kindliad.State.Trie
import Kindliad.State.HashedTrie
import Kindliad.State.Book
import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.TypeEq
import Kindliad.NanoBend.Check
import Kindliad.NanoBend.Eval
import Kindliad.NanoBend.Proofs
import Kindliad.Ledger.Action
import Kindliad.NanoBend.Parse
import Kindliad.Ledger.Apply
import Kindliad.Ledger.Proofs
import Kindliad.Ledger.Sponsor
import Kindliad.Chain.Difficulty
import Kindliad.Chain.ForkChoice
import Kindliad.Chain.Backbone
import Kindliad.Chain.VarDiffBackbone
import Kindliad.Extensions.Receipt
import Kindliad.Extensions.CoIntent
import Kindliad.Machine.CostedIsa
import Kindliad.Machine.JitSpec

/-!
# Top-Level Protocol Claims, Refutation Floors, and Concrete Instantiations

`Kindliad.Spec.Top` states what `kindliad` claims over clean abstract interfaces, proves that
named defective or trivial systems fail those claims (**refutation floors**), and **inhabits**
every consensus-layer interface with the concrete verified `Kindliad.*` modules:

1. **`Spec.Lang` (`kindliadLang`)**: Instantiated by `Kindliad.NanoBend` (`Check` + `Eval` +
   `Proofs`), discharging `progress` (`≠ .typeErr`), `typed` (`preservation`), `within`,
   `spaceBounded` (`peakStack ≤ spent + 1 ∧ cellsBorn ≤ spent`), `alwaysSpaceBounded`
   (`peakStack ≤ w + 1 ∧ cellsBorn ≤ w` across **all** evaluation outcomes), `oneCost`, `oneArm`,
   and `charges`, paired with `free_floor` and `uncheckedLoader_fails_progress`.
2. **Concrete `NanoBend` -> `Ledger.VmRuntime` Bridge (`nanoBendVmRuntime` & `nanoBendFrontend`)**:
   Connects `Kindliad.NanoBend.evalPValFromFar` and the pure fuel-total UTF-8 lexer, parser,
   resolver, typechecker, and linearity checker (`Kindliad.NanoBend.Parse`) directly to
   `Kindliad.Ledger.VmRuntime` with `SPEC.md` §8 `checkBookInst` (`def_main` / `def_init` type
   signature check). General `Ledger` safety theorems (`kindliadLedger_*`) hold universally for
   every `fe : SourceFrontend`, while `nanoBendFrontend` inhabits `WellFormedFrontend` and
   `nanoBendVmRuntime_supportsTransferBody` proves `Ledger.SupportsTransferBody` (discharging
   `Ledger.neverStranded`) end-to-end over the concrete 195-byte UTF-8 NanoBend source
   `NanoBend.mkTransferSource recipient sendAmt`.
3. **`Spec.Ledger` (`kindliadLedger`)**: Instantiated by `Kindliad.Ledger` over canonical rest
   states `{ s : LedgerState // LedgerInv s }`, discharging `lands`, `txConserves`, `blockMints`,
   `senderAuthorized`, `rotates` (one-step non-self rotation, paired with multi-step
   `Ledger.nonceFree_replayFreedom`), and `kindliadLedger_accountCustody_or_hashBreak`, paired with
   `refuseAll_floor`.
4. **`Spec.ForkChoice` (`kindliadForkChoice` & `kindliadFullForkChoice`)**: Instantiated both over
   `ValidHeaderChain` and over full-block `ValidBlockChain` (`SPEC.md` §9 rules 1–5: PoW/ASERT
   headers + `packTxs` commitment + `BlockBudgetsOk` + `Ledger.applyBlock` execution from
   `LedgerState.genesis` with exact cumulative issuance `< 2^64`), discharging `mostWork`, `agree`,
   `monotone`, and `stable` (IIA).
5. **Machine & End-to-End Assurance**: Connects `Kindliad.NanoBend` to `Kindliad.Machine.NanoBendLang`
   (`nanoBendMachineLang`, binding the loaded program's type table `tbl`) alongside `CostedIsa`/`JitSpec`
   W^X, I-cache, and cold-cache floors.
-/

namespace Kindliad.Spec

/-! ## §1. The Language (`Spec.Lang`) -/

/-- Four-way evaluation outcome separating `.typeErr` from `.noArm` so static progress is a
genuine theorem rather than a tautological total wrapper. -/
inductive Outcome (V : Type) where
  | done (v : V) (left : Nat)
  | noArm
  | outOfWork
  | typeErr
  deriving DecidableEq, Repr

/-- Abstract metered functional language interface. -/
structure Lang where
  Prog : Type
  Val : Type
  Ty : Type
  Loads : Prog → Ty → Ty → Prop
  HasTy : Prog → Val → Ty → Prop
  run : Prog → Val → (work : Nat) → Outcome Val
  peakStack : Prog → Val → (work : Nat) → Nat
  cellsBorn : Prog → Val → (work : Nat) → Nat

namespace Lang
variable (L : Lang)

/-- **Progress.** A loaded program run on a well-typed input never gets stuck on `.typeErr`. -/
def Claim.progress : Prop :=
  ∀ p A B v w, L.Loads p A B → L.HasTy p v A → L.run p v w ≠ .typeErr

/-- **Type Preservation.** Whenever a loaded program finishes with `.done v' left`, `v'` has the
declared return type `B`. -/
def Claim.typed : Prop :=
  ∀ p A B v w v' left, L.Loads p A B → L.HasTy p v A → L.run p v w = .done v' left → L.HasTy p v' B

/-- **Budget Soundness.** A finishing run never reports more remaining work than it was given. -/
def Claim.within : Prop :=
  ∀ p v w v' left, L.run p v w = .done v' left → left ≤ w

/-- **Spent-Work Space Bounds (Closing Kindelia Gap 2 on `.done`).**
Peak call-stack depth and fresh heap cells allocated are bounded linearly in spent work `w - left`. -/
def Claim.spaceBounded : Prop :=
  ∀ p v w v' left, L.run p v w = .done v' left →
    L.peakStack p v w ≤ w - left + 1 ∧ L.cellsBorn p v w ≤ w - left

/-- **Outcome-Unconditional Space Bounds (Closing Kindelia Gap 2 across ALL outcomes).**
Whether a run finishes, misses an arm, exhausts work, or faults, peak call-stack depth never exceeds
`w + 1` and fresh heap cells allocated never exceed `w`. -/
def Claim.alwaysSpaceBounded : Prop :=
  ∀ p v w, L.peakStack p v w ≤ w + 1 ∧ L.cellsBorn p v w ≤ w

/-- **Exact Cost Determinism (`.done`).** Every finishing run has one exact cost `w - left`. -/
def Claim.oneCost : Prop :=
  ∀ p v w v' left, L.run p v w = .done v' left →
    (∀ w', w - left ≤ w' → L.run p v w' = .done v' (w' - (w - left))) ∧
    (∀ w', w' < w - left → L.run p v w' = .outOfWork)

/-- **Exact Cost Determinism (`.noArm`).** Every missing-arm failure has one exact threshold cost. -/
def Claim.oneArm : Prop :=
  ∀ p v w, L.run p v w = .noArm →
    ∃ c, c ≤ w ∧
      (∀ w', c ≤ w' → L.run p v w' = .noArm) ∧
      (∀ w', w' < c → L.run p v w' = .outOfWork)

/-- **Non-Trivial Metering.** At least one loaded program on a well-typed value costs positive work. -/
def Claim.charges : Prop :=
  ∃ p A B v, L.Loads p A B ∧ L.HasTy p v A ∧ L.run p v 0 = .outOfWork

/-- Floor 1: A zero-cost language satisfies `progress`, `typed`, `within`, and `oneCost`,
yet fails `charges`. -/
def free : Lang where
  Prog := Unit
  Val := Unit
  Ty := Unit
  Loads := fun _ _ _ => True
  HasTy := fun _ _ _ => True
  run := fun _ v w => .done v w
  peakStack := fun _ _ _ => 1
  cellsBorn := fun _ _ _ => 0

theorem free_floor :
    Claim.progress free ∧ Claim.typed free ∧ Claim.within free ∧
      Claim.oneCost free ∧ ¬ Claim.charges free := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ _ _ _; trivial
  · intro _ _ w _ left h
    simp [free] at h
    obtain ⟨_, rfl⟩ := h
    exact Nat.le_refl _
  · intro _ v w v' left h
    simp [free] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun w' _ => by simp [free], fun w' hlt => by simp at hlt⟩
  · rintro ⟨_, _, _, _, _, _, h⟩
    simp [free] at h

/-! ### Concrete Instantiation: `kindliadLang` (`Kindliad.NanoBend`) -/

/-- Translate `NanoBend.StepOutcome` 1-for-1 into `Spec.Outcome NanoBend.Val`. -/
def ofStepOutcome : NanoBend.StepOutcome → Outcome NanoBend.Val
  | .done v left => .done v left
  | .noArm => .noArm
  | .outOfWork => .outOfWork
  | .typeErr => .typeErr

theorem ofStepOutcome_inj {a b : NanoBend.StepOutcome}
    (h : ofStepOutcome a = ofStepOutcome b) : a = b := by
  cases a <;> cases b <;> simp [ofStepOutcome] at h ⊢
  exact ⟨h.1, h.2⟩

/-- Concrete `Spec.Lang` inhabited by `Kindliad.NanoBend`. -/
def kindliadLang : Lang where
  Prog := NanoBend.TyTable × Array NanoBend.Def × NanoBend.Def
  Val := NanoBend.Val
  Ty := NanoBend.Ty
  Loads := fun (tbl, defs, d) A B =>
    NanoBend.checkDefs tbl defs = true ∧
    NanoBend.checkDef tbl defs d = true ∧
    d.arg = some A ∧
    d.ret = B
  HasTy := fun (tbl, _, _) v T => NanoBend.HasTy tbl v T
  run := fun (_, defs, d) v w => ofStepOutcome (NanoBend.eval defs d v w).outcome
  peakStack := fun (_, defs, d) v w => (NanoBend.eval defs d v w).peakStack
  cellsBorn := fun (_, defs, d) v w => (NanoBend.eval defs d v w).cellsBorn

theorem kindliadLang_progress : Claim.progress kindliadLang := by
  rintro ⟨tbl, defs, d⟩ A B v w ⟨hdefs, hd, harg, _⟩ hv herr
  have hraw : (NanoBend.eval defs d v w).outcome = .typeErr :=
    ofStepOutcome_inj herr
  exact NanoBend.typed_never_typeErr tbl defs d v w hdefs hd harg hv hraw

theorem kindliadLang_typed : Claim.typed kindliadLang := by
  rintro ⟨tbl, defs, d⟩ A B v w v' left ⟨hdefs, hd, harg, rfl⟩ hv hdone
  have hraw : (NanoBend.eval defs d v w).outcome = .done v' left :=
    ofStepOutcome_inj hdone
  exact NanoBend.preservation tbl defs d v w hdefs hd harg hv hraw

theorem kindliadLang_within : Claim.within kindliadLang := by
  rintro ⟨_, defs, d⟩ v w v' left hdone
  have hraw : (NanoBend.eval defs d v w).outcome = .done v' left :=
    ofStepOutcome_inj hdone
  exact (NanoBend.stack_and_cells_bounded_by_work defs d v w hraw).1

theorem kindliadLang_spaceBounded : Claim.spaceBounded kindliadLang := by
  rintro ⟨_, defs, d⟩ v w v' left hdone
  have hraw : (NanoBend.eval defs d v w).outcome = .done v' left :=
    ofStepOutcome_inj hdone
  exact (NanoBend.stack_and_cells_bounded_by_work defs d v w hraw).2

theorem kindliadLang_alwaysSpaceBounded : Claim.alwaysSpaceBounded kindliadLang := by
  rintro ⟨_, defs, d⟩ v w
  exact NanoBend.always_stack_and_cells_bounded_by_work defs d v w

theorem kindliadLang_oneCost : Claim.oneCost kindliadLang := by
  rintro ⟨_, defs, d⟩ v w v' left hdone
  have hraw : (NanoBend.eval defs d v w).outcome = .done v' left :=
    ofStepOutcome_inj hdone
  obtain ⟨_, hge, hlt⟩ := NanoBend.oneCost defs d v w hraw
  refine ⟨fun w' hw' => ?_, fun w' hw' => ?_⟩
  · dsimp [kindliadLang]
    rw [hge w' hw']
    rfl
  · dsimp [kindliadLang]
    rw [hlt w' hw']
    rfl

theorem kindliadLang_oneArm : Claim.oneArm kindliadLang := by
  rintro ⟨_, defs, d⟩ v w hnoArm
  have hraw : (NanoBend.eval defs d v w).outcome = .noArm :=
    ofStepOutcome_inj hnoArm
  obtain ⟨c, hc, hge, hlt⟩ := NanoBend.oneArm defs d v w hraw
  refine ⟨c, hc, fun w' hw' => ?_, fun w' hw' => ?_⟩
  · dsimp [kindliadLang]; rw [hge w' hw']; rfl
  · dsimp [kindliadLang]; rw [hlt w' hw']; rfl

theorem kindliadLang_charges : Claim.charges kindliadLang := by
  refine ⟨(#[], #[], NanoBend.partialMatDef), .sum .top .top, .top, .inj false .one, ?_, ?_, ?_⟩
  · refine ⟨by decide +kernel, NanoBend.missingArm_returns_noArm.1, rfl, rfl⟩
  · exact ⟨.top, .top, rfl, rfl⟩
  · dsimp [kindliadLang]; rfl

/-- Floor 2: Replacing `kindliadLang.Loads` with an unchecked loader that admits ill-typed ASTs
breaks `Claim.progress` on `NanoBend.illTypedAddDef`. -/
def uncheckedNanoBendLang : Lang :=
  { kindliadLang with Loads := fun (_, _, d) A B => d.arg = some A ∧ d.ret = B }

theorem uncheckedLoader_fails_progress : ¬ Claim.progress uncheckedNanoBendLang := by
  intro hprog
  apply hprog (#[], #[], NanoBend.illTypedAddDef) .top .u64 .one 100 ⟨rfl, rfl⟩ rfl
  dsimp [uncheckedNanoBendLang, kindliadLang]
  rw [NanoBend.illTyped_rejected_and_returns_typeErr.2]
  rfl

end Lang

/-! ## §2. Concrete `NanoBend` -> `Ledger.VmRuntime` & `Machine.NanoBendLang` Bridges -/

/-- Extract the callable `Array NanoBend.Def` table from a `State.Book` (mapping nominal type
entries to the well-typed uncallable placeholder `λ-x : ⊥. $ : ⊤`). -/
abbrev bookDefs : State.Book → Array NanoBend.Def := NanoBend.bookDefs

/-- Extract the `NanoBend.TyTable` view of `b : State.Book` for `tyEq` checks. -/
abbrev bookTyTable : State.Book → NanoBend.TyTable := NanoBend.bookTyTable

/-- Unroll intra-file `μ` wrappers (`slot ∈ [bf.firstTySlot, bf.firstTySlot + bf.tySlotCount)` whose
body is `.ref u`) belonging to `fIdx`, matching `Book::unroll_in_file` in `types.rs`. -/
def unrollInFile (b : State.Book) (fIdx : Nat) : Nat → NanoBend.Ty → NanoBend.Ty
  | 0, t => t
  | fuel + 1, .ref j =>
    if fIdx == 0 then .ref j
    else
      match b.files[fIdx]?, b.tyPool[j]? with
      | some bf, some entry =>
        if bf.firstTySlot ≤ j && j < bf.firstTySlot + bf.tySlotCount then
          match entry.body with
          | .ref u => unrollInFile b fIdx fuel (.ref u)
          | _ => .ref j
        else .ref j
      | _, _ => .ref j
  | _ + 1, t => t

/-- Cross-file state-type equality between two distinct `Defn` files (`SPEC.md` §6 L237:
"A type of another file is equal to itself only; `⊤`, `⊥`, `U64` to themselves"): either both
unfold to the same primitive `.bot | .top | .u64`, or both resolve to the same sealed `.bookNominal`
`TypeId` in `b.tyPool` (rejecting un-aliased inline `.sum`/`.and` written separately in two files). -/
def crossFileStateEq (tbl : NanoBend.TyTable) (a b : NanoBend.Ty) : Bool :=
  match NanoBend.eqHead tbl a, NanoBend.eqHead tbl b with
  | .bot, .bot => true
  | .top, .top => true
  | .u64, .u64 => true
  | .bookNominal id1 _, .bookNominal id2 _ => (id1 == id2) && NanoBend.tyEq tbl a b
  | _, _ => false

/-- Exact `SPEC.md` §8 L450-452 contract instantiation signature check (`def_main` & `def_init` in
`clang/vm.c` and `state.rs:177-225`):
1. `dMain` in file `fMain` has signature `mainStat & (@0 Hash & (U64 & (U64 & @1 Data))) →
   (mainStat & @1 Data) | (@2 Actn & mainStat)` under `fMain`'s intra-file `TyTable`;
2. `dInit` in file `fInit` has `initArg` equal to nominal `@1 Data` under `fInit`'s `TyTable`;
3. When `fMain == fInit` (same `Defn` file), `dInit.ret` equals `mainStat` structurally under
   `fMain`'s intra-file `TyTable` (`SPEC.md` §6 L236); when `fMain != fInit` (cross-file `Inst`),
   `dInit.ret` and `mainStat` (after unrolling any local `μ X. @N` wrappers in their respective
   files) satisfy `crossFileStateEq (bookTyTable b)` (`SPEC.md` §6 L237). -/
def checkBookInst (b : State.Book) (mainIdx initIdx : Nat) : Bool :=
  match b.entries[mainIdx]?, b.entries[initIdx]? with
  | some (.fn dMain fMain), some (.fn dInit fInit) =>
    match dMain.arg, dInit.arg with
    | some mainArg, some initArg =>
      let tblMain := NanoBend.bookTyTableForFile b fMain
      let tblInit := NanoBend.bookTyTableForFile b fInit
      match NanoBend.shapeForm tblMain mainArg with
      | some (.and mainStat _) =>
        let dataTy := NanoBend.Ty.ref State.bookIdxData
        let hashTy := NanoBend.Ty.ref State.bookIdxHash
        let actnTy := NanoBend.Ty.ref State.bookIdxActn
        let expectedMainArg :=
          NanoBend.Ty.and mainStat (.and hashTy (.and .u64 (.and .u64 dataTy)))
        let expectedIo :=
          NanoBend.Ty.sum (.and mainStat dataTy) (.and actnTy mainStat)
        let mainOk :=
          NanoBend.tyEq tblMain mainArg expectedMainArg &&
          NanoBend.tyEq tblMain dMain.ret expectedIo
        let initArgOk := NanoBend.tyEq tblInit initArg dataTy
        let statOk :=
          if fMain == fInit then
            NanoBend.tyEq tblMain dInit.ret mainStat
          else
            let fuel := b.tyPool.size + 1
            let initRet' := unrollInFile b fInit fuel dInit.ret
            let mainStat' := unrollInFile b fMain fuel mainStat
            crossFileStateEq (bookTyTable b) initRet' mainStat'
        mainOk && initArgOk && statOk
      | _ => false
    | _, _ => false
  | _, _ => false

/-- Source loader callbacks supplying parsed `(TyTable, Def)` modules to `nanoBendVmRuntime`. -/
structure SourceFrontend where
  parseTxBody : State.Book → ByteArray → Option (Array NanoBend.Def × NanoBend.Def × List Nat)
  loadDefnFile : State.Book → ByteArray → Option (State.Book × Nat × Nat × Nat)

/-- Soundness obligations on a byte-level `SourceFrontend`:
1. Every parsed transaction body has `b.size ≤ defs.size` and is well-typed (`checkDef` +
   `checkTxBodyMainSig` + `checkDefAt` on every local definition `b.size ≤ i < defs.size`);
2. On `State.Book.genesis`, every parsed transaction body produces a globally well-typed `defs`
   array (`checkDefs tbl defs = true ∧ checkDef tbl defs mainDef = true`);
3. Every `loadDefnFile` call appends to `b` via `State.Book.appendFile` (preserving all existing
   `Book` entries and reporting exact `(fnAdded, tyMarks)` counts for `defnCells`). -/
structure WellFormedFrontend (fe : SourceFrontend) : Prop where
  parse_typed : ∀ b src defs mainDef deps,
    fe.parseTxBody b src = some (defs, mainDef, deps) →
    b.size ≤ defs.size ∧
    ∃ tbl,
      NanoBend.checkDef tbl defs mainDef = true ∧
      NanoBend.checkTxBodyMainSig tbl mainDef = true ∧
      (∀ i (hi : i < defs.size), b.size ≤ i → NanoBend.checkDefAt tbl defs i defs[i] = true)
  parse_genesis_typed : ∀ src defs mainDef deps,
    fe.parseTxBody State.Book.genesis src = some (defs, mainDef, deps) →
    ∃ tbl, NanoBend.checkDefs tbl defs = true ∧ NanoBend.checkDef tbl defs mainDef = true
  load_appends : ∀ b src b' numCount fnAdded tyMarks,
    fe.loadDefnFile b src = some (b', numCount, fnAdded, tyMarks) →
    ∃ deps newPoolEntries newEntries,
      b' = b.appendFile (State.bytesUpToZero src).size tyMarks deps newPoolEntries newEntries ∧
      fnAdded = newEntries.length ∧
      b.entries.size ≤ b'.entries.size ∧
      ∃ stTbl,
        (∀ t, NanoBend.shapeForm (bookTyTable b') t = NanoBend.shapeForm stTbl t) ∧
        (∀ i (hi : i < (bookDefs b').size), b.size ≤ i →
          NanoBend.checkDefAt stTbl (bookDefs b') i (bookDefs b')[i] = true)

/-- Concrete pure UTF-8 NanoBend `SourceFrontend` (`Kindliad.NanoBend.Parse`). -/
def nanoBendFrontend : SourceFrontend where
  parseTxBody := NanoBend.parseTxBodyBytes
  loadDefnFile := NanoBend.loadDefnBytes

/-- `nanoBendFrontend` satisfies `WellFormedFrontend` for all `Book`s and byte inputs. -/
theorem nanoBendFrontend_wellFormed : WellFormedFrontend nanoBendFrontend where
  parse_typed := by
    intro b src defs mainDef deps h
    obtain ⟨hle, _, tbl, hmain, hsig, hloc⟩ := NanoBend.parseTxBodyBytes_typed h
    exact ⟨hle, tbl, hmain, hsig, hloc⟩
  parse_genesis_typed := fun _ _ _ _ h => NanoBend.parseTxBodyBytes_genesis_checkDefs h
  load_appends := fun _ _ _ _ _ _ h => NanoBend.loadDefnBytes_appends h

/-- Concrete `Ledger.VmRuntime` executing transaction bodies and contract `main` functions directly
through the verified `Kindliad.NanoBend.evalPValFromFar` evaluator, threading per-Tx `FarState`,
and checking `SPEC.md` §8 `checkBookInst`. -/
def nanoBendVmRuntime (fe : SourceFrontend) : Ledger.VmRuntime where
  checkTxBody := fun book src =>
    match fe.parseTxBody book src with
    | some (_, _, deps) => some deps
    | none => none
  loadDefn := fe.loadDefnFile
  checkInst := checkBookInst
  runTxBody := fun book body arg w far =>
    match fe.parseTxBody book (State.bytesUpToZero body) with
    | none => none
    | some (defs, mainDef, _) =>
      let rep := NanoBend.evalPValFromFar defs mainDef arg w far
      match rep.rawOutcome with
      | .val pv => some (pv, rep.rawWorkLeft, rep.far)
      | _ => none
  runContract := fun book fnIdx arg w far =>
    match book.entries[fnIdx]? with
    | some (.fn d _) =>
      let rep := NanoBend.evalPValFromFar (bookDefs book) d arg w far
      match rep.rawOutcome with
      | .val pv => some (pv, rep.rawWorkLeft, rep.far)
      | _ => none
    | _ => none
  runTxBody_work_le := by
    intro b body arg w far pv w' far' h
    cases hp : fe.parseTxBody b (State.bytesUpToZero body) with
    | none => simp [hp] at h
    | some parsed =>
      rcases parsed with ⟨defs, mainDef, deps⟩
      simp only [hp] at h
      cases hraw : (NanoBend.evalPValFromFar defs mainDef arg w far).rawOutcome with
      | val pvOut =>
        simp only [hraw, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact NanoBend.evalPValFromFar_work_le hraw
      | noArm | outOfWork | typeErr | fuelExhausted =>
        simp [hraw] at h
  runContract_work_le := by
    intro b fnIdx arg w far pv w' far' h
    cases hent : b.entries[fnIdx]? with
    | none => simp [hent] at h
    | some entry =>
      cases entry with
      | ty _ _ => simp [hent] at h
      | fn d _ =>
        simp only [hent] at h
        cases hraw : (NanoBend.evalPValFromFar (bookDefs b) d arg w far).rawOutcome with
        | val pvOut =>
          simp only [hraw, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          exact NanoBend.evalPValFromFar_work_le hraw
        | noArm | outOfWork | typeErr | fuelExhausted =>
          simp [hraw] at h

/-! ### Concrete UTF-8 NanoBend Transfer Source Witness for `neverStranded` -/

/-- Closed NanoBend expression synthesizing any ground `NanoBend.Val`. -/
abbrev valToExp : NanoBend.Val → NanoBend.Exp := NanoBend.valToExp

private def valExpCost : NanoBend.Val → Nat
  | .one => 0
  | .num _ => 1
  | .inj _ inner => valExpCost inner + 1
  | .tup a b => valExpCost a + valExpCost b + 1

private def valExpDepth : NanoBend.Val → Nat
  | .one => 1
  | .num _ => 1
  | .inj _ inner => valExpDepth inner + 1
  | .tup a b => Nat.max (valExpDepth a) (valExpDepth b) + 1

private theorem evalExpAux_valToExp (cfg : NanoBend.FarConfig) (defs : Array NanoBend.Def) :
    ∀ (v : NanoBend.Val) (fuel : Nat) (env : List NanoBend.EnvEntry) (isTail : Bool)
      (st : NanoBend.EvalState),
      valExpDepth v ≤ fuel →
      valExpCost v ≤ st.workLeft →
      ∃ (pv : State.PVal) (st' : NanoBend.EvalState),
        NanoBend.evalExpAux cfg .leftToRight defs fuel env isTail (valToExp v) st =
          (.val pv, env, st') ∧
        pv.toVal = v ∧
        (∀ s, v = .inj s .one → pv = .inj (.fresh 0) s .one) ∧
        st'.workLeft = st.workLeft - valExpCost v ∧
        st'.coldLeft = st.coldLeft
  | .one, fuel + 1, env, isTail, st, _, _ => by
    refine ⟨.one, st, rfl, rfl, ?_, by simp [valExpCost], rfl⟩
    intro _ h; cases h
  | .num n, fuel + 1, env, isTail, st, _, hw => by
    have h1 : 1 ≤ st.workLeft := hw
    refine ⟨.num n, { st with workLeft := st.workLeft - 1, constFuel := defs.size },
      ?_, rfl, ?_, rfl, rfl⟩
    · simp [valToExp, NanoBend.valToExp, NanoBend.evalExpAux, NanoBend.chargeWork, h1]
    · intro _ h; cases h
  | .inj side inner, fuel + 1, env, isTail, st, hf, hw => by
    simp only [valExpDepth] at hf
    simp only [valExpCost] at hw
    obtain ⟨pvi, st1, hev, hto, _, hw1, hc1⟩ :=
      evalExpAux_valToExp cfg defs inner fuel env false st (by omega) (by omega)
    have h1 : 1 ≤ st1.workLeft := by omega
    let st2 : NanoBend.EvalState := { st1 with workLeft := st1.workLeft - 1, constFuel := defs.size }
    rcases hal : NanoBend.allocInj side pvi st2 with ⟨pvOut, st3⟩
    refine ⟨pvOut, st3, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valToExp, NanoBend.valToExp, NanoBend.evalExpAux, hev, NanoBend.chargeWork, h1, st2, hal]
    · unfold NanoBend.allocInj at hal
      split at hal <;> cases hal <;> simp [State.PVal.toVal, hto]
    · intro s hv
      cases hv
      have hpvi : pvi = .one := by cases pvi <;> simp [State.PVal.toVal] at hto; rfl
      subst hpvi
      have hnc : NanoBend.injHasCell .one = false := rfl
      unfold NanoBend.allocInj at hal
      rw [hnc] at hal
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hal
      exact hal.1.symm
    · unfold NanoBend.allocInj at hal
      split at hal <;> cases hal <;> dsimp [st2, valExpCost] <;> omega
    · unfold NanoBend.allocInj at hal
      split at hal <;> cases hal <;> exact hc1
  | .tup a b, fuel + 1, env, isTail, st, hf, hw => by
    simp only [valExpDepth, Nat.max_def] at hf
    simp only [valExpCost] at hw
    have hfa : valExpDepth a ≤ fuel := by split at hf <;> omega
    have hfb : valExpDepth b ≤ fuel := by split at hf <;> omega
    obtain ⟨pva, st1, heva, htoa, _, hw1, hc1⟩ :=
      evalExpAux_valToExp cfg defs a fuel env false st hfa (by omega)
    obtain ⟨pvb, st2, hevb, htob, _, hw2, hc2⟩ :=
      evalExpAux_valToExp cfg defs b fuel env false st1 hfb (by omega)
    have h1 : 1 ≤ st2.workLeft := by omega
    let st3 : NanoBend.EvalState := { st2 with workLeft := st2.workLeft - 1, constFuel := defs.size }
    rcases hal : NanoBend.allocTup pva pvb st3 with ⟨pvOut, st4⟩
    refine ⟨pvOut, st4, ?_, ?_, ?_, ?_, ?_⟩
    · simp [valToExp, NanoBend.valToExp, NanoBend.evalExpAux, heva, hevb, NanoBend.chargeWork, h1, st3, hal]
    · unfold NanoBend.allocTup at hal; cases hal; simp [State.PVal.toVal, htoa, htob]
    · intro _ h; cases h
    · unfold NanoBend.allocTup at hal; cases hal; dsimp [st3, valExpCost]; omega
    · unfold NanoBend.allocTup at hal; cases hal; dsimp [st3]; exact hc2.trans hc1

private theorem evalExpAux_inj_step (cfg : NanoBend.FarConfig) (order : NanoBend.EvalOrder)
    (defs : Array NanoBend.Def) (f : Nat) (env : List NanoBend.EnvEntry) (isTail side : Bool)
    (sub : NanoBend.Exp) (st : NanoBend.EvalState) :
    NanoBend.evalExpAux cfg order defs (f + 1) env isTail (.inj side sub) st =
      (let (r, env1, st1) := NanoBend.evalExpAux cfg order defs f env false sub st
       match r with
       | .val pv =>
         match NanoBend.chargeWork defs.size 1 st1 with
         | none => (.outOfWork, env1, st1)
         | some st2 =>
           let (pv', st3) := NanoBend.allocInj side pv st2
           (.val pv', env1, st3)
       | other => (other, env1, st1)) := rfl

private theorem evalExpAux_tup_lr_step (cfg : NanoBend.FarConfig) (defs : Array NanoBend.Def)
    (f : Nat) (env : List NanoBend.EnvEntry) (isTail : Bool) (a b : NanoBend.Exp)
    (st : NanoBend.EvalState) :
    NanoBend.evalExpAux cfg .leftToRight defs (f + 1) env isTail (.tup a b) st =
      (let (ra, env1, st1) := NanoBend.evalExpAux cfg .leftToRight defs f env false a st
       match ra with
       | .val pva =>
         let (rb, env2, st2) := NanoBend.evalExpAux cfg .leftToRight defs f env1 false b st1
         match rb with
         | .val pvb =>
           match NanoBend.chargeWork defs.size 1 st2 with
           | none => (.outOfWork, env2, st2)
           | some st3 =>
             let (pv', st4) := NanoBend.allocTup pva pvb st3
             (.val pv', env2, st4)
         | other => (other, env2, st2)
       | other => (other, env1, st1)) := rfl

private def mainCallTailPVal (fromA : Hash) (h : UInt64) (far : NanoBend.FarState) : State.PVal :=
  let b := far.cellsBorn
  let p_h_a := State.PVal.tup (.fresh b) (.num h) Ledger.emptyDataPVal
  let p_c_ha := State.PVal.tup (.fresh (b + 1)) (.num 0) p_h_a
  let (fromP, _) := Ledger.allocHashFresh fromA { far with cellsBorn := b + 2 }
  State.PVal.tup (.fresh (b + 5)) fromP p_c_ha

private theorem evalFn_fourSteps (defs : Array NanoBend.Def) (fnA fnB : NanoBend.Exp) (side : Bool)
    (fromA : Hash) (h : UInt64) (f0 w : Nat) (far : NanoBend.FarState) (hw : 4 ≤ w) :
    let callRes := Ledger.allocMainCallArg (.inj (.fresh 0) side .one) fromA 0 h Ledger.emptyDataPVal far
    let restP := mainCallTailPVal fromA h far
    let env2 : List NanoBend.EnvEntry :=
      [{ val := restP, use := .never, used := false },
       { val := .one, use := .never, used := false }]
    let st4 : NanoBend.EvalState :=
      { NanoBend.EvalState.initFromFar defs.size w callRes.2 with
        workLeft := w - 4, constFuel := defs.size }
    NanoBend.evalFnAux NanoBend.FarConfig.default .leftToRight defs (((((f0 + 1) + 1) + 1) + 1) + 1) []
      [callRes.1]
      (.get (.mat (some (.lam .never (.lam .never (.body fnA))))
                  (some (.lam .never (.lam .never (.body fnB))))))
      (NanoBend.EvalState.initFromFar defs.size w callRes.2) =
    (let (re, _, stOut) := NanoBend.evalExpAux NanoBend.FarConfig.default .leftToRight defs f0 env2 true
       (if side = true then fnB else fnA) st4
     (re, stOut)) := by
  have hw1 : 1 ≤ w := by omega
  have hw2 : 1 ≤ w - 1 := by omega
  have hw3 : 1 ≤ w - 1 - 1 := by omega
  have hw4 : 1 ≤ w - 1 - 1 - 1 := by omega
  have hsub4 : w - 1 - 1 - 1 - 1 = w - 4 := by omega
  have h1pos : (1 : Nat) > 0 := Nat.zero_lt_one
  have hrd : ∀ st : NanoBend.EvalState, st.cellsBorn = far.cellsBorn + 7 →
      NanoBend.readFreshCell NanoBend.FarConfig.default (far.cellsBorn + 6) st = some st := by
    intro st hcb
    have hwin : (far.cellsBorn + 6) + (NanoBend.FarConfig.default).window > far.cellsBorn + 7 := by
      simp only [NanoBend.FarConfig.default]; omega
    simp [NanoBend.readFreshCell, hcb, hwin]
  cases side <;> (
    dsimp only [Ledger.allocMainCallArg, mainCallTailPVal]
    rw [NanoBend.evalFnAux.eq_def]
    simp only [NanoBend.chargeWork, h1pos, NanoBend.EvalState.initFromFar, hw1, ↓reduceIte,
      NanoBend.chargeCellRead]
    rw [hrd _ rfl]
    dsimp only
    rw [NanoBend.evalFnAux.eq_def]
    simp only [NanoBend.chargeWork, h1pos, hw2, Bool.false_eq_true, ↓reduceIte,
      NanoBend.startsWithErase, Bool.true_or]
    rw [NanoBend.evalFnAux.eq_def]
    simp only [NanoBend.chargeWork, h1pos, hw3, ↓reduceIte]
    rw [NanoBend.evalFnAux.eq_def]
    simp only [NanoBend.chargeWork, h1pos, hw4, ↓reduceIte, hsub4]
    rw [NanoBend.evalFnAux.eq_def])

/-- Concrete NanoBend `Fn` body for a 2-step transfer (`-$` -> `Exec(Send(recipient, sendAmt, []), +$)`;
`+$` -> `Done(+$, [])`). -/
abbrev transferMainFn : Hash → UInt64 → NanoBend.Fn := NanoBend.transferMainFn

private theorem initialFuel_transferMain_ge (defs : Array NanoBend.Def)
    (recipient : Hash) (sendAmt : UInt64) (w : Nat) :
    17 ≤ NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w := by
  have hfnRk : NanoBend.fnRank (transferMainFn recipient sendAmt) = 15 := rfl
  have hrk : 17 ≤ NanoBend.rankStepBound defs (transferMainFn recipient sendAmt) := by
    unfold NanoBend.rankStepBound
    dsimp only
    rw [hfnRk]
    exact Nat.add_le_add_right (Nat.le_max_right _ 15) 2
  unfold NanoBend.initialFuel
  dsimp only
  omega

private theorem evalPValFromFar_transferMain_step1 (defs : Array NanoBend.Def) (statSlot : Nat)
    (recipient fromA : Hash) (sendAmt h : UInt64)
    (w : Nat) (far : NanoBend.FarState) (hw : 32 ≤ w) :
    let callRes := Ledger.allocMainCallArg Ledger.bodyInitStatePVal fromA 0 h Ledger.emptyDataPVal far
    let rep := NanoBend.evalPValFromFar defs
      (NanoBend.transferParsedDef statSlot recipient sendAmt) callRes.1 w callRes.2
    ∃ (pv : State.PVal),
      rep.rawOutcome = .val pv ∧
      rep.rawWorkLeft = w - 21 ∧
      rep.far.coldLeft = far.coldLeft ∧
      Ledger.decodeIoActn? pv = some (.exec (.send recipient sendAmt []) Ledger.afterSendStatPVal) := by
  dsimp only
  let callRes := Ledger.allocMainCallArg Ledger.bodyInitStatePVal fromA 0 h Ledger.emptyDataPVal far
  have hF : 17 ≤ NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w :=
    initialFuel_transferMain_ge defs recipient sendAmt w
  obtain ⟨f2, hf2⟩ : ∃ f2, NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w =
      (((((((f2 + 1) + 1) + 1) + 1) + 1) + 1) + 1) :=
    ⟨NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w - 7, by omega⟩
  let restP := mainCallTailPVal fromA h far
  let env2 : List NanoBend.EnvEntry :=
    [{ val := restP, use := .never, used := false },
     { val := .one, use := .never, used := false }]
  let st4 : NanoBend.EvalState :=
    { NanoBend.EvalState.initFromFar defs.size w callRes.2 with
      workLeft := w - 4, constFuel := defs.size }
  let actnVal := Ledger.encodeActn (.send recipient sendAmt [])
  have hcA : valExpCost actnVal = 14 := rfl
  have hcS : valExpCost (.inj true .one) = 1 := rfl
  have hactn_d : valExpDepth actnVal ≤ f2 := by
    have : valExpDepth actnVal = 8 := rfl; omega
  have hactn_c : valExpCost actnVal ≤ st4.workLeft := by
    dsimp [st4, NanoBend.EvalState.initFromFar]; omega
  obtain ⟨pvActn, st5, hevA, htoA, _, hw5, hc5⟩ :=
    evalExpAux_valToExp NanoBend.FarConfig.default defs actnVal f2 env2 false st4 hactn_d hactn_c
  have hd_stat : valExpDepth (.inj true .one) ≤ f2 := by
    have : valExpDepth (.inj true .one) = 2 := rfl; omega
  have hc_stat : valExpCost (.inj true .one) ≤ st5.workLeft := by
    dsimp [st4, NanoBend.EvalState.initFromFar] at hw5; omega
  obtain ⟨pvStat, st6, hevS, htoS, hfreshS, hw6, hc6⟩ :=
    evalExpAux_valToExp NanoBend.FarConfig.default defs (.inj true .one) f2 env2 false st5 hd_stat hc_stat
  have hpvStat : pvStat = Ledger.afterSendStatPVal := hfreshS true rfl
  subst hpvStat
  have h1pos : (1 : Nat) > 0 := Nat.zero_lt_one
  unfold NanoBend.evalPValFromFar NanoBend.evalDefFromFar NanoBend.transferParsedDef
  dsimp only
  rw [hf2]
  have hstep4 := evalFn_fourSteps defs
    (.inj true (.tup (valToExp actnVal) (valToExp (.inj true .one))))
    (.inj false (.tup (valToExp (.inj true .one)) (valToExp (.inj false .one))))
    false fromA h ((f2 + 1) + 1) w far (by omega)
  dsimp only [Ledger.bodyInitStatePVal, transferMainFn, NanoBend.transferMainFn, callRes] at hstep4 ⊢
  rw [hstep4]
  have hcondF : (if false = true then
      NanoBend.Exp.inj false (.tup (valToExp (.inj true .one)) (valToExp (.inj false .one)))
    else
      NanoBend.Exp.inj true (.tup (valToExp actnVal) (valToExp (.inj true .one)))) =
      NanoBend.Exp.inj true (.tup (valToExp actnVal) (valToExp (.inj true .one))) := rfl
  rw [hcondF]
  have hw7 : 1 ≤ st6.workLeft := by dsimp [st4, NanoBend.EvalState.initFromFar] at hw5; omega
  have hw9 : 1 ≤ st6.workLeft - 1 := by dsimp [st4, NanoBend.EvalState.initFromFar] at hw5; omega
  rw [evalExpAux_inj_step]
  dsimp only
  rw [evalExpAux_tup_lr_step]
  dsimp only
  dsimp only [env2, st4, callRes, Ledger.bodyInitStatePVal] at hevA
  rw [hevA]
  dsimp only
  rw [hevS]
  dsimp only
  simp only [NanoBend.chargeWork, h1pos, hw7, ↓reduceIte, NanoBend.allocTup, hw9]
  unfold NanoBend.allocInj
  have hnc : NanoBend.injHasCell (.tup (.fresh st6.cellsBorn) pvActn Ledger.afterSendStatPVal) = false := rfl
  rw [hnc]
  simp only [Bool.false_eq_true, ↓reduceIte, NanoBend.EvalState.toFarState]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · dsimp [st4, NanoBend.EvalState.initFromFar] at hw5
    omega
  · have hcl0 : st4.coldLeft = far.coldLeft := rfl
    exact hc6.trans (hc5.trans hcl0)
  · simp [Ledger.decodeIoActn?, htoA, actnVal, Ledger.decodeActn?_encodeActn, Ledger.afterSendStatPVal]

private theorem evalPValFromFar_transferMain_step2 (defs : Array NanoBend.Def) (statSlot : Nat)
    (recipient fromA : Hash) (sendAmt h : UInt64)
    (w : Nat) (far : NanoBend.FarState) (hw : 32 ≤ w) :
    let callRes := Ledger.allocMainCallArg Ledger.afterSendStatPVal fromA 0 h Ledger.emptyDataPVal far
    let rep := NanoBend.evalPValFromFar defs
      (NanoBend.transferParsedDef statSlot recipient sendAmt) callRes.1 w callRes.2
    ∃ (pv : State.PVal),
      rep.rawOutcome = .val pv ∧
      rep.rawWorkLeft = w - 8 ∧
      rep.far.coldLeft = far.coldLeft ∧
      Ledger.decodeIoActn? pv = some (.done Ledger.afterSendStatPVal []) := by
  dsimp only
  let callRes := Ledger.allocMainCallArg Ledger.afterSendStatPVal fromA 0 h Ledger.emptyDataPVal far
  have hF : 17 ≤ NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w :=
    initialFuel_transferMain_ge defs recipient sendAmt w
  obtain ⟨f2, hf2⟩ : ∃ f2, NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w =
      (((((((f2 + 1) + 1) + 1) + 1) + 1) + 1) + 1) :=
    ⟨NanoBend.initialFuel defs (transferMainFn recipient sendAmt) w - 7, by omega⟩
  let restP := mainCallTailPVal fromA h far
  let env2 : List NanoBend.EnvEntry :=
    [{ val := restP, use := .never, used := false },
     { val := .one, use := .never, used := false }]
  let st4 : NanoBend.EvalState :=
    { NanoBend.EvalState.initFromFar defs.size w callRes.2 with
      workLeft := w - 4, constFuel := defs.size }
  have hcS : valExpCost (.inj true .one) = 1 := rfl
  have hcN : valExpCost (.inj false .one) = 1 := rfl
  have hd_stat : valExpDepth (.inj true .one) ≤ f2 := by
    have : valExpDepth (.inj true .one) = 2 := rfl; omega
  have hc_stat : valExpCost (.inj true .one) ≤ st4.workLeft := by
    dsimp [st4, NanoBend.EvalState.initFromFar]; omega
  obtain ⟨pvStat, st5, hevS, htoS, hfreshS, hw5, hc5⟩ :=
    evalExpAux_valToExp NanoBend.FarConfig.default defs (.inj true .one) f2 env2 false st4 hd_stat hc_stat
  have hpvStat : pvStat = Ledger.afterSendStatPVal := hfreshS true rfl
  subst hpvStat
  have hd_nil : valExpDepth (.inj false .one) ≤ f2 := by
    have : valExpDepth (.inj false .one) = 2 := rfl; omega
  have hc_nil : valExpCost (.inj false .one) ≤ st5.workLeft := by
    dsimp [st4, NanoBend.EvalState.initFromFar] at hw5; omega
  obtain ⟨pvNil, st6, hevN, htoN, _, hw6, hc6⟩ :=
    evalExpAux_valToExp NanoBend.FarConfig.default defs (.inj false .one) f2 env2 false st5 hd_nil hc_nil
  have h1pos : (1 : Nat) > 0 := Nat.zero_lt_one
  unfold NanoBend.evalPValFromFar NanoBend.evalDefFromFar NanoBend.transferParsedDef
  dsimp only
  rw [hf2]
  have hstep4 := evalFn_fourSteps defs
    (.inj true (.tup (valToExp (Ledger.encodeActn (.send recipient sendAmt []))) (valToExp (.inj true .one))))
    (.inj false (.tup (valToExp (.inj true .one)) (valToExp (.inj false .one))))
    true fromA h ((f2 + 1) + 1) w far (by omega)
  dsimp only [Ledger.afterSendStatPVal, transferMainFn, NanoBend.transferMainFn, callRes] at hstep4 ⊢
  rw [hstep4]
  have hcondT : (if true = true then
      NanoBend.Exp.inj false (.tup (valToExp (.inj true .one)) (valToExp (.inj false .one)))
    else
      NanoBend.Exp.inj true (.tup (valToExp (Ledger.encodeActn (.send recipient sendAmt [])))
        (valToExp (.inj true .one)))) =
      NanoBend.Exp.inj false (.tup (valToExp (.inj true .one)) (valToExp (.inj false .one))) := rfl
  rw [hcondT]
  have hw7 : 1 ≤ st6.workLeft := by dsimp [st4, NanoBend.EvalState.initFromFar] at hw5; omega
  have hw9 : 1 ≤ st6.workLeft - 1 := by dsimp [st4, NanoBend.EvalState.initFromFar] at hw5; omega
  rw [evalExpAux_inj_step]
  dsimp only
  rw [evalExpAux_tup_lr_step]
  dsimp only
  dsimp only [env2, st4, callRes, Ledger.afterSendStatPVal] at hevS
  rw [hevS]
  dsimp only
  rw [hevN]
  dsimp only
  simp only [NanoBend.chargeWork, h1pos, hw7, ↓reduceIte, NanoBend.allocTup, hw9]
  unfold NanoBend.allocInj
  have hnc : NanoBend.injHasCell
      (.tup (.fresh st6.cellsBorn) (.inj (.fresh 0) true .one) pvNil) = false := rfl
  rw [hnc]
  simp only [Bool.false_eq_true, ↓reduceIte, NanoBend.EvalState.toFarState]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · dsimp [st4, NanoBend.EvalState.initFromFar] at hw5
    omega
  · have hcl0 : st4.coldLeft = far.coldLeft := rfl
    exact hc6.trans (hc5.trans hcl0)
  · simp [Ledger.decodeIoActn?, htoN, State.valToData?]

/-- `nanoBendVmRuntime nanoBendFrontend` satisfies `Ledger.SupportsTransferBody` over the concrete
195-byte UTF-8 NanoBend source `NanoBend.mkTransferSource recipient sendAmt`, machine-checking
UTF-8 lexing, recursive-descent parsing, name resolution, bidirectional typing, path linearity,
`main` signature checking, and 2-step `Kindliad.NanoBend.evalPValFromFar` execution (`21` work on
Step 1, `8` work on Step 2, `0` cold reads regardless of prior `FarState` history) for every
`b : State.Book` with `b.HasGenesis`, discharging `Ledger.neverStranded` with zero synthetic shims. -/
theorem nanoBendVmRuntime_supportsTransferBody (recipient : Hash) (sendAmt : UInt64) :
    Ledger.SupportsTransferBody (nanoBendVmRuntime nanoBendFrontend)
      (NanoBend.mkTransferSource recipient sendAmt) recipient sendAmt where
  body_short := by
    rw [NanoBend.mkTransferSource_size]
    decide
  body_loads := by
    intro b hb
    dsimp only [nanoBendVmRuntime, nanoBendFrontend]
    rw [NanoBend.bytesUpToZero_mkTransferSource,
        NanoBend.parseTxBodyBytes_mkTransferSource hb]
  step_send := by
    intro b hb fromA h w far hw
    let defs := bookDefs b ++ #[NanoBend.transferParsedDef b.tyPool.size recipient sendAmt]
    let mainD := NanoBend.transferParsedDef b.tyPool.size recipient sendAmt
    obtain ⟨pv, hraw, hwl, hcl, hdec⟩ :=
      evalPValFromFar_transferMain_step1 defs b.tyPool.size recipient fromA sendAmt h w far (by omega)
    let callRes := Ledger.allocMainCallArg Ledger.bodyInitStatePVal fromA 0 h Ledger.emptyDataPVal far
    let rep := NanoBend.evalPValFromFar defs mainD callRes.1 w callRes.2
    refine ⟨pv, w - 21, rep.far, by omega, Nat.sub_le _ _, hcl, hdec, ?_⟩
    dsimp only [nanoBendVmRuntime, nanoBendFrontend]
    rw [NanoBend.bytesUpToZero_mkTransferSource,
        NanoBend.parseTxBodyBytes_mkTransferSource hb]
    dsimp only [defs, mainD, bookDefs]
    change (match rep.rawOutcome with
      | .val pv => some (pv, rep.rawWorkLeft, rep.far)
      | _ => none) = some (pv, w - 21, rep.far)
    rw [hraw, hwl]
  step_done := by
    intro b hb fromA h w far hw
    let defs := bookDefs b ++ #[NanoBend.transferParsedDef b.tyPool.size recipient sendAmt]
    let mainD := NanoBend.transferParsedDef b.tyPool.size recipient sendAmt
    obtain ⟨pv, hraw, hwl, hcl, hdec⟩ :=
      evalPValFromFar_transferMain_step2 defs b.tyPool.size recipient fromA sendAmt h w far (by omega)
    let callRes := Ledger.allocMainCallArg Ledger.afterSendStatPVal fromA 0 h Ledger.emptyDataPVal far
    let rep := NanoBend.evalPValFromFar defs mainD callRes.1 w callRes.2
    refine ⟨pv, w - 8, rep.far, by omega, Nat.sub_le _ _, hcl, hdec, ?_⟩
    dsimp only [nanoBendVmRuntime, nanoBendFrontend]
    rw [NanoBend.bytesUpToZero_mkTransferSource,
        NanoBend.parseTxBodyBytes_mkTransferSource hb]
    dsimp only [defs, mainD, bookDefs]
    change (match rep.rawOutcome with
      | .val pv => some (pv, rep.rawWorkLeft, rep.far)
      | _ => none) = some (pv, w - 8, rep.far)
    rw [hraw, hwl]

/-- Translate `NanoBend.StepOutcome` 1-for-1 into `Machine.RunOutcome`. -/
def toMachineOutcome : NanoBend.StepOutcome → Machine.RunOutcome
  | .done v left => .done v left
  | .noArm => .noArm
  | .outOfWork => .outOfWork
  | .typeErr => .typeErr

/-- Concrete `Machine.NanoBendLang` bridged to `Kindliad.State.Book` and `Kindliad.NanoBend`,
binding the loaded program's `TyTable` in `HasTy`. -/
def nanoBendMachineLang
    (parseProg : State.Book → ByteArray →
      Option ((NanoBend.TyTable × Array NanoBend.Def × NanoBend.Def) × NanoBend.Ty × NanoBend.Ty)) :
    Machine.NanoBendLang where
  Book := State.Book
  Prog := NanoBend.TyTable × Array NanoBend.Def × NanoBend.Def
  Order := NanoBend.EvalOrder
  bookBytes := fun b => b.files.foldl (fun acc f => acc + f.byteLen) 0
  load := fun book src =>
    match parseProg book src with
    | some ((tbl, defs, d), A, B) =>
      if NanoBend.checkDefs tbl defs && NanoBend.checkDef tbl defs d &&
          decide (d.arg = some A) && decide (d.ret = B) then
        some ((tbl, defs, d), A, B)
      else
        none
    | none => none
  HasTy := fun _ (tbl, _, _) v T => NanoBend.HasTy tbl v T
  eval := fun ord _ (_, defs, d) v w =>
    toMachineOutcome (NanoBend.evalWith NanoBend.FarConfig.default ord defs d (State.PVal.ofKept v) w).outcome

/-! ## §3. The Ledger (`Spec.Ledger`) -/

/-- Abstract consensus ledger interface over valid rest states. -/
structure Ledger where
  State : Type
  Tx : Type
  Addr : Type
  Key : Type
  coin : State → Addr → Nat
  key : State → Addr → Option Key
  total : State → Nat
  sender : Tx → Addr
  fees : Tx → Nat
  next : Tx → Key
  opens : Tx → Key → Prop
  valid : State → Tx → Prop
  apply : (height : Nat) → State → Tx → Option State
  reward : Nat → Nat
  applyBlock : (height : Nat) → State → Addr → List Tx → Option State

namespace Ledger
variable (L : Ledger)

/-- **Sender Authorization.** Every applied transaction was signed by the key its sender account held. -/
def Claim.senderAuthorized : Prop :=
  ∀ h s tx s', L.apply h s tx = some s' →
    ∃ k, L.key s (L.sender tx) = some k ∧ L.opens tx k

/-- **Fee-Exact Transaction Conservation.** A transaction creates no coin and loses none beyond its
fee (which `applyBlock` transfers to the block miner). -/
def Claim.txConserves : Prop :=
  ∀ h s tx s', L.apply h s tx = some s' → L.total s' + L.fees tx = L.total s

/-- **Exact Block Issuance.** Every applied block increases total supply by `L.reward h` exactly. -/
def Claim.blockMints : Prop :=
  ∀ h s mine txs s', L.applyBlock h s mine txs = some s' → L.total s' = L.total s + L.reward h

/-- **Validity Domain (`lands`).** A transaction applies if and only if `L.valid s tx` holds. -/
def Claim.lands : Prop :=
  ∀ h s tx, L.valid s tx ↔ (L.apply h s tx).isSome

/-- **Single-Step Nonce-Free Key Rotation.** Whenever a transaction rotates its sender to a distinct
`next` key (`L.next tx ≠ k`), the same transaction is immediately invalid in `s'` — even if Step 2
overwrote `sender tx` with a contract! (Full multi-step non-replay along non-recurring key chains
is proved in `Kindliad.Ledger.nonceFree_replayFreedom`.) -/
def Claim.rotates : Prop :=
  ∀ h s tx s' k,
    L.key s (L.sender tx) = some k →
    L.next tx ≠ k →
    L.apply h s tx = some s' →
    ¬ L.valid s' tx

/-- Floor of `lands`: a ledger refusing every transaction satisfies authorization, conservation,
and rotation vacuously, yet fails `lands`. -/
def refuseAll : Ledger where
  State := Unit
  Tx := Unit
  Addr := Unit
  Key := Unit
  coin := fun _ _ => 0
  key := fun _ _ => some ()
  total := fun _ => 0
  sender := fun _ => ()
  fees := fun _ => 0
  next := fun _ => ()
  opens := fun _ _ => True
  valid := fun _ _ => True
  apply := fun _ _ _ => none
  reward := fun _ => 0
  applyBlock := fun _ _ _ _ => none

theorem refuseAll_floor :
    Claim.senderAuthorized refuseAll ∧ Claim.txConserves refuseAll ∧
      Claim.rotates refuseAll ∧ ¬ Claim.lands refuseAll := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ hap; cases hap
  · intro _ _ _ _ hap; cases hap
  · intro _ _ _ _ _ _ _ hap; cases hap
  · intro hl
    have := (hl 0 () ()).mp trivial
    cases this

/-! ### Concrete Instantiation: `kindliadLedger` (`Kindliad.Ledger`) -/

/-- Canonical rest states of the Kindelia ledger (`Canonical map ∧ NoBusyAtRest map`). -/
abbrev ValidLedgerState := { s : Kindliad.Ledger.LedgerState // Kindliad.Ledger.LedgerInv s }

/-- Total `applyTx` lifted to `ValidLedgerState` via `Kindliad.Ledger.applyTx_preserves_inv`. -/
def applyValidTx (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64)
    (height : Nat) (s : ValidLedgerState) (tx : Kindliad.Ledger.Tx) : Option ValidLedgerState :=
  match hap : Kindliad.Ledger.applyTx rt start level height s.val tx with
  | some s' => some ⟨s', Kindliad.Ledger.applyTx_preserves_inv s.property hap⟩
  | none => none

/-- Total `applyBlock` lifted to `ValidLedgerState` via `Kindliad.Ledger.applyBlock_preserves_inv`. -/
def applyValidBlock (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64)
    (height : Nat) (s : ValidLedgerState) (mine : Hash) (txns : List Kindliad.Ledger.Tx) :
    Option ValidLedgerState :=
  match hap : Kindliad.Ledger.applyBlock rt start level height s.val mine txns with
  | some s' => some ⟨s', Kindliad.Ledger.applyBlock_preserves_inv s.property hap⟩
  | none => none

/-- Concrete `Spec.Ledger` inhabited by `Kindliad.Ledger` for any `rt : VmRuntime` (in particular
`nanoBendVmRuntime fe`). -/
def kindliadLedger (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) : Ledger where
  State := ValidLedgerState
  Tx := Kindliad.Ledger.Tx
  Addr := Hash
  Key := Hash
  coin := fun s a => Kindliad.Ledger.coinOf s.val a
  key := fun s a => Kindliad.Ledger.keyOf s.val a
  total := fun s => Kindliad.Ledger.sumCoin s.val
  sender := fun tx => tx.fromAddr
  fees := fun tx => tx.fees.toNat
  next := fun tx => tx.nextKey
  opens := fun tx k =>
    Crypto.verifiesDigest Crypto.sha3_256 k (Kindliad.Ledger.txDigest start level tx) tx.sign
  valid := fun s tx => Kindliad.Ledger.TxValid start level s.val.map tx
  apply := applyValidTx rt start level
  reward := Kindliad.Ledger.blockReward
  applyBlock := applyValidBlock rt start level

private theorem applyValidTx_eq_some_iff {rt : Kindliad.Ledger.VmRuntime} {start level : UInt64}
    {h : Nat} {s s' : ValidLedgerState} {tx : Kindliad.Ledger.Tx} :
    applyValidTx rt start level h s tx = some s' ↔
      Kindliad.Ledger.applyTx rt start level h s.val tx = some s'.val := by
  unfold applyValidTx
  split
  · rename_i s1 hap
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hap
    · intro heq; exact Subtype.ext (Option.some.inj (hap.symm.trans heq))
  · rename_i hnone
    simp only [reduceCtorEq, false_iff]
    intro heq
    rw [hnone] at heq
    cases heq

private theorem applyValidBlock_eq_some_iff {rt : Kindliad.Ledger.VmRuntime} {start level : UInt64}
    {h : Nat} {s s' : ValidLedgerState} {mine : Hash} {txs : List Kindliad.Ledger.Tx} :
    applyValidBlock rt start level h s mine txs = some s' ↔
      Kindliad.Ledger.applyBlock rt start level h s.val mine txs = some s'.val := by
  unfold applyValidBlock
  split
  · rename_i s1 hap
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hap
    · intro heq; exact Subtype.ext (Option.some.inj (hap.symm.trans heq))
  · rename_i hnone
    simp only [reduceCtorEq, false_iff]
    intro heq
    rw [hnone] at heq
    cases heq

theorem kindliadLedger_lands (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) :
    Claim.lands (kindliadLedger rt start level) := by
  intro h s tx
  dsimp [kindliadLedger]
  rw [Kindliad.Ledger.valid_iff_applyTx_isSome rt start level h s.val tx]
  unfold applyValidTx
  split <;> simp_all

theorem kindliadLedger_senderAuthorized (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) :
    Claim.senderAuthorized (kindliadLedger rt start level) := by
  intro h s tx s' hap
  have hap' := applyValidTx_eq_some_iff.mp hap
  unfold Kindliad.Ledger.applyTx at hap'
  obtain ⟨out, hd, _⟩ := Option.map_eq_some_iff.mp hap'
  obtain ⟨⟨sk, sc, hsk, _, hsig⟩, _⟩ := Kindliad.Ledger.accountCustody s.property hd
  exact ⟨sk, by simp [kindliadLedger, Kindliad.Ledger.keyOf, hsk], hsig⟩

theorem kindliadLedger_txConserves (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) :
    Claim.txConserves (kindliadLedger rt start level) := by
  intro h s tx s' hap
  exact Kindliad.Ledger.txFeeConservation s.property (applyValidTx_eq_some_iff.mp hap)

theorem kindliadLedger_blockMints (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) :
    Claim.blockMints (kindliadLedger rt start level) := by
  intro h s mine txs s' hap
  exact (Kindliad.Ledger.blockExactIssuance s.property (applyValidBlock_eq_some_iff.mp hap)).2.1

theorem kindliadLedger_rotates (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) :
    Claim.rotates (kindliadLedger rt start level) := by
  intro h s tx s' k hk hne hap
  have hap' := applyValidTx_eq_some_iff.mp hap
  unfold Kindliad.Ledger.applyTx at hap'
  obtain ⟨out, hd, hs'⟩ := Option.map_eq_some_iff.mp hap'
  dsimp [kindliadLedger, Kindliad.Ledger.keyOf] at hk
  cases hget : s.val.map.get tx.fromAddr with
  | none => simp [hget] at hk
  | some entry =>
    cases entry with
    | account oldK oldC =>
      simp only [hget] at hk
      injection hk with hk
      subst hk
      have hrot := (Kindliad.Ledger.singleStep_keyRotation s.property hget hd).2 hne
      dsimp [kindliadLedger]
      rw [← hs']
      exact hrot
    | contract _ _ _ => simp [hget] at hk
    | busy => simp [hget] at hk

/-- Full third-party account custody (both balance monotonicity and `key` immutability, up to a
constructive 40B-vs-1024B `sha3_256` collision witness if `Inst` collides with a WOTS wallet). -/
theorem kindliadLedger_accountCustody_or_hashBreak
    {rt : Kindliad.Ledger.VmRuntime} {start level : UInt64} {height : Nat}
    {s : Kindliad.Ledger.LedgerState} {tx : Kindliad.Ledger.Tx} {out : Kindliad.Ledger.TxOutcome}
    (hinv : Kindliad.Ledger.LedgerInv s)
    (hap : Kindliad.Ledger.applyTxDetailed rt start level height s tx = some out)
    {a secret : Hash} {coin : UInt64} (hne : a ≠ tx.fromAddr)
    (hacct : s.map.get a = some (.account (Crypto.pubkeySha3 secret) coin))
    (haddr : a = Crypto.pubkeySha3 secret) :
    (∃ coin', out.state.map.get a = some (.account (Crypto.pubkeySha3 secret) coin') ∧
      coin.toNat ≤ coin'.toNat) ∨
    Nonempty (Crypto.HashBreak Crypto.sha3_256 (fun _ => False)) := by
  rcases (Kindliad.Ledger.accountCustody hinv hap).2 a (Crypto.pubkeySha3 secret) coin hne hacct with
    hkeep | ⟨maker, _, _, salt, _, hhash⟩
  · exact .inl hkeep
  · exact .inr ⟨Kindliad.Ledger.inst_account_takeover_collision maker salt secret
      (hhash.symm.trans haddr)⟩

end Ledger

/-! ## §4. The Chain (`Spec.ForkChoice`: Header Chains & Full-Block Chains) -/

/-- Abstract fork-choice interface over valid candidate chains. -/
structure ForkChoice where
  Chain : Type
  work : Chain → Nat
  best : List Chain → Option Chain

namespace ForkChoice
variable (F : ForkChoice)

/-- **Heaviest Chain.** Whenever any valid chain is known, `best` chooses a member of maximal work. -/
def Claim.mostWork : Prop :=
  ∀ cs, (cs ≠ [] → ∃ b, F.best cs = some b) ∧
    ∀ b, F.best cs = some b → b ∈ cs ∧ ∀ c ∈ cs, F.work c ≤ F.work b

/-- **Arrival-Order Agreement.** Any two candidate lists holding the same valid chains select the
exact same winner, independent of arrival order or duplicates. -/
def Claim.agree : Prop :=
  ∀ cs cs', (∀ c, c ∈ cs ↔ c ∈ cs') → F.best cs = F.best cs'

/-- **Work Monotonicity.** Learning of an additional valid chain never lowers chosen chain work. -/
def Claim.monotone : Prop :=
  ∀ cs c b b', F.best cs = some b → F.best (c :: cs) = some b' → F.work b ≤ F.work b'

/-- **IIA Stability (`stable`).** Learning of an additional valid chain `c` either leaves the node
on its prior winner `b` or switches it to `c` (refuting `Chain.flipBest`). -/
def Claim.stable : Prop :=
  ∀ cs c b, F.best cs = some b → F.best (c :: cs) = some b ∨ F.best (c :: cs) = some c

/-! ### Concrete Instantiation 4A: `kindliadForkChoice` (`ValidHeaderChain`) -/

/-- Subtype of header chains passing `Kindliad.Chain.validChain net`. -/
abbrev ValidHeaderChain (net : Kindliad.Chain.NetParams) :=
  { c : Kindliad.Chain.HeaderChain // Kindliad.Chain.validChain net c = true }

/-- Lift `Chain.bestChain net` onto `List (ValidHeaderChain net)`. -/
def bestValidChain (net : Kindliad.Chain.NetParams)
    (cs : List (ValidHeaderChain net)) : Option (ValidHeaderChain net) :=
  match hb : Kindliad.Chain.bestChain net (cs.map Subtype.val) with
  | some b =>
    some ⟨b, ((Kindliad.Chain.best_mem net (cs.map Subtype.val)).2 b hb).2⟩
  | none => none

/-- Concrete `Spec.ForkChoice` inhabited by `Kindliad.Chain` (`cumWork` + `bestChain`). -/
def kindliadForkChoice (net : Kindliad.Chain.NetParams) : ForkChoice where
  Chain := ValidHeaderChain net
  work := fun c => Kindliad.Chain.cumWork net c.val
  best := bestValidChain net

private theorem bestValidChain_eq_some_iff (net : Kindliad.Chain.NetParams)
    {cs : List (ValidHeaderChain net)} {b : ValidHeaderChain net} :
    bestValidChain net cs = some b ↔
      Kindliad.Chain.bestChain net (cs.map Subtype.val) = some b.val := by
  unfold bestValidChain
  split
  · rename_i b0 hb0
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hb0
    · intro heq; exact Subtype.ext (Option.some.inj (hb0.symm.trans heq))
  · rename_i hnone
    simp only [reduceCtorEq, false_iff]
    intro heq; rw [hnone] at heq; cases heq

theorem kindliadForkChoice_mostWork (net : Kindliad.Chain.NetParams) :
    Claim.mostWork (kindliadForkChoice net) := by
  intro cs
  refine ⟨?_, ?_⟩
  · intro hne
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      obtain ⟨b, hb⟩ := (Kindliad.Chain.best_mem net ((c :: rest).map Subtype.val)).1
        ⟨c.val, List.mem_cons_self, c.property⟩
      refine ⟨⟨b, ((Kindliad.Chain.best_mem net _).2 b hb).2⟩, ?_⟩
      exact (bestValidChain_eq_some_iff net).mpr hb
  · intro b hb
    have hb' := (bestValidChain_eq_some_iff net).mp hb
    obtain ⟨hmem_val, _⟩ := (Kindliad.Chain.best_mem net (cs.map Subtype.val)).2 b.val hb'
    obtain ⟨c0, hc0_mem, hc0_eq⟩ := List.mem_map.mp hmem_val
    have hb_mem : b ∈ cs := Subtype.ext hc0_eq.symm ▸ hc0_mem
    refine ⟨hb_mem, fun c hc => ?_⟩
    exact Kindliad.Chain.best_mostWork net hb' c.val (List.mem_map_of_mem hc) c.property

theorem kindliadForkChoice_agree (net : Kindliad.Chain.NetParams) :
    Claim.agree (kindliadForkChoice net) := by
  intro cs cs' hsame
  have hraw : Kindliad.Chain.bestChain net (cs.map Subtype.val) =
      Kindliad.Chain.bestChain net (cs'.map Subtype.val) := by
    apply Kindliad.Chain.best_agree net
    intro raw
    constructor
    · rintro ⟨hm, hv⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact ⟨List.mem_map_of_mem ((hsame c).mp hc), hv⟩
    · rintro ⟨hm, hv⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact ⟨List.mem_map_of_mem ((hsame c).mpr hc), hv⟩
  dsimp [kindliadForkChoice]
  cases hb : bestValidChain net cs with
  | none =>
    cases hb' : bestValidChain net cs' with
    | none => rfl
    | some b' =>
      have h2 := (bestValidChain_eq_some_iff net).mp hb'
      rw [← hraw] at h2
      have h1 : bestValidChain net cs = some b' := (bestValidChain_eq_some_iff net).mpr h2
      rw [hb] at h1; cases h1
  | some b =>
    have h1 := (bestValidChain_eq_some_iff net).mp hb
    rw [hraw] at h1
    exact ((bestValidChain_eq_some_iff net).mpr h1).symm

theorem kindliadForkChoice_stable (net : Kindliad.Chain.NetParams) :
    Claim.stable (kindliadForkChoice net) := by
  intro cs c b hb
  have hb' := (bestValidChain_eq_some_iff net).mp hb
  rcases Kindliad.Chain.best_stable net (cs.map Subtype.val) c.val b.val hb' with hkeep | hswitch
  · exact .inl ((bestValidChain_eq_some_iff net).mpr hkeep)
  · exact .inr ((bestValidChain_eq_some_iff net).mpr hswitch)

theorem kindliadForkChoice_monotone (net : Kindliad.Chain.NetParams) :
    Claim.monotone (kindliadForkChoice net) := by
  intro cs c b b' hb hb'
  obtain ⟨_, hmax⟩ := (kindliadForkChoice_mostWork net (c :: cs)).2 b' hb'
  obtain ⟨hb_mem, _⟩ := (kindliadForkChoice_mostWork net cs).2 b hb
  exact hmax b (List.mem_cons_of_mem c hb_mem)

/-! ### Concrete Instantiation 4B: Full-Block `ValidBlockChain` (`SPEC.md` §9 Rules 1–5) -/

/-- Project a full `Ledger.Block` to its `Chain.BlockHead` (`pack = packTxs b.txns`). -/
def blockToChainHead (b : Kindliad.Ledger.Block) : Kindliad.Chain.BlockHead where
  prev := b.prev
  time := b.time
  nonc := b.nonc
  mine := b.mine
  pack := Kindliad.Ledger.packTxs b.txns

/-- Sequential full-block ledger execution from `(height, state)`. -/
def applyBlocksFrom (rt : Kindliad.Ledger.VmRuntime) (start level : UInt64) :
    Nat → Kindliad.Ledger.LedgerState → List Kindliad.Ledger.Block → Option Kindliad.Ledger.LedgerState
  | _, s, [] => some s
  | h, s, b :: rest => do
    let s' ← Kindliad.Ledger.applyBlock rt start level h s b.mine b.txns
    applyBlocksFrom rt start level (h + 1) s' rest

private theorem applyBlocksFrom_to_chainTrace {rt : Kindliad.Ledger.VmRuntime} {start level : UInt64} :
    ∀ (blocks : List Kindliad.Ledger.Block) (h : Nat)
      (s sFinal : Kindliad.Ledger.LedgerState) (hist : List Kindliad.Ledger.Tx),
      Kindliad.Ledger.ChainTrace rt start level h s hist →
      applyBlocksFrom rt start level h s blocks = some sFinal →
      ∃ histFinal, Kindliad.Ledger.ChainTrace rt start level (h + blocks.length) sFinal histFinal
  | [], h, s, sFinal, hist, htr, hap => by
    simp only [applyBlocksFrom, Option.some.injEq, List.length_nil, Nat.add_zero] at hap ⊢
    subst hap
    exact ⟨hist, htr⟩
  | b :: rest, h, s, sFinal, hist, htr, hap => by
    unfold applyBlocksFrom at hap
    cases hb : Kindliad.Ledger.applyBlock rt start level h s b.mine b.txns with
    | none => simp [hb, bind, Option.bind] at hap
    | some s1 =>
      simp only [hb, bind, Option.bind] at hap
      obtain ⟨histFinal, htrF⟩ :=
        applyBlocksFrom_to_chainTrace rest (h + 1) s1 sFinal (hist ++ b.txns) (.step htr hb) hap
      refine ⟨histFinal, ?_⟩
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using htrF

/-- Full `SPEC.md` §9 block-chain validity (`prev` + timestamps + ASERT PoW difficulty + `packTxs`
commitment + `BlockBudgetsOk` + every block's transactions and miner rewards succeeding under
`Ledger.applyBlock` from `LedgerState.genesis`). -/
def FullChainValid (rt : Kindliad.Ledger.VmRuntime) (net : Kindliad.Chain.NetParams)
    (hdrs : Kindliad.Chain.HeaderChain) : Prop :=
  Kindliad.Chain.validChain net hdrs = true ∧
  ∃ (blocks : List Kindliad.Ledger.Block) (sFinal : Kindliad.Ledger.LedgerState),
    blocks.map blockToChainHead = hdrs ∧
    applyBlocksFrom rt net.start net.level 0 Kindliad.Ledger.LedgerState.genesis blocks = some sFinal

abbrev ValidBlockChain (rt : Kindliad.Ledger.VmRuntime) (net : Kindliad.Chain.NetParams) :=
  { hdrs : Kindliad.Chain.HeaderChain // FullChainValid rt net hdrs }

/-- Every `ValidBlockChain` executes from `LedgerState.genesis` to a canonical `LedgerInv` state
with exact supply `sumCoin sFinal = cumulativeReward c.val.length < 2^64`. -/
theorem validBlockChain_supply_exact (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams) (c : ValidBlockChain rt net) :
    ∃ (blocks : List Kindliad.Ledger.Block) (sFinal : Kindliad.Ledger.LedgerState),
      blocks.map blockToChainHead = c.val ∧
      applyBlocksFrom rt net.start net.level 0 Kindliad.Ledger.LedgerState.genesis blocks = some sFinal ∧
      Kindliad.Ledger.LedgerInv sFinal ∧
      Kindliad.Ledger.sumCoin sFinal = Kindliad.Ledger.cumulativeReward c.val.length ∧
      Kindliad.Ledger.sumCoin sFinal < UInt64.size := by
  obtain ⟨_, blocks, sFinal, hmap, hap⟩ := c.property
  obtain ⟨hist, htr⟩ :=
    applyBlocksFrom_to_chainTrace blocks 0 Kindliad.Ledger.LedgerState.genesis sFinal [] .genesis hap
  simp only [Nat.zero_add] at htr
  obtain ⟨hinv, hsum, hlt⟩ := Kindliad.Ledger.chainIssuanceBound htr
  have hlen : blocks.length = c.val.length := by rw [← hmap, List.length_map]
  exact ⟨blocks, sFinal, hmap, hap, hinv, hlen ▸ hsum, hlt⟩

def bestValidBlockChain (rt : Kindliad.Ledger.VmRuntime) (net : Kindliad.Chain.NetParams)
    (cs : List (ValidBlockChain rt net)) : Option (ValidBlockChain rt net) :=
  match Kindliad.Chain.bestChain net (cs.map Subtype.val) with
  | some b =>
    match cs.find? (fun c => c.val == b) with
    | some c => some c
    | none => none
  | none => none

/-- Concrete full-block `Spec.ForkChoice` over `ValidBlockChain rt net`. -/
def kindliadFullForkChoice (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams) : ForkChoice where
  Chain := ValidBlockChain rt net
  work := fun c => Kindliad.Chain.cumWork net c.val
  best := bestValidBlockChain rt net

private theorem bestValidBlockChain_eq_some_iff (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams)
    {cs : List (ValidBlockChain rt net)} {b : ValidBlockChain rt net} :
    bestValidBlockChain rt net cs = some b ↔
      b ∈ cs ∧ Kindliad.Chain.bestChain net (cs.map Subtype.val) = some b.val := by
  unfold bestValidBlockChain
  cases hb : Kindliad.Chain.bestChain net (cs.map Subtype.val) with
  | none =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ h; cases h
  | some rawB =>
    dsimp only
    cases hf : cs.find? (fun c => c.val == rawB) with
    | none =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hmem heq
      injection heq with hraw
      have hnone := List.find?_eq_none.mp hf b hmem
      simp [hraw] at hnone
    | some found =>
      simp only [Option.some.injEq]
      have hmem_f : found ∈ cs := List.mem_of_find?_eq_some hf
      have heq_f : found.val = rawB :=
        beq_iff_eq.mp (List.find?_some (p := fun (c : ValidBlockChain rt net) => c.val == rawB) hf)
      constructor
      · rintro rfl
        exact ⟨hmem_f, heq_f.symm⟩
      · rintro ⟨_, hb_eq⟩
        exact Subtype.ext (heq_f.trans hb_eq)

theorem kindliadFullForkChoice_mostWork (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams) :
    Claim.mostWork (kindliadFullForkChoice rt net) := by
  intro cs
  refine ⟨?_, ?_⟩
  · intro hne
    cases cs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      obtain ⟨rawB, hb⟩ := (Kindliad.Chain.best_mem net ((c :: rest).map Subtype.val)).1
        ⟨c.val, List.mem_cons_self, c.property.1⟩
      obtain ⟨hmem_map, _⟩ := (Kindliad.Chain.best_mem net ((c :: rest).map Subtype.val)).2 rawB hb
      obtain ⟨winner, hwin_mem, hwin_val⟩ := List.mem_map.mp hmem_map
      exact ⟨winner, (bestValidBlockChain_eq_some_iff rt net).mpr ⟨hwin_mem, hwin_val ▸ hb⟩⟩
  · intro b hb
    obtain ⟨hb_mem, hb_raw⟩ := (bestValidBlockChain_eq_some_iff rt net).mp hb
    refine ⟨hb_mem, fun c hc => ?_⟩
    exact Kindliad.Chain.best_mostWork net hb_raw c.val (List.mem_map_of_mem hc) c.property.1

theorem kindliadFullForkChoice_agree (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams) :
    Claim.agree (kindliadFullForkChoice rt net) := by
  intro cs cs' hsame
  have hraw : Kindliad.Chain.bestChain net (cs.map Subtype.val) =
      Kindliad.Chain.bestChain net (cs'.map Subtype.val) := by
    apply Kindliad.Chain.best_agree net
    intro raw
    constructor
    · rintro ⟨hm, hv⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact ⟨List.mem_map_of_mem ((hsame c).mp hc), hv⟩
    · rintro ⟨hm, hv⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact ⟨List.mem_map_of_mem ((hsame c).mpr hc), hv⟩
  dsimp [kindliadFullForkChoice]
  cases hb : bestValidBlockChain rt net cs with
  | none =>
    cases hb' : bestValidBlockChain rt net cs' with
    | none => rfl
    | some b' =>
      obtain ⟨hm', hr'⟩ := (bestValidBlockChain_eq_some_iff rt net).mp hb'
      have h1 : bestValidBlockChain rt net cs = some b' :=
        (bestValidBlockChain_eq_some_iff rt net).mpr ⟨(hsame b').mpr hm', hraw.trans hr'⟩
      rw [hb] at h1; cases h1
  | some b =>
    obtain ⟨hm, hr⟩ := (bestValidBlockChain_eq_some_iff rt net).mp hb
    exact ((bestValidBlockChain_eq_some_iff rt net).mpr ⟨(hsame b).mp hm, hraw.symm.trans hr⟩).symm

theorem kindliadFullForkChoice_stable (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams) :
    Claim.stable (kindliadFullForkChoice rt net) := by
  intro cs c b hb
  obtain ⟨hb_mem, hb_raw⟩ := (bestValidBlockChain_eq_some_iff rt net).mp hb
  rcases Kindliad.Chain.best_stable net (cs.map Subtype.val) c.val b.val hb_raw with hkeep | hswitch
  · exact .inl ((bestValidBlockChain_eq_some_iff rt net).mpr
      ⟨List.mem_cons_of_mem c hb_mem, hkeep⟩)
  · exact .inr ((bestValidBlockChain_eq_some_iff rt net).mpr
      ⟨List.mem_cons_self, hswitch⟩)

theorem kindliadFullForkChoice_monotone (rt : Kindliad.Ledger.VmRuntime)
    (net : Kindliad.Chain.NetParams) :
    Claim.monotone (kindliadFullForkChoice rt net) := by
  intro cs c b b' hb hb'
  obtain ⟨_, hmax⟩ := (kindliadFullForkChoice_mostWork rt net (c :: cs)).2 b' hb'
  obtain ⟨hb_mem, _⟩ := (kindliadFullForkChoice_mostWork rt net cs).2 b hb
  exact hmax b (List.mem_cons_of_mem c hb_mem)

end ForkChoice

/-! ## §5. End-to-End Vertical Assurance Summary (`kindliad_vertical_stack`) -/

/-- Single bundled theorem witnessing that `kindliad`'s concrete Language (`kindliadLang`),
Verified UTF-8 NanoBend Frontend (`nanoBendFrontend_wellFormed`), NanoBend-backed Ledger
(`kindliadLedger (nanoBendVmRuntime fe)`), Concrete UTF-8 NanoBend Transfer Liveness
(`nanoBendVmRuntime_supportsTransferBody` on `NanoBend.mkTransferSource recipient sendAmt`),
Canonical Header & Full-Block Fork Choice (`kindliadForkChoice net` &
`kindliadFullForkChoice (nanoBendVmRuntime fe) net`), and 1-second $\Delta$-synchronous PoW
Backbone threshold simultaneously inhabit all top-level protocol claims. -/
theorem kindliad_vertical_stack (fe : SourceFrontend) (net : Chain.NetParams)
    (recipient : Hash) (sendAmt : UInt64)
    (deltaNetMs verifyMs : Nat) (hbudget : deltaNetMs + verifyMs ≤ 150) :
    Lang.Claim.progress Lang.kindliadLang ∧
    Lang.Claim.typed Lang.kindliadLang ∧
    Lang.Claim.within Lang.kindliadLang ∧
    Lang.Claim.spaceBounded Lang.kindliadLang ∧
    Lang.Claim.alwaysSpaceBounded Lang.kindliadLang ∧
    Lang.Claim.oneCost Lang.kindliadLang ∧
    Lang.Claim.oneArm Lang.kindliadLang ∧
    Lang.Claim.charges Lang.kindliadLang ∧
    WellFormedFrontend nanoBendFrontend ∧
    Ledger.Claim.lands (Ledger.kindliadLedger (nanoBendVmRuntime fe) net.start net.level) ∧
    Ledger.Claim.senderAuthorized (Ledger.kindliadLedger (nanoBendVmRuntime fe) net.start net.level) ∧
    Ledger.Claim.txConserves (Ledger.kindliadLedger (nanoBendVmRuntime fe) net.start net.level) ∧
    Ledger.Claim.blockMints (Ledger.kindliadLedger (nanoBendVmRuntime fe) net.start net.level) ∧
    Ledger.Claim.rotates (Ledger.kindliadLedger (nanoBendVmRuntime fe) net.start net.level) ∧
    Kindliad.Ledger.SupportsTransferBody
      (nanoBendVmRuntime nanoBendFrontend) (NanoBend.mkTransferSource recipient sendAmt)
      recipient sendAmt ∧
    ForkChoice.Claim.mostWork (ForkChoice.kindliadForkChoice net) ∧
    ForkChoice.Claim.agree (ForkChoice.kindliadForkChoice net) ∧
    ForkChoice.Claim.stable (ForkChoice.kindliadForkChoice net) ∧
    ForkChoice.Claim.monotone (ForkChoice.kindliadForkChoice net) ∧
    ForkChoice.Claim.mostWork (ForkChoice.kindliadFullForkChoice (nanoBendVmRuntime fe) net) ∧
    ForkChoice.Claim.agree (ForkChoice.kindliadFullForkChoice (nanoBendVmRuntime fe) net) ∧
    ForkChoice.Claim.stable (ForkChoice.kindliadFullForkChoice (nanoBendVmRuntime fe) net) ∧
    ForkChoice.Claim.monotone (ForkChoice.kindliadFullForkChoice (nanoBendVmRuntime fe) net) ∧
    Chain.demboNakamotoHolds 54 46 Chain.kindeliaBlockIntervalMs
      (Chain.effectiveDelayMs deltaNetMs verifyMs) ∧
    ((Chain.honestAsertLineExec (2 ^ 60) (by decide)).VarDiffTypicalExecution (2 ^ 60) 4 4 3 1 ∧
     (Chain.honestAsertLineExec (2 ^ 60) (by decide)).VarDiffTypicalExecution (2 ^ 60) 4 4 2 2) :=
  ⟨Lang.kindliadLang_progress,
   Lang.kindliadLang_typed,
   Lang.kindliadLang_within,
   Lang.kindliadLang_spaceBounded,
   Lang.kindliadLang_alwaysSpaceBounded,
   Lang.kindliadLang_oneCost,
   Lang.kindliadLang_oneArm,
   Lang.kindliadLang_charges,
   nanoBendFrontend_wellFormed,
   Ledger.kindliadLedger_lands (nanoBendVmRuntime fe) net.start net.level,
   Ledger.kindliadLedger_senderAuthorized (nanoBendVmRuntime fe) net.start net.level,
   Ledger.kindliadLedger_txConserves (nanoBendVmRuntime fe) net.start net.level,
   Ledger.kindliadLedger_blockMints (nanoBendVmRuntime fe) net.start net.level,
   Ledger.kindliadLedger_rotates (nanoBendVmRuntime fe) net.start net.level,
   nanoBendVmRuntime_supportsTransferBody recipient sendAmt,
   ForkChoice.kindliadForkChoice_mostWork net,
   ForkChoice.kindliadForkChoice_agree net,
   ForkChoice.kindliadForkChoice_stable net,
   ForkChoice.kindliadForkChoice_monotone net,
   ForkChoice.kindliadFullForkChoice_mostWork (nanoBendVmRuntime fe) net,
   ForkChoice.kindliadFullForkChoice_agree (nanoBendVmRuntime fe) net,
   ForkChoice.kindliadFullForkChoice_stable (nanoBendVmRuntime fe) net,
   ForkChoice.kindliadFullForkChoice_monotone (nanoBendVmRuntime fe) net,
   Chain.kindelia_1s_threshold_holds deltaNetMs verifyMs hbudget,
   Chain.honestAsertLineExec_36Byear_typical⟩

end Kindliad.Spec
