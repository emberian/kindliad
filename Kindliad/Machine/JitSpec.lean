import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.NanoBend.Syntax
import Kindliad.Machine.CostedIsa

/-!
# Costed JIT Engine Specification and Hardware Refutation Floors

Top-level machine-code theorem statements for a verified NanoBend JIT engine and verified SHA3-256
machine code targeting an authoritative `CostedIsa`:

1. **Machine-Owned ABI (`TargetMachine`):** `boot`, `readOutcome`, `bootCompiler`, `readCompiled`,
   `bootSha3`, and `readSha3` belong strictly to the fixed target machine ABI, never to `JitEngine`.
   This structurally rules out oracle engines and empty-bytecode cheating (`emptyCode_fails_refines`).
2. **Work-Spent Resource Bounds & Frame Preservation (`JitEngine.Claim.refines`):** execution
   cycles, stack growth, and arena growth are bounded in **work actually spent (`spent`)** — not
   the declared budget `w` — while preserving host memory (`FramePreserved`) outside the sandbox
   arena/stack at every intermediate step.
3. **On-Machine Linear Compilation (`JitEngine.Claim.linearCompileOnMachine`):** the compiler
   itself is machine code `compilerBytes : ByteArray` executing on the target machine inside the
   linear reach budget `2^12 + 2^6 * textBytes`.
4. **Verified SHA3-256 Machine Code (`JitEngine.Claim.sha3CodeCorrect`):** `sha3Bytes : ByteArray`
   executes on the target machine to compute `Kindliad.Crypto.sha3_256` in linear time.
5. **Hardware Wall-Clock Budget & Cold I-Cache Floor (`coldCache_refutes_naive_unit_step_bound`):**
   demonstrates mathematically why an unpriced cross-page cold I-cache jump loop that takes only 1
   instruction per unit of work still violates `fitsInBlockBudget` at `blockWorkMax = 2^28` and
   `targetWallNs = 1_000_000_000` (taking ~3.4 s at 3 GHz).
-/

namespace Kindliad.Machine

/-! ## 1. Hardware Ceilings and Compilation Budget -/

/-- Concrete hardware resource ceilings for single-block validation. -/
structure HardwareLimits where
  /-- Maximum work units permitted in a single block (`2^28`). -/
  blockWorkMax : Nat
  /-- Maximum native call-stack size in bytes (`2^33`, 8 GiB). -/
  stackMax : Nat
  /-- Maximum heap/arena allocation in bytes (`2^32`, 4 GiB). -/
  arenaMax : Nat
  /-- Maximum JIT code buffer size in bytes (`2^31 - 2^27`, 1.875 GiB). -/
  codeMax : Nat
  /-- Target wall-clock validation budget in nanoseconds (`1_000_000_000`, 1 second). -/
  targetWallNs : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Kindelia's deployed hardware constants. -/
def HardwareLimits.kindelia : HardwareLimits where
  blockWorkMax := 2 ^ 28
  stackMax := 2 ^ 33
  arenaMax := 2 ^ 32
  codeMax := 2 ^ 31 - 2 ^ 27
  targetWallNs := 1_000_000_000

/-- Concrete on-machine compilation cycle budget as a function of reachable source text bytes:
`2^12 + 2^6 * textBytes` (`4096 + 64 * textBytes`). -/
def compileReachBudget (textBytes : Nat) : Nat :=
  2 ^ 12 + 2 ^ 6 * textBytes

/-! ## 2. NanoBend Execution Outcome and Language Interface -/

/-- The four semantic outcomes of evaluating a NanoBend program under work limit `w`
(`typeErr` is kept distinct from `noArm` so type-safety progress is non-vacuous). -/
inductive RunOutcome where
  /-- Terminated with value `v` and remaining unspent work `left`. -/
  | done (v : NanoBend.Val) (left : Nat)
  /-- Reached an omitted match arm. -/
  | noArm
  /-- Exhausted its work budget. -/
  | outOfWork
  /-- Stuck on an ill-typed runtime operation (unreachable on well-typed programs). -/
  | typeErr
  deriving DecidableEq, Repr

/-- Work actually spent by a run under work limit `w`: a finishing run spent `w - left`, while a
failing run (`noArm`, `outOfWork`, or `typeErr`) is charged at most `w`. -/
def RunOutcome.spent (w : Nat) : RunOutcome → Nat
  | .done _ left => w - left
  | .noArm => w
  | .outOfWork => w
  | .typeErr => w

/-- Abstract language interface instantiated by NanoBend's concrete loader, type checker, and
evaluator over `Kindliad.NanoBend.Val` and `Kindliad.NanoBend.Ty`. -/
structure NanoBendLang where
  Book : Type
  Prog : Type
  Order : Type
  /-- Total source byte length stored in `Book` (bounding transitive `reachedBytes`). -/
  bookBytes : Book → Nat
  /-- Total deterministic loader returning the resolved program together with its argument and
  return types. -/
  load : Book → ByteArray → Option (Prog × NanoBend.Ty × NanoBend.Ty)
  /-- Value typing judgment over `Book` and loaded `Prog`. -/
  HasTy : Book → Prog → NanoBend.Val → NanoBend.Ty → Prop
  /-- Reference metered evaluator parameterized by evaluation order `Order`. -/
  eval : Order → Book → Prog → NanoBend.Val → (work : Nat) → RunOutcome

/-! ## 3. Machine-Owned ABI (`TargetMachine`) and Well-Formedness -/

/-- A costed target machine anchored in an authoritative `CostedIsa`.

All ABI entry/exit hooks (`boot`, `readOutcome`, `bootCompiler`, `readCompiled`, `bootSha3`,
`readSha3`) are owned strictly by `TargetMachine` rather than by `JitEngine`, preventing an engine
from smuggling semantic computation into machine initialization or result decoding. -/
structure TargetMachine (Book : Type) (Regs : Type) where
  /-- Authoritative target ISA with W^X, icache coherence, and cycle-accurate step cost. -/
  isa : CostedIsa Regs
  /-- Concrete hardware ceilings. -/
  limits : HardwareLimits
  /-- Processor clock frequency in cycles per second (Hz). -/
  clockHz : Nat
  /-- Fixed ABI entry point for running JIT-compiled machine code `code` on value `v` with work
  budget `w`. -/
  boot : (code : ByteArray) → NanoBend.Val → (work : Nat) → ProcState Regs
  /-- Fixed ABI exit decoder extracting a `RunOutcome` from a halted execution state. -/
  readOutcome : ProcState Regs → Option RunOutcome
  /-- Fixed ABI entry point for running on-machine compiler bytes `compilerBytes` against `book`
  and source text `src`. -/
  bootCompiler : (compilerBytes : ByteArray) → Book → (src : ByteArray) → ProcState Regs
  /-- Fixed ABI exit decoder extracting the compiler outcome from a halted compiler state:
  `some (some code)` when compilation succeeded, `some none` when compilation cleanly rejected
  invalid `src`, and `none` if the machine faulted or failed to halt cleanly. -/
  readCompiled : ProcState Regs → Option (Option ByteArray)
  /-- Fixed ABI entry point for running SHA3-256 machine code `sha3Bytes` on `input`. -/
  bootSha3 : (sha3Bytes : ByteArray) → (input : ByteArray) → ProcState Regs
  /-- Fixed ABI exit decoder extracting the 32-byte digest from a halted SHA3-256 state. -/
  readSha3 : ProcState Regs → Option Hash
  /-- Current native call-stack footprint in bytes. -/
  stackBytes : ProcState Regs → Nat
  /-- Current sandbox arena high-water footprint in bytes. -/
  arenaBytes : ProcState Regs → Nat
  /-- Sandbox writable region (arena + call stack) for an initial booted state `s0`. All host
  memory outside `writableRegion s0` must remain unchanged across execution. -/
  writableRegion : ProcState Regs → Nat → Prop

/-- Architectural non-vacuity invariant on `TargetMachine` tying abstract footprint projections
to concrete `ProcState` memory protections and hardware stack pointer displacement:
1. `clockHz > 0`.
2. Every byte inside `writableRegion s0` resides on a `.readWrite` page of `s0` (never `.readExec`
   or `.readOnly`).
3. `stackBytes sm` is bounded below by the hardware stack-pointer displacement `|sm.sp - s0.sp|`
   whenever `sm` is reached from `s0`. -/
structure TargetMachine.WellFormed {Book Regs : Type} (M : TargetMachine Book Regs) : Prop where
  clock_pos : 0 < M.clockHz
  writable_is_rw : ∀ s0 a, M.writableRegion s0 a → s0.pages (pageOf a) = some .readWrite
  sp_displacement_le_stackBytes : ∀ s0 n,
    let sm := M.isa.after n s0
    s0.sp - sm.sp ≤ M.stackBytes sm ∧ sm.sp - s0.sp ≤ M.stackBytes sm

/-- Under `TargetMachine.WellFormed`, `FramePreserved (M.writableRegion s0)` guarantees that every
byte on an executable (`readExec`) or `readOnly` page of `s0` is strictly immutable. -/
theorem TargetMachine.WellFormed.nonRwPages_immutable {Book Regs : Type}
    {M : TargetMachine Book Regs} (hwf : M.WellFormed)
    {s0 sm : ProcState Regs} (hframe : FramePreserved (M.writableRegion s0) s0.mem sm.mem)
    {a : Nat} (hnrw : s0.pages (pageOf a) ≠ some .readWrite) :
    sm.mem a = s0.mem a :=
  hframe a (fun hw => hnrw (hwf.writable_is_rw s0 a hw))

/-! ## 4. Verified JIT Engine and Top-Level Claims -/

/-- Concrete linear resource constants of a verified JIT engine. -/
structure EngineBounds where
  /-- Costed machine cycles per unit of spent work. -/
  cyclesPerWork : Nat
  /-- Constant setup/teardown cycles per invocation. -/
  cyclesBase : Nat
  /-- Stack growth in bytes per unit of spent work. -/
  stackPerWork : Nat
  /-- Constant stack overhead in bytes. -/
  stackBase : Nat
  /-- Arena growth in bytes per unit of spent work. -/
  arenaPerWork : Nat
  /-- Constant arena overhead in bytes. -/
  arenaBase : Nat
  /-- Emitted machine-code bytes per reachable source byte. -/
  codePerTextByte : Nat
  /-- Constant code prologue/epilogue bytes. -/
  codeBase : Nat
  /-- Costed machine cycles per input byte for SHA3-256. -/
  sha3CyclesPerByte : Nat
  /-- Constant setup/finalization cycles for SHA3-256. -/
  sha3CyclesBase : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A verified native JIT engine + SHA3-256 kernel targeting a fixed `TargetMachine`. -/
structure JitEngine (L : NanoBendLang) {Regs : Type} (M : TargetMachine L.Book Regs) where
  /-- Pure specification of the 1-pass NanoBend compiler. -/
  compile : L.Book → ByteArray → Option ByteArray
  /-- Native machine-code bytes of the on-machine compiler. -/
  compilerBytes : ByteArray
  /-- Native machine-code bytes of the SHA3-256 implementation. -/
  sha3Bytes : ByteArray
  /-- Reachable source text size in bytes for compiling `(book, src)`. -/
  reachedBytes : L.Book → ByteArray → Nat
  /-- `reachedBytes` never exceeds the actual bytes present in `(book, src)`, preventing an engine
  from inflating `compileReachBudget` with synthetic reach counts. -/
  reachedBytes_le : ∀ book src, reachedBytes book src ≤ L.bookBytes book + src.size
  /-- Concrete linear resource bounds. -/
  bounds : EngineBounds

namespace JitEngine

variable {L : NanoBendLang} {Regs : Type} {M : TargetMachine L.Book Regs} (E : JitEngine L M)

/-- **Engine Refinement, Work-Spent Resource Bounds, and Sandbox Frame Preservation.**

For every loaded program `(p, A, B)`, well-typed input `v : A`, and work limit `w ≤ blockWorkMax`:
1. `compile` succeeds with code size linear in `reachedBytes` and at most `codeMax`.
2. Booted through the machine-owned ABI `M.boot code v w`, the machine halts in `n` steps with the
   exact `RunOutcome` of `L.eval`.
3. Costed execution cycles, stack **growth**, and arena **growth** are linearly bounded in
   **`spent`** (the work actually consumed), never merely the budget `w`, and never exceed
   `stackMax` / `arenaMax`.
4. Every intermediate step preserves all host memory outside `M.writableRegion s0`. -/
def Claim.refines (ord : L.Order) : Prop :=
  ∀ book src p A B v w,
    L.load book src = some (p, A, B) →
    L.HasTy book p v A →
    w ≤ M.limits.blockWorkMax →
    ∃ code, E.compile book src = some code ∧
      code.size ≤ E.bounds.codePerTextByte * E.reachedBytes book src + E.bounds.codeBase ∧
      code.size ≤ M.limits.codeMax ∧
      ∃ n,
        let s0 := M.boot code v w
        let out := L.eval ord book p v w
        let spent := out.spent w
        M.isa.step (M.isa.after n s0) = none ∧
        M.readOutcome (M.isa.after n s0) = some out ∧
        M.isa.cyclesAfter n s0 ≤ E.bounds.cyclesPerWork * spent + E.bounds.cyclesBase ∧
        ∀ m, m ≤ n →
          let sm := M.isa.after m s0
          M.stackBytes sm ≤ M.stackBytes s0 + E.bounds.stackPerWork * spent + E.bounds.stackBase ∧
          M.stackBytes sm ≤ M.limits.stackMax ∧
          M.arenaBytes sm ≤ M.arenaBytes s0 + E.bounds.arenaPerWork * spent + E.bounds.arenaBase ∧
          M.arenaBytes sm ≤ M.limits.arenaMax ∧
          FramePreserved (M.writableRegion s0) s0.mem sm.mem

/-- **On-Machine Linear-Time Compilation (Accepting AND Rejecting Paths) inside `2^12 + 2^6 * textBytes`.**

For **every** `book : L.Book` and **every** `src : ByteArray` — both valid programs (`some code`)
and malformed/ill-typed adversarial inputs (`none`, closing `SPEC.md` Gap 3) — executing
`E.compilerBytes` on `M` via `M.bootCompiler` halts cleanly with `some (E.compile book src)` inside
`compileReachBudget (E.reachedBytes book src)` costed cycles while preserving host memory outside
the compiler's writable sandbox. -/
def Claim.linearCompileOnMachine : Prop :=
  ∀ (book : L.Book) (src : ByteArray),
    ∃ n,
      let s0 := M.bootCompiler E.compilerBytes book src
      M.isa.step (M.isa.after n s0) = none ∧
      M.readCompiled (M.isa.after n s0) = some (E.compile book src) ∧
      M.isa.cyclesAfter n s0 ≤ compileReachBudget (E.reachedBytes book src) ∧
      ∀ m, m ≤ n → FramePreserved (M.writableRegion s0) s0.mem (M.isa.after m s0).mem

/-- **Verified SHA3-256 Machine Code.**

Executing `E.sha3Bytes` on `M` via the machine-owned `M.bootSha3` halts with the exact digest
`Kindliad.Crypto.sha3_256 input` in linear costed cycles while preserving host memory outside its
writable sandbox. -/
def Claim.sha3CodeCorrect : Prop :=
  ∀ input : ByteArray,
    ∃ n,
      let s0 := M.bootSha3 E.sha3Bytes input
      M.isa.step (M.isa.after n s0) = none ∧
      M.readSha3 (M.isa.after n s0) = some (Crypto.sha3_256 input) ∧
      M.isa.cyclesAfter n s0 ≤ E.bounds.sha3CyclesPerByte * input.size + E.bounds.sha3CyclesBase ∧
      ∀ m, m ≤ n → FramePreserved (M.writableRegion s0) s0.mem (M.isa.after m s0).mem

/-- **Hardware Block-Budget Feasibility (`fitsInBlockBudget`).**

At full block work `W = M.limits.blockWorkMax` and reachable source bytes `maxTextBytes`, the
engine's stack, arena, and code ceilings stay inside `M.limits`, and the total costed cycles
(execution + compilation) fit inside `M.limits.targetWallNs` nanoseconds at `M.clockHz` Hz. -/
def Claim.fitsInBlockBudget (maxTextBytes : Nat) : Prop :=
  let W := M.limits.blockWorkMax
  E.bounds.stackPerWork * W + E.bounds.stackBase ≤ M.limits.stackMax ∧
  E.bounds.arenaPerWork * W + E.bounds.arenaBase ≤ M.limits.arenaMax ∧
  E.bounds.codePerTextByte * maxTextBytes + E.bounds.codeBase ≤ M.limits.codeMax ∧
  (E.bounds.cyclesPerWork * W + E.bounds.cyclesBase + compileReachBudget maxTextBytes) *
      1_000_000_000 ≤ M.limits.targetWallNs * M.clockHz

/-! ## 5. Refutation Floor 1: Empty Bytecode Cannot Pass Fixed-ABI `Claim.refines` -/

/-- Minimal `CostedIsa` whose `rawStep` immediately halts (`none`) without writing memory. -/
def haltingIsa : CostedIsa Bool where
  rawStep := fun _ => none
  fetchLen := fun _ => 4
  stepCycles := fun _ => 1
  rawStep_respects_wx := fun _ _ h => by cases h

/-- Fixed-ABI target machine: `boot` marks `regs := !code.isEmpty` (only non-empty code can place
a valid exit witness), and `readOutcome` refuses states booted from empty code (`regs = false`). -/
def fixedBootTargetMachine : TargetMachine Unit Bool where
  isa := haltingIsa
  limits := HardwareLimits.kindelia
  clockHz := 3_000_000_000
  boot := fun code _ _ =>
    { regs := !code.isEmpty
      pc := 0
      sp := 0
      mem := fun _ => 0
      pages := fun p => if p == 0 then some .readExec else none
      icacheClean := fun _ => true
      hotPages := [0] }
  readOutcome := fun s => if s.regs then some (.done .one 0) else none
  bootCompiler := fun _ _ _ =>
    { regs := false
      pc := 0
      sp := 0
      mem := fun _ => 0
      pages := fun _ => none
      icacheClean := fun _ => true
      hotPages := [] }
  readCompiled := fun _ => none
  bootSha3 := fun _ _ =>
    { regs := false
      pc := 0
      sp := 0
      mem := fun _ => 0
      pages := fun _ => none
      icacheClean := fun _ => true
      hotPages := [] }
  readSha3 := fun _ => none
  stackBytes := fun _ => 0
  arenaBytes := fun _ => 0
  writableRegion := fun _ _ => False

def trivialLang : NanoBendLang where
  Book := Unit
  Prog := Unit
  Order := Unit
  bookBytes := fun _ => 0
  load := fun _ _ => some ((), .top, .top)
  HasTy := fun _ _ v t => v = .one ∧ t = .top
  eval := fun _ _ _ _ w => .done .one w

def emptyCodeEngine : JitEngine trivialLang fixedBootTargetMachine where
  compile := fun _ _ => some ByteArray.empty
  compilerBytes := ByteArray.empty
  sha3Bytes := ByteArray.empty
  reachedBytes := fun _ _ => 0
  reachedBytes_le := fun _ _ => Nat.zero_le _
  bounds := ⟨1, 0, 0, 0, 0, 0, 1, 0, 1, 0⟩

/-- **Floor Theorem (`emptyCode_fails_refines`):** with `boot` and `readOutcome` fixed by
`TargetMachine`, an engine emitting empty machine code cannot satisfy `Claim.refines`. -/
theorem emptyCode_fails_refines : ¬ Claim.refines emptyCodeEngine () := by
  intro href
  obtain ⟨code, hcomp, _, _, n, _, hout, _, _⟩ :=
    href () ByteArray.empty () .top .top .one 1 rfl ⟨rfl, rfl⟩ (by decide)
  simp only [emptyCodeEngine, Option.some.injEq] at hcomp
  subst hcomp
  have ha :
      ∀ k, fixedBootTargetMachine.isa.after k (fixedBootTargetMachine.boot ByteArray.empty .one 1) =
        fixedBootTargetMachine.boot ByteArray.empty .one 1 := by
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      have hstep :
          fixedBootTargetMachine.isa.step (fixedBootTargetMachine.boot ByteArray.empty .one 1) =
            none := by
        unfold CostedIsa.step
        dsimp only [fixedBootTargetMachine, haltingIsa]
        cases (fixedBootTargetMachine.boot ByteArray.empty .one 1).canFetch 4 <;> rfl
      simp [CostedIsa.after, hstep]
  rw [ha n] at hout
  dsimp only [fixedBootTargetMachine] at hout
  rw [show (!ByteArray.empty.isEmpty) = false from rfl] at hout
  cases hout

/-! ## 6. Refutation Floor 2: Cold Cross-Page I-Cache Misses Break Naive Unit-Step Bounds -/

/-- A `CostedIsa` modeling a cross-page indirect-jump / cold-code workload:
each step decrements the remaining step counter `regs` by 1 and jumps forward by `pageSize` (4096
bytes) to a distinct, uncached (`hotPages = []`) executable page. Every step suffers a cold I-cache
miss (`CacheLatency.reference.icacheMissCycles = 38` cycles) instead of an L1 hit (`1` cycle). -/
def thrashingIcacheIsa : CostedIsa Nat where
  rawStep := fun s =>
    match s.regs with
    | 0 => none
    | k + 1 => some { s with regs := k, pc := s.pc + pageSize }
  fetchLen := fun _ => 4
  stepCycles := fetchCycles CacheLatency.reference
  rawStep_respects_wx := fun s s' h => by
    cases hreg : s.regs with
    | zero => simp [hreg] at h
    | succ k =>
      simp [hreg] at h
      cases h
      exact ⟨rfl, fun _ hd => hd, fun _ hne => absurd rfl hne⟩

/-- Construct a clean, executable cold-cache state with `k` cross-page jumps remaining and an empty
hot-page working set (`hotPages = []`). -/
def coldThrashState (k : Nat) (pc : Nat := 0) : ProcState Nat where
  regs := k
  pc := pc
  sp := 0
  mem := fun _ => 0
  pages := fun _ => some .readExec
  icacheClean := fun _ => true
  hotPages := []

theorem thrashingIcacheIsa_canFetch (k pc : Nat) :
    (coldThrashState k pc).canFetch 4 = true :=
  rfl

theorem thrashingIcacheIsa_step_succ (k pc : Nat) :
    thrashingIcacheIsa.step (coldThrashState (k + 1) pc) =
      some (coldThrashState k (pc + pageSize)) := by
  unfold CostedIsa.step
  change (if (coldThrashState (k + 1) pc).canFetch 4 = true then
      thrashingIcacheIsa.rawStep (coldThrashState (k + 1) pc) else none) = _
  rw [thrashingIcacheIsa_canFetch (k + 1) pc]
  rfl

theorem thrashingIcacheIsa_step_zero (pc : Nat) :
    thrashingIcacheIsa.step (coldThrashState 0 pc) = none := by
  unfold CostedIsa.step
  change (if (coldThrashState 0 pc).canFetch 4 = true then
      thrashingIcacheIsa.rawStep (coldThrashState 0 pc) else none) = none
  rw [thrashingIcacheIsa_canFetch 0 pc]
  rfl

theorem thrashingIcacheIsa_stepCycles (k pc : Nat) :
    thrashingIcacheIsa.stepCycles (coldThrashState k pc) = 38 := by
  rfl

/-- Executing `k` cross-page jumps halts in exactly `k` machine steps (1 instruction per work). -/
theorem thrashingIcacheIsa_after (k pc : Nat) :
    thrashingIcacheIsa.after k (coldThrashState k pc) = coldThrashState 0 (pc + k * pageSize) := by
  induction k generalizing pc with
  | zero =>
    simp [CostedIsa.after]
  | succ j ih =>
    simp only [CostedIsa.after, thrashingIcacheIsa_step_succ j pc]
    rw [ih (pc + pageSize)]
    have hpc : pc + pageSize + j * pageSize = pc + (j + 1) * pageSize := by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm pageSize (j * pageSize)]
    rw [hpc]

/-- Executing `k` cross-page jumps accumulates `38 * k` costed cycles due to cold I-cache misses. -/
theorem thrashingIcacheIsa_cyclesAfter (k pc : Nat) :
    thrashingIcacheIsa.cyclesAfter k (coldThrashState k pc) = 38 * k := by
  induction k generalizing pc with
  | zero =>
    simp [CostedIsa.cyclesAfter]
  | succ j ih =>
    simp only [CostedIsa.cyclesAfter, thrashingIcacheIsa_step_succ j pc,
      thrashingIcacheIsa_stepCycles]
    rw [ih (pc + pageSize)]
    omega

/-- Target machine backed by `thrashingIcacheIsa` running at 3 GHz under `HardwareLimits.kindelia`. -/
def coldThrashMachine : TargetMachine Unit Nat where
  isa := thrashingIcacheIsa
  limits := HardwareLimits.kindelia
  clockHz := 3_000_000_000
  boot := fun _ _ w => coldThrashState w 0
  readOutcome := fun s => if s.regs == 0 then some (.done .one 0) else none
  bootCompiler := fun _ _ _ => coldThrashState 0 0
  readCompiled := fun _ => some (some ByteArray.empty)
  bootSha3 := fun _ _ => coldThrashState 0 0
  readSha3 := fun _ => none
  stackBytes := fun _ => 0
  arenaBytes := fun _ => 0
  writableRegion := fun _ _ => False

theorem coldThrashMachine_wellFormed : coldThrashMachine.WellFormed where
  clock_pos := by decide
  writable_is_rw := fun _ _ h => False.elim h
  sp_displacement_le_stackBytes := by
    intro s0 n
    have hsp : ∀ k s, (thrashingIcacheIsa.after k s).sp = s.sp := by
      intro k
      induction k with
      | zero => intro s; rfl
      | succ j ih =>
        intro s
        simp only [CostedIsa.after]
        cases hs : thrashingIcacheIsa.step s with
        | none => rfl
        | some s' =>
          have hraw : s'.sp = s.sp := by
            unfold CostedIsa.step at hs
            cases hcf : s.canFetch (thrashingIcacheIsa.fetchLen s) with
            | false => rw [hcf] at hs; cases hs
            | true =>
              rw [hcf] at hs
              dsimp only [ ↓reduceIte, thrashingIcacheIsa] at hs
              cases hsr : s.regs with
              | zero => rw [hsr] at hs; cases hs
              | succ m => rw [hsr] at hs; injection hs with hs'; rw [← hs']
          exact (ih s').trans hraw
    dsimp [coldThrashMachine]
    rw [hsp n s0]
    omega

/-- **Floor Theorem (`coldCache_refutes_naive_unit_step_bound`):**
At full block work `W = 2^28`, a cross-page cold I-cache workload finishes in exactly `W` machine
steps (1 instruction per work — passing a naive unit-step bound `steps ≤ 1 * W`), yet incurs
`38 * 2^28 = 10_200_547_328` costed cycles (~3.40 seconds at 3 GHz). Consequently, NO `JitEngine`
whose costed bound covers this cold-cache execution can satisfy `Claim.fitsInBlockBudget` for a
1-second (`1_000_000_000` ns) block validation budget! -/
theorem coldCache_refutes_naive_unit_step_bound
    (E : JitEngine trivialLang coldThrashMachine) (maxTextBytes : Nat)
    (hcover :
      let W := coldThrashMachine.limits.blockWorkMax
      coldThrashMachine.isa.cyclesAfter W (coldThrashMachine.boot ByteArray.empty .one W) ≤
        E.bounds.cyclesPerWork * W + E.bounds.cyclesBase) :
    let W := coldThrashMachine.limits.blockWorkMax
    let s0 := coldThrashMachine.boot ByteArray.empty .one W
    coldThrashMachine.isa.step (coldThrashMachine.isa.after W s0) = none ∧
    coldThrashMachine.isa.cyclesAfter W s0 = 38 * W ∧
    ¬ Claim.fitsInBlockBudget E maxTextBytes := by
  dsimp only [coldThrashMachine, HardwareLimits.kindelia] at hcover ⊢
  refine ⟨?_, thrashingIcacheIsa_cyclesAfter (2 ^ 28) 0, ?_⟩
  · rw [thrashingIcacheIsa_after (2 ^ 28) 0]
    exact thrashingIcacheIsa_step_zero _
  · intro hfits
    have hwall := hfits.2.2.2
    dsimp only [coldThrashMachine, HardwareLimits.kindelia] at hwall
    rw [thrashingIcacheIsa_cyclesAfter (2 ^ 28) 0] at hcover
    omega

end JitEngine

end Kindliad.Machine
