import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.Eval
import Kindliad.State.Value
import Kindliad.State.Trie
import Kindliad.State.Book
import Kindliad.Ledger.Action

/-!
# Ledger Execution: `VmRuntime`, Step 1 Fee/Rotation, Step 2 Action Loop, and `applyBlock`

Implements Kindelia's consensus state transition (`SPEC.md` §5–§9, `clang/exec.c` and
`clang/chain.c`), parameterized over `VmRuntime` so Ledger custody, conservation, issuance,
replay-freedom, and liveness theorems hold independently of the concrete NanoBend evaluator:

- **Step 1 (`payAndRotate`)**: Checks `TxValid`, deducts `tx.fees`, and rotates `fromAddr`'s
  one-time Winternitz key to `tx.nextKey`, committing `paidMap`.
- **Step 2 (`execStep2`)**: Runs the transaction body and `IO Actn` loop (`Defn`, `Inst`, `Send`,
  `Hash`), charging exact action work (`workCall`, `workSend`, `workInst`, `workNode * metNodes`,
  `workHash`, transitive `reachEntries`), enforcing `.busy` non-reentrancy and `UInt64`
  non-overflow on coin transfers, charging `keepWorkPerCell` on `dirtyBatchCells`, checking
  `stateCells + codeCells` against `tx.size`, and rolling back atomically to `(paidMap, oldBook)`
  on any Step 2 failure.
- **Block Application (`applyBlock`)**: Enforces static block `work` (`≤ 2^28`) and `size`
  (`≤ 2^14`) caps, folds `applyTx` across `txns`, and credits `mine` with
  `blockReward height + totalFees` without invoking contract code.
-/

namespace Kindliad.Ledger

/-! ## §1. `VmRuntime` Interface -/

/-- Abstract interface to the NanoBend loader, typechecker, and evaluator (`clang/vm.c` & `exec.c`).
Only minimal work-monotonicity laws (`runTxBody_work_le`, `runContract_work_le`) are required by
the Ledger layer, allowing `execLoop` to terminate structurally by well-founded recursion on
remaining `work` (`0` artificial fuel). -/
structure VmRuntime where
  /-- Validate `tx.body` against `Book` (prior to any `Defn` in the Tx) and return the list of
  `@N` Book term dependencies for once-per-Tx `reach` pricing (`body_load` in `clang/exec.c:405`). -/
  checkTxBody : State.Book → ByteArray → Option (List Nat) := fun _ _ => some []
  /-- Parse, check, and append a `Defn(code)` file to `Book`, returning
  `(book', numU64s, entriesAdded, typeMarks)` (`vm_keep` + `defn_cells` in `clang/vm.c:54-84`). -/
  loadDefn : State.Book → ByteArray → Option (State.Book × Nat × Nat × Nat)
  /-- Check whether Book indices `(mainIdx, initIdx)` form a valid
  `(main : S & .. → IO S, init : Data → S)` pair (`def_main` & `def_init` in `clang/vm.c:124-153`). -/
  checkInst : State.Book → (mainIdx : Nat) → (initIdx : Nat) → Bool :=
    fun b m i => decide (m < b.size ∧ i < b.size)
  /-- Run the transaction `body`'s `main` on 5-tuple `arg : State.PVal` with step-work budget `w`
  and per-Tx `FarState`, returning `(ioPVal, rawWorkLeft, far')`. -/
  runTxBody : State.Book → ByteArray → State.PVal → (work : Nat) → NanoBend.FarState →
    Option (State.PVal × Nat × NanoBend.FarState)
  /-- Run Book function `fnIdx` (`main` or `init`) on `arg : State.PVal` with step-work budget `w`
  and per-Tx `FarState`, returning `(resultPVal, rawWorkLeft, far')`. -/
  runContract : State.Book → (fnIdx : Nat) → State.PVal → (work : Nat) → NanoBend.FarState →
    Option (State.PVal × Nat × NanoBend.FarState)
  runTxBody_work_le : ∀ b body arg w far pv w' far',
    runTxBody b body arg w far = some (pv, w', far') → w' ≤ w ∧ far'.coldLeft ≤ far.coldLeft
  runContract_work_le : ∀ b fn arg w far pv w' far',
    runContract b fn arg w far = some (pv, w', far') → w' ≤ w ∧ far'.coldLeft ≤ far.coldLeft

/-! ## §2. `LedgerState`, Rest Invariants, and Balance Projections -/

/-- Full consensus state: canonical address-to-`Entry` crit-bit trie plus append-only `Book`. -/
structure LedgerState where
  map  : State.Trie State.Entry
  book : State.Book
  deriving Repr, Inhabited

/-- Initial state before block `0` (`SPEC.md` §5 L128-134: empty state map and 3-type Genesis Book). -/
def LedgerState.genesis : LedgerState where
  map  := .empty
  book := State.Book.genesis

/-- No entry in `map` is in the transient `.busy` call-lock state at rest. -/
def NoBusyAtRest (map : State.Trie State.Entry) : Prop :=
  ∀ a : Hash, map.get a ≠ some .busy

/-- Consensus state invariant preserved across every transaction and block:
1. `map` is a `Canonical` crit-bit trie (`nodes = entries - 1`, exact `sumBy_insert`);
2. No entry is `.busy` outside of Step 2 contract calls. -/
structure LedgerInv (s : LedgerState) : Prop where
  canonical : State.Trie.Canonical s.map
  noBusy    : NoBusyAtRest s.map

theorem LedgerInv.genesis : LedgerInv LedgerState.genesis :=
  ⟨State.Trie.Canonical.empty, fun a => by simp [LedgerState.genesis]⟩

/-- Total coin across all entries in `s.map` (`SPEC.md` §5). -/
def sumCoin (s : LedgerState) : Nat :=
  s.map.sumBy State.Entry.coinVal

/-- Coin held at `addr` in `s.map` (`0` if unallocated or `.busy`). -/
def coinOf (s : LedgerState) (addr : Hash) : Nat :=
  match s.map.get addr with
  | some e => e.coinVal
  | none => 0

/-- Account signing key at `addr`, or `none` if `addr` is unallocated or a contract. -/
def keyOf (s : LedgerState) (addr : Hash) : Option Hash :=
  match s.map.get addr with
  | some (.account k _) => some k
  | _ => none

/-! ## §3. Step 1: Fee Payment and One-Time Key Rotation (`payAndRotate`) -/

/-- Step 1 of `tx_apply` (`SPEC.md` §7 L375-382, `clang/exec.c:379-397`):
validates `tx` against `map`, deducts `tx.fees` from `fromAddr`, and sets `fromAddr`'s key to
`tx.nextKey`. Returns `none` iff `¬ TxValid start level map tx`. -/
def payAndRotate (start level : UInt64) (map : State.Trie State.Entry) (tx : Tx) :
    Option (State.Trie State.Entry) :=
  if decide (tx.byteSize ≤ tx.size.toNat) then
    match map.get tx.fromAddr with
    | some (.account key coin) =>
      if decide (tx.fees ≤ coin) then
        let d := txDigest start level tx
        if (d.byteSum == Crypto.signSum) && (Crypto.openKeySha3 tx.sign d == key) then
          some (map.insert tx.fromAddr (.account tx.nextKey (coin - tx.fees)))
        else
          none
      else
        none
    | _ => none
  else
    none

/-! ## §4. Step 2: Action Loop, Non-Reentrancy, Cell/Keep Accounting, and Atomic Rollback -/

/-- Observable action event recorded in Step 2's execution trace (for custody & flow theorems). -/
inductive ExecEvent where
  | defn (caller : Hash) (numWords : Nat)
  | inst (maker : Hash) (mainIdx initIdx : Nat) (salt : UInt64) (deployed : Hash)
  | send (sender : Hash) (fromRootBody : Bool) (dst : Hash) (coin : UInt64) (enteredContract : Bool)
  | hash (caller : Hash) (numWords : Nat)
  deriving DecidableEq, Repr

/-- Active contract frame waiting on an `Exec` (`Call` at `depth > 1` in `clang/exec.c:54-61`).
While `f` is on the stack, `map.get f.self = some .busy` and `f.coin` holds the contract's coin. -/
structure ContractFrame where
  self     : Hash
  fromAddr : Hash
  main     : Nat
  coin     : UInt64
  stat     : State.PVal
  deriving Repr

/-- Sum of coins held across active contract call frames on `stack`. -/
def stackCoinSum (stack : List ContractFrame) : Nat :=
  stack.foldr (fun f acc => f.coin.toNat + acc) 0

/-- Mutable execution environment threaded through Step 2 (`Exec` in `clang/exec.c:66-76`). -/
structure Step2State where
  map        : State.Trie State.Entry
  book       : State.Book
  work       : Nat
  far        : NanoBend.FarState
  metNodes   : Nat
  codeCells  : Nat
  reached    : List Nat
  dirtyAddrs : List Hash
  freshStats : List (Hash × State.PVal)
  rootStat   : State.PVal
  stack      : List ContractFrame
  trace      : List ExecEvent
  deriving Repr

/-- Lookup the latest provenance-annotated state `PVal` written to `addr` during this Tx. -/
def lookupFreshStat? (freshStats : List (Hash × State.PVal)) (addr : Hash) : Option State.PVal :=
  match freshStats with
  | [] => none
  | (k, v) :: rest => if k = addr then some v else lookupFreshStat? rest addr

/-- Fresh body cells written at a modified leaf (`SPEC.md` §5 L167-169 & §6 L320-325):
`4` for an account, `2 + newCells statP` for a contract. -/
def entryBodyNewCells (freshStats : List (Hash × State.PVal)) (addr : Hash) :
    State.Entry → Nat
  | .account _ _ => 4
  | .contract _ _ _ =>
    2 + match lookupFreshStat? freshStats addr with
        | some p => State.newCells p
        | none => 0
  | .busy => 0

/-- Address of the currently executing `main` (`tx.fromAddr` at root, `f.self` inside a contract). -/
def currentSelf (tx : Tx) (stack : List ContractFrame) : Hash :=
  match stack with
  | [] => tx.fromAddr
  | f :: _ => f.self

/-- Read the saved `stat` of the top-of-stack `main`. -/
def getTopStat (st : Step2State) : State.PVal :=
  match st.stack with
  | [] => st.rootStat
  | f :: _ => f.stat

/-- Update the saved `stat` of the top-of-stack `main` (`c->stat` in `clang/exec.c:323`). -/
def setTopStat (st : Step2State) (nextStat : State.PVal) : Step2State :=
  match st.stack with
  | [] => { st with rootStat := nextStat }
  | f :: rest => { st with stack := { f with stat := nextStat } :: rest }

/-- Invoke the `main` of the active frame on `(stat, from, coin, height, argmP)`, paying
`workCall + metNodes * workNode` upfront, allocating the 7-cell 5-tuple on `st.far`, and
resetting `metNodes := 0` (`exec_call` in `clang/exec.c:143-155`, `exec.rs:178-195`). -/
def callTopMain (rt : VmRuntime) (oldBook : State.Book) (tx : Tx) (height : UInt64)
    (st : Step2State) (stat : State.PVal) (coin : UInt64) (argmP : State.PVal) :
    Option (State.PVal × Step2State) :=
  let callCost := workCall + st.metNodes * workNode
  if callCost ≤ st.work then
    let w1 := st.work - callCost
    match st.stack with
    | [] =>
      let (arg, far1) := allocMainCallArg stat tx.fromAddr coin height argmP st.far
      match rt.runTxBody oldBook tx.body arg w1 far1 with
      | some (io, w2, far2) =>
        some (io, { st with work := w2, far := far2, metNodes := 0 })
      | none => none
    | f :: _ =>
      let (reachCost, reached') := st.book.reachEntries st.reached [f.main]
      if reachCost ≤ w1 then
        let w1' := w1 - reachCost
        let (arg, far1) := allocMainCallArg stat f.fromAddr coin height argmP st.far
        match rt.runContract st.book f.main arg w1' far1 with
        | some (io, w2, far2) =>
          some (io, { st with work := w2, far := far2, metNodes := 0, reached := reached' })
        | none => none
      else
        none
  else
    none

theorem callTopMain_work_lt {rt : VmRuntime} {oldBook : State.Book} {tx : Tx} {height : UInt64}
    {st : Step2State} {stat : State.PVal} {coin : UInt64} {argmP : State.PVal}
    {io : State.PVal} {st' : Step2State}
    (h : callTopMain rt oldBook tx height st stat coin argmP = some (io, st')) :
    st'.work < st.work := by
  unfold callTopMain at h
  dsimp only at h
  have hwc : 0 < workCall := by decide
  split at h
  · rename_i hpay
    cases hstk : st.stack with
    | nil =>
      simp only [hstk] at h
      rcases hal : allocMainCallArg stat tx.fromAddr coin height argmP st.far with ⟨arg, far1⟩
      simp only [hal] at h
      cases hrun : rt.runTxBody oldBook tx.body arg
          (st.work - (workCall + st.metNodes * workNode)) far1 with
      | none => simp [hrun] at h
      | some res =>
        rcases res with ⟨io0, w2, far2⟩
        simp only [hrun, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        have hle := (rt.runTxBody_work_le _ _ _ _ _ _ _ _ hrun).1
        dsimp only
        omega
    | cons f rest =>
      simp only [hstk] at h
      split at h
      · rcases hal : allocMainCallArg stat f.fromAddr coin height argmP st.far with ⟨arg, far1⟩
        simp only [hal] at h
        cases hrun : rt.runContract st.book f.main arg
            (st.work - (workCall + st.metNodes * workNode) - (st.book.reachEntries st.reached [f.main]).1)
            far1 with
        | none => simp [hrun] at h
        | some res =>
          rcases res with ⟨io0, w2, far2⟩
          simp only [hrun, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hle := (rt.runContract_work_le _ _ _ _ _ _ _ _ hrun).1
          dsimp only
          omega
      · cases h
  · cases h

/-- Execute one `Defn(code)` action (`exec_defn` in `clang/exec.c:171-188`, `exec.rs:208-230`). -/
def stepDefn (rt : VmRuntime) (tx : Tx) (st : Step2State) (code : List UInt64) :
    Option (State.PVal × Step2State) :=
  let cost := defnBaseWork + code.length * defnWordWork
  if cost ≤ st.work then
    let w1 := st.work - cost
    let fromIdx := st.book.size
    if fromIdx < UInt64.size then
      let rawBytes := State.bytesUpToZero (State.dataToBytesLE code)
      if rawBytes.size ≤ txBodyMax then
        match rt.loadDefn st.book rawBytes with
        | some (book', _, entriesAdded, typeMarks) =>
          let addedCells := State.Book.defnCells code.length entriesAdded typeMarks
          let caller := currentSelf tx st.stack
          let (ansP, far1) := allocDataFresh [UInt64.ofNat fromIdx] st.far
          some (ansP, { st with
            book := book'
            work := w1
            far := far1
            codeCells := st.codeCells + addedCells
            trace := st.trace ++ [.defn caller code.length]
          })
        | none => none
      else none
    else none
  else none

theorem stepDefn_work_le {rt : VmRuntime} {tx : Tx} {st : Step2State} {code : List UInt64}
    {ansP : State.PVal} {st' : Step2State}
    (h : stepDefn rt tx st code = some (ansP, st')) : st'.work ≤ st.work := by
  unfold stepDefn at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases hload : rt.loadDefn st.book (State.bytesUpToZero (State.dataToBytesLE code)) with
        | none => simp [hload] at h
        | some res =>
          rcases res with ⟨book', nU, entA, tyM⟩
          simp only [hload, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          dsimp only; omega
      · cases h
    · cases h
  · cases h

/-- Execute one `Inst(mainU, initU, salt, argmP)` action (`exec_inst` in `clang/exec.c:193-226`,
`exec.rs:232-293`), passing `argmP` directly to `init` and accounting exact run-arena births. -/
def stepInst (rt : VmRuntime) (tx : Tx) (st : Step2State)
    (mainU initU salt : UInt64) (argmP : State.PVal) :
    Option (State.PVal × Step2State) :=
  if workInst ≤ st.work then
    let w1 := st.work - workInst
    let mainIdx := mainU.toNat
    let initIdx := initU.toNat
    if mainIdx < st.book.size ∧ initIdx < st.book.size ∧ rt.checkInst st.book mainIdx initIdx = true then
      let maker := currentSelf tx st.stack
      let addr := Crypto.hashWith maker salt
      let metRead := st.map.walkNodes addr
      match st.map.get addr with
      | some (.contract _ _ _) | some .busy => none
      | atOpt =>
        let inheritedCoin : UInt64 :=
          match atOpt with
          | some (.account _ c) => c
          | _ => 0
        let (reachCost, reached') := st.book.reachEntries st.reached [initIdx]
        if reachCost ≤ w1 then
          let w2 := w1 - reachCost
          match rt.runContract st.book initIdx argmP w2 st.far with
          | some (firstP, w3, far1) =>
            let newEntry := State.Entry.contract inheritedCoin mainIdx firstP.toVal
            let metWrite := st.map.writeWalkNodes addr
            let map' := st.map.insert addr newEntry
            let far2 := far1.bump (State.statePutCells st.map addr newEntry)
            let (ansP, far3) := allocDataFresh (State.hashToLimbs addr) far2
            some (ansP, { st with
              map := map'
              work := w3
              far := far3
              metNodes := st.metNodes + metRead + metWrite
              reached := reached'
              dirtyAddrs := addr :: st.dirtyAddrs
              freshStats := (addr, firstP) :: st.freshStats
              trace := st.trace ++ [.inst maker mainIdx initIdx salt addr]
            })
          | none => none
        else none
    else none
  else none

theorem stepInst_work_le {rt : VmRuntime} {tx : Tx} {st : Step2State}
    {mainU initU salt : UInt64} {argmP ansP : State.PVal} {st' : Step2State}
    (h : stepInst rt tx st mainU initU salt argmP = some (ansP, st')) : st'.work ≤ st.work := by
  unfold stepInst at h
  dsimp only at h
  split at h
  · split at h
    · cases hget : st.map.get (Crypto.hashWith (currentSelf tx st.stack) salt) with
      | none =>
        simp only [hget] at h
        split at h
        · cases hrun : rt.runContract st.book initU.toNat argmP
              (st.work - workInst - (st.book.reachEntries st.reached [initU.toNat]).1) st.far with
          | none => simp [hrun] at h
          | some res =>
            rcases res with ⟨firstP, w3, far1⟩
            simp only [hrun, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl⟩ := h
            have hle := (rt.runContract_work_le _ _ _ _ _ _ _ _ hrun).1
            dsimp only; omega
        · cases h
      | some entry =>
        cases entry with
        | account k c =>
          simp only [hget] at h
          split at h
          · cases hrun : rt.runContract st.book initU.toNat argmP
                (st.work - workInst - (st.book.reachEntries st.reached [initU.toNat]).1) st.far with
            | none => simp [hrun] at h
            | some res =>
              rcases res with ⟨firstP, w3, far1⟩
              simp only [hrun, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              have hle := (rt.runContract_work_le _ _ _ _ _ _ _ _ hrun).1
              dsimp only; omega
          · cases h
        | contract _ _ _ => simp [hget] at h
        | busy => simp [hget] at h
    · cases h
  · cases h

/-- Outcome of `stepSend`: either immediate `answer` `-$` (sent to account / unallocated) or
`enteredContract` (pushed a `ContractFrame` onto `stack` whose `main` must now be called). -/
inductive SendOutcome where
  | answer (st : Step2State)
  | enteredContract (coin : UInt64) (argmP : State.PVal) (st : Step2State)

/-- Execute one `Send(addr, coin, argmP)` action (`exec_send` in `clang/exec.c:230-276`,
`exec.rs:295-405`). Enforces sender balance, exact `UInt64` non-overflow on receiver credit,
`.busy` non-reentrancy, and exact run-arena `state_put` / `state_take` cell births. -/
def stepSend (tx : Tx) (st : Step2State) (addr : Hash) (coin : UInt64) (argmP : State.PVal) :
    Option SendOutcome :=
  if workSend ≤ st.work then
    let w1 := st.work - workSend
    let sender := currentSelf tx st.stack
    let debitOpt :
        Option (State.Trie State.Entry × List ContractFrame × Nat × List Hash × Bool × NanoBend.FarState) :=
      match st.stack with
      | [] =>
        let metR := st.map.walkNodes tx.fromAddr
        match st.map.get tx.fromAddr with
        | some (.account key selfCoin) =>
          if coin ≤ selfCoin then
            let newSelf := State.Entry.account key (selfCoin - coin)
            let metW := st.map.writeWalkNodes tx.fromAddr
            let m1 := st.map.insert tx.fromAddr newSelf
            let far1 := st.far.bump (State.statePutCells st.map tx.fromAddr newSelf)
            some (m1, [], metR + metW, tx.fromAddr :: st.dirtyAddrs, true, far1)
          else none
        | some (.contract selfCoin m sVal) =>
          if coin ≤ selfCoin then
            let newSelf := State.Entry.contract (selfCoin - coin) m sVal
            let metW := st.map.writeWalkNodes tx.fromAddr
            let m1 := st.map.insert tx.fromAddr newSelf
            let far1 := st.far.bump (State.statePutCells st.map tx.fromAddr newSelf)
            some (m1, [], metR + metW, tx.fromAddr :: st.dirtyAddrs, true, far1)
          else none
        | _ => none
      | f :: rest =>
        if coin ≤ f.coin then
          some (st.map, { f with coin := f.coin - coin } :: rest, 0, st.dirtyAddrs, false, st.far)
        else none
    match debitOpt with
    | none => none
    | some (map1, stack1, metSelf, dirty1, isRoot, far1) =>
      let metRecvR := map1.walkNodes addr
      match map1.get addr with
      | none =>
        let newRecv := State.Entry.account addr coin
        let metRecvW := map1.writeWalkNodes addr
        let map2 := map1.insert addr newRecv
        let far2 := far1.bump (State.statePutCells map1 addr newRecv)
        some (.answer { st with
          map := map2
          work := w1
          far := far2
          metNodes := st.metNodes + metSelf + metRecvR + metRecvW
          dirtyAddrs := addr :: dirty1
          stack := stack1
          trace := st.trace ++ [.send sender isRoot addr coin false]
        })
      | some (.account rKey rCoin) =>
        if rCoin.toNat + coin.toNat < UInt64.size then
          let newCoin : UInt64 := UInt64.ofNat (rCoin.toNat + coin.toNat)
          let newRecv := State.Entry.account rKey newCoin
          let metRecvW := map1.writeWalkNodes addr
          let map2 := map1.insert addr newRecv
          let far2 := far1.bump (State.statePutCells map1 addr newRecv)
          some (.answer { st with
            map := map2
            work := w1
            far := far2
            metNodes := st.metNodes + metSelf + metRecvR + metRecvW
            dirtyAddrs := addr :: dirty1
            stack := stack1
            trace := st.trace ++ [.send sender isRoot addr coin false]
          })
        else none
      | some (.contract rCoin rMain rStat) =>
        if rCoin.toNat + coin.toNat < UInt64.size then
          let newCoin : UInt64 := UInt64.ofNat (rCoin.toNat + coin.toNat)
          let metRecvW := map1.writeWalkNodes addr
          let map2 := map1.insert addr .busy
          let far2 := far1.bump (State.statePutCells map1 addr .busy)
          let initStatP := (lookupFreshStat? st.freshStats addr).getD (State.PVal.ofKept rStat)
          let into : ContractFrame := {
            self := addr
            fromAddr := sender
            main := rMain
            coin := newCoin
            stat := initStatP
          }
          some (.enteredContract coin argmP { st with
            map := map2
            work := w1
            far := far2
            metNodes := st.metNodes + metSelf + metRecvR + metRecvW
            dirtyAddrs := dirty1
            stack := into :: stack1
            trace := st.trace ++ [.send sender isRoot addr coin true]
          })
        else none
      | some .busy =>
        -- Non-reentrancy (`SPEC.md` §8 L473, `clang/exec.c:274`): calling a busy contract fails!
        none
  else none

theorem stepSend_work_le {tx : Tx} {st : Step2State} {addr : Hash} {coin : UInt64}
    {argmP : State.PVal} {out : SendOutcome}
    (h : stepSend tx st addr coin argmP = some out) :
    (match out with | .answer st' => st'.work | .enteredContract _ _ st' => st'.work) ≤ st.work := by
  unfold stepSend at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · rename_i map1 stack1 metSelf dirty1 isRoot far1 _
      cases hget : map1.get addr with
      | none =>
        simp only [hget, Option.some.injEq] at h
        subst h; dsimp only; omega
      | some entry =>
        cases entry with
        | account rKey rCoin =>
          simp only [hget] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h; dsimp only; omega
          · cases h
        | contract rCoin rMain rStat =>
          simp only [hget] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h; dsimp only; omega
          · cases h
        | busy =>
          simp [hget] at h
  · cases h

/-- Execute one `Hash(data)` action (`exec_hash` in `clang/exec.c:279-293`, `exec.rs:407-420`). -/
def stepHash (tx : Tx) (st : Step2State) (data : List UInt64) :
    Option (State.PVal × Step2State) :=
  let cost := data.length * workHash
  if cost ≤ st.work then
    let w1 := st.work - cost
    let digest := Crypto.sha3_256 (State.dataToBytesLE data)
    let (ansP, far1) := allocDataFresh (State.hashToLimbs digest) st.far
    let caller := currentSelf tx st.stack
    some (ansP, { st with
      work := w1
      far := far1
      trace := st.trace ++ [.hash caller data.length]
    })
  else none

theorem stepHash_work_le {tx : Tx} {st : Step2State} {data : List UInt64}
    {ansP : State.PVal} {st' : Step2State}
    (h : stepHash tx st data = some (ansP, st')) : st'.work ≤ st.work := by
  unfold stepHash at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    dsimp only; omega
  · cases h

/-- Follow the `IO` stream of the transaction body and any nested contract calls until the root
body returns `Done` (`exec_loop` in `clang/exec.c:315-345`, `exec.rs:438-486`).
Terminates by strict decrease of `st.work` (`0` artificial fuel). -/
def execLoop (rt : VmRuntime) (oldBook : State.Book) (tx : Tx) (height : UInt64)
    (io : State.PVal) (st : Step2State) : Option Step2State :=
  match decodeIoStep? io with
  | none => none
  | some (.done finalStatP _ retrP) =>
    match st.stack with
    | [] =>
      some (setTopStat st finalStatP)
    | f :: rest =>
      let newCont := State.Entry.contract f.coin f.main finalStatP.toVal
      let metWrite := st.map.writeWalkNodes f.self
      let map' := st.map.insert f.self newCont
      let far1 := st.far.bump (State.statePutCells st.map f.self newCont)
      let stPopped : Step2State := { st with
        map := map'
        far := far1
        metNodes := st.metNodes + metWrite
        dirtyAddrs := f.self :: st.dirtyAddrs
        freshStats := (f.self, finalStatP) :: st.freshStats
        stack := rest
      }
      match hcall : callTopMain rt oldBook tx height stPopped (getTopStat stPopped) 0 retrP with
      | none => none
      | some (ioNext, stNext) =>
        have hlt : stNext.work < st.work := by
          simpa [stPopped] using callTopMain_work_lt hcall
        execLoop rt oldBook tx height ioNext stNext
  | some (.exec actn nextStatP) =>
    let stSaved := setTopStat st nextStatP
    have hsaved_w : stSaved.work = st.work := by
      unfold stSaved setTopStat; cases st.stack <;> rfl
    match actn with
    | .defn code =>
      match hact : stepDefn rt tx stSaved code with
      | none => none
      | some (ansP, st1) =>
        match hcall : callTopMain rt oldBook tx height st1 (getTopStat st1) 0 ansP with
        | none => none
        | some (ioNext, stNext) =>
          have hlt : stNext.work < st.work := by
            have h1 := stepDefn_work_le hact
            have h2 := callTopMain_work_lt hcall
            omega
          execLoop rt oldBook tx height ioNext stNext
    | .inst mainU initU salt _ argmP =>
      match hact : stepInst rt tx stSaved mainU initU salt argmP with
      | none => none
      | some (ansP, st1) =>
        match hcall : callTopMain rt oldBook tx height st1 (getTopStat st1) 0 ansP with
        | none => none
        | some (ioNext, stNext) =>
          have hlt : stNext.work < st.work := by
            have h1 := stepInst_work_le hact
            have h2 := callTopMain_work_lt hcall
            omega
          execLoop rt oldBook tx height ioNext stNext
    | .send addr coin _ argmP =>
      match hact : stepSend tx stSaved addr coin argmP with
      | none => none
      | some (.answer st1) =>
        match hcall : callTopMain rt oldBook tx height st1 (getTopStat st1) 0 emptyDataPVal with
        | none => none
        | some (ioNext, stNext) =>
          have hlt : stNext.work < st.work := by
            have h1 : st1.work ≤ stSaved.work := by
              simpa using stepSend_work_le hact
            have h2 := callTopMain_work_lt hcall
            omega
          execLoop rt oldBook tx height ioNext stNext
      | some (.enteredContract cAmt cArgmP st1) =>
        match hcall : callTopMain rt oldBook tx height st1 (getTopStat st1) cAmt cArgmP with
        | none => none
        | some (ioNext, stNext) =>
          have hlt : stNext.work < st.work := by
            have h1 : st1.work ≤ stSaved.work := by
              simpa using stepSend_work_le hact
            have h2 := callTopMain_work_lt hcall
            omega
          execLoop rt oldBook tx height ioNext stNext
    | .hash data =>
      match hact : stepHash tx stSaved data with
      | none => none
      | some (ansP, st1) =>
        match hcall : callTopMain rt oldBook tx height st1 (getTopStat st1) 0 ansP with
        | none => none
        | some (ioNext, stNext) =>
          have hlt : stNext.work < st.work := by
            have h1 := stepHash_work_le hact
            have h2 := callTopMain_work_lt hcall
            omega
          execLoop rt oldBook tx height ioNext stNext
termination_by st.work

/-- Full Step 2 execution of `tx` starting from `(paidMap, oldBook)` (`clang/exec.c:398-441`,
`exec.rs:560-692`):
1. Validates `tx.body` (truncated at first zero byte, `< 2^16` bytes) and charges initial `reach`
   on any `@N` Book functions referenced by `tx.body`, while initializing `far` with
   `coldLeft = tx.work.toNat`.
2. Calls `tx.body`'s `main` on `(-$, tx.fromAddr, 0, height, -$)` and runs `execLoop` to `Done`.
3. Charges `keepWorkPerCell` (`2^8`) per dirty cell in `dirtyBatchCells` ("out of work" before
   "out of size", `SPEC.md` §8 L504), then clamps remaining work by `stDone.far.coldLeft`.
4. Checks net state + Book cell growth against `(tx.size - tx.byteSize) / 16` (`SPEC.md` §8 L499). -/
def execStep2 (rt : VmRuntime) (height : Nat) (paidMap : State.Trie State.Entry)
    (oldBook : State.Book) (tx : Tx) : Option (LedgerState × Nat × Nat × List ExecEvent) :=
  let bodySrc := State.bytesUpToZero tx.body
  if bodySrc.size ≤ txBodyMax then
    match rt.checkTxBody oldBook bodySrc with
    | none => none
    | some bodyDeps =>
      let (bodyReachWork, reached0) := oldBook.reachEntries [] bodyDeps
      if bodyReachWork ≤ tx.work.toNat then
        let initSt : Step2State := {
          map        := paidMap
          book       := oldBook
          work       := tx.work.toNat - bodyReachWork
          far        := NanoBend.FarState.init tx.work.toNat
          metNodes   := 0
          codeCells  := 0
          reached    := reached0
          dirtyAddrs := []
          freshStats := []
          rootStat   := bodyInitStatePVal
          stack      := []
          trace      := []
        }
        let hU64 := UInt64.ofNat height
        match callTopMain rt oldBook tx hU64 initSt bodyInitStatePVal 0 emptyDataPVal with
        | none => none
        | some (io0, st0) =>
          match execLoop rt oldBook tx hU64 io0 st0 with
          | none => none
          | some stDone =>
            let newCellsKept :=
              State.Trie.dirtyBatchCells (entryBodyNewCells stDone.freshStats)
                stDone.map stDone.dirtyAddrs
            let keepWork := newCellsKept * keepWorkPerCell
            if keepWork ≤ stDone.work then
              let wAfterKeep := stDone.work - keepWork
              let finalWork := Nat.min wAfterKeep stDone.far.coldLeft
              let cellBudget := (tx.size.toNat - tx.byteSize) / cellBytes
              if State.stateCells stDone.map + stDone.codeCells ≤
                  State.stateCells paidMap + cellBudget then
                some ({ map := stDone.map, book := stDone.book },
                  finalWork, stDone.codeCells, stDone.trace)
              else
                none
            else
              none
      else
        none
  else
    none

/-! ## §5. `applyTxDetailed`, `applyTx`, `creditMiner`, and `applyBlock` -/

/-- Detailed outcome of `tx_apply` (`clang/exec.c:370-446`, `exec.rs:694-710`), exposing `paidMap`,
`bodyOk`, `workLeft`, `codeCells`, and the Step 2 action `trace` alongside `LedgerState`. -/
structure TxOutcome where
  state     : LedgerState
  paidMap   : State.Trie State.Entry
  bodyOk    : Bool
  workLeft  : Nat
  codeCells : Nat
  trace     : List ExecEvent
  deriving Repr

/-- Apply `tx` at `height` with full Step 1 / Step 2 telemetry (`tx_apply` in `clang/exec.c`).
If Step 1 fails (`¬ TxValid`), returns `none`.
If Step 1 succeeds and Step 2 fails for any reason, rolls back atomically to
`{ map := paidMap, book := s.book }` with `bodyOk = false`, `workLeft = 0`, `codeCells = 0`,
`trace = []`. -/
def applyTxDetailed (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) (tx : Tx) : Option TxOutcome := do
  let paidMap ← payAndRotate start level s.map tx
  match execStep2 rt height paidMap s.book tx with
  | some (s', workLeft, codeCells, trace) =>
    some {
      state     := s'
      paidMap   := paidMap
      bodyOk    := true
      workLeft  := workLeft
      codeCells := codeCells
      trace     := trace
    }
  | none =>
    some {
      state     := { map := paidMap, book := s.book }
      paidMap   := paidMap
      bodyOk    := false
      workLeft  := 0
      codeCells := 0
      trace     := []
    }

/-- Consensus transaction state transition (`SPEC.md` §7 & §8). -/
def applyTx (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) (tx : Tx) : Option LedgerState :=
  (applyTxDetailed rt start level height s tx).map (·.state)

/-- Fold `applyTx` across a list of transactions, accumulating `totalFees` (`clang/chain.c:304-314`). -/
def applyTxList (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) : List Tx → Option (LedgerState × Nat)
  | [] => some (s, 0)
  | tx :: rest => do
    let s1 ← applyTx rt start level height s tx
    let (sFinal, restFees) ← applyTxList rt start level height s1 rest
    some (sFinal, tx.fees.toNat + restFees)

/-- Credit `mine` at block end with `credit = blockReward height + totalFees` (`SPEC.md` §9 L553-556,
`clang/chain.c:316-326`):
- If `mine` is unallocated, creates `account(key = mine, coin = credit)`.
- If `mine` is an `account`, adds `credit` to its `coin` without changing `key`.
- If `mine` is a `contract`, adds `credit` to its `coin` without running `main` or changing `stat`.
Guards against `UInt64` overflow (provably unreachable on all valid chains since total supply `< 2^51`). -/
def creditMiner (map : State.Trie State.Entry) (mine : Hash) (credit : Nat) :
    Option (State.Trie State.Entry) :=
  match map.get mine with
  | none =>
    if credit < UInt64.size then
      some (map.insert mine (.account mine (UInt64.ofNat credit)))
    else
      none
  | some (.account key coin) =>
    if coin.toNat + credit < UInt64.size then
      some (map.insert mine (.account key (UInt64.ofNat (coin.toNat + credit))))
    else
      none
  | some (.contract coin main stat) =>
    if coin.toNat + credit < UInt64.size then
      some (map.insert mine (.contract (UInt64.ofNat (coin.toNat + credit)) main stat))
    else
      none
  | some .busy =>
    none

/-- Consensus block state transition (`SPEC.md` §9 L539-557, `clang/block.c` & `clang/chain.c`):
1. Enforces static block work (`≤ 2^28`) and size (`≤ 2^14`) budgets (`checkBlockBudgets`).
2. Applies `txns` sequentially via `applyTxList` (rolling back the entire block if any Tx is invalid).
3. Credits `mine` with `blockReward height + totalFees`. -/
def applyBlock (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) (mine : Hash) (txns : List Tx) : Option LedgerState := do
  if checkBlockBudgets txns then
    let (sAfterTxs, totalFees) ← applyTxList rt start level height s txns
    let mapFinal ← creditMiner sAfterTxs.map mine (blockReward height + totalFees)
    some { sAfterTxs with map := mapFinal }
  else
    none

end Kindliad.Ledger
