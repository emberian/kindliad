import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.Eval
import Kindliad.State.Value
import Kindliad.State.Trie
import Kindliad.State.Book

/-!
# Ledger Constants, Actions, Transactions, and Block Wire Layout

Protocol constants (`SPEC.md` §2, §7, §8, §9 and `clang/{tx.c,exec.c,block.c}`),
halving block-reward schedule with 64-bit cumulative supply bound, decoded `Actn` and
`IoActn` algebraic representations with roundtrip value codecs, and wire-exact `Tx`,
`BlockHead`, and `Block` encodings and digests.
-/

namespace Kindliad.Ledger

/-! ## §1. Protocol Constants (`SPEC.md` §2, §7, §8, §9) -/

/-- Work charged before every `main` invocation (`WORK_CALL` in `clang/exec.c`). -/
abbrev workCall : Nat := 2 ^ 10

/-- Work charged for `Send(addr, coin, argm)` (`WORK_SEND` in `clang/exec.c`). -/
abbrev workSend : Nat := 2 ^ 12

/-- Work charged for `Inst(main, init, salt, argm)` (`WORK_INST` in `clang/exec.c`). -/
abbrev workInst : Nat := 2 ^ 13

/-- Work charged per internal state-map node visited (`WORK_NODE` in `clang/exec.c`). -/
abbrev workNode : Nat := 2 ^ 7

/-- Work charged per `UInt64` word hashed by `Hash(data)` (`WORK_HASH` in `clang/exec.c`). -/
abbrev workHash : Nat := 2 ^ 8

/-- Work charged per newly kept cell at the end of a transaction body (`SPEC.md` §2 & §6). -/
abbrev keepWorkPerCell : Nat := 2 ^ 8

/-- Base work charged by `Defn(code)` (`REACH_WORK` in `clang/exec.c:175`). -/
abbrev defnBaseWork : Nat := State.Book.reachBaseWork

/-- Per-`UInt64` word work charged by `Defn(code)` (`8 * REACH_BYTE = 2^9` in `clang/exec.c:175`). -/
abbrev defnWordWork : Nat := 8 * State.Book.reachByteWork

/-- Maximum work budget per transaction and per block (`BLOCK_WORK = 2^28` in `clang/block.c`). -/
abbrev blockWorkMax : Nat := 2 ^ 28

/-- Maximum byte/size ceiling per transaction and per block (`BLOCK_SIZE = 2^14` in `clang/block.c`). -/
abbrev blockSizeMax : Nat := 2 ^ 14

/-- Maximum NanoBend source file length (`< 2^16`, `SPEC.md` §2 & §6). -/
abbrev txBodyMax : Nat := 2 ^ 16 - 1

/-- Wire byte size of a `Tx` with an empty `body` (`TX_BYTES = 1128` in `clang/tx.c:59`). -/
abbrev txEmptyBytes : Nat := 1128

/-- Bytes of transaction `size` budget required per net cell of state/Book growth (`SPEC.md` §2 & §8). -/
abbrev cellBytes : Nat := 16

/-- Wire byte size of an empty block (`BLOCK_BYTES = 88` in `clang/block.c:75`). -/
abbrev blockEmptyBytes : Nat := 88

/-- Wire byte size of a block header (`HEAD_BYTES = 112` in `clang/block.c:76`). -/
abbrev blockHeadBytes : Nat := 112

/-! ## §2. Halving Block-Reward Schedule & 64-Bit Supply Bound (`SPEC.md` §2 & §9, `clang/block.c`) -/

/-- Atomic units per `Ki` (`KI = 1_000_000` in `clang/block.c:81`). -/
abbrev kiUnits : Nat := 1000000

/-- Initial per-block reward before the first halving (`REWARD * KI = 10_000_000` in `clang/block.c`). -/
abbrev initialBlockReward : Nat := 10 * kiUnits

/-- Log2 of the halving era length (`HALVE = 26`, i.e. `2^26` blocks per halving in `clang/block.c`). -/
abbrev halvingShift : Nat := 26

/-- Blocks per halving era (`2^26`). -/
abbrev halvingBlocks : Nat := 2 ^ halvingShift

/-- Exact block reward at `height` (`block_reward` in `clang/block.c:132-135`, `SPEC.md` §9):
`10_000_000 >> (height >> 26)` (zero from era 24 onward, and guarded at `era < 64` as in C). -/
def blockReward (height : Nat) : Nat :=
  let era := height >>> halvingShift
  if era < 64 then initialBlockReward >>> era else 0

/-- Cumulative issuance minted across blocks `0, 1, ..., h - 1`. -/
def cumulativeReward : Nat → Nat
  | 0 => 0
  | h + 1 => cumulativeReward h + blockReward h

theorem blockReward_eq_shift (height : Nat) :
    blockReward height = initialBlockReward >>> (height >>> halvingShift) := by
  unfold blockReward
  dsimp only
  split
  · rfl
  · rename_i hge
    have hera : 64 ≤ height >>> halvingShift := by omega
    rw [Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 64 ≤ 2 ^ (height >>> halvingShift) :=
      Nat.pow_le_pow_right (by decide) hera
    have hlt : initialBlockReward < 2 ^ (height >>> halvingShift) := by
      have : initialBlockReward < 2 ^ 64 := by decide
      omega
    exact (Nat.div_eq_of_lt hlt).symm

theorem blockReward_le_initial (height : Nat) :
    blockReward height ≤ initialBlockReward := by
  rw [blockReward_eq_shift, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

theorem blockReward_zero_after_era24 (height : Nat) (hge : 24 * halvingBlocks ≤ height) :
    blockReward height = 0 := by
  rw [blockReward_eq_shift]
  have hera : 24 ≤ height >>> halvingShift := by
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hge
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ 24 ≤ 2 ^ (height >>> halvingShift) :=
    Nat.pow_le_pow_right (by decide) hera
  have hlt : initialBlockReward < 2 ^ (height >>> halvingShift) := by
    have : initialBlockReward < 2 ^ 24 := by decide
    omega
  exact Nat.div_eq_of_lt hlt

private theorem cumulativeReward_le_mul (n : Nat) :
    cumulativeReward n ≤ n * initialBlockReward := by
  induction n with
  | zero => simp [cumulativeReward]
  | succ m ih =>
    rw [cumulativeReward, Nat.succ_mul]
    have hb := blockReward_le_initial m
    omega

theorem cumulativeReward_le_cap (h : Nat) :
    cumulativeReward h ≤ 24 * halvingBlocks * initialBlockReward := by
  induction h with
  | zero => simp [cumulativeReward]
  | succ k ih =>
    simp only [cumulativeReward]
    by_cases hlt : k < 24 * halvingBlocks
    · have h1 := cumulativeReward_le_mul (k + 1)
      have h2 : (k + 1) * initialBlockReward ≤ 24 * halvingBlocks * initialBlockReward :=
        Nat.mul_le_mul_right initialBlockReward (by omega)
      simp only [cumulativeReward] at h1
      exact Nat.le_trans h1 h2
    · rw [blockReward_zero_after_era24 k (by omega), Nat.add_zero]
      exact ih

/-- Total Kindelia issuance across all heights fits strictly inside `2^51 < 2^64 = UInt64.size`
(`SPEC.md` §9: total `1,342,176,743,129,088` units `< 2^51`). -/
theorem cumulativeReward_lt_u64 (h : Nat) : cumulativeReward h < UInt64.size := by
  have hcap := cumulativeReward_le_cap h
  have hbound : 24 * halvingBlocks * initialBlockReward < UInt64.size := by decide
  exact Nat.lt_of_le_of_lt hcap hbound

theorem blockReward_lt_u64 (h : Nat) : blockReward h < UInt64.size := by
  have hle := blockReward_le_initial h
  have hlt : initialBlockReward < UInt64.size := by decide
  exact Nat.lt_of_le_of_lt hle hlt

/-! ## §3. Decoded `Actn` and `IoActn` (`SPEC.md` §5 & §8, `clang/vm.c` & `clang/exec.c`) -/

/-- Decoded action requested by an `Exec(actn, stat)` step (`@2 Actn` in `SPEC.md` §5 & §8):
- `Defn(code)`      ↔ `-code`
- `Inst(m,i,s,arg)` ↔ `+-(m, (i, (s, arg)))`
- `Send(to,c,arg)`  ↔ `++-(to, (c, arg))`
- `Hash(data)`      ↔ `+++data` -/
inductive Actn where
  | defn (code : List UInt64)
  | inst (main : UInt64) (init : UInt64) (salt : UInt64) (argm : List UInt64)
  | send (addr : Hash) (coin : UInt64) (argm : List UInt64)
  | hash (data : List UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Encode an `Actn` as a `NanoBend.Val` of Genesis type `@2 Actn`. -/
def encodeActn : Actn → NanoBend.Val
  | .defn code =>
    .inj false (State.dataToVal code)
  | .inst main init salt argm =>
    .inj true (.inj false
      (.tup (.num main) (.tup (.num init) (.tup (.num salt) (State.dataToVal argm)))))
  | .send addr coin argm =>
    .inj true (.inj true (.inj false
      (.tup (State.hashToVal addr) (.tup (.num coin) (State.dataToVal argm)))))
  | .hash data =>
    .inj true (.inj true (.inj true (State.dataToVal data)))

/-- Decode a `NanoBend.Val` of Genesis type `@2 Actn` (`exec_actn` in `clang/exec.c:297-311`). -/
def decodeActn? : NanoBend.Val → Option Actn
  | .inj false codeVal => do
    let code ← State.valToData? codeVal
    some (.defn code)
  | .inj true (.inj false (.tup (.num main) (.tup (.num init) (.tup (.num salt) argmVal)))) => do
    let argm ← State.valToData? argmVal
    some (.inst main init salt argm)
  | .inj true (.inj true (.inj false (.tup addrVal (.tup (.num coin) argmVal)))) => do
    let addr ← State.valToHash? addrVal
    let argm ← State.valToData? argmVal
    some (.send addr coin argm)
  | .inj true (.inj true (.inj true dataVal)) => do
    let data ← State.valToData? dataVal
    some (.hash data)
  | _ => none

@[simp] theorem decodeActn?_encodeActn (a : Actn) :
    decodeActn? (encodeActn a) = some a := by
  cases a <;> simp [encodeActn, decodeActn?]

/-- Decoded `IO S` return value of a `main` call (`SPEC.md` §8, `exec_loop` in `clang/exec.c`):
- `Done(stat : S, retr : Data)` ↔ `-(stat, retr)`
- `Exec(actn : Actn, stat : S)` ↔ `+(actn, stat)` -/
inductive IoActn (S : Type) where
  | done (stat : S) (retr : List UInt64)
  | exec (actn : Actn) (stat : S)
  deriving DecidableEq, Repr

/-- Encode an `IoActn NanoBend.Val` into a plain `NanoBend.Val`. -/
def encodeIoVal : IoActn NanoBend.Val → NanoBend.Val
  | .done stat retr => .inj false (.tup stat (State.dataToVal retr))
  | .exec actn stat => .inj true (.tup (encodeActn actn) stat)

/-- Decode a plain `NanoBend.Val` as `IoActn NanoBend.Val`. -/
def decodeIoVal? : NanoBend.Val → Option (IoActn NanoBend.Val)
  | .inj false (.tup stat retrVal) => do
    let retr ← State.valToData? retrVal
    some (.done stat retr)
  | .inj true (.tup actnVal stat) => do
    let actn ← decodeActn? actnVal
    some (.exec actn stat)
  | _ => none

@[simp] theorem decodeIoVal?_encodeIoVal (io : IoActn NanoBend.Val) :
    decodeIoVal? (encodeIoVal io) = some io := by
  cases io <;> simp [encodeIoVal, decodeIoVal?]

/-- Encode an `IoActn State.PVal` into a provenance-annotated `State.PVal`. -/
def encodeIoPVal : IoActn State.PVal → State.PVal
  | .done stat retr =>
    .inj (.fresh 0) false (.tup (.fresh 0) stat (State.PVal.ofFresh (State.dataToVal retr)))
  | .exec actn stat =>
    .inj (.fresh 0) true (.tup (.fresh 0) (State.PVal.ofFresh (encodeActn actn)) stat)

/-- Decode a provenance-annotated `State.PVal` as `IoActn State.PVal`, preserving the exact
kept/fresh cell provenance of `stat` (`SPEC.md` §6 & §8). -/
def decodeIoActn? : State.PVal → Option (IoActn State.PVal)
  | .inj _ false (.tup _ stat retrP) => do
    let retr ← State.valToData? retrP.toVal
    some (.done stat retr)
  | .inj _ true (.tup _ actnP stat) => do
    let actn ← decodeActn? actnP.toVal
    some (.exec actn stat)
  | _ => none

@[simp] theorem decodeIoActn?_encodeIoPVal (io : IoActn State.PVal) :
    decodeIoActn? (encodeIoPVal io) = some io := by
  cases io <;> simp [encodeIoPVal, decodeIoActn?]

/-- Initial state `-$` passed to a transaction body's `main` (`SPEC.md` §8 L431, `clang/exec.c:417`). -/
def bodyInitStatePVal : State.PVal :=
  .inj (.fresh 0) false .one

/-- Construct the 5-tuple input `(stat, (from, (coin, (height, argm))))` for `exec_call`
(`SPEC.md` §8 L403 & §6 L301, `clang/exec.c:149-150`): `stat` retains its provenance, while
node-synthesized tuple spines, `from`, and `argm` are marked `fresh`. -/
def mainCallArgPVal (stat : State.PVal) (fromAddr : Hash) (coin height : UInt64)
    (argm : List UInt64) : State.PVal :=
  let fromP := State.PVal.ofFresh (State.hashToVal fromAddr)
  let argmP := State.PVal.ofFresh (State.dataToVal argm)
  .tup (.fresh 0) stat
    (.tup (.fresh 0) fromP
      (.tup (.fresh 0) (.num coin)
        (.tup (.fresh 0) (.num height) argmP)))

/-- Empty `Data` value `-$` (`data_val(&[])`, `0` cells). -/
def emptyDataPVal : State.PVal :=
  .inj (.fresh 0) false .one

/-- Allocate a fresh 3-cell `Hash` value from right to left, matching `hash_val` (`state.rs:143-149`). -/
def allocHashFresh (h : Hash) (far : NanoBend.FarState) : State.PVal × NanoBend.FarState :=
  let b := far.cellsBorn
  let p2 := State.PVal.tup (.fresh b) (.num (h.limb ⟨2, by omega⟩)) (.num (h.limb ⟨3, by omega⟩))
  let p1 := State.PVal.tup (.fresh (b + 1)) (.num (h.limb ⟨1, by omega⟩)) p2
  let p0 := State.PVal.tup (.fresh (b + 2)) (.num (h.limb ⟨0, by omega⟩)) p1
  (p0, { far with cellsBorn := b + 3 })

@[simp] theorem allocHashFresh_toVal (h : Hash) (far : NanoBend.FarState) :
    (allocHashFresh h far).1.toVal = State.hashToVal h := rfl

@[simp] theorem allocHashFresh_coldLeft (h : Hash) (far : NanoBend.FarState) :
    (allocHashFresh h far).2.coldLeft = far.coldLeft := rfl

/-- Allocate a fresh `Data` list from right to left, matching `data_val` (`state.rs:161-169`). -/
def allocDataFresh : List UInt64 → NanoBend.FarState → State.PVal × NanoBend.FarState
  | [], far => (.inj (.fresh 0) false .one, far)
  | x :: rest, far =>
    let (tailP, far1) := allocDataFresh rest far
    let b := far1.cellsBorn
    (.inj (.fresh 0) true (.tup (.fresh b) (.num x) tailP), { far1 with cellsBorn := b + 1 })

@[simp] theorem allocDataFresh_nil (far : NanoBend.FarState) :
    allocDataFresh [] far = (.inj (.fresh 0) false .one, far) := rfl

@[simp] theorem allocDataFresh_toVal :
    ∀ (xs : List UInt64) (far : NanoBend.FarState),
      (allocDataFresh xs far).1.toVal = State.dataToVal xs
  | [], _ => rfl
  | x :: rest, far => by
    have ih := allocDataFresh_toVal rest far
    rcases hd : allocDataFresh rest far with ⟨tailP, far1⟩
    simp [allocDataFresh, hd, State.dataToVal, State.PVal.toVal] at ih ⊢
    exact ih

@[simp] theorem allocDataFresh_coldLeft :
    ∀ (xs : List UInt64) (far : NanoBend.FarState),
      (allocDataFresh xs far).2.coldLeft = far.coldLeft
  | [], _ => rfl
  | _ :: rest, far => by
    have ih := allocDataFresh_coldLeft rest far
    rcases hd : allocDataFresh rest far with ⟨tailP, far1⟩
    simp [allocDataFresh, hd] at ih ⊢
    exact ih

/-- Allocate the 7-cell 5-tuple `(stat, (from, (coin, (height, argmP))))` in exact `exec_call`
birth order (`clang/exec.c:149-150`, `exec.rs:184-189`). -/
def allocMainCallArg (stat : State.PVal) (fromAddr : Hash) (coin height : UInt64)
    (argmP : State.PVal) (far : NanoBend.FarState) : State.PVal × NanoBend.FarState :=
  let b := far.cellsBorn
  let p_h_a := State.PVal.tup (.fresh b) (.num height) argmP
  let p_c_ha := State.PVal.tup (.fresh (b + 1)) (.num coin) p_h_a
  let (fromP, _) := allocHashFresh fromAddr { far with cellsBorn := b + 2 }
  let p_f_cha := State.PVal.tup (.fresh (b + 5)) fromP p_c_ha
  let full_arg := State.PVal.tup (.fresh (b + 6)) stat p_f_cha
  (full_arg, { far with cellsBorn := b + 7 })

@[simp] theorem allocMainCallArg_coldLeft (stat : State.PVal) (fromAddr : Hash)
    (coin height : UInt64) (argmP : State.PVal) (far : NanoBend.FarState) :
    (allocMainCallArg stat fromAddr coin height argmP far).2.coldLeft = far.coldLeft := rfl

@[simp] theorem allocMainCallArg_cellsBorn (stat : State.PVal) (fromAddr : Hash)
    (coin height : UInt64) (argmP : State.PVal) (far : NanoBend.FarState) :
    (allocMainCallArg stat fromAddr coin height argmP far).2.cellsBorn = far.cellsBorn + 7 := rfl

/-- Provenance-preserving decoded action (`exec_actn` in `clang/exec.c:297-311`, `exec.rs:208-436`),
retaining `argmP : State.PVal` on `Inst` and `Send` while validating `State.valToData?` so
consensus action validity matches `decodeActn?` identically. -/
inductive ActnPVal where
  | defn (code : List UInt64)
  | inst (main : UInt64) (init : UInt64) (salt : UInt64) (argm : List UInt64) (argmP : State.PVal)
  | send (addr : Hash) (coin : UInt64) (argm : List UInt64) (argmP : State.PVal)
  | hash (data : List UInt64)
  deriving DecidableEq, Repr, Inhabited

def ActnPVal.toActn : ActnPVal → Actn
  | .defn code => .defn code
  | .inst main init salt argm _ => .inst main init salt argm
  | .send addr coin argm _ => .send addr coin argm
  | .hash data => .hash data

def decodeActnPVal? : State.PVal → Option ActnPVal
  | .inj _ false codeP => do
    let code ← State.valToData? codeP.toVal
    some (.defn code)
  | .inj _ true (.inj _ false (.tup _ (.num main) (.tup _ (.num init) (.tup _ (.num salt) argmP)))) => do
    let argm ← State.valToData? argmP.toVal
    some (.inst main init salt argm argmP)
  | .inj _ true (.inj _ true (.inj _ false (.tup _ addrP (.tup _ (.num coin) argmP)))) => do
    let addr ← State.valToHash? addrP.toVal
    let argm ← State.valToData? argmP.toVal
    some (.send addr coin argm argmP)
  | .inj _ true (.inj _ true (.inj _ true dataP)) => do
    let data ← State.valToData? dataP.toVal
    some (.hash data)
  | _ => none

/-- Provenance-preserving decoded `IO S` return value (`exec_loop` in `exec.rs:438-486`),
retaining `stat : State.PVal` and `retrP : State.PVal` while validating `State.valToData?`. -/
inductive IoStepPVal where
  | done (stat : State.PVal) (retr : List UInt64) (retrP : State.PVal)
  | exec (actn : ActnPVal) (stat : State.PVal)
  deriving DecidableEq, Repr, Inhabited

def IoStepPVal.toIoActn : IoStepPVal → IoActn State.PVal
  | .done stat retr _ => .done stat retr
  | .exec actn stat => .exec actn.toActn stat

def decodeIoStep? : State.PVal → Option IoStepPVal
  | .inj _ false (.tup _ stat retrP) => do
    let retr ← State.valToData? retrP.toVal
    some (.done stat retr retrP)
  | .inj _ true (.tup _ actnP stat) => do
    let actn ← decodeActnPVal? actnP
    some (.exec actn stat)
  | _ => none

theorem decodeActnPVal?_map_toActn (p : State.PVal) :
    (decodeActnPVal? p).map ActnPVal.toActn = decodeActn? p.toVal := by
  cases p with
  | one | num _ | tup _ _ _ => rfl
  | inj _ s0 p1 =>
    cases s0
    · simp [decodeActnPVal?, decodeActn?, State.PVal.toVal]
      cases State.valToData? p1.toVal <;> rfl
    · cases p1 with
      | one | num _ | tup _ _ _ => rfl
      | inj _ s1 p2 =>
        cases s1
        · cases p2 with
          | one | num _ | inj _ _ _ => rfl
          | tup _ a b =>
            cases a with
            | one | tup _ _ _ | inj _ _ _ => rfl
            | num main =>
              cases b with
              | one | num _ | inj _ _ _ => rfl
              | tup _ c d =>
                cases c with
                | one | tup _ _ _ | inj _ _ _ => rfl
                | num init =>
                  cases d with
                  | one | num _ | inj _ _ _ => rfl
                  | tup _ e argmP =>
                    cases e with
                    | one | tup _ _ _ | inj _ _ _ => rfl
                    | num salt =>
                      simp [decodeActnPVal?, decodeActn?, State.PVal.toVal]
                      cases State.valToData? argmP.toVal <;> rfl
        · cases p2 with
          | one | num _ | tup _ _ _ => rfl
          | inj _ s2 p3 =>
            cases s2
            · cases p3 with
              | one | num _ | inj _ _ _ => rfl
              | tup _ addrP rest =>
                cases rest with
                | one | num _ | inj _ _ _ => rfl
                | tup _ c argmP =>
                  cases c with
                  | one | tup _ _ _ | inj _ _ _ => rfl
                  | num coin =>
                    simp [decodeActnPVal?, decodeActn?, State.PVal.toVal]
                    cases State.valToHash? addrP.toVal with
                    | none => rfl
                    | some _ =>
                      dsimp only [bind, Option.bind]
                      cases State.valToData? argmP.toVal <;> rfl
            · simp [decodeActnPVal?, decodeActn?, State.PVal.toVal]
              cases State.valToData? p3.toVal <;> rfl

theorem decodeIoStep?_map_toIoActn (io : State.PVal) :
    (decodeIoStep? io).map IoStepPVal.toIoActn = decodeIoActn? io := by
  cases io with
  | one | num _ | tup _ _ _ => rfl
  | inj _ side body =>
    cases side
    · cases body with
      | one | num _ | inj _ _ _ => rfl
      | tup _ stat retrP =>
        simp [decodeIoStep?, decodeIoActn?]
        cases State.valToData? retrP.toVal <;> rfl
    · cases body with
      | one | num _ | inj _ _ _ => rfl
      | tup _ actnP stat =>
        simp only [decodeIoStep?, decodeIoActn?]
        rw [← decodeActnPVal?_map_toActn actnP]
        cases decodeActnPVal? actnP <;> rfl

/-! ## §4. Network Parameters, `Tx`, Wire Encoding, Digest, and Validity (`SPEC.md` §7, `clang/tx.c`) -/

/-- Network identity `(start, level)` (`SPEC.md` §2 L75, `START` and `LEVEL` in `clang/tx.c:69-70`). -/
structure NetParams where
  start : UInt64
  level : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- A Kindelia transaction (`SPEC.md` §7, `Tx` in `clang/tx.c:36-47`). -/
structure Tx where
  fromAddr : Hash
  nextKey  : Hash
  fees     : UInt64
  work     : UInt64
  size     : UInt64
  salt     : UInt64
  body     : ByteArray
  sign     : Crypto.Signature
  deriving DecidableEq, Inhabited

instance : Repr Tx where
  reprPrec tx n := reprPrec (tx.fromAddr, tx.nextKey, tx.fees, tx.work, tx.size, tx.salt, tx.body.data) n

/-- Exact wire byte count of `tx` (`tx_bytes` in `clang/tx.c:79-81`: `1128 + body.size`). -/
def Tx.byteSize (tx : Tx) : Nat :=
  txEmptyBytes + tx.body.size

/-- Append the unsigned fields of `tx` to `b` (`tx_push_head` in `clang/tx.c:84-93`):
`from 32 | next 32 | fees 8 | work 8 | size 8 | salt 8 | u64LE body.size 8 | body`. -/
def txPushHead (b : ByteArray) (tx : Tx) : ByteArray :=
  let b := Hash.put b tx.fromAddr
  let b := Hash.put b tx.nextKey
  let b := putU64LE b tx.fees
  let b := putU64LE b tx.work
  let b := putU64LE b tx.size
  let b := putU64LE b tx.salt
  let b := putU64LE b (UInt64.ofNat tx.body.size)
  b ++ tx.body

/-- Unsigned transaction payload bytes (`bytes before sign` in `SPEC.md` §7 L368). -/
def txHeadBytes (tx : Tx) : ByteArray :=
  txPushHead ByteArray.empty tx

/-- Full serialized wire bytes of `tx` (`tx_push` in `clang/tx.c:95-98`). -/
def txWireBytes (tx : Tx) : ByteArray :=
  txHeadBytes tx ++ tx.sign.toBytes

/-- Transaction identifier `H(bytes)` (`tx->hash` in `clang/tx.c:116`, `name` in `SPEC.md` §7 L369). -/
def txHash (tx : Tx) : Hash :=
  Crypto.sha3_256 (txWireBytes tx)

/-- Exact preimage hashed by `tx_digest` (`clang/tx.c:120-128`, `SPEC.md` §7 L368):
`u64LE start 8 | u64LE level 8 | from 32 | next 32 | fees 8 | work 8 | size 8 | salt 8 | u64LE body.size 8 | body`. -/
def txPreimage (start level : UInt64) (tx : Tx) : ByteArray :=
  txPushHead (putU64LE (putU64LE ByteArray.empty start) level) tx

/-- Network-bound transaction digest signed by Winternitz (`tx_digest` in `clang/tx.c:120-128`). -/
def txDigest (start level : UInt64) (tx : Tx) : Hash :=
  Crypto.sha3_256 (txPreimage start level tx)

theorem txPushHead_size (b : ByteArray) (tx : Tx) :
    (txPushHead b tx).size = b.size + 104 + tx.body.size := by
  simp only [txPushHead, ByteArray.size_append, putU64LE_size, Hash.put_size]

theorem txHeadBytes_size (tx : Tx) :
    (txHeadBytes tx).size = 104 + tx.body.size := by
  unfold txHeadBytes
  rw [txPushHead_size]
  have he : ByteArray.empty.size = 0 := rfl
  omega

theorem txWireBytes_size (tx : Tx) :
    (txWireBytes tx).size = tx.byteSize := by
  simp only [txWireBytes, Tx.byteSize, txEmptyBytes, ByteArray.size_append,
    txHeadBytes_size, Crypto.Signature.toBytes_size]
  omega

theorem txPreimage_size (start level : UInt64) (tx : Tx) :
    (txPreimage start level tx).size = 120 + tx.body.size := by
  unfold txPreimage
  rw [txPushHead_size]
  simp only [putU64LE_size]
  have he : ByteArray.empty.size = 0 := rfl
  omega

/-- Read a 1,024-byte `Crypto.Signature` from `b` at offset `off`. -/
def getSignature? (b : ByteArray) (off : Nat) : Option (Crypto.Signature × Nat) :=
  if h : off + 1024 ≤ b.size then
    let sig := Crypto.Signature.ofFn fun i =>
      let base := off + 32 * i.val
      let slice := b.extract base (base + 32)
      ⟨slice, by
        have hi := i.isLt
        simp [slice, ByteArray.size_extract]
        omega⟩
    some (sig, off + 1024)
  else
    none

/-- Stream decoder for `Tx` (`tx_read` in `clang/tx.c:101-118`). -/
def getTx? (b : ByteArray) (off : Nat) : Option (Tx × Nat) := do
  let (fromAddr, off) ← Hash.get? b off
  let (nextKey, off)  ← Hash.get? b off
  let (fees, off)     ← getU64LE? b off
  let (work, off)     ← getU64LE? b off
  let (size, off)     ← getU64LE? b off
  let (salt, off)     ← getU64LE? b off
  let (bodyLen, off)  ← getU64LE? b off
  let (body, off)     ← getBytes? b off bodyLen.toNat
  let (sign, off)     ← getSignature? b off
  some ({
    fromAddr := fromAddr
    nextKey  := nextKey
    fees     := fees
    work     := work
    size     := size
    salt     := salt
    body     := body
    sign     := sign
  }, off)

private theorem byteArray_ext_data {a b : ByteArray} (hd : a.data = b.data) : a = b := by
  cases a; cases b; cases hd; rfl

private theorem byteArray_ext_local {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

private theorem putU64LE_eq_append (a : ByteArray) (n : UInt64) :
    putU64LE a n = a ++ u64ToBytesLE n := by
  apply byteArray_ext_data
  apply Array.ext'
  simp [putU64LE, u64ToBytesLE, ByteArray.data_append, ByteArray.data_push]

private theorem extract_mid (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  apply byteArray_ext_local (by simp [ByteArray.size_extract])
  intro j hj1 _
  rw [ByteArray.getElem_extract hj1]
  have hleft : pre.size + j < (pre ++ mid).size := by
    simp [ByteArray.size_append]; omega
  rw [ByteArray.getElem_append_left hleft, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem hash_get?_mid (pre : ByteArray) (x : Hash) (post : ByteArray) :
    Hash.get? (pre ++ x.bytes ++ post) pre.size = some (x, pre.size + 32) := by
  have hsz : pre.size + 32 ≤ (pre ++ x.bytes ++ post).size := by
    simp [ByteArray.size_append, x.size_eq]
  unfold Hash.get?
  rw [dite_eq_left_of_eq_true (eq_true hsz)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  apply Hash.ext
  simpa [x.size_eq] using extract_mid pre x.bytes post

private theorem u64_get?_mid (pre : ByteArray) (n : UInt64) (post : ByteArray) :
    getU64LE? (pre ++ u64ToBytesLE n ++ post) pre.size = some (n, pre.size + 8) := by
  have hsz : pre.size + 8 ≤ (pre ++ u64ToBytesLE n ++ post).size := by
    simp [ByteArray.size_append, u64ToBytesLE_size]
  unfold getU64LE?
  rw [dite_eq_left_of_eq_true (eq_true hsz)]
  dsimp only
  have atIdx (k : Nat) (hk : k < 8) :
      (pre ++ u64ToBytesLE n ++ post)[pre.size + k]'(by omega) =
        (u64ToBytesLE n)[k]'(by rw [u64ToBytesLE_size]; exact hk) := by
    have hleft : pre.size + k < (pre ++ u64ToBytesLE n).size := by
      simp [ByteArray.size_append, u64ToBytesLE_size]; omega
    rw [ByteArray.getElem_append_left hleft, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    simp
  have a0 : (pre ++ u64ToBytesLE n ++ post)[pre.size]'(by omega) =
      (u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega) := by
    simpa using atIdx 0 (by omega)
  have h0 : (u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega) = n.toUInt8 := rfl
  have h1 : (u64ToBytesLE n)[1]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 8).toUInt8 := rfl
  have h2 : (u64ToBytesLE n)[2]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 16).toUInt8 := rfl
  have h3 : (u64ToBytesLE n)[3]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 24).toUInt8 := rfl
  have h4 : (u64ToBytesLE n)[4]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 32).toUInt8 := rfl
  have h5 : (u64ToBytesLE n)[5]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 40).toUInt8 := rfl
  have h6 : (u64ToBytesLE n)[6]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 48).toUInt8 := rfl
  have h7 : (u64ToBytesLE n)[7]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 56).toUInt8 := rfl
  rw [a0, atIdx 1 (by omega), atIdx 2 (by omega), atIdx 3 (by omega),
      atIdx 4 (by omega), atIdx 5 (by omega), atIdx 6 (by omega), atIdx 7 (by omega),
      h0, h1, h2, h3, h4, h5, h6, h7, ofLE64_put]

private theorem getBytes?_mid (pre mid post : ByteArray) :
    getBytes? (pre ++ mid ++ post) pre.size mid.size = some (mid, pre.size + mid.size) := by
  have hsz : pre.size + mid.size ≤ (pre ++ mid ++ post).size := by
    simp [ByteArray.size_append]
  unfold getBytes?
  rw [ite_eq_left_iff.mpr (fun hnot => absurd hsz hnot), extract_mid]

private theorem getSignature?_mid (pre : ByteArray) (sig : Crypto.Signature) (post : ByteArray) :
    getSignature? (pre ++ sig.toBytes ++ post) pre.size = some (sig, pre.size + 1024) := by
  have hsig : sig.toBytes.size = 1024 := Crypto.Signature.toBytes_size sig
  have hsz : pre.size + 1024 ≤ (pre ++ sig.toBytes ++ post).size := by
    simp [ByteArray.size_append, hsig]
  unfold getSignature?
  rw [dite_eq_left_of_eq_true (eq_true hsz)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  apply Crypto.Signature.ext
  intro i
  rw [Crypto.Signature.link_ofFn]
  apply Hash.ext
  apply byteArray_ext_local
    (by simp [ByteArray.size_extract, (sig.link i).size_eq, hsig]; have := i.isLt; omega)
  intro j hj1 hj2
  have hj : j < 32 := by rw [(sig.link i).size_eq] at hj2; exact hj2
  rw [ByteArray.getElem_extract hj1]
  have hleft : pre.size + 32 * i.val + j < (pre ++ sig.toBytes).size := by
    simp [ByteArray.size_append, hsig]; have := i.isLt; omega
  have hassoc : pre.size + 32 * i.val + j = pre.size + (32 * i.val + j) := by omega
  simp only [hassoc]
  rw [ByteArray.getElem_append_left (by omega), ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  have hsub : pre.size + (32 * i.val + j) - pre.size = 32 * i.val + j := by omega
  simp only [hsub, Crypto.Signature.toBytes]
  exact Crypto.concat32_getElem sig.link i ⟨j, hj⟩

theorem getTx?_txWireBytes_append (tx : Tx) (post : ByteArray) (hb : tx.body.size < UInt64.size) :
    getTx? (txWireBytes tx ++ post) 0 = some (tx, tx.byteSize) := by
  unfold txWireBytes txHeadBytes txPushHead Hash.put
  simp only [putU64LE_eq_append]
  let p0 := ByteArray.empty
  let p1 := p0 ++ tx.fromAddr.bytes
  let p2 := p1 ++ tx.nextKey.bytes
  let p3 := p2 ++ u64ToBytesLE tx.fees
  let p4 := p3 ++ u64ToBytesLE tx.work
  let p5 := p4 ++ u64ToBytesLE tx.size
  let p6 := p5 ++ u64ToBytesLE tx.salt
  let p7 := p6 ++ u64ToBytesLE (UInt64.ofNat tx.body.size)
  let p8 := p7 ++ tx.body
  change getTx? (p8 ++ tx.sign.toBytes ++ post) 0 = some (tx, tx.byteSize)
  unfold getTx?
  have s0 : p0.size = 0 := rfl
  have s1 : p1.size = 32 := by
    have : p0.size = 0 := rfl
    simp [p1, ByteArray.size_append, tx.fromAddr.size_eq, this]
  have s2 : p2.size = 64 := by simp [p2, ByteArray.size_append, s1, tx.nextKey.size_eq]
  have s3 : p3.size = 72 := by simp [p3, ByteArray.size_append, s2, u64ToBytesLE_size]
  have s4 : p4.size = 80 := by simp [p4, ByteArray.size_append, s3, u64ToBytesLE_size]
  have s5 : p5.size = 88 := by simp [p5, ByteArray.size_append, s4, u64ToBytesLE_size]
  have s6 : p6.size = 96 := by simp [p6, ByteArray.size_append, s5, u64ToBytesLE_size]
  have s7 : p7.size = 104 := by simp [p7, ByteArray.size_append, s6, u64ToBytesLE_size]
  have s8 : p8.size = 104 + tx.body.size := by simp [p8, ByteArray.size_append, s7]
  have h1 : Hash.get? (p8 ++ tx.sign.toBytes ++ post) 0 = some (tx.fromAddr, 32) := by
    simpa [p8, p7, p6, p5, p4, p3, p2, p1, s0, ByteArray.append_assoc] using
      hash_get?_mid p0 tx.fromAddr (tx.nextKey.bytes ++ u64ToBytesLE tx.fees ++ u64ToBytesLE tx.work ++
        u64ToBytesLE tx.size ++ u64ToBytesLE tx.salt ++ u64ToBytesLE (UInt64.ofNat tx.body.size) ++
        tx.body ++ tx.sign.toBytes ++ post)
  have h2 : Hash.get? (p8 ++ tx.sign.toBytes ++ post) 32 = some (tx.nextKey, 64) := by
    simpa [p8, p7, p6, p5, p4, p3, p2, s1, ByteArray.append_assoc] using
      hash_get?_mid p1 tx.nextKey (u64ToBytesLE tx.fees ++ u64ToBytesLE tx.work ++
        u64ToBytesLE tx.size ++ u64ToBytesLE tx.salt ++ u64ToBytesLE (UInt64.ofNat tx.body.size) ++
        tx.body ++ tx.sign.toBytes ++ post)
  have h3 : getU64LE? (p8 ++ tx.sign.toBytes ++ post) 64 = some (tx.fees, 72) := by
    simpa [p8, p7, p6, p5, p4, p3, s2, ByteArray.append_assoc] using
      u64_get?_mid p2 tx.fees (u64ToBytesLE tx.work ++
        u64ToBytesLE tx.size ++ u64ToBytesLE tx.salt ++ u64ToBytesLE (UInt64.ofNat tx.body.size) ++
        tx.body ++ tx.sign.toBytes ++ post)
  have h4 : getU64LE? (p8 ++ tx.sign.toBytes ++ post) 72 = some (tx.work, 80) := by
    simpa [p8, p7, p6, p5, p4, s3, ByteArray.append_assoc] using
      u64_get?_mid p3 tx.work (u64ToBytesLE tx.size ++ u64ToBytesLE tx.salt ++
        u64ToBytesLE (UInt64.ofNat tx.body.size) ++ tx.body ++ tx.sign.toBytes ++ post)
  have h5 : getU64LE? (p8 ++ tx.sign.toBytes ++ post) 80 = some (tx.size, 88) := by
    simpa [p8, p7, p6, p5, s4, ByteArray.append_assoc] using
      u64_get?_mid p4 tx.size (u64ToBytesLE tx.salt ++
        u64ToBytesLE (UInt64.ofNat tx.body.size) ++ tx.body ++ tx.sign.toBytes ++ post)
  have h6 : getU64LE? (p8 ++ tx.sign.toBytes ++ post) 88 = some (tx.salt, 96) := by
    simpa [p8, p7, p6, s5, ByteArray.append_assoc] using
      u64_get?_mid p5 tx.salt (u64ToBytesLE (UInt64.ofNat tx.body.size) ++ tx.body ++ tx.sign.toBytes ++ post)
  have h7 : getU64LE? (p8 ++ tx.sign.toBytes ++ post) 96 = some (UInt64.ofNat tx.body.size, 104) := by
    simpa [p8, p7, s6, ByteArray.append_assoc] using
      u64_get?_mid p6 (UInt64.ofNat tx.body.size) (tx.body ++ tx.sign.toBytes ++ post)
  have hblen : (UInt64.ofNat tx.body.size).toNat = tx.body.size := UInt64.toNat_ofNat_of_lt hb
  have h8 : getBytes? (p8 ++ tx.sign.toBytes ++ post) 104 tx.body.size = some (tx.body, 104 + tx.body.size) := by
    simpa [p8, s7, ByteArray.append_assoc] using getBytes?_mid p7 tx.body (tx.sign.toBytes ++ post)
  have h9 : getSignature? (p8 ++ tx.sign.toBytes ++ post) (104 + tx.body.size) =
      some (tx.sign, 104 + tx.body.size + 1024) := by
    simpa [s8, ByteArray.append_assoc] using getSignature?_mid p8 tx.sign post
  simp only [bind, Option.bind, h1, h2, h3, h4, h5, h6, h7, hblen, h8, h9, Option.some.injEq, Prod.mk.injEq]
  cases tx
  simp [Tx.byteSize, txEmptyBytes]
  omega

theorem getTx?_txWireBytes (tx : Tx) (hb : tx.body.size < UInt64.size) :
    getTx? (txWireBytes tx) 0 = some (tx, tx.byteSize) := by
  have hempty : txWireBytes tx ++ ByteArray.empty = txWireBytes tx := by
    apply byteArray_ext_data; simp
  simpa [hempty] using getTx?_txWireBytes_append tx ByteArray.empty hb

theorem txWireBytes_inj {a b : Tx} (ha : a.body.size < UInt64.size) (hb : b.body.size < UInt64.size)
    (h : txWireBytes a = txWireBytes b) : a = b := by
  have ha' := getTx?_txWireBytes a ha
  have hb' := getTx?_txWireBytes b hb
  rw [h] at ha'
  have := ha'.symm.trans hb'
  exact (Prod.mk.inj (Option.some.inj this)).1

/-- Consensus validity of `tx` against state map `map` (`SPEC.md` §7 L375-380, `clang/exec.c:379-390`):
1. `fromAddr` is an existing `account(key, coin)` with `tx.fees ≤ coin`;
2. `tx.byteSize ≤ tx.size.toNat` (`size >= tx_bytes(tx)`);
3. `txDigest start level tx` has byte sum `4,080` and `tx.sign` opens to `key`. -/
def TxValid (start level : UInt64) (map : State.Trie State.Entry) (tx : Tx) : Prop :=
  tx.byteSize ≤ tx.size.toNat ∧
  ∃ key coin,
    map.get tx.fromAddr = some (.account key coin) ∧
    tx.fees ≤ coin ∧
    Crypto.verifiesDigest Crypto.sha3_256 key (txDigest start level tx) tx.sign

/-- Executable Boolean checker for `TxValid` (`tx_apply` precheck in `clang/exec.c:379-390`). -/
def txCheck (start level : UInt64) (map : State.Trie State.Entry) (tx : Tx) : Bool :=
  decide (tx.byteSize ≤ tx.size.toNat) &&
  match map.get tx.fromAddr with
  | some (.account key coin) =>
    decide (tx.fees ≤ coin) &&
    let d := txDigest start level tx
    (d.byteSum == Crypto.signSum) &&
    (Crypto.openKeySha3 tx.sign d == key)
  | _ => false

theorem txCheck_iff_valid (start level : UInt64) (map : State.Trie State.Entry) (tx : Tx) :
    txCheck start level map tx = true ↔ TxValid start level map tx := by
  unfold txCheck TxValid Crypto.verifiesDigest Crypto.openKeySha3
  cases hget : map.get tx.fromAddr with
  | none =>
    simp
  | some entry =>
    cases entry with
    | account key coin =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨hsz, hf, hsum, hopen⟩
        exact ⟨hsz, key, coin, rfl, hf, hsum, hopen⟩
      · rintro ⟨hsz, key', coin', hkc, hf, hsum, hopen⟩
        injection hkc with hkc'
        injection hkc' with hk hc
        subst hk hc
        exact ⟨hsz, hf, hsum, hopen⟩
    | contract _ _ _ =>
      simp
    | busy =>
      simp

instance (start level : UInt64) (map : State.Trie State.Entry) (tx : Tx) :
    Decidable (TxValid start level map tx) :=
  decidable_of_iff (txCheck start level map tx = true) (txCheck_iff_valid start level map tx)

/-- Note: Any `TxValid` transaction automatically has `tx.body.size < UInt64.size` because
`1128 + tx.body.size = tx.byteSize ≤ tx.size.toNat < UInt64.size`. -/
theorem TxValid.body_size_lt_u64 {start level : UInt64} {map : State.Trie State.Entry} {tx : Tx}
    (hv : TxValid start level map tx) : tx.body.size < UInt64.size := by
  have hsz : txEmptyBytes + tx.body.size ≤ tx.size.toNat := hv.1
  have hlt : tx.size.toNat < UInt64.size := tx.size.toNat_lt
  omega

/-! ## §5. `Block` and `BlockHead` Wire Encodings (`SPEC.md` §9, `clang/block.c`) -/

/-- A 112-byte Kindelia block header (`Head` in `SPEC.md` §9, `clang/block.c:20-25`). -/
structure BlockHead where
  prev : Hash
  time : UInt64
  nonc : UInt64
  mine : Hash
  pack : Hash
  deriving DecidableEq, Repr, Inhabited

/-- A Kindelia block (`Block` in `SPEC.md` §9, `clang/block.c:8-16`). -/
structure Block where
  prev : Hash
  time : UInt64
  nonc : UInt64
  mine : Hash
  txns : List Tx
  deriving DecidableEq, Repr, Inhabited

/-- Serialize `count 8 | Txs` (`data + 80` in `clang/block.c:172`). -/
def packPreimage (txns : List Tx) : ByteArray :=
  txns.foldl (fun acc tx => acc ++ txWireBytes tx)
    (putU64LE ByteArray.empty (UInt64.ofNat txns.length))

/-- Transaction pack commitment `H(count 8 | Txs)` (`pack` in `SPEC.md` §9 L520, `clang/block.c:172`). -/
def packTxs (txns : List Tx) : Hash :=
  Crypto.sha3_256 (packPreimage txns)

/-- Project a full `Block` to its 112-byte `BlockHead`. -/
def Block.toHead (b : Block) : BlockHead where
  prev := b.prev
  time := b.time
  nonc := b.nonc
  mine := b.mine
  pack := packTxs b.txns

/-- Serialize a `BlockHead` into 112 wire bytes (`prev 32 | time 8 | nonc 8 | mine 32 | pack 32`). -/
def BlockHead.toBytes (h : BlockHead) : ByteArray :=
  let b := Hash.put ByteArray.empty h.prev
  let b := putU64LE b h.time
  let b := putU64LE b h.nonc
  let b := Hash.put b h.mine
  Hash.put b h.pack

theorem BlockHead.toBytes_size (h : BlockHead) : h.toBytes.size = blockHeadBytes := by
  simp only [toBytes, blockHeadBytes, Hash.put_size, putU64LE_size]
  rfl

/-- Serialize the 104-byte nonce-free header core (`prev 32 | time 8 | mine 32 | pack 32`,
`head_core` in `clang/block.c:179-184`). -/
def BlockHead.corePreimage (h : BlockHead) : ByteArray :=
  let b := Hash.put ByteArray.empty h.prev
  let b := putU64LE b h.time
  let b := Hash.put b h.mine
  Hash.put b h.pack

theorem BlockHead.corePreimage_size (h : BlockHead) : h.corePreimage.size = 104 := by
  simp only [corePreimage, Hash.put_size, putU64LE_size]
  rfl

/-- Header core hash `H(prev | time | mine | pack)` (`head_core` in `clang/block.c:179-184`). -/
def BlockHead.core (h : BlockHead) : Hash :=
  Crypto.sha3_256 h.corePreimage

/-- Block PoW hash `H(H(prev | time | mine | pack) | nonc)` (`head_hash` in `clang/block.c:202-208`). -/
def BlockHead.hash (h : BlockHead) : Hash :=
  Crypto.hashWith h.core h.nonc

/-- Block hash of a full `Block`. -/
def Block.hash (b : Block) : Hash :=
  b.toHead.hash

/-- Full serialized wire bytes of a `Block` (`prev 32 | time 8 | nonc 8 | mine 32 | count 8 | Txs`). -/
def Block.toBytes (b : Block) : ByteArray :=
  let pre := Hash.put ByteArray.empty b.prev
  let pre := putU64LE pre b.time
  let pre := putU64LE pre b.nonc
  let pre := Hash.put pre b.mine
  pre ++ packPreimage b.txns

/-- Static block-level work and size budget checks (`SPEC.md` §9 L544, `block_read` in `clang/block.c:155-165`):
every `tx` has `tx.work ≤ 2^28` and `tx.size ≤ 2^14`, and their sums across the block are within
the same two limits. -/
def BlockBudgetsOk (txns : List Tx) : Prop :=
  (∀ tx ∈ txns, tx.work.toNat ≤ blockWorkMax ∧ tx.size.toNat ≤ blockSizeMax) ∧
  txns.foldl (fun acc tx => acc + tx.work.toNat) 0 ≤ blockWorkMax ∧
  txns.foldl (fun acc tx => acc + tx.size.toNat) 0 ≤ blockSizeMax

def checkBlockBudgets (txns : List Tx) : Bool :=
  txns.all (fun tx => decide (tx.work.toNat ≤ blockWorkMax) && decide (tx.size.toNat ≤ blockSizeMax)) &&
  decide (txns.foldl (fun acc tx => acc + tx.work.toNat) 0 ≤ blockWorkMax) &&
  decide (txns.foldl (fun acc tx => acc + tx.size.toNat) 0 ≤ blockSizeMax)

theorem checkBlockBudgets_iff (txns : List Tx) :
    checkBlockBudgets txns = true ↔ BlockBudgetsOk txns := by
  simp [checkBlockBudgets, BlockBudgetsOk, and_assoc]

end Kindliad.Ledger
