import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.NanoBend.Syntax

/-!
# State Values, Provenance, and Tree-Size Accounting

Provenance-annotated NanoBend values (`Origin`, `PVal`, `PVal.KeptClosed`), value/wire conversions
(`hashToVal`, `valToHash?`, `dataToVal`, `valToData?` matching `clang/vm.c`), prefix-free
`ByteArray` value serialization, and exact tree-size cell accounting (`cells` and `newCells`
matching `SPEC.md` §5 and §6).
-/

namespace Kindliad.State

/-- Whether a heap cell or sign node came from kept state (`kept`) or was born during the
current transaction (`fresh`, carrying its 0-indexed birth cell identifier when boxed). -/
inductive Origin where
  | kept
  | fresh (birth : Nat := 0)
  deriving DecidableEq, Repr, Inhabited

def Origin.isKept : Origin → Bool
  | .kept => true
  | .fresh _ => false

def Origin.isFresh : Origin → Bool
  | .kept => false
  | .fresh _ => true

/-- Provenance-annotated NanoBend value (`SPEC.md` §6: every cell is old/`kept` or new/`fresh`). -/
inductive PVal where
  | one
  | num (n : UInt64)
  | tup (orig : Origin) (a b : PVal)
  | inj (orig : Origin) (side : Bool) (a : PVal)
  deriving DecidableEq, Repr, Inhabited

namespace PVal

/-- Erase provenance annotations down to a plain `NanoBend.Val`. -/
def toVal : PVal → NanoBend.Val
  | .one => .one
  | .num n => .num n
  | .tup _ a b => .tup a.toVal b.toVal
  | .inj _ side a => .inj side a.toVal

/-- Mark every node of `v` as `kept` (state before a transaction body runs). -/
def ofKept : NanoBend.Val → PVal
  | .one => .one
  | .num n => .num n
  | .tup a b => .tup .kept (ofKept a) (ofKept b)
  | .inj side a => .inj .kept side (ofKept a)

/-- Mark every node of `v` as `fresh` (values newly synthesized by the node or a run). -/
def ofFresh : NanoBend.Val → PVal
  | .one => .one
  | .num n => .num n
  | .tup a b => .tup (.fresh 0) (ofFresh a) (ofFresh b)
  | .inj side a => .inj (.fresh 0) side (ofFresh a)

/-- Every node of `p` is `Origin.kept` (`allKept`). -/
def allKept : PVal → Prop
  | .one => True
  | .num _ => True
  | .tup orig a b => orig = .kept ∧ allKept a ∧ allKept b
  | .inj orig _ a => orig = .kept ∧ allKept a

/-- Heap provenance closure invariant (`SPEC.md` §6 & §10): kept cells are immutable and never
point to fresh run cells, so every subtree beneath an `Origin.kept` node is `allKept`. -/
def KeptClosed : PVal → Prop
  | .one => True
  | .num _ => True
  | .tup .kept a b => allKept a ∧ allKept b
  | .tup (.fresh _) a b => KeptClosed a ∧ KeptClosed b
  | .inj .kept _ a => allKept a
  | .inj (.fresh _) _ a => KeptClosed a

theorem allKept.keptClosed : ∀ {p : PVal}, allKept p → KeptClosed p
  | .one, _ => trivial
  | .num _, _ => trivial
  | .tup .kept _ _, ⟨_, ha, hb⟩ => ⟨ha, hb⟩
  | .inj .kept _ _, ⟨_, ha⟩ => ha

theorem allKept_ofKept (v : NanoBend.Val) : allKept (ofKept v) := by
  induction v with
  | one => trivial
  | num _ => trivial
  | tup _ _ iha ihb => exact ⟨rfl, iha, ihb⟩
  | inj _ _ iha => exact ⟨rfl, iha⟩

theorem keptClosed_ofKept (v : NanoBend.Val) : KeptClosed (ofKept v) :=
  (allKept_ofKept v).keptClosed

theorem keptClosed_ofFresh (v : NanoBend.Val) : KeptClosed (ofFresh v) := by
  induction v with
  | one => trivial
  | num _ => trivial
  | tup _ _ iha ihb => exact ⟨iha, ihb⟩
  | inj _ _ iha => exact iha

@[simp] theorem toVal_ofKept (v : NanoBend.Val) : (ofKept v).toVal = v := by
  induction v with
  | one => rfl
  | num _ => rfl
  | tup _ _ iha ihb => simp [ofKept, toVal, iha, ihb]
  | inj _ _ ih => simp [ofKept, toVal, ih]

@[simp] theorem toVal_ofFresh (v : NanoBend.Val) : (ofFresh v).toVal = v := by
  induction v with
  | one => rfl
  | num _ => rfl
  | tup _ _ iha ihb => simp [ofFresh, toVal, iha, ihb]
  | inj _ _ ih => simp [ofFresh, toVal, ih]

end PVal

/-! ## Exact Tree-Size Accounting (`SPEC.md` §5 & §6) -/

/-- Kind of the non-injection core underneath a chain of signs. -/
inductive CoreKind where
  | one
  | num
  | tup
  deriving DecidableEq, Repr, Inhabited

/-- Cells owned by `k` consecutive signs over `$` (`SPEC.md` §5):
`k > 40 ? (k - 1) / 20 - 1 : 0`. -/
def signCellsOverOne (k : Nat) : Nat :=
  if k > 40 then (k - 1) / 20 - 1 else 0

/-- Structural helper for `cells`: `k` is the count of immediately enclosing signs peeled so far. -/
def cellsAux (k : Nat) : NanoBend.Val → Nat
  | .inj _ a => cellsAux (k + 1) a
  | .one => if k = 0 then 0 else signCellsOverOne k
  | .num _ => if k = 0 then 0 else (k - 1) / 20 + 1
  | .tup a b => (if k = 0 then 0 else (k - 1) / 20) + 1 + cellsAux 0 a + cellsAux 0 b

/-- Exact `SPEC.md` §5 tree-size of a `NanoBend.Val` in 16-byte cells. -/
def cells (v : NanoBend.Val) : Nat :=
  cellsAux 0 v

@[simp] theorem cells_one : cells .one = 0 := rfl
@[simp] theorem cells_num (n : UInt64) : cells (.num n) = 0 := rfl

@[simp] theorem cells_tup (a b : NanoBend.Val) :
    cells (.tup a b) = 1 + cells a + cells b := by
  simp [cells, cellsAux, Nat.add_assoc]

/-- Does the `j`-th consecutive sign (1-indexed from innermost) over `kind` allocate a heap cell? -/
def injOwnsCell (j : Nat) (kind : CoreKind) : Bool :=
  match kind with
  | .one => decide (j > 40) && decide (j % 20 == 1)
  | .num => decide (j > 0) && decide (j % 20 == 1)
  | .tup => decide (j > 20) && decide (j % 20 == 1)

/-- Returns `(newCellCount, signDepthFromCore, coreKind)` for a `PVal`.
Kept subtrees (`Origin.kept`) are not re-entered and contribute `0` new cells (`SPEC.md` §6). -/
def newCellsInfo : PVal → Nat × Nat × CoreKind
  | .one => (0, 0, .one)
  | .num _ => (0, 0, .num)
  | .tup .kept _ _ => (0, 0, .tup)
  | .tup (.fresh _) a b =>
    let (ca, _, _) := newCellsInfo a
    let (cb, _, _) := newCellsInfo b
    (1 + ca + cb, 0, .tup)
  | .inj .kept _ a =>
    let (_, d, kind) := newCellsInfo a
    (0, d + 1, kind)
  | .inj (.fresh _) _ a =>
    let (ca, d, kind) := newCellsInfo a
    let j := d + 1
    let own := if injOwnsCell j kind then 1 else 0
    (own + ca, j, kind)

/-- Count of fresh cells in `p` (`SPEC.md` §6 `keep` charge: kept subtrees count as `0`). -/
def newCells (p : PVal) : Nat :=
  (newCellsInfo p).1

@[simp] theorem newCells_ofKept (v : NanoBend.Val) : newCells (PVal.ofKept v) = 0 := by
  cases v <;> rfl

theorem newCells_allKept {p : PVal} (h : p.allKept) : newCells p = 0 := by
  cases p with
  | one => rfl
  | num _ => rfl
  | tup orig _ _ => obtain ⟨rfl, _, _⟩ := h; rfl
  | inj orig _ _ => obtain ⟨rfl, _⟩ := h; rfl

private def sumSignCells : Nat → CoreKind → Nat
  | 0, _ => 0
  | j + 1, kind => (if injOwnsCell (j + 1) kind then 1 else 0) + sumSignCells j kind

private theorem sumSignCells_one (k : Nat) :
    sumSignCells k .one = if k = 0 then 0 else signCellsOverOne k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumSignCells, ih]
    by_cases hm0 : m = 0
    · subst hm0; decide
    · simp only [injOwnsCell, signCellsOverOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        hm0, Nat.succ_ne_zero, ↓reduceIte]
      by_cases h1 : m + 1 > 40 <;> by_cases h2 : m > 40 <;> by_cases h3 : (m + 1) % 20 = 1 <;>
        simp [h1, h2, h3] <;> omega

private theorem sumSignCells_num (k : Nat) :
    sumSignCells k .num = if k = 0 then 0 else (k - 1) / 20 + 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumSignCells, ih]
    by_cases hm0 : m = 0
    · subst hm0; decide
    · simp only [injOwnsCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        hm0, Nat.succ_ne_zero, ↓reduceIte]
      by_cases h3 : (m + 1) % 20 = 1 <;> simp [h3] <;> omega

private theorem sumSignCells_tup (k : Nat) :
    sumSignCells k .tup = if k = 0 then 0 else (k - 1) / 20 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [sumSignCells, ih]
    by_cases hm0 : m = 0
    · subst hm0; decide
    · simp only [injOwnsCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        hm0, Nat.succ_ne_zero, ↓reduceIte]
      by_cases h1 : m + 1 > 20 <;> by_cases h3 : (m + 1) % 20 = 1 <;> simp [h1, h3] <;> omega

private def baseCoreCells : NanoBend.Val → Nat
  | .one => 0
  | .num _ => 0
  | .tup a b => 1 + cellsAux 0 a + cellsAux 0 b
  | .inj _ a => baseCoreCells a

private theorem fresh_cells_bundle (v : NanoBend.Val) :
    let info := newCellsInfo (PVal.ofFresh v)
    (∀ k, cellsAux k v = sumSignCells (k + info.2.1) info.2.2 + baseCoreCells v) ∧
    info.1 = sumSignCells info.2.1 info.2.2 + baseCoreCells v := by
  induction v with
  | one =>
    refine ⟨fun k => ?_, rfl⟩
    simp [PVal.ofFresh, newCellsInfo, cellsAux, baseCoreCells, sumSignCells_one]
  | num n =>
    refine ⟨fun k => ?_, rfl⟩
    simp [PVal.ofFresh, newCellsInfo, cellsAux, baseCoreCells, sumSignCells_num]
  | tup a b iha ihb =>
    have ha0 : cellsAux 0 a = (newCellsInfo (PVal.ofFresh a)).1 := by
      have h := iha.1 0; simp only [Nat.zero_add] at h; exact h.trans iha.2.symm
    have hb0 : cellsAux 0 b = (newCellsInfo (PVal.ofFresh b)).1 := by
      have h := ihb.1 0; simp only [Nat.zero_add] at h; exact h.trans ihb.2.symm
    refine ⟨fun k => ?_, ?_⟩
    · simp [PVal.ofFresh, newCellsInfo, cellsAux, baseCoreCells, sumSignCells_tup, Nat.add_assoc]
    · simp [PVal.ofFresh, newCellsInfo, baseCoreCells, sumSignCells, ha0, hb0, Nat.add_assoc]
  | inj side a iha =>
    refine ⟨fun k => ?_, ?_⟩
    · have hk := iha.1 (k + 1)
      simpa [PVal.ofFresh, newCellsInfo, cellsAux, baseCoreCells, Nat.add_assoc, Nat.add_comm 1] using hk
    · have hc := iha.2
      simp [PVal.ofFresh, newCellsInfo, baseCoreCells, sumSignCells, hc, Nat.add_assoc]

/-- Freshly constructed values satisfy `newCells (ofFresh v) = cells v`. -/
theorem newCells_ofFresh (v : NanoBend.Val) : newCells (PVal.ofFresh v) = cells v := by
  have hb := fresh_cells_bundle v
  unfold newCells cells
  have h0 := hb.1 0
  simp only [Nat.zero_add] at h0
  exact hb.2.trans h0.symm

/-! ## `Hash` and `Data` Value Conversions (`clang/vm.c`) -/

/-- Encode a 32-byte `Hash` as `U64 & U64 & U64 & U64` (`hash_val` in `clang/vm.c:158-164`). -/
def hashToVal (h : Hash) : NanoBend.Val :=
  .tup (.num (h.limb ⟨0, by omega⟩))
    (.tup (.num (h.limb ⟨1, by omega⟩))
      (.tup (.num (h.limb ⟨2, by omega⟩))
        (.num (h.limb ⟨3, by omega⟩))))

/-- Decode a NanoBend value of shape `U64 & U64 & U64 & U64` into a `Hash` (`val_see_hash`). -/
def valToHash? : NanoBend.Val → Option Hash
  | .tup (.num n0) (.tup (.num n1) (.tup (.num n2) (.num n3))) =>
    some (Hash.ofLimbs n0 n1 n2 n3)
  | _ => none

/-- Four little-endian `UInt64` limbs of a `Hash`. -/
def hashToLimbs (h : Hash) : List UInt64 :=
  [h.limb ⟨0, by omega⟩, h.limb ⟨1, by omega⟩, h.limb ⟨2, by omega⟩, h.limb ⟨3, by omega⟩]

/-- Encode a list of `UInt64` as `Data = μX. ⊤ | U64 & X` (`data_val` in `clang/vm.c:193-198`). -/
def dataToVal : List UInt64 → NanoBend.Val
  | [] => .inj false .one
  | x :: xs => .inj true (.tup (.num x) (dataToVal xs))

/-- Decode a NanoBend `Data` value (`-$` or `+(x, rest)`) into `List UInt64`. -/
def valToData? : NanoBend.Val → Option (List UInt64)
  | .inj false .one => some []
  | .inj true (.tup (.num x) rest) => do
    let xs ← valToData? rest
    some (x :: xs)
  | _ => none

/-- Pack a `Data` list of `UInt64` words into little-endian bytes (`exec_data` in `clang/exec.c`). -/
def dataToBytesLE (xs : List UInt64) : ByteArray :=
  xs.foldl putU64LE ByteArray.empty

/-- Truncate a `ByteArray` at its first zero byte (`SPEC.md` §6 "Files"). -/
def bytesUpToZero (b : ByteArray) : ByteArray :=
  let rec go (i : Nat) (acc : ByteArray) : ByteArray :=
    if h : i < b.size then
      let c := b[i]
      if c == 0 then acc else go (i + 1) (acc.push c)
    else acc
  termination_by b.size - i
  go 0 ByteArray.empty

private theorem ofLE64_extract_bytes {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (h : ofLE64 a0 a1 a2 a3 a4 a5 a6 a7 = ofLE64 b0 b1 b2 b3 b4 b5 b6 b7) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  have shiftEq (s : UInt64) :
      (ofLE64 a0 a1 a2 a3 a4 a5 a6 a7 >>> s).toUInt8 =
      (ofLE64 b0 b1 b2 b3 b4 b5 b6 b7 >>> s).toUInt8 := by rw [h]
  have byteOf (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 0).toUInt8 = x0 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 8).toUInt8 = x1 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 16).toUInt8 = x2 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 24).toUInt8 = x3 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 32).toUInt8 = x4 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 40).toUInt8 = x5 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 48).toUInt8 = x6 ∧
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7 >>> 56).toUInt8 = x7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.eq_of_toBitVec_eq; ext i hi;
     rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> try omega
     all_goals simp [ofLE64, UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64])
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩ := byteOf a0 a1 a2 a3 a4 a5 a6 a7
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := byteOf b0 b1 b2 b3 b4 b5 b6 b7
  exact ⟨l0 ▸ r0 ▸ shiftEq 0, l1 ▸ r1 ▸ shiftEq 8, l2 ▸ r2 ▸ shiftEq 16, l3 ▸ r3 ▸ shiftEq 24,
         l4 ▸ r4 ▸ shiftEq 32, l5 ▸ r5 ▸ shiftEq 40, l6 ▸ r6 ▸ shiftEq 48, l7 ▸ r7 ▸ shiftEq 56⟩

private theorem push_eq_append_singleton (pre : ByteArray) (t : UInt8) :
    pre.push t = pre ++ ⟨#[t]⟩ := by
  apply ByteArray.ext_iff.mpr
  apply Array.ext'
  simp [ByteArray.data_push, ByteArray.data_append]

private theorem empty_push_eq (t : UInt8) :
    ByteArray.empty.push t = ⟨#[t]⟩ := by
  apply ByteArray.ext_iff.mpr
  apply Array.ext'
  simp [ByteArray.data_push]

private theorem putU64LE_append (pre : ByteArray) (n : UInt64) :
    putU64LE pre n = pre ++ u64ToBytesLE n := by
  apply ByteArray.ext_iff.mpr
  apply Array.ext'
  simp [putU64LE, u64ToBytesLE, ByteArray.data_append, ByteArray.data_push]

private theorem byteArray_getElem_append_right (pre post : ByteArray) (r : Nat) (hr : r < post.size) :
    (pre ++ post)[pre.size + r]'(by simp [ByteArray.size_append]; omega) = post[r]'hr := by
  rw [ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem byteArray_getElem_append_left (pre post : ByteArray) (i : Nat) (hi : i < pre.size) :
    (pre ++ post)[i]'(by simp [ByteArray.size_append]; omega) = pre[i]'hi :=
  ByteArray.getElem_append_left hi

private theorem putU64LE_get (b : ByteArray) (n : UInt64) (r : Nat) (hr : r < 8) :
    (putU64LE b n)[b.size + r]'(by rw [putU64LE_size]; omega) =
      (u64ToBytesLE n)[r]'(by rw [u64ToBytesLE_size]; exact hr) := by
  have heq := putU64LE_append b n
  have h1 : (putU64LE b n)[b.size + r]'(by rw [putU64LE_size]; omega) =
      (b ++ u64ToBytesLE n)[b.size + r]'(by simp [ByteArray.size_append, u64ToBytesLE_size]; omega) := by
    congr 1
  rw [h1]
  exact byteArray_getElem_append_right b (u64ToBytesLE n) r (by rw [u64ToBytesLE_size]; exact hr)

private theorem putU64LE_get_left (b : ByteArray) (n : UInt64) (i : Nat) (hi : i < b.size) :
    (putU64LE b n)[i]'(by rw [putU64LE_size]; omega) = b[i]'hi := by
  have heq := putU64LE_append b n
  have h1 : (putU64LE b n)[i]'(by rw [putU64LE_size]; omega) =
      (b ++ u64ToBytesLE n)[i]'(by simp [ByteArray.size_append]; omega) := by
    congr 1
  rw [h1]
  exact byteArray_getElem_append_left b (u64ToBytesLE n) i hi

private theorem ofLE64_u64ToBytesLE (n : UInt64) :
    ofLE64
      ((u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[1]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[2]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[3]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[4]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[5]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[6]'(by rw [u64ToBytesLE_size]; omega))
      ((u64ToBytesLE n)[7]'(by rw [u64ToBytesLE_size]; omega)) = n := by
  exact ofLE64_put n

private theorem limb_ofLimbs (n0 n1 n2 n3 : UInt64) :
    (Hash.ofLimbs n0 n1 n2 n3).limb ⟨0, by omega⟩ = n0 ∧
    (Hash.ofLimbs n0 n1 n2 n3).limb ⟨1, by omega⟩ = n1 ∧
    (Hash.ofLimbs n0 n1 n2 n3).limb ⟨2, by omega⟩ = n2 ∧
    (Hash.ofLimbs n0 n1 n2 n3).limb ⟨3, by omega⟩ = n3 := by
  let b1 := putU64LE ByteArray.empty n0
  let b2 := putU64LE b1 n1
  let b3 := putU64LE b2 n2
  let b4 := putU64LE b3 n3
  have hs0 : ByteArray.empty.size = 0 := rfl
  have hs1 : b1.size = 8 := by simp [b1, putU64LE_size, hs0]
  have hs2 : b2.size = 16 := by simp [b2, putU64LE_size, hs1]
  have hs3 : b3.size = 24 := by simp [b3, putU64LE_size, hs2]
  have g0 : ∀ (r : Nat) (hr : r < 8), b4[r]'(by simp [b4, putU64LE_size, hs3]; omega) =
      (u64ToBytesLE n0)[r]'(by rw [u64ToBytesLE_size]; exact hr) := by
    intro r hr
    rw [putU64LE_get_left b3 n3 r (by omega), putU64LE_get_left b2 n2 r (by omega),
      putU64LE_get_left b1 n1 r (by omega)]
    have h0 := putU64LE_get ByteArray.empty n0 r hr
    simpa [b1, hs0] using h0
  have g1 : ∀ (r : Nat) (hr : r < 8), b4[8 + r]'(by simp [b4, putU64LE_size, hs3]; omega) =
      (u64ToBytesLE n1)[r]'(by rw [u64ToBytesLE_size]; exact hr) := by
    intro r hr
    rw [putU64LE_get_left b3 n3 (8 + r) (by omega), putU64LE_get_left b2 n2 (8 + r) (by omega)]
    have h1 := putU64LE_get b1 n1 r hr
    simpa [b2, hs1] using h1
  have g2 : ∀ (r : Nat) (hr : r < 8), b4[16 + r]'(by simp [b4, putU64LE_size, hs3]; omega) =
      (u64ToBytesLE n2)[r]'(by rw [u64ToBytesLE_size]; exact hr) := by
    intro r hr
    rw [putU64LE_get_left b3 n3 (16 + r) (by omega)]
    have h2 := putU64LE_get b2 n2 r hr
    simpa [b3, hs2] using h2
  have g3 : ∀ (r : Nat) (hr : r < 8), b4[24 + r]'(by simp [b4, putU64LE_size, hs3]; omega) =
      (u64ToBytesLE n3)[r]'(by rw [u64ToBytesLE_size]; exact hr) := by
    intro r hr
    have h3 := putU64LE_get b3 n3 r hr
    simpa [b4, hs3] using h3
  have eq_limb : ∀ (k : Fin 4) (n : UInt64)
      (g : ∀ (r : Nat) (hr : r < 8),
        b4[8 * k.val + r]'(by simp [b4, putU64LE_size, hs3]; omega) =
          (u64ToBytesLE n)[r]'(by rw [u64ToBytesLE_size]; exact hr)),
      (Hash.ofLimbs n0 n1 n2 n3).limb k = n := by
    intro k n g
    unfold Hash.limb Hash.ofLimbs
    dsimp only
    have e0 := g 0 (by omega)
    have e1 := g 1 (by omega)
    have e2 := g 2 (by omega)
    have e3 := g 3 (by omega)
    have e4 := g 4 (by omega)
    have e5 := g 5 (by omega)
    have e6 := g 6 (by omega)
    have e7 := g 7 (by omega)
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact ofLE64_u64ToBytesLE n
  refine ⟨eq_limb ⟨0, by omega⟩ n0 (by intro r hr; simpa using g0 r hr),
          eq_limb ⟨1, by omega⟩ n1 (by intro r hr; simpa using g1 r hr),
          eq_limb ⟨2, by omega⟩ n2 (by intro r hr; simpa using g2 r hr),
          eq_limb ⟨3, by omega⟩ n3 (by intro r hr; simpa using g3 r hr)⟩

private theorem hash_ext_byte {a b : Hash} (h : ∀ i : Fin 32, a.byte i = b.byte i) : a = b := by
  apply Hash.ext
  cases a with | mk ba hsa =>
  cases b with | mk bb hsb =>
  dsimp only
  cases ba with | mk da =>
  cases bb with | mk db =>
  congr 1
  apply Array.ext (hsa.trans hsb.symm)
  intro i ha _
  have hi : i < 32 := by have : da.size = 32 := hsa; omega
  exact h ⟨i, hi⟩

theorem ofLimbs_limbs (h : Hash) :
    Hash.ofLimbs
      (h.limb ⟨0, by omega⟩) (h.limb ⟨1, by omega⟩)
      (h.limb ⟨2, by omega⟩) (h.limb ⟨3, by omega⟩) = h := by
  obtain ⟨hl0, hl1, hl2, hl3⟩ := limb_ofLimbs
    (h.limb ⟨0, by omega⟩) (h.limb ⟨1, by omega⟩)
    (h.limb ⟨2, by omega⟩) (h.limb ⟨3, by omega⟩)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := ofLE64_extract_bytes (by simpa [Hash.limb] using hl0)
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := ofLE64_extract_bytes (by simpa [Hash.limb] using hl1)
  obtain ⟨e16, e17, e18, e19, e20, e21, e22, e23⟩ := ofLE64_extract_bytes (by simpa [Hash.limb] using hl2)
  obtain ⟨e24, e25, e26, e27, e28, e29, e30, e31⟩ := ofLE64_extract_bytes (by simpa [Hash.limb] using hl3)
  apply hash_ext_byte
  intro ⟨i, hi⟩
  unfold Hash.byte
  match i, hi with
  | 0, _ => exact e0 | 1, _ => exact e1 | 2, _ => exact e2 | 3, _ => exact e3
  | 4, _ => exact e4 | 5, _ => exact e5 | 6, _ => exact e6 | 7, _ => exact e7
  | 8, _ => exact e8 | 9, _ => exact e9 | 10, _ => exact e10 | 11, _ => exact e11
  | 12, _ => exact e12 | 13, _ => exact e13 | 14, _ => exact e14 | 15, _ => exact e15
  | 16, _ => exact e16 | 17, _ => exact e17 | 18, _ => exact e18 | 19, _ => exact e19
  | 20, _ => exact e20 | 21, _ => exact e21 | 22, _ => exact e22 | 23, _ => exact e23
  | 24, _ => exact e24 | 25, _ => exact e25 | 26, _ => exact e26 | 27, _ => exact e27
  | 28, _ => exact e28 | 29, _ => exact e29 | 30, _ => exact e30 | 31, _ => exact e31
  | n + 32, hi => omega

@[simp] theorem valToHash?_hashToVal (h : Hash) :
    valToHash? (hashToVal h) = some h := by
  unfold hashToVal valToHash?
  dsimp only
  rw [ofLimbs_limbs]

@[simp] theorem valToData?_dataToVal (xs : List UInt64) :
    valToData? (dataToVal xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [dataToVal, valToData?, ih]

/-- `SPEC.md` §5: "A Hash is 3 cells." -/
@[simp] theorem cells_hashToVal (h : Hash) : cells (hashToVal h) = 3 := rfl

/-- `SPEC.md` §5: "`Data` of `n` numbers is `n` cells." -/
@[simp] theorem cells_dataToVal (xs : List UInt64) : cells (dataToVal xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hstep : cells (.inj true (.tup (.num x) (dataToVal rest))) =
        1 + cells (dataToVal rest) := rfl
    simp only [dataToVal, List.length_cons]
    rw [hstep, ih]
    omega

/-! ## Prefix-Free Canonical `ByteArray` Serialization of `NanoBend.Val` -/

/-- Append `v` in prefix-free binary form onto `b` (`RC = 1` linear `ByteArray.push` pass). -/
def putVal (b : ByteArray) : NanoBend.Val → ByteArray
  | .one => b.push 0
  | .num n => putU64LE (b.push 1) n
  | .inj false a => putVal (b.push 2) a
  | .inj true a => putVal (b.push 3) a
  | .tup a c => putVal (putVal (b.push 4) a) c

def encodeVal (v : NanoBend.Val) : ByteArray :=
  putVal ByteArray.empty v

def valNodeCount : NanoBend.Val → Nat
  | .one => 1
  | .num _ => 1
  | .inj _ a => 1 + valNodeCount a
  | .tup a b => 1 + valNodeCount a + valNodeCount b

/-- Stream reader decoding a `NanoBend.Val` from `b` at byte offset `off`. -/
def getVal? : Nat → ByteArray → Nat → Option (NanoBend.Val × Nat)
  | 0, _, _ => none
  | fuel + 1, b, off =>
    if h : off < b.size then
      match b[off] with
      | 0 => some (.one, off + 1)
      | 1 => do
        let (n, off') ← getU64LE? b (off + 1)
        some (.num n, off')
      | 2 => do
        let (a, off') ← getVal? fuel b (off + 1)
        some (.inj false a, off')
      | 3 => do
        let (a, off') ← getVal? fuel b (off + 1)
        some (.inj true a, off')
      | 4 => do
        let (a, off1) ← getVal? fuel b (off + 1)
        let (c, off2) ← getVal? fuel b off1
        some (.tup a c, off2)
      | _ => none
    else none

private theorem putVal_append (pre : ByteArray) (v : NanoBend.Val) :
    putVal pre v = pre ++ encodeVal v := by
  induction v generalizing pre with
  | one =>
    unfold putVal encodeVal
    unfold putVal
    simp only [push_eq_append_singleton, ByteArray.empty_append]
  | num n =>
    unfold putVal encodeVal
    unfold putVal
    simp only [push_eq_append_singleton, putU64LE_append, ByteArray.empty_append,
      ByteArray.append_assoc]
  | inj side a iha =>
    cases side
    · change putVal (pre.push 2) a = pre ++ putVal (ByteArray.empty.push 2) a
      rw [iha, iha, empty_push_eq, push_eq_append_singleton, ByteArray.append_assoc]
    · change putVal (pre.push 3) a = pre ++ putVal (ByteArray.empty.push 3) a
      rw [iha, iha, empty_push_eq, push_eq_append_singleton, ByteArray.append_assoc]
  | tup a c iha ihc =>
    change putVal (putVal (pre.push 4) a) c = pre ++ putVal (putVal (ByteArray.empty.push 4) a) c
    rw [ihc, iha, ihc (putVal (ByteArray.empty.push 4) a), iha (ByteArray.empty.push 4),
      empty_push_eq, push_eq_append_singleton]
    simp only [ByteArray.append_assoc]

private theorem getU64LE?_frame (pre post : ByteArray) (n : UInt64) :
    getU64LE? (pre ++ u64ToBytesLE n ++ post) pre.size = some (n, pre.size + 8) := by
  unfold getU64LE?
  have hsize : (pre ++ u64ToBytesLE n ++ post).size = pre.size + 8 + post.size := by
    simp [ByteArray.size_append, u64ToBytesLE_size]
  have hle : pre.size + 8 ≤ (pre ++ u64ToBytesLE n ++ post).size := by omega
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  have idx_eq : ∀ (k : Nat) (hk : k < 8),
      (pre ++ u64ToBytesLE n ++ post)[pre.size + k]'(by omega) =
        (u64ToBytesLE n)[k]'(by rw [u64ToBytesLE_size]; exact hk) := by
    intro k hk
    rw [byteArray_getElem_append_left (pre ++ u64ToBytesLE n) post (pre.size + k)
      (by simp [ByteArray.size_append, u64ToBytesLE_size]; omega)]
    exact byteArray_getElem_append_right pre (u64ToBytesLE n) k (by rw [u64ToBytesLE_size]; exact hk)
  have h0 := idx_eq 0 (by omega)
  have h1 := idx_eq 1 (by omega)
  have h2 := idx_eq 2 (by omega)
  have h3 := idx_eq 3 (by omega)
  have h4 := idx_eq 4 (by omega)
  have h5 := idx_eq 5 (by omega)
  have h6 := idx_eq 6 (by omega)
  have h7 := idx_eq 7 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7, ofLE64_u64ToBytesLE]

private theorem tag_size (t : UInt8) : (⟨#[t]⟩ : ByteArray).size = 1 := rfl

private theorem tag_at (pre rest : ByteArray) (t : UInt8) :
    (pre ++ ⟨#[t]⟩ ++ rest)[pre.size]'(by
      simp [ByteArray.size_append, tag_size]; omega) = t := by
  have hleft : pre.size < (pre ++ ⟨#[t]⟩).size := by simp [ByteArray.size_append, tag_size]
  rw [ByteArray.getElem_append_left hleft, ByteArray.getElem_append_right (Nat.le_refl _)]
  simp
  rfl

theorem getVal?_encodeVal (v : NanoBend.Val) :
    ∀ (fuel : Nat) (pre post : ByteArray),
      valNodeCount v ≤ fuel →
      getVal? fuel (pre ++ encodeVal v ++ post) pre.size =
        some (v, pre.size + (encodeVal v).size) := by
  induction v with
  | one =>
    intro fuel pre post hle
    cases fuel with
    | zero => simp [valNodeCount] at hle
    | succ f =>
      have henc : encodeVal .one = ⟨#[0]⟩ := empty_push_eq 0
      rw [henc, tag_size]
      unfold getVal?
      have hlt : pre.size < (pre ++ ⟨#[0]⟩ ++ post).size := by
        simp [ByteArray.size_append, tag_size]; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt), tag_at]
      rfl
  | num n =>
    intro fuel pre post hle
    cases fuel with
    | zero => simp [valNodeCount] at hle
    | succ f =>
      have henc : encodeVal (.num n) = ⟨#[1]⟩ ++ u64ToBytesLE n := by
        unfold encodeVal putVal
        rw [empty_push_eq, putU64LE_append]
      have hsz : (encodeVal (.num n)).size = 9 := by
        rw [henc]; simp [ByteArray.size_append, tag_size, u64ToBytesLE_size]
      rw [hsz, henc]
      have hassoc : pre ++ (⟨#[1]⟩ ++ u64ToBytesLE n) ++ post =
          pre ++ ⟨#[1]⟩ ++ (u64ToBytesLE n ++ post) := by simp [ByteArray.append_assoc]
      unfold getVal?
      have hlt : pre.size < (pre ++ (⟨#[1]⟩ ++ u64ToBytesLE n) ++ post).size := by
        rw [hassoc]; simp [ByteArray.size_append, tag_size]; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have htag : (pre ++ (⟨#[1]⟩ ++ u64ToBytesLE n) ++ post)[pre.size]'hlt = 1 := by
        simpa [hassoc] using tag_at pre (u64ToBytesLE n ++ post) 1
      rw [htag]
      have hassoc2 : pre ++ (⟨#[1]⟩ ++ u64ToBytesLE n) ++ post =
          (pre ++ ⟨#[1]⟩) ++ u64ToBytesLE n ++ post := by simp [ByteArray.append_assoc]
      have hp1 : (pre ++ ⟨#[1]⟩).size = pre.size + 1 := by simp [ByteArray.size_append, tag_size]
      rw [hassoc2, ← hp1, getU64LE?_frame, hp1]
      dsimp [bind, Option.bind]
      simp [Nat.add_assoc]
  | inj side a iha =>
    intro fuel pre post hle
    cases fuel with
    | zero => simp [valNodeCount] at hle
    | succ f =>
      have hfa : valNodeCount a ≤ f := by simp [valNodeCount] at hle; omega
      cases side
      · have henc : encodeVal (.inj false a) = ⟨#[2]⟩ ++ encodeVal a := by
          change putVal (ByteArray.empty.push 2) a = ⟨#[2]⟩ ++ encodeVal a
          rw [empty_push_eq, putVal_append]
        have hsz : (encodeVal (.inj false a)).size = 1 + (encodeVal a).size := by
          rw [henc]; simp [ByteArray.size_append, tag_size]
        rw [hsz, henc]
        unfold getVal?
        have hlt : pre.size < (pre ++ (⟨#[2]⟩ ++ encodeVal a) ++ post).size := by
          simp [ByteArray.size_append, tag_size]; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have htag : (pre ++ (⟨#[2]⟩ ++ encodeVal a) ++ post)[pre.size]'hlt = 2 := by
          have ha2 : pre ++ (⟨#[2]⟩ ++ encodeVal a) ++ post = pre ++ ⟨#[2]⟩ ++ (encodeVal a ++ post) := by
            simp [ByteArray.append_assoc]
          simpa [ha2] using tag_at pre (encodeVal a ++ post) 2
        rw [htag]
        have hassoc2 : pre ++ (⟨#[2]⟩ ++ encodeVal a) ++ post = (pre ++ ⟨#[2]⟩) ++ encodeVal a ++ post := by
          simp [ByteArray.append_assoc]
        have hp1 : (pre ++ ⟨#[2]⟩).size = pre.size + 1 := by simp [ByteArray.size_append, tag_size]
        rw [hassoc2, ← hp1, iha f (pre ++ ⟨#[2]⟩) post hfa, hp1]
        dsimp [bind, Option.bind]
        simp [Nat.add_assoc]
      · have henc : encodeVal (.inj true a) = ⟨#[3]⟩ ++ encodeVal a := by
          change putVal (ByteArray.empty.push 3) a = ⟨#[3]⟩ ++ encodeVal a
          rw [empty_push_eq, putVal_append]
        have hsz : (encodeVal (.inj true a)).size = 1 + (encodeVal a).size := by
          rw [henc]; simp [ByteArray.size_append, tag_size]
        rw [hsz, henc]
        unfold getVal?
        have hlt : pre.size < (pre ++ (⟨#[3]⟩ ++ encodeVal a) ++ post).size := by
          simp [ByteArray.size_append, tag_size]; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have htag : (pre ++ (⟨#[3]⟩ ++ encodeVal a) ++ post)[pre.size]'hlt = 3 := by
          have ha2 : pre ++ (⟨#[3]⟩ ++ encodeVal a) ++ post = pre ++ ⟨#[3]⟩ ++ (encodeVal a ++ post) := by
            simp [ByteArray.append_assoc]
          simpa [ha2] using tag_at pre (encodeVal a ++ post) 3
        rw [htag]
        have hassoc2 : pre ++ (⟨#[3]⟩ ++ encodeVal a) ++ post = (pre ++ ⟨#[3]⟩) ++ encodeVal a ++ post := by
          simp [ByteArray.append_assoc]
        have hp1 : (pre ++ ⟨#[3]⟩).size = pre.size + 1 := by simp [ByteArray.size_append, tag_size]
        rw [hassoc2, ← hp1, iha f (pre ++ ⟨#[3]⟩) post hfa, hp1]
        dsimp [bind, Option.bind]
        simp [Nat.add_assoc]
  | tup a c iha ihc =>
    intro fuel pre post hle
    cases fuel with
    | zero => simp [valNodeCount] at hle
    | succ f =>
      have hfa : valNodeCount a ≤ f := by simp [valNodeCount] at hle; omega
      have hfc : valNodeCount c ≤ f := by simp [valNodeCount] at hle; omega
      have henc : encodeVal (.tup a c) = ⟨#[4]⟩ ++ encodeVal a ++ encodeVal c := by
        unfold encodeVal
        calc putVal (putVal (ByteArray.empty.push 4) a) c
            = putVal (putVal ⟨#[4]⟩ a) c := by rw [empty_push_eq]
          _ = putVal ⟨#[4]⟩ a ++ encodeVal c := putVal_append _ c
          _ = ⟨#[4]⟩ ++ encodeVal a ++ encodeVal c := by rw [putVal_append ⟨#[4]⟩ a]
      have hsz : (encodeVal (.tup a c)).size = 1 + (encodeVal a).size + (encodeVal c).size := by
        rw [henc]; simp [ByteArray.size_append, tag_size]
      rw [hsz, henc]
      unfold getVal?
      have hlt : pre.size < (pre ++ (⟨#[4]⟩ ++ encodeVal a ++ encodeVal c) ++ post).size := by
        simp [ByteArray.size_append, tag_size]; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have htag : (pre ++ (⟨#[4]⟩ ++ encodeVal a ++ encodeVal c) ++ post)[pre.size]'hlt = 4 := by
        have ha2 : pre ++ (⟨#[4]⟩ ++ encodeVal a ++ encodeVal c) ++ post =
            pre ++ ⟨#[4]⟩ ++ (encodeVal a ++ encodeVal c ++ post) := by
          simp [ByteArray.append_assoc]
        simpa [ha2] using tag_at pre (encodeVal a ++ encodeVal c ++ post) 4
      rw [htag]
      have ha1 : pre ++ (⟨#[4]⟩ ++ encodeVal a ++ encodeVal c) ++ post =
          (pre ++ ⟨#[4]⟩) ++ encodeVal a ++ (encodeVal c ++ post) := by
        simp [ByteArray.append_assoc]
      have hp1 : (pre ++ ⟨#[4]⟩).size = pre.size + 1 := by simp [ByteArray.size_append, tag_size]
      rw [ha1, ← hp1, iha f (pre ++ ⟨#[4]⟩) (encodeVal c ++ post) hfa]
      dsimp [bind, Option.bind]
      have ha2 : (pre ++ ⟨#[4]⟩) ++ encodeVal a ++ (encodeVal c ++ post) =
          (pre ++ ⟨#[4]⟩ ++ encodeVal a) ++ encodeVal c ++ post := by
        simp [ByteArray.append_assoc]
      have hp2 : (pre ++ ⟨#[4]⟩ ++ encodeVal a).size = (pre ++ ⟨#[4]⟩).size + (encodeVal a).size := by
        simp [ByteArray.size_append]
      rw [ha2, ← hp2, ihc f (pre ++ ⟨#[4]⟩ ++ encodeVal a) post hfc, hp2, hp1]
      dsimp [bind, Option.bind]
      simp [Nat.add_assoc]

theorem encodeVal_inj {a b : NanoBend.Val} (h : encodeVal a = encodeVal b) : a = b := by
  let fuel := valNodeCount a + valNodeCount b
  have ha := getVal?_encodeVal a fuel ByteArray.empty ByteArray.empty (by omega)
  have hb := getVal?_encodeVal b fuel ByteArray.empty ByteArray.empty (by omega)
  rw [h] at ha
  have heq := ha.symm.trans hb
  injection heq with hp
  injection hp

end Kindliad.State
