import Kindliad.Bytes
import Kindliad.NanoBend.Syntax
import Kindliad.State.Value
import Kindliad.State.Trie

/-!
# State Entries, Append-Only Book, `defnCells`, and Transitive `reach` Pricing

- `Entry`: `account`, `contract`, and `busy` (`clang/state.c:34-43`, `SPEC.md` §5 & §8), with
  injective byte serialization (`ValHash Entry`) for canonical `Trie Entry` commitments.
- `Book`: Append-only global definition table starting with Genesis `@0 Hash`, `@1 Data`, `@2 Actn`
  (`clang/vm.c:24-27`, `SPEC.md` §5), checkpoint/rollback (`BookMark`), `defnCells` (`SPEC.md` §8),
  and once-per-transaction transitive file `reach` pricing (`2^12 + 2^6 * bytes`, `SPEC.md` §6).
-/

namespace Kindliad.State

/-! ## State Entry & `ValHash Entry` -/

/-- Entry stored at a 32-byte `Hash` address in the state map (`SPEC.md` §5, `clang/state.c`). -/
inductive Entry where
  | account (key : Hash) (coin : UInt64)
  | contract (coin : UInt64) (main : Nat) (stat : NanoBend.Val)
  | busy
  deriving DecidableEq, Repr, Inhabited

namespace Entry

/-- Coin balance held directly in an `Entry` (`0` while transiently marked `busy`). -/
def coinVal : Entry → Nat
  | .account _ c => c.toNat
  | .contract c _ _ => c.toNat
  | .busy => 0

/-- Body cells of an `Entry` (`SPEC.md` §5: `4` for an account, `2 + cells stat` for a contract). -/
def bodyCells : Entry → Nat
  | .account _ _ => 4
  | .contract _ _ stat => 2 + cells stat
  | .busy => 0

end Entry

/-- Total tree-size of a state map in 16-byte cells (`SPEC.md` §5):
`sum over entries of (4 + body) + 2 * (entries - 1)` (`0` when empty). -/
def stateCells (m : Trie Entry) : Nat :=
  if m.entries = 0 then 0
  else m.sumBy (fun e => 4 + e.bodyCells) + 2 * (m.entries - 1)

/-- Run-arena pair cells allocated by `entry_val` (`clang/state.c:69-85`, `state.rs:181-200`):
`4` for `.account` (`3` in `hash_val` + `1` outer pair), `2` for `.contract`, `0` for `.busy`. -/
def entryAllocCells : Entry → Nat
  | .account _ _ => 4
  | .contract _ _ _ => 2
  | .busy => 0

/-- Total run-arena pair cells allocated by `state_set` / `state_put` (`state.rs:317-351`). -/
def statePutCells (m : Trie Entry) (addr : Hash) (e : Entry) : Nat :=
  entryAllocCells e + m.mapSetCells addr

/-- Compact self-delimiting base-128 `ByteArray` encoding of `Nat` (`O(log n)` bytes). -/
def encodeNat : Nat → ByteArray
  | 0 => ⟨#[0]⟩
  | n + 1 =>
    let m := n + 1
    ⟨#[(m % 128 + 128).toUInt8]⟩ ++ encodeNat (m / 128)
termination_by n => n

def getNat? : Nat → ByteArray → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, b, off =>
    if h : off < b.size then
      let c := b[off]
      if c == 0 then
        some (0, off + 1)
      else if c.toNat ≥ 128 then do
        let (hi, off') ← getNat? fuel b (off + 1)
        some ((c.toNat - 128) + 128 * hi, off')
      else none
    else none

private theorem one_byte_size (t : UInt8) : (⟨#[t]⟩ : ByteArray).size = 1 := rfl

private theorem one_byte_at (pre post : ByteArray) (t : UInt8) :
    (pre ++ ⟨#[t]⟩ ++ post)[pre.size]'(by
      simp [ByteArray.size_append, one_byte_size]; omega) = t := by
  have hleft : pre.size < (pre ++ ⟨#[t]⟩).size := by simp [ByteArray.size_append, one_byte_size]
  rw [ByteArray.getElem_append_left hleft, ByteArray.getElem_append_right (Nat.le_refl _)]
  simp
  rfl

theorem getNat?_encodeNat (n : Nat) :
    ∀ (fuel : Nat) (pre post : ByteArray),
      n + 1 ≤ fuel →
      getNat? fuel (pre ++ encodeNat n ++ post) pre.size =
        some (n, pre.size + (encodeNat n).size) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel pre post hle
    cases fuel with
    | zero => omega
    | succ f =>
      cases n with
      | zero =>
        have henc : encodeNat 0 = ⟨#[0]⟩ := by unfold encodeNat; rfl
        rw [henc, one_byte_size]
        unfold getNat?
        have hlt : pre.size < (pre ++ ⟨#[0]⟩ ++ post).size := by
          simp [ByteArray.size_append, one_byte_size]; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt), one_byte_at]
        rfl
      | succ k =>
        let m := k + 1
        have hm_div : m / 128 < m := Nat.div_lt_self (by omega) (by decide)
        have hf : m / 128 + 1 ≤ f := by omega
        let b : UInt8 := (m % 128 + 128).toUInt8
        have hb_nat : b.toNat = m % 128 + 128 := by
          simp [b, UInt8.toNat_ofNat']; omega
        have hb0 : (b == 0) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro h0
          have := congrArg UInt8.toNat h0
          have h0n : (0 : UInt8).toNat = 0 := rfl
          rw [hb_nat, h0n] at this; omega
        have hb_ge : b.toNat ≥ 128 := by rw [hb_nat]; omega
        have henc : encodeNat (k + 1) = ⟨#[b]⟩ ++ encodeNat (m / 128) := by
          rw [encodeNat]
        have hsz : (encodeNat (k + 1)).size = 1 + (encodeNat (m / 128)).size := by
          rw [henc]; simp [ByteArray.size_append, one_byte_size]
        rw [hsz, henc]
        unfold getNat?
        have hlt : pre.size < (pre ++ (⟨#[b]⟩ ++ encodeNat (m / 128)) ++ post).size := by
          simp [ByteArray.size_append, one_byte_size]; omega
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have htag : (pre ++ (⟨#[b]⟩ ++ encodeNat (m / 128)) ++ post)[pre.size]'hlt = b := by
          have ha : pre ++ (⟨#[b]⟩ ++ encodeNat (m / 128)) ++ post =
              pre ++ ⟨#[b]⟩ ++ (encodeNat (m / 128) ++ post) := by simp [ByteArray.append_assoc]
          simpa [ha] using one_byte_at pre (encodeNat (m / 128) ++ post) b
        rw [htag]
        dsimp only
        rw [hb0]
        simp only [Bool.false_eq_true, ↓reduceIte, hb_ge]
        have ha2 : pre ++ (⟨#[b]⟩ ++ encodeNat (m / 128)) ++ post =
            (pre ++ ⟨#[b]⟩) ++ encodeNat (m / 128) ++ post := by simp [ByteArray.append_assoc]
        have hp1 : (pre ++ ⟨#[b]⟩).size = pre.size + 1 := by simp [ByteArray.size_append, one_byte_size]
        rw [ha2, ← hp1, ih (m / 128) hm_div f (pre ++ ⟨#[b]⟩) post hf, hp1]
        dsimp [bind, Option.bind]
        simp only [hb_nat, Option.some.injEq, Prod.mk.injEq]
        omega

def encodeEntry : Entry → ByteArray
  | .account key coin =>
    ⟨#[0]⟩ ++ key.bytes ++ u64ToBytesLE coin
  | .contract coin main stat =>
    ⟨#[1]⟩ ++ u64ToBytesLE coin ++ encodeNat main ++ encodeVal stat
  | .busy => ⟨#[2]⟩

private theorem u64ToBytesLE_inj_ba {a b : UInt64}
    (h : u64ToBytesLE a = u64ToBytesLE b) : a = b := by
  have h1 := getU64LE?_u64ToBytesLE a
  have h2 := getU64LE?_u64ToBytesLE b
  rw [h] at h1
  have := h1.symm.trans h2
  injection this with hp
  injection hp

private theorem byteArray_ext_bk {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

private theorem byteArray_extract_slice (pre mid post : ByteArray) :
    (pre ++ mid ++ post).extract pre.size (pre.size + mid.size) = mid := by
  apply byteArray_ext_bk (by simp [ByteArray.size_extract, ByteArray.size_append])
  intro i hi1 hi2
  rw [ByteArray.getElem_extract]
  have hleft : pre.size + i < (pre ++ mid).size := by simp [ByteArray.size_append]; omega
  rw [ByteArray.getElem_append_left hleft, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  congr 1; omega

private theorem byteArray_cancel_left {pre a b : ByteArray}
    (h : pre ++ a = pre ++ b) : a = b := by
  have h1 := byteArray_extract_slice pre a ByteArray.empty
  have h2 := byteArray_extract_slice pre b ByteArray.empty
  have hsz : a.size = b.size := by
    have := congrArg ByteArray.size h
    simp [ByteArray.size_append] at this
    exact this
  simp only [ByteArray.append_empty] at h1 h2
  calc a = (pre ++ a).extract pre.size (pre.size + a.size) := h1.symm
    _ = (pre ++ b).extract pre.size (pre.size + b.size) := by rw [h, hsz]
    _ = b := h2

private def entryTag : Entry → UInt8
  | .account _ _ => 0
  | .contract _ _ _ => 1
  | .busy => 2

private theorem encodeEntry_tag (e : Entry) :
    (encodeEntry e)[0]? = some (entryTag e) := by
  have hpos : 0 < (encodeEntry e).size := by
    cases e <;> simp [encodeEntry, ByteArray.size_append, one_byte_size, u64ToBytesLE_size] <;> omega
  rw [getElem?_pos (encodeEntry e) 0 hpos]
  congr 1
  cases e with
  | account key coin =>
    have ha : encodeEntry (.account key coin) =
        ByteArray.empty ++ ⟨#[0]⟩ ++ (key.bytes ++ u64ToBytesLE coin) := by
      simp [encodeEntry, ByteArray.empty_append, ByteArray.append_assoc]
    simpa [ha, entryTag] using one_byte_at ByteArray.empty (key.bytes ++ u64ToBytesLE coin) 0
  | contract coin main stat =>
    have ha : encodeEntry (.contract coin main stat) =
        ByteArray.empty ++ ⟨#[1]⟩ ++ (u64ToBytesLE coin ++ encodeNat main ++ encodeVal stat) := by
      simp [encodeEntry, ByteArray.empty_append, ByteArray.append_assoc]
    simpa [ha, entryTag] using one_byte_at ByteArray.empty (u64ToBytesLE coin ++ encodeNat main ++ encodeVal stat) 1
  | busy => rfl

theorem encodeEntry_inj {e1 e2 : Entry} (h : encodeEntry e1 = encodeEntry e2) : e1 = e2 := by
  have htag : entryTag e1 = entryTag e2 := by
    have t1 := encodeEntry_tag e1
    have t2 := encodeEntry_tag e2
    rw [h] at t1
    have := t1.symm.trans t2
    injection this
  cases e1 <;> cases e2
  · rename_i k1 c1 k2 c2
    have hrest : k1.bytes ++ u64ToBytesLE c1 = k2.bytes ++ u64ToBytesLE c2 := by
      apply byteArray_cancel_left (pre := ⟨#[0]⟩)
      simpa [encodeEntry, ByteArray.append_assoc] using h
    have hk : k1.bytes = k2.bytes := by
      have s1 := byteArray_extract_slice ByteArray.empty k1.bytes (u64ToBytesLE c1)
      have s2 := byteArray_extract_slice ByteArray.empty k2.bytes (u64ToBytesLE c2)
      simp only [ByteArray.empty_append, show ByteArray.empty.size = 0 from rfl, Nat.zero_add,
        k1.size_eq, k2.size_eq] at s1 s2
      calc k1.bytes = (k1.bytes ++ u64ToBytesLE c1).extract 0 32 := s1.symm
        _ = (k2.bytes ++ u64ToBytesLE c2).extract 0 32 := by rw [hrest]
        _ = k2.bytes := s2
    have hk_eq : k1 = k2 := Hash.ext hk
    subst hk_eq
    have hc := u64ToBytesLE_inj_ba (byteArray_cancel_left hrest)
    subst hc; rfl
  · cases htag
  · cases htag
  · cases htag
  · rename_i c1 m1 s1 c2 m2 s2
    have hrest : u64ToBytesLE c1 ++ (encodeNat m1 ++ encodeVal s1) =
        u64ToBytesLE c2 ++ (encodeNat m2 ++ encodeVal s2) := by
      apply byteArray_cancel_left (pre := ⟨#[1]⟩)
      simpa [encodeEntry, ByteArray.append_assoc] using h
    have hc_bytes : u64ToBytesLE c1 = u64ToBytesLE c2 := by
      have x1 := byteArray_extract_slice ByteArray.empty (u64ToBytesLE c1) (encodeNat m1 ++ encodeVal s1)
      have x2 := byteArray_extract_slice ByteArray.empty (u64ToBytesLE c2) (encodeNat m2 ++ encodeVal s2)
      simp only [ByteArray.empty_append, show ByteArray.empty.size = 0 from rfl, Nat.zero_add,
        u64ToBytesLE_size] at x1 x2
      calc u64ToBytesLE c1 = (u64ToBytesLE c1 ++ (encodeNat m1 ++ encodeVal s1)).extract 0 8 := x1.symm
        _ = (u64ToBytesLE c2 ++ (encodeNat m2 ++ encodeVal s2)).extract 0 8 := by rw [hrest]
        _ = u64ToBytesLE c2 := x2
    have hc : c1 = c2 := u64ToBytesLE_inj_ba hc_bytes
    subst hc
    have hms := byteArray_cancel_left hrest
    let fuel := m1 + m2 + 2
    have hm1 := getNat?_encodeNat m1 fuel ByteArray.empty (encodeVal s1) (by omega)
    have hm2 := getNat?_encodeNat m2 fuel ByteArray.empty (encodeVal s2) (by omega)
    simp only [ByteArray.empty_append, show ByteArray.empty.size = 0 from rfl, Nat.zero_add] at hm1 hm2
    rw [hms] at hm1
    have hmeq := hm1.symm.trans hm2
    injection hmeq with hp
    injection hp with hm _
    subst hm
    have hs := encodeVal_inj (byteArray_cancel_left hms)
    subst hs; rfl
  · cases htag
  · cases htag
  · cases htag
  · rfl

instance : ValHash Entry where
  encode := encodeEntry
  encode_inj := encodeEntry_inj

/-! ## Append-Only `Book`, Genesis Types, `defnCells`, and Transitive `reach` Pricing -/

/-- Well-known Genesis Book indices (`SPEC.md` §5, `clang/vm.c:24-27`). -/
abbrev bookIdxHash : Nat := 0
abbrev bookIdxData : Nat := 1
abbrev bookIdxActn : Nat := 2

/-- `@0 Hash = U64 & U64 & U64 & U64`. -/
def genesisHashTy : NanoBend.Ty :=
  .and .u64 (.and .u64 (.and .u64 .u64))

/-- `@1 Data = μX. ⊤ | U64 & X` (`X` is `@1` itself). -/
def genesisDataTy : NanoBend.Ty :=
  .sum .top (.and .u64 (.ref bookIdxData))

/-- `@2 Actn = Data | (U64 & U64 & U64 & Data) | (Hash & U64 & Data) | Data`. -/
def genesisActnTy : NanoBend.Ty :=
  .sum (.ref bookIdxData)
    (.sum (.and .u64 (.and .u64 (.and .u64 (.ref bookIdxData))))
      (.sum (.and (.ref bookIdxHash) (.and .u64 (.ref bookIdxData)))
        (.ref bookIdxData)))

/-- A single entry in the append-only global `Book` (`SPEC.md` §5 & §6). -/
inductive BookEntry where
  /-- Nominal type alias kept in the Book (`@N`), storing its resolved type reference (into
  `Book.tyPool`, sharing the canonical `TypeId` on re-aliases `H = @0` / `T = S`) and owning file. -/
  | ty (aliasTy : NanoBend.Ty) (fileIdx : Nat)
  /-- Function or constant kept in the Book (`@N`), with its checked `Def` and owning file index. -/
  | fn (def_ : NanoBend.Def) (fileIdx : Nat)
  deriving Repr, Inhabited

/-- Metadata of a file kept in the `Book` (`clang/nanobend.c:4097-4105`, `SPEC.md` §6 "Files"). -/
structure BookFile where
  /-- Length of the file's source bytes (strictly below `2^16`). -/
  byteLen : Nat
  /-- First `Book` entry index added by this file. -/
  firstEntry : Nat
  /-- Number of `Book` entries added by this file (`> 0` for kept files). -/
  entryCount : Nat
  /-- First `tyPool` slot index allocated by this file. -/
  firstTySlot : Nat
  /-- Number of `tyPool` slots allocated by this file. -/
  tySlotCount : Nat
  /-- Count of `⊤`, `⊥`, `μ`, `&`, `|` type formers written in the file (`defn_cells`). -/
  typeMarks : Nat
  /-- Book entry indices `@N` named in terms across this file's definitions (for transitive `reach`). -/
  termBookDeps : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Append-only global `Book` (`SPEC.md` §5 & §6, `TYPES[]` + `BOOK[]` in `clang/nanobend.c`). -/
structure Book where
  entries : Array BookEntry
  tyPool  : NanoBend.TyTable
  files   : Array BookFile
  deriving Repr, Inhabited

/-- Checkpoint mark for atomic `Book` rollback when a transaction's Step 2 fails (`vm_undo`). -/
structure BookMark where
  entryLen   : Nat
  tyPoolSize : Nat
  fileLen    : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Book

/-- Genesis `Book` before block 0 (`SPEC.md` §5 L128-132, `clang/vm.c:24-27`):
holds `@0 Hash`, `@1 Data`, `@2 Actn` and no executable code. -/
def genesis : Book where
  entries := #[
    .ty (.ref 0) 0,
    .ty (.ref 1) 0,
    .ty (.ref 2) 0
  ]
  tyPool := #[
    .bookDef 0 genesisHashTy,
    .bookDef 1 genesisDataTy,
    .bookDef 2 genesisActnTy
  ]
  files := #[
    { byteLen := 0
      firstEntry := 0
      entryCount := 3
      firstTySlot := 0
      tySlotCount := 3
      typeMarks := 13
      termBookDeps := [] }
  ]

def size (b : Book) : Nat := b.entries.size

/-- Whether `b` holds the three Genesis nominal types `@0 Hash`, `@1 Data`, `@2 Actn` (`SPEC.md` §5). -/
def HasGenesis (b : Book) : Prop :=
  b.entries[0]? = some (.ty (.ref 0) 0) ∧
  b.entries[1]? = some (.ty (.ref 1) 0) ∧
  b.entries[2]? = some (.ty (.ref 2) 0) ∧
  b.tyPool[0]? = some (.bookDef 0 genesisHashTy) ∧
  b.tyPool[1]? = some (.bookDef 1 genesisDataTy) ∧
  b.tyPool[2]? = some (.bookDef 2 genesisActnTy)

theorem HasGenesis.genesis : HasGenesis Book.genesis :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem HasGenesis.size_ge_three {b : Book} (h : HasGenesis b) : 3 ≤ b.entries.size := by
  obtain ⟨_, _, h2, _, _, _⟩ := h
  obtain ⟨h2lt, _⟩ := Array.getElem?_eq_some_iff.mp h2
  omega

theorem HasGenesis.tyPool_size_ge_three {b : Book} (h : HasGenesis b) : 3 ≤ b.tyPool.size := by
  obtain ⟨_, _, _, _, _, ht2⟩ := h
  obtain ⟨h2lt, _⟩ := Array.getElem?_eq_some_iff.mp ht2
  omega

def mark (b : Book) : BookMark :=
  ⟨b.entries.size, b.tyPool.size, b.files.size⟩

/-- Roll `b` back to a saved `BookMark` (`vm_undo` in `clang/vm.c:66-70`). -/
def rollback (b : Book) (m : BookMark) : Book where
  entries := b.entries.extract 0 m.entryLen
  tyPool  := b.tyPool.extract 0 m.tyPoolSize
  files   := b.files.extract 0 m.fileLen

/-- Append a newly loaded file's entries and sealed `tyPool` slots to `b`. Per `SPEC.md` §8 L440
("A file that adds no entry is not kept"), an empty list of entries leaves `b` unchanged. -/
def appendFile (b : Book) (byteLen typeMarks : Nat) (termBookDeps : List Nat)
    (newPoolEntries : Array NanoBend.TyDef)
    (newEntries : List (Sum NanoBend.Ty NanoBend.Def)) : Book :=
  if newEntries.isEmpty then
    b
  else
    let fIdx := b.files.size
    let first := b.entries.size
    let firstTy := b.tyPool.size
    let mapped := newEntries.map fun
      | .inl aliasTy => BookEntry.ty aliasTy fIdx
      | .inr d => BookEntry.fn d fIdx
    let f : BookFile := {
      byteLen := byteLen
      firstEntry := first
      entryCount := newEntries.length
      firstTySlot := firstTy
      tySlotCount := newPoolEntries.size
      typeMarks := typeMarks
      termBookDeps := termBookDeps
    }
    { entries := b.entries ++ mapped.toArray
      tyPool := b.tyPool ++ newPoolEntries
      files := b.files.push f }

theorem HasGenesis.appendFile {b : Book} (h : HasGenesis b)
    (byteLen typeMarks : Nat) (deps : List Nat)
    (newPoolEntries : Array NanoBend.TyDef)
    (newEntries : List (Sum NanoBend.Ty NanoBend.Def)) :
    HasGenesis (b.appendFile byteLen typeMarks deps newPoolEntries newEntries) := by
  unfold Book.appendFile
  split
  · exact h
  · have hsz := h.size_ge_three
    have htsz := h.tyPool_size_ge_three
    obtain ⟨h0, h1, h2, ht0, ht1, ht2⟩ := h
    dsimp only [HasGenesis]
    rw [Array.getElem?_append_left (by omega),
        Array.getElem?_append_left (by omega),
        Array.getElem?_append_left (by omega),
        Array.getElem?_append_left (by omega),
        Array.getElem?_append_left (by omega),
        Array.getElem?_append_left (by omega)]
    exact ⟨h0, h1, h2, ht0, ht1, ht2⟩

@[simp] theorem rollback_mark (b : Book) : b.rollback b.mark = b := by
  cases b with
  | mk entries tyPool files =>
    simp [rollback, mark]

theorem rollback_appendFile (b : Book) (byteLen typeMarks : Nat) (deps : List Nat)
    (newPoolEntries : Array NanoBend.TyDef)
    (newEntries : List (Sum NanoBend.Ty NanoBend.Def)) :
    (b.appendFile byteLen typeMarks deps newPoolEntries newEntries).rollback b.mark = b := by
  unfold appendFile
  split
  · exact rollback_mark b
  · cases b with
    | mk entries tyPool files =>
      simp only [rollback, mark, Book.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · apply Array.ext
        · simp
        · intro i hi1 hi2
          simp only [Array.getElem_extract, Nat.zero_add]
          exact Array.getElem_append_left hi2
      · apply Array.ext
        · simp
        · intro i hi1 hi2
          simp only [Array.getElem_extract, Nat.zero_add]
          exact Array.getElem_append_left hi2
      · apply Array.ext
        · simp
        · intro i hi1 hi2
          simp only [Array.getElem_extract, Nat.zero_add]
          exact Array.getElem_push_lt hi2

/-! ### `defnCells` and Transitive `reach` Work Pricing (`SPEC.md` §2, §6, §8) -/

/-- Work constants for `reach` (`SPEC.md` §2, `clang/nanobend.c:4205-4206`). -/
abbrev reachBaseWork : Nat := 2 ^ 12
abbrev reachByteWork : Nat := 2 ^ 6

/-- Cells of state size paid by `Defn(code)` (`SPEC.md` §8 L437-440, `clang/vm.c:80-84`):
- `1` cell per `2` `U64` numbers of code, rounded up: `(numU64s + 1) / 2`
- `2` cells per entry added
- `1` cell per `⊤`, `⊥`, `μ`, `&`, `|` type mark written (when at least one entry is added;
  a file that adds no entry is not kept and pays for its numbers alone). -/
def defnCells (numU64s entriesAdded typeMarks : Nat) : Nat :=
  if entriesAdded = 0 then
    (numU64s + 1) / 2
  else
    (numU64s + 1) / 2 + 2 * entriesAdded + typeMarks

/-- `SPEC.md` §8 L439 sanity check: `T = ⊤ | ⊤;` is 2 numbers, 1 entry, 3 type marks = 6 cells. -/
example : defnCells 2 1 3 = 6 := by decide

/-- Work cost of reaching a single `BookFile` for the first time in a transaction (`SPEC.md` §6):
`2^12 + 2^6 * byteLen` (`0` for the Genesis type-only file 0, which has no code). -/
def fileReachWork (fileIdx : Nat) (f : BookFile) : Nat :=
  if fileIdx = 0 then 0 else reachBaseWork + reachByteWork * f.byteLen

/-- Find the `fileIdx` owning Book entry `entryIdx`, if `entryIdx` is a function/constant (`fn`).
(`SPEC.md` §6 L343: "an `@N` written in a term: a type's `@N` reaches nothing".) -/
def entryCodeFile? (b : Book) (entryIdx : Nat) : Option Nat :=
  match b.entries[entryIdx]? with
  | some (.fn _ fIdx) => some fIdx
  | _ => none

/-- Compute transitive file `reach` from root Book entry indices `rootEntries`, given the list
`alreadyReached` of file indices already paid for earlier in the current transaction.
Returns `(totalNewWork, updatedReachedFiles)` (`SPEC.md` §6 L341-350). -/
def reachEntries (b : Book) (alreadyReached : List Nat) (rootEntries : List Nat) :
    Nat × List Nat :=
  let initQueue := rootEntries.filterMap b.entryCodeFile?
  let rec loop (fuel : Nat) (queue : List Nat) (reached : List Nat) (accWork : Nat) :
      Nat × List Nat :=
    match fuel, queue with
    | 0, _ => (accWork, reached)
    | _, [] => (accWork, reached)
    | fuel + 1, fIdx :: rest =>
      if fIdx ∈ reached then
        loop fuel rest reached accWork
      else
        match b.files[fIdx]? with
        | none => loop fuel rest reached accWork
        | some f =>
          let w := fileReachWork fIdx f
          let subFiles := f.termBookDeps.filterMap b.entryCodeFile?
          loop fuel (subFiles ++ rest) (fIdx :: reached) (accWork + w)
  -- Each distinct `fIdx < b.files.size` enters `reached` at most once; adding the sum of
  -- `termBookDeps.length` across all files bounds total queue pops unconditionally even if
  -- a `BookFile` carries un-deduplicated `termBookDeps`.
  let depsSum := b.files.foldl (fun acc f => acc + f.termBookDeps.length) 0
  let maxQueueBound := b.files.size * (b.entries.size + 1) + depsSum + initQueue.length + 1
  loop maxQueueBound initQueue alreadyReached 0

@[simp] theorem reachEntries_nil (b : Book) (reached : List Nat) :
    reachEntries b reached [] = (0, reached) := by
  unfold reachEntries
  simp only [List.filterMap_nil, List.length_nil]
  generalize b.files.size * (b.entries.size + 1) +
    b.files.foldl (fun acc f => acc + f.termBookDeps.length) 0 + 0 + 1 = K
  cases K <;> rfl

/-- Reaching an already-reached file charges `0` work (`SPEC.md` §6: "once a Tx"). -/
theorem reachEntries_already_reached (b : Book) (reached : List Nat) (entryIdx : Nat)
    (h : ∀ fIdx, b.entryCodeFile? entryIdx = some fIdx → fIdx ∈ reached) :
    reachEntries b reached [entryIdx] = (0, reached) := by
  unfold reachEntries
  cases he : b.entryCodeFile? entryIdx with
  | none =>
    simp [he, reachEntries.loop]
  | some fIdx =>
    have hmem := h fIdx he
    have hfm : List.filterMap b.entryCodeFile? [entryIdx] = [fIdx] := by
      simp [he]
    rw [hfm]
    simp only [List.length_singleton]
    generalize b.files.size * (b.entries.size + 1) +
      b.files.foldl (fun acc f => acc + f.termBookDeps.length) 0 + 1 + 1 = K
    cases K with
    | zero => rfl
    | succ k =>
      simp only [reachEntries.loop, hmem, ↓reduceIte]
      cases k <;> rfl

private theorem reachLoop_sub (b : Book) :
    ∀ (fuel : Nat) (queue reached : List Nat) (acc : Nat) (x : Nat),
      x ∈ reached → x ∈ (reachEntries.loop b fuel queue reached acc).2
  | 0, _, _, _, _, hx => hx
  | _ + 1, [], _, _, _, hx => hx
  | fuel + 1, fIdx :: rest, reached, acc, x, hx => by
    simp only [reachEntries.loop]
    split
    · exact reachLoop_sub b fuel rest reached acc x hx
    · cases b.files[fIdx]? with
      | none => exact reachLoop_sub b fuel rest reached acc x hx
      | some f =>
        exact reachLoop_sub b fuel _ (fIdx :: reached) _ x (List.mem_cons_of_mem _ hx)

/-- `reachEntries` monotonically extends the set of reached files. -/
theorem reachEntries_subset (b : Book) (reached roots : List Nat) {x : Nat}
    (hx : x ∈ reached) : x ∈ (reachEntries b reached roots).2 :=
  reachLoop_sub b _ _ reached 0 x hx

end Book
end Kindliad.State
