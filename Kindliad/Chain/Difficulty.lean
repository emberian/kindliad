import Kindliad.Bytes
import Kindliad.Crypto.Sha3

/-!
# Block Header Hashing, Exact Integer ASERT Difficulty, and Supply Issuance

Formal specification and metatheory of Kindelia `SPEC.md` §9 (`clang/block.c`):

1. **112-Byte Block Header & Two-Stage PoW Hashing**: `BlockHead` (`prev | time | nonc | mine | pack`,
   112B), `headCore` (104B hashed once per block template), and `headHash` (40B hashed per nonce try,
   fitting inside a single 136B SHA3-256 block).
2. **Exact Integer ASERT (`asertDiff`, `diffMeets`)**:
   - `asert_pos`: `1 ≤ asertDiff start level height parentTime`
   - `asert_sibling_eq`: sibling child headers on the same parent share identical difficulty regardless
     of child timestamp
   - `asert_doubles`: `+1024` in `x` doubles difficulty above the `1` floor
   - `asert_mono_x`: monotone non-decreasing in `x = height - (parentTime - start)`
   - `asert_chain_work_lower_bound`: anti-time-warp cumulative work lower bound over any `N`-block
     timestamp sequence bounded above by `T`
3. **Halving Issuance & `2^53` / `UInt64` Safety**:
   - `blockReward_zero_from_era24`: reward vanishes from era 24 onward (`height ≥ 24 * 2^26`)
   - `totalIssued_exact_cap`: exact terminal supply `1,342,176,743,129,088` units (`SPEC.md` §9)
   - `totalIssued_lt_two_pow_53`: `totalIssued n < 2 ^ 53 < 2 ^ 64` for all `n`
-/

namespace Kindliad.Chain

/-! ## §1. Protocol Block Constants & 112-Byte Header (`SPEC.md` §2 & §9, `clang/block.c`) -/

abbrev blockWorkLimit : Nat := 2 ^ 28
abbrev blockSizeLimit : Nat := 2 ^ 14
abbrev emptyBlockBytes : Nat := 88
abbrev headBytes : Nat := 112
abbrev kiUnits : Nat := 1000000
abbrev initialRewardKi : Nat := 10
abbrev halvingShift : Nat := 26
def eraBlocks : Nat := 2 ^ halvingShift
def totalSupplyCap : Nat := 1342176743129088

/-- 112-byte on-wire block header (`Head` in `SPEC.md` §9, `clang/block.c`). -/
structure BlockHead where
  prev : Hash
  time : UInt64
  nonc : UInt64
  mine : Hash
  pack : Hash
  deriving DecidableEq, Repr, Inhabited

namespace BlockHead

/-- Serialize a `BlockHead` to its canonical 112-byte wire representation:
`prev (32B) | time (8B LE) | nonc (8B LE) | mine (32B) | pack (32B)`. -/
def toBytes (h : BlockHead) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 112
  let b := Hash.put b h.prev
  let b := putU64LE b h.time
  let b := putU64LE b h.nonc
  let b := Hash.put b h.mine
  Hash.put b h.pack

theorem toBytes_size (h : BlockHead) : h.toBytes.size = 112 := by
  have hempty : (ByteArray.emptyWithCapacity 112).size = 0 := rfl
  simp [toBytes, Hash.put_size, putU64LE_size, hempty]

/-- Parse a 112-byte wire slice into a `BlockHead`. -/
def ofBytes? (b : ByteArray) : Option BlockHead := do
  if b.size != 112 then none
  let (prev, off) ← Hash.get? b 0
  let (time, off) ← getU64LE? b off
  let (nonc, off) ← getU64LE? b off
  let (mine, off) ← Hash.get? b off
  let (pack, _) ← Hash.get? b off
  pure { prev, time, nonc, mine, pack }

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

private theorem hash_get?_mid (pre : ByteArray) (x : Hash) (post : ByteArray) :
    Hash.get? (pre ++ x.bytes ++ post) pre.size = some (x, pre.size + 32) := by
  have hsz : pre.size + 32 ≤ (pre ++ x.bytes ++ post).size := by
    simp [ByteArray.size_append, x.size_eq]
  unfold Hash.get?
  rw [dite_eq_left_of_eq_true (eq_true hsz)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  apply Hash.ext
  apply byteArray_ext_local (by simp [ByteArray.size_extract, x.size_eq])
  intro j hj1 hj2
  have hj : j < 32 := by rw [x.size_eq] at hj2; exact hj2
  rw [ByteArray.getElem_extract hj1]
  have hleft : pre.size + j < (pre ++ x.bytes).size := by
    simp [ByteArray.size_append, x.size_eq]; omega
  rw [ByteArray.getElem_append_left hleft, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp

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
  have at0 : (pre ++ u64ToBytesLE n ++ post)[pre.size]'(by omega) =
      (u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega) := by
    simpa using atIdx 0 (by omega)
  rw [at0, atIdx 1 (by omega), atIdx 2 (by omega), atIdx 3 (by omega),
      atIdx 4 (by omega), atIdx 5 (by omega), atIdx 6 (by omega), atIdx 7 (by omega)]
  have b0 : (u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega) = n.toUInt8 := rfl
  have b1 : (u64ToBytesLE n)[1]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 8).toUInt8 := rfl
  have b2 : (u64ToBytesLE n)[2]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 16).toUInt8 := rfl
  have b3 : (u64ToBytesLE n)[3]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 24).toUInt8 := rfl
  have b4 : (u64ToBytesLE n)[4]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 32).toUInt8 := rfl
  have b5 : (u64ToBytesLE n)[5]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 40).toUInt8 := rfl
  have b6 : (u64ToBytesLE n)[6]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 48).toUInt8 := rfl
  have b7 : (u64ToBytesLE n)[7]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 56).toUInt8 := rfl
  rw [b0, b1, b2, b3, b4, b5, b6, b7, ofLE64_put]

theorem ofBytes?_toBytes (h : BlockHead) : ofBytes? h.toBytes = some h := by
  have hsz : h.toBytes.size = 112 := h.toBytes_size
  have he0 : ByteArray.emptyWithCapacity 112 = ByteArray.empty :=
    byteArray_ext_data rfl
  have hcanon :
      h.toBytes =
        ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time ++
          u64ToBytesLE h.nonc ++ h.mine.bytes ++ h.pack.bytes := by
    simp [toBytes, he0, Hash.put, putU64LE_eq_append]
  unfold ofBytes?
  rw [hsz]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hcanon]
  have hempsz : ByteArray.empty.size = 0 := rfl
  have assoc_emp (x : ByteArray) : x ++ ByteArray.empty = x :=
    byteArray_ext_data (by simp)
  have p0 : Hash.get?
      (ByteArray.empty ++ h.prev.bytes ++
        (u64ToBytesLE h.time ++ u64ToBytesLE h.nonc ++ h.mine.bytes ++ h.pack.bytes)) 0 =
      some (h.prev, 32) := by
    simpa [ByteArray.size_append, hempsz] using
      hash_get?_mid ByteArray.empty h.prev
        (u64ToBytesLE h.time ++ u64ToBytesLE h.nonc ++ h.mine.bytes ++ h.pack.bytes)
  have p1 : getU64LE?
      ((ByteArray.empty ++ h.prev.bytes) ++ u64ToBytesLE h.time ++
        (u64ToBytesLE h.nonc ++ h.mine.bytes ++ h.pack.bytes)) 32 =
      some (h.time, 40) := by
    simpa [ByteArray.size_append, hempsz, h.prev.size_eq] using
      u64_get?_mid (ByteArray.empty ++ h.prev.bytes) h.time
        (u64ToBytesLE h.nonc ++ h.mine.bytes ++ h.pack.bytes)
  have p2 : getU64LE?
      ((ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time) ++ u64ToBytesLE h.nonc ++
        (h.mine.bytes ++ h.pack.bytes)) 40 =
      some (h.nonc, 48) := by
    simpa [ByteArray.size_append, hempsz, h.prev.size_eq, u64ToBytesLE_size] using
      u64_get?_mid (ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time) h.nonc
        (h.mine.bytes ++ h.pack.bytes)
  have p3 : Hash.get?
      ((ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time ++ u64ToBytesLE h.nonc) ++
        h.mine.bytes ++ h.pack.bytes) 48 =
      some (h.mine, 80) := by
    simpa [ByteArray.size_append, hempsz, h.prev.size_eq, u64ToBytesLE_size] using
      hash_get?_mid (ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time ++ u64ToBytesLE h.nonc)
        h.mine h.pack.bytes
  have p4 : Hash.get?
      ((ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time ++ u64ToBytesLE h.nonc ++
        h.mine.bytes) ++ h.pack.bytes ++ ByteArray.empty) 80 =
      some (h.pack, 112) := by
    simpa [ByteArray.size_append, hempsz, h.prev.size_eq, h.mine.size_eq, u64ToBytesLE_size] using
      hash_get?_mid
        (ByteArray.empty ++ h.prev.bytes ++ u64ToBytesLE h.time ++ u64ToBytesLE h.nonc ++
          h.mine.bytes)
        h.pack ByteArray.empty
  simp only [ByteArray.append_assoc] at p0 p1 p2 p3 p4 ⊢
  rw [assoc_emp] at p4
  change (do
    let (prev, off) ← Hash.get? _ 0
    let (time, off) ← getU64LE? _ off
    let (nonc, off) ← getU64LE? _ off
    let (mine, off) ← Hash.get? _ off
    let (pack, _) ← Hash.get? _ off
    pure { prev, time, nonc, mine, pack }) = some h
  rw [p0]
  dsimp only [Bind.bind, Option.bind]
  rw [p1]
  dsimp only [Bind.bind, Option.bind]
  rw [p2]
  dsimp only [Bind.bind, Option.bind]
  rw [p3]
  dsimp only [Bind.bind, Option.bind]
  rw [p4]
  rfl

theorem toBytes_injective {h1 h2 : BlockHead} (heq : h1.toBytes = h2.toBytes) : h1 = h2 :=
  Option.some.inj ((ofBytes?_toBytes h1).symm.trans (by rw [heq]; exact ofBytes?_toBytes h2))

end BlockHead

/-- 104-byte nonce-excluded header core `prev (32B) | time (8B LE) | mine (32B) | pack (32B)`
(`head_core` seed in `clang/block.c`). -/
def headCoreBytes (h : BlockHead) : ByteArray :=
  let b := ByteArray.emptyWithCapacity 104
  let b := Hash.put b h.prev
  let b := putU64LE b h.time
  let b := Hash.put b h.mine
  Hash.put b h.pack

theorem headCoreBytes_size (h : BlockHead) :
    (headCoreBytes h).size = 104 ∧ 104 < Crypto.sha3Rate := by
  refine ⟨?_, by decide⟩
  have hempty : (ByteArray.emptyWithCapacity 104).size = 0 := rfl
  simp [headCoreBytes, Hash.put_size, putU64LE_size, hempty]

/-- `H(prev | time | mine | pack)` (`head_core` in `clang/block.c`, hashed once per block template). -/
def headCore (h : BlockHead) : Hash :=
  Crypto.sha3_256 (headCoreBytes h)

/-- 40-byte PoW try payload `core (32B) | nonc (8B LE)` (`hash_with` input in `clang/block.c`). -/
def headHashBytes (core : Hash) (nonc : UInt64) : ByteArray :=
  putU64LE core.bytes nonc

theorem headHashBytes_size (core : Hash) (nonc : UInt64) :
    (headHashBytes core nonc).size = 40 ∧ 40 < Crypto.sha3Rate := by
  refine ⟨?_, by decide⟩
  simp [headHashBytes, putU64LE_size, core.size_eq]

/-- Block hash `H(H(prev | time | mine | pack) | nonc)` (`head_hash` in `clang/block.c`). -/
def headHash (h : BlockHead) : Hash :=
  Crypto.hashWith (headCore h) h.nonc

/-! ## §2. Exact Integer ASERT Difficulty Schedule & PoW Target (`SPEC.md` §9) -/

/-- Exact integer ASERT difficulty as a function of `x = height - (parentTime - start)`:
`q = floor(x / 1024)`, `r = x mod 1024 ∈ [0, 1023]`, `e = level + q - 10`,
`asertOfX = max(1, floor((1024 + r) * 2^e))`. -/
def asertOfX (level : Nat) (x : Int) : Nat :=
  let q : Int := x.ediv 1024
  let r : Nat := (x.emod 1024).toNat
  let e : Int := (level : Int) + q - 10
  let raw : Nat :=
    if 0 ≤ e then
      (1024 + r) * 2 ^ e.toNat
    else
      (1024 + r) / 2 ^ (-e).toNat
  max 1 raw

/-- Consensus ASERT difficulty of a block at `height` whose parent has timestamp `parentTime`
(at `height = 0`, `parentTime = start`). -/
def asertDiff (start level height parentTime : Nat) : Nat :=
  asertOfX level ((height : Int) - ((parentTime : Int) - (start : Int)))

/-- Difficulty required of a candidate child header `child` placed at `height` atop a parent
with timestamp `parentTime`. -/
def childBlockDiff (start level height parentTime : Nat) (_child : BlockHead) : Nat :=
  asertDiff start level height parentTime

/-- Exact integer PoW check `hash.toNatLE * diff < 2^256` (`diff_meets` in `clang/block.c`). -/
def diffMeets (diff : Nat) (hash : Hash) : Bool :=
  decide (hash.toNatLE * diff < 2 ^ 256)

theorem diffMeets_iff (diff : Nat) (hash : Hash) :
    diffMeets diff hash = true ↔ hash.toNatLE * diff < 2 ^ 256 :=
  decide_eq_true_iff

theorem diffMeets_one (hash : Hash) : diffMeets 1 hash = true := by
  rw [diffMeets_iff, Nat.mul_one]
  exact hash.toNatLE_lt

/-- **ASERT Positivity (`asert_pos`)**: Every block has difficulty at least `1`. -/
theorem asert_pos (start level height parentTime : Nat) :
    1 ≤ asertDiff start level height parentTime :=
  Nat.le_max_left 1 _

/-- **ASERT Sibling Equality (`asert_sibling_eq`)**: Difficulty depends strictly on
`(start, level, height, parentTime)` and never on the child's own timestamp, nonce, or miner. -/
theorem asert_sibling_eq (start level height parentTime : Nat) (c1 c2 : BlockHead) :
    childBlockDiff start level height parentTime c1 =
      childBlockDiff start level height parentTime c2 :=
  rfl

private theorem max_le_max_one {a b : Nat} (h : a ≤ b) : max 1 a ≤ max 1 b := by
  omega

private theorem ediv_emod_1024 (x : Int) :
    x.emod 1024 + 1024 * x.ediv 1024 = x ∧ 0 ≤ x.emod 1024 ∧ x.emod 1024 < 1024 :=
  ⟨Int.emod_add_mul_ediv x 1024, Int.emod_nonneg x (by decide), Int.emod_lt_of_pos x (by decide)⟩

/-- **ASERT Exact Doubling (`asert_doubles`)**: Advancing `x` by `1,024` (ahead of schedule by
1,024 blocks or seconds) exactly doubles difficulty whenever the exponent `level + q - 10 ≥ 0`. -/
theorem asert_doubles (level : Nat) (x : Int) (habove : 0 ≤ (level : Int) + x.ediv 1024 - 10) :
    asertOfX level (x + 1024) = 2 * asertOfX level x := by
  unfold asertOfX
  have ⟨hs1, hs2, hs3⟩ := ediv_emod_1024 x
  have ⟨ht1, ht2, ht3⟩ := ediv_emod_1024 (x + 1024)
  have hed : (x + 1024).ediv 1024 = x.ediv 1024 + 1 := by omega
  have hem : (x + 1024).emod 1024 = x.emod 1024 := by omega
  rw [hed, hem]
  have hge1 : 0 ≤ (level : Int) + (x.ediv 1024 + 1) - 10 := by omega
  simp only [habove, hge1, ↓reduceIte]
  have htonat : ((level : Int) + (x.ediv 1024 + 1) - 10).toNat =
                ((level : Int) + x.ediv 1024 - 10).toNat + 1 := by omega
  rw [htonat, Nat.pow_succ]
  have hpos : 1 ≤ (1024 + (x.emod 1024).toNat) * 2 ^ ((level : Int) + x.ediv 1024 - 10).toNat := by
    have hp : 1 ≤ 2 ^ ((level : Int) + x.ediv 1024 - 10).toNat := Nat.one_le_two_pow
    have hmul := Nat.mul_le_mul (Nat.le_add_right 1024 (x.emod 1024).toNat) hp
    omega
  have hpos2 :
      1 ≤ (1024 + (x.emod 1024).toNat) * (2 ^ ((level : Int) + x.ediv 1024 - 10).toNat * 2) := by
    have : (1024 + (x.emod 1024).toNat) * (2 ^ ((level : Int) + x.ediv 1024 - 10).toNat * 2) =
           2 * ((1024 + (x.emod 1024).toNat) * 2 ^ ((level : Int) + x.ediv 1024 - 10).toNat) := by
      rw [Nat.mul_comm 2, Nat.mul_assoc]
    omega
  rw [Nat.max_eq_right hpos, Nat.max_eq_right hpos2, Nat.mul_comm 2, Nat.mul_assoc]

theorem asertDiff_doubles_height (start level height parentTime : Nat)
    (habove : 0 ≤ (level : Int) +
      ((height : Int) - ((parentTime : Int) - (start : Int))).ediv 1024 - 10) :
    asertDiff start level (height + 1024) parentTime =
      2 * asertDiff start level height parentTime := by
  unfold asertDiff
  have hx : ((height + 1024 : Nat) : Int) - ((parentTime : Int) - (start : Int)) =
      ((height : Int) - ((parentTime : Int) - (start : Int))) + 1024 := by omega
  rw [hx]
  exact asert_doubles level _ habove

private theorem asert_step_one (level : Nat) (x : Int) :
    asertOfX level x ≤ asertOfX level (x + 1) := by
  unfold asertOfX
  have ⟨hs1, hs2, hs3⟩ := ediv_emod_1024 x
  have ⟨ht1, ht2, ht3⟩ := ediv_emod_1024 (x + 1)
  if hwrap : x.emod 1024 = 1023 then
    have hq : (x + 1).ediv 1024 = x.ediv 1024 + 1 := by omega
    have hr : (x + 1).emod 1024 = 0 := by omega
    rw [hq, hr, hwrap]
    have h1023 : (1023 : Int).toNat = 1023 := rfl
    have h0 : (0 : Int).toNat = 0 := rfl
    rw [h1023, h0]
    if he : 0 ≤ (level : Int) + x.ediv 1024 - 10 then
      have he' : 0 ≤ (level : Int) + (x.ediv 1024 + 1) - 10 := by omega
      simp only [he, he', ↓reduceIte]
      have ht : ((level : Int) + (x.ediv 1024 + 1) - 10).toNat =
                ((level : Int) + x.ediv 1024 - 10).toNat + 1 := by omega
      rw [ht, Nat.pow_succ]
      apply max_le_max_one
      have hmul : (1024 + 0) * (2 ^ ((level : Int) + x.ediv 1024 - 10).toNat * 2) =
                  2048 * 2 ^ ((level : Int) + x.ediv 1024 - 10).toNat := by
        rw [Nat.add_zero, Nat.mul_comm (2 ^ _), ← Nat.mul_assoc]
      rw [hmul]
      exact Nat.mul_le_mul_right _ (by decide)
    else if he' : 0 ≤ (level : Int) + (x.ediv 1024 + 1) - 10 then
      simp only [he, he', ↓reduceIte]
      have heq1 : -((level : Int) + x.ediv 1024 - 10) = 1 := by omega
      have heq0 : (level : Int) + (x.ediv 1024 + 1) - 10 = 0 := by omega
      rw [heq1, heq0]
      decide
    else
      simp only [he, he', ↓reduceIte]
      have ht : (-((level : Int) + x.ediv 1024 - 10)).toNat =
                (-((level : Int) + (x.ediv 1024 + 1) - 10)).toNat + 1 := by omega
      rw [ht, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      apply max_le_max_one
      have hdiv : (1024 + 1023) / 2 ≤ 1024 + 0 := by decide
      have hdiv2 : (1024 + 1023) / 2 ^ (-((level : Int) + (x.ediv 1024 + 1) - 10)).toNat / 2 =
                   (1024 + 1023) / 2 / 2 ^ (-((level : Int) + (x.ediv 1024 + 1) - 10)).toNat := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
      rw [hdiv2]
      exact Nat.div_le_div_right hdiv
  else
    have hq : (x + 1).ediv 1024 = x.ediv 1024 := by omega
    have hr : (x + 1).emod 1024 = x.emod 1024 + 1 := by omega
    rw [hq, hr]
    have htonat : (x.emod 1024 + 1).toNat = (x.emod 1024).toNat + 1 := by omega
    rw [htonat]
    dsimp only
    if he : 0 ≤ (level : Int) + x.ediv 1024 - 10 then
      simp only [he, ↓reduceIte]
      apply max_le_max_one
      exact Nat.mul_le_mul_right _ (by omega)
    else
      simp only [he, ↓reduceIte]
      apply max_le_max_one
      exact Nat.div_le_div_right (by omega)

/-- **ASERT Monotonicity (`asert_mono_x`)**: `asertOfX level x` is monotone non-decreasing in `x`. -/
theorem asert_mono_x (level : Nat) {x1 x2 : Int} (hle : x1 ≤ x2) :
    asertOfX level x1 ≤ asertOfX level x2 := by
  have hd : ∃ d : Nat, x2 = x1 + (d : Int) := ⟨(x2 - x1).toNat, by omega⟩
  rcases hd with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : x1 + ((k + 1 : Nat) : Int) = (x1 + (k : Int)) + 1 := by omega
    rw [h1]
    exact Nat.le_trans (ih (by omega)) (asert_step_one level _)

theorem asertDiff_anti_parentTime (start level height : Nat) {t1 t2 : Nat} (hle : t1 ≤ t2) :
    asertDiff start level height t2 ≤ asertDiff start level height t1 := by
  unfold asertDiff
  apply asert_mono_x
  omega

/-- Cumulative ASERT work of a block sequence starting at height `h` with parent timestamp `prevT`
and block timestamps `ts`. -/
def chainAsertWork (start level : Nat) : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | h, prevT, t :: ts =>
    asertDiff start level h prevT + chainAsertWork start level (h + 1) t ts

/-- Worst-case minimum cumulative ASERT work over `n` blocks starting at height `h` when every
parent timestamp is pushed up to ceiling `T`. -/
def minScheduleWork (start level T : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | h, n + 1 => asertDiff start level h T + minScheduleWork start level T (h + 1) n

/-- **Anti-Time-Warp Lower Bound (`asert_chain_work_lower_bound`)**:
Over *any* `N`-block chain whose timestamps are bounded above by `T`, cumulative ASERT work is at
least `minScheduleWork start level T h N` — an attacker manipulating intermediate timestamps within
`≤ T` can never undercut the maximally delayed `T`-ceiling work schedule! -/
theorem asert_chain_work_lower_bound (start level T : Nat) :
    ∀ h prevT ts, prevT ≤ T → (∀ t ∈ ts, t ≤ T) →
      minScheduleWork start level T h ts.length ≤ chainAsertWork start level h prevT ts := by
  intro h prevT ts
  induction ts generalizing h prevT with
  | nil => intro _ _; exact Nat.le_refl 0
  | cons t ts ih =>
    intro hp hall
    simp only [List.length_cons, minScheduleWork, chainAsertWork]
    have hhead : asertDiff start level h T ≤ asertDiff start level h prevT :=
      asertDiff_anti_parentTime start level h hp
    have htail := ih (h + 1) t (hall t List.mem_cons_self)
      (fun x hx => hall x (List.mem_cons_of_mem t hx))
    omega

/-! ## §3. Block Reward Halving & Exact `2^53` / `UInt64` Supply Bound (`SPEC.md` §9) -/

/-- Block reward at `height`: `(10 * 10^6) >> (height >> 26)` (`block_reward` in `clang/block.c`). -/
def blockReward (height : Nat) : Nat :=
  (initialRewardKi * kiUnits) / (2 ^ (height / eraBlocks))

/-- Total coin minted across the first `numBlocks` blocks (`heights 0 .. numBlocks - 1`). -/
def totalIssued : Nat → Nat
  | 0 => 0
  | n + 1 => totalIssued n + blockReward n

theorem totalIssued_mono {m n : Nat} (hle : m ≤ n) : totalIssued m ≤ totalIssued n := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    simp only [totalIssued]
    omega

/-- **Era-24 Zero Floor (`blockReward_zero_from_era24`)**:
Because `10 * 10^6 = 10,000,000 < 2^24 = 16,777,216`, `blockReward height = 0` for every block from
halving era 24 onward (`24 ≤ height / 2^26`, equivalently `height ≥ 24 * 2^26`). -/
theorem blockReward_zero_from_era24 {height : Nat} (hera : 24 ≤ height / eraBlocks) :
    blockReward height = 0 := by
  unfold blockReward initialRewardKi kiUnits
  apply Nat.div_eq_of_lt
  have hlt24 : 10 * 1000000 < 2 ^ 24 := by decide
  exact Nat.lt_of_lt_of_le hlt24 (Nat.pow_le_pow_right (by decide) hera)

theorem blockReward_zero_of_ge {height : Nat} (hge : 24 * eraBlocks ≤ height) :
    blockReward height = 0 := by
  apply blockReward_zero_from_era24
  have hpos : 0 < eraBlocks := by unfold eraBlocks halvingShift; decide
  exact (Nat.le_div_iff_mul_le hpos).mpr hge

private theorem div_era_of_offset (e k : Nat) (hk : k < eraBlocks) :
    (e * eraBlocks + k) / eraBlocks = e := by
  have hpos : 0 < eraBlocks := by unfold eraBlocks halvingShift; decide
  rw [Nat.mul_comm e eraBlocks, Nat.mul_add_div hpos, Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem totalIssued_succ (n : Nat) :
    totalIssued (n + 1) = totalIssued n + blockReward n := rfl

private theorem totalIssued_chunk_offset (eraSz : Nat)
    (hrew : ∀ e k, k < eraSz → blockReward (e * eraSz + k) = (initialRewardKi * kiUnits) / (2 ^ e))
    (e : Nat) :
    ∀ k, k ≤ eraSz →
      totalIssued (e * eraSz + k) =
        totalIssued (e * eraSz) + k * ((initialRewardKi * kiUnits) / (2 ^ e)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    have hk : k < eraSz := Nat.lt_of_succ_le hle
    have hstep : e * eraSz + (k + 1) = (e * eraSz + k) + 1 := rfl
    have hmul : (k + 1) * ((initialRewardKi * kiUnits) / (2 ^ e)) =
        k * ((initialRewardKi * kiUnits) / (2 ^ e)) + (initialRewardKi * kiUnits) / (2 ^ e) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hstep, totalIssued_succ, ih (Nat.le_of_succ_le hle), hrew e k hk, hmul, Nat.add_assoc]

private def eraIssuedAux (eraSz : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => eraIssuedAux eraSz e + eraSz * ((initialRewardKi * kiUnits) / (2 ^ e))

private theorem totalIssued_at_chunk (eraSz : Nat)
    (hrew : ∀ e k, k < eraSz → blockReward (e * eraSz + k) = (initialRewardKi * kiUnits) / (2 ^ e)) :
    ∀ e : Nat, totalIssued (e * eraSz) = eraIssuedAux eraSz e := by
  intro e
  induction e with
  | zero => simp [totalIssued, eraIssuedAux]
  | succ e ih =>
    have hsplit : (e + 1) * eraSz = e * eraSz + eraSz := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit, totalIssued_chunk_offset eraSz hrew e eraSz (Nat.le_refl _), ih, eraIssuedAux]

private theorem totalIssued_const_from (base : Nat) (hzero : ∀ m, base ≤ m → blockReward m = 0) :
    ∀ d : Nat, totalIssued (base + d) = totalIssued base := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : base + (d + 1) = (base + d) + 1 := rfl
    rw [hstep, totalIssued_succ, hzero (base + d) (Nat.le_add_right _ _), Nat.add_zero, ih]

/-- Exact terminal supply proved directly from the block-by-block `totalIssued` recurrence:
`1,342,176,743,129,088` units (`SPEC.md` §9). -/
theorem totalIssued_exact_cap : totalIssued (24 * eraBlocks) = totalSupplyCap := by
  have hrew : ∀ e k, k < eraBlocks →
      blockReward (e * eraBlocks + k) = (initialRewardKi * kiUnits) / (2 ^ e) := by
    intro e k hk
    unfold blockReward
    rw [div_era_of_offset e k hk]
  have hat := totalIssued_at_chunk eraBlocks hrew 24
  have hval : eraIssuedAux eraBlocks 24 = totalSupplyCap := by decide +kernel
  exact hat.trans hval

theorem totalIssued_le_cap (n : Nat) : totalIssued n ≤ totalSupplyCap := by
  if hlt : n ≤ 24 * eraBlocks then
    exact Nat.le_trans (totalIssued_mono hlt) (Nat.le_of_eq totalIssued_exact_cap)
  else
    have hconst := totalIssued_const_from (24 * eraBlocks)
      (fun _ hm => blockReward_zero_of_ge hm) (n - 24 * eraBlocks)
    have hd : n = 24 * eraBlocks + (n - 24 * eraBlocks) := by
      have hgt : 24 * eraBlocks < n := Nat.lt_of_not_ge hlt
      exact (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
    rw [hd, hconst, totalIssued_exact_cap]
    exact Nat.le_refl _

/-- **`2^53` & `UInt64` Supply Bound (`totalIssued_lt_two_pow_53`)**:
Cumulative coin supply strictly fits below `2^53` (exact in IEEE-754 double per `SPEC.md` §11) and
well below `2^64` (so coin sums across any collection of accounts/contracts never overflow `UInt64`). -/
theorem totalIssued_lt_two_pow_53 (n : Nat) :
    totalIssued n < 2 ^ 53 ∧ 2 ^ 53 < 2 ^ 64 := by
  have hle := totalIssued_le_cap n
  have hcap : totalSupplyCap < 2 ^ 53 := by unfold totalSupplyCap; decide
  exact ⟨Nat.lt_of_le_of_lt hle hcap, by decide⟩

theorem totalIssued_lt_two_pow_64 (n : Nat) : totalIssued n < 2 ^ 64 :=
  have ⟨h1, h2⟩ := totalIssued_lt_two_pow_53 n
  Nat.lt_trans h1 h2

/-! ## §4. Tight `LEAD` Discount, One-Block Self-Healing, and Timestamp-Jump Length Refutation -/

/-- **Positive Theorem (`asert_lead_discount_tight`)**:
Above the `1` floor (`0 ≤ level + x.ediv 1024 - 10`), shifting `x` by `L ≤ 1024` increases
`asertOfX` by at most the exact multiplicative factor `(1024 + L) / 1024` (equivalently, pushing
`parentTime` forward by `L ≤ 1024` seconds reduces difficulty by at most `L / (1024 + L)`). -/
theorem asert_lead_discount_tight (level : Nat) (x : Int) (L : Nat)
    (hL : L ≤ 1024) (habove : 0 ≤ (level : Int) + x.ediv 1024 - 10) :
    1024 * asertOfX level (x + (L : Int)) ≤ (1024 + L) * asertOfX level x := by
  unfold asertOfX
  dsimp only
  have ⟨hs1, hs2, hs3⟩ := ediv_emod_1024 x
  have ⟨ht1, ht2, ht3⟩ := ediv_emod_1024 (x + (L : Int))
  let q : Int := x.ediv 1024
  let r : Nat := (x.emod 1024).toNat
  let e : Nat := ((level : Int) + q - 10).toNat
  have hq_above : 0 ≤ (level : Int) + q - 10 := habove
  have hr_lt : r < 1024 := by omega
  have hr_int : (r : Int) = x.emod 1024 := by omega
  have hx_pos : 1 ≤ (1024 + r) * 2 ^ e := by
    have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hmul := Nat.mul_le_mul (Nat.le_add_right 1024 r) hp
    omega
  if hwrap : r + L < 1024 then
    have hq' : (x + (L : Int)).ediv 1024 = q := by omega
    have hr' : (x + (L : Int)).emod 1024 = x.emod 1024 + (L : Int) := by omega
    have hr'_nat : ((x + (L : Int)).emod 1024).toNat = r + L := by omega
    rw [hq', hr'_nat]
    change 1024 * max 1 (if 0 ≤ (level : Int) + q - 10 then (1024 + (r + L)) * 2 ^ e else _) ≤
      (1024 + L) * max 1 (if 0 ≤ (level : Int) + q - 10 then (1024 + r) * 2 ^ e else _)
    simp only [hq_above, ↓reduceIte]
    have hxl_pos : 1 ≤ (1024 + (r + L)) * 2 ^ e := by
      have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hmul := Nat.mul_le_mul (Nat.le_add_right 1024 (r + L)) hp
      omega
    rw [Nat.max_eq_right hx_pos, Nat.max_eq_right hxl_pos]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right (2 ^ e)
    have hid : (1024 + L) * (1024 + r) = 1024 * (1024 + (r + L)) + L * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.mul_comm L 1024]
      omega
    omega
  else
    have hq' : (x + (L : Int)).ediv 1024 = q + 1 := by omega
    have hr' : (x + (L : Int)).emod 1024 = x.emod 1024 + (L : Int) - 1024 := by omega
    have hr'_nat : ((x + (L : Int)).emod 1024).toNat = r + L - 1024 := by omega
    have he' : 0 ≤ (level : Int) + (q + 1) - 10 := by omega
    have he'_nat : ((level : Int) + (q + 1) - 10).toNat = e + 1 := by omega
    rw [hq', hr'_nat]
    change 1024 * max 1 (if 0 ≤ (level : Int) + (q + 1) - 10 then
        (1024 + (r + L - 1024)) * 2 ^ ((level : Int) + (q + 1) - 10).toNat else _) ≤
      (1024 + L) * max 1 (if 0 ≤ (level : Int) + q - 10 then (1024 + r) * 2 ^ e else _)
    simp only [hq_above, he', ↓reduceIte]
    rw [he'_nat, Nat.pow_succ]
    have hadd_cancel : 1024 + (r + L - 1024) = r + L := by omega
    rw [hadd_cancel]
    have hxl_pos : 1 ≤ (r + L) * (2 ^ e * 2) := by
      have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hp2 : 1 ≤ 2 ^ e * 2 := by omega
      have hmul := Nat.mul_le_mul (by omega : 1 ≤ r + L) hp2
      omega
    rw [Nat.max_eq_right hx_pos, Nat.max_eq_right hxl_pos]
    have hlhs : 1024 * ((r + L) * (2 ^ e * 2)) = (2048 * (r + L)) * 2 ^ e := by
      calc 1024 * ((r + L) * (2 ^ e * 2))
          = 1024 * ((r + L) * (2 * 2 ^ e)) := by rw [Nat.mul_comm (2 ^ e) 2]
        _ = 1024 * (((r + L) * 2) * 2 ^ e) := by rw [← Nat.mul_assoc (r + L) 2 (2 ^ e)]
        _ = (1024 * ((r + L) * 2)) * 2 ^ e := by rw [← Nat.mul_assoc 1024 ((r + L) * 2) (2 ^ e)]
        _ = (2048 * (r + L)) * 2 ^ e := by
            exact congrArg (· * 2 ^ e) (by omega)
    rw [hlhs, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right (2 ^ e)
    let a : Nat := 1024 - L
    let b : Nat := 1024 - r
    have ha : L + a = 1024 := by omega
    have hb : r + b = 1024 := by omega
    have hquad : 1024 * r + 1024 * L + a * b = 1024 * 1024 + L * r := by
      have h1 : 1024 * 1024 = (L + a) * (r + b) := by rw [ha, hb]
      have h2 : 1024 * r = (L + a) * r := by rw [ha]
      have h3 : 1024 * L = L * (r + b) := by rw [hb, Nat.mul_comm]
      rw [h1, h2, h3]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hexp : (1024 + L) * (1024 + r) = 1024 * 1024 + 1024 * r + 1024 * L + L * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm L 1024]
      omega
    have hlhs2 : 2048 * (r + L) = 2048 * r + 2048 * L := Nat.mul_add 2048 r L
    omega

/-- **Tightness Attainment (`asert_lead_discount_attained`)**:
The `(1024 + L) / 1024` factor of `asert_lead_discount_tight` is attained with equality at every
doubling knot `x = 1024 * q` (`0 ≤ level + q - 10`, `L ≤ 1024`). -/
theorem asert_lead_discount_attained (level : Nat) (q : Int) (L : Nat)
    (hL : L ≤ 1024) (habove : 0 ≤ (level : Int) + q - 10) :
    1024 * asertOfX level (1024 * q + (L : Int)) =
      (1024 + L) * asertOfX level (1024 * q) := by
  have ⟨hs1, hs2, hs3⟩ := ediv_emod_1024 (1024 * q)
  have hq0 : (1024 * q).ediv 1024 = q := by omega
  have hr0 : (1024 * q).emod 1024 = 0 := by omega
  if hEq : L = 1024 then
    subst hEq
    have hhab : 0 ≤ (level : Int) + (1024 * q).ediv 1024 - 10 := by rw [hq0]; exact habove
    have h2 := asert_doubles level (1024 * q) hhab
    have hint : (1024 : Nat) = (1024 : Int) := rfl
    rw [show (1024 * q + ((1024 : Nat) : Int)) = 1024 * q + 1024 by rfl, h2]
    omega
  else
    have hLlt : L < 1024 := by omega
    have ⟨ht1, ht2, ht3⟩ := ediv_emod_1024 (1024 * q + (L : Int))
    have hqL : (1024 * q + (L : Int)).ediv 1024 = q := by omega
    have hrL : (1024 * q + (L : Int)).emod 1024 = (L : Int) := by omega
    unfold asertOfX
    rw [hq0, hr0, hqL, hrL]
    simp only [habove, ↓reduceIte]
    have h0n : (0 : Int).toNat = 0 := rfl
    have hLn : ((L : Int)).toNat = L := by omega
    rw [h0n, hLn, Nat.add_zero]
    let e : Nat := ((level : Int) + q - 10).toNat
    have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hpos1 : 1 ≤ 1024 * 2 ^ e := by
      have := Nat.mul_le_mul (by decide : 1 ≤ 1024) hp; omega
    have hpos2 : 1 ≤ (1024 + L) * 2 ^ e := by
      have := Nat.mul_le_mul (by omega : 1 ≤ 1024 + L) hp; omega
    change 1024 * max 1 ((1024 + L) * 2 ^ e) = (1024 + L) * max 1 (1024 * 2 ^ e)
    rw [Nat.max_eq_right hpos1, Nat.max_eq_right hpos2]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 1024 (1024 + L)]

/-- Last timestamp of a timestamp schedule starting from anchor `prevT`. -/
def lastTimestamp : Nat → List Nat → Nat
  | prevT, [] => prevT
  | _, t :: ts => lastTimestamp t ts

theorem lastTimestamp_append (prevT : Nat) (xs ys : List Nat) :
    lastTimestamp prevT (xs ++ ys) = lastTimestamp (lastTimestamp prevT xs) ys := by
  induction xs generalizing prevT with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, lastTimestamp]
    exact ih x

theorem lastTimestamp_append_singleton (prevT : Nat) (xs : List Nat) (T : Nat) :
    lastTimestamp prevT (xs ++ [T]) = T := by
  rw [lastTimestamp_append]
  rfl

theorem chainAsertWork_append (start level : Nat) :
    ∀ (h prevT : Nat) (xs ys : List Nat),
      chainAsertWork start level h prevT (xs ++ ys) =
        chainAsertWork start level h prevT xs +
          chainAsertWork start level (h + xs.length) (lastTimestamp prevT xs) ys
  | h, prevT, [], ys => by
    simp [chainAsertWork, lastTimestamp]
  | h, prevT, x :: xs, ys => by
    simp only [List.cons_append, chainAsertWork, lastTimestamp, List.length_cons]
    rw [chainAsertWork_append start level (h + 1) x xs ys]
    have hidx : h + 1 + xs.length = h + (xs.length + 1) := by omega
    rw [hidx, Nat.add_assoc]

/-- **Positive Theorem (`asert_one_block_recovery`)**:
Regardless of arbitrary prior adversarial timestamp manipulation across heights `0 .. h - 1`,
a single honest block at height `h` stamped at real time `T` resets height `h + 1`'s difficulty
solely to `asertDiff start level (h + 1) T` (completely independent of the prior prefix), and any
subsequent suffix with timestamps `≤ T_max` pays at least `minScheduleWork start level T_max (h + 1) suffix.length`. -/
theorem asert_one_block_recovery (start level h T T_max : Nat)
    (advPrefix1 advPrefix2 suffix : List Nat)
    (hlen1 : advPrefix1.length = h) (hlen2 : advPrefix2.length = h)
    (hT : T ≤ T_max) (hsuf : ∀ t ∈ suffix, t ≤ T_max) :
    asertDiff start level (advPrefix1 ++ [T]).length (lastTimestamp start (advPrefix1 ++ [T])) =
      asertDiff start level (h + 1) T ∧
    asertDiff start level (advPrefix1 ++ [T]).length (lastTimestamp start (advPrefix1 ++ [T])) =
      asertDiff start level (advPrefix2 ++ [T]).length (lastTimestamp start (advPrefix2 ++ [T])) ∧
    chainAsertWork start level 0 start (advPrefix1 ++ T :: suffix) =
      chainAsertWork start level 0 start (advPrefix1 ++ [T]) +
        chainAsertWork start level (h + 1) T suffix ∧
    minScheduleWork start level T_max (h + 1) suffix.length ≤
      chainAsertWork start level (h + 1) T suffix := by
  have h1 : (advPrefix1 ++ [T]).length = h + 1 := by simp [hlen1]
  have h2 : (advPrefix2 ++ [T]).length = h + 1 := by simp [hlen2]
  have ht1 : lastTimestamp start (advPrefix1 ++ [T]) = T :=
    lastTimestamp_append_singleton start advPrefix1 T
  have ht2 : lastTimestamp start (advPrefix2 ++ [T]) = T :=
    lastTimestamp_append_singleton start advPrefix2 T
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, ht1]
  · rw [h1, h2, ht1, ht2]
  · have hsplit : advPrefix1 ++ T :: suffix = (advPrefix1 ++ [T]) ++ suffix := by simp
    rw [hsplit, chainAsertWork_append, h1, ht1, Nat.zero_add]
  · exact asert_chain_work_lower_bound start level T_max (h + 1) T suffix hT hsuf

/-- Non-decreasing timestamp monotonicity from anchor `prevT` (`prevT ≤ t_0 ≤ t_1 ≤ ...`). -/
def isMonotoneTs : Nat → List Nat → Prop
  | _, [] => True
  | prevT, t :: ts => prevT ≤ t ∧ isMonotoneTs t ts

private theorem isMonotoneTs_replicate (prevT c : Nat) (hle : prevT ≤ c) :
    ∀ n : Nat, isMonotoneTs prevT (List.replicate n c)
  | 0 => trivial
  | n + 1 => ⟨hle, isMonotoneTs_replicate c c (Nat.le_refl c) n⟩

private theorem asertOfX_zero (level : Nat) (hlev : 10 ≤ level) :
    asertOfX level 0 = 2 ^ level := by
  unfold asertOfX
  have hq : (0 : Int).ediv 1024 = 0 := rfl
  have hr : (0 : Int).emod 1024 = 0 := rfl
  have he : 0 ≤ (level : Int) + 0 - 10 := by omega
  rw [hq, hr]
  simp only [he, ↓reduceIte]
  have h0n : (0 : Int).toNat = 0 := rfl
  have hen : ((level : Int) + 0 - 10).toNat = level - 10 := by omega
  rw [h0n, hen, Nat.add_zero]
  have hpow : 1024 * 2 ^ (level - 10) = 2 ^ level := by
    have h1024 : 1024 = 2 ^ 10 := by decide
    rw [h1024, ← Nat.pow_add]
    congr 1
    omega
  rw [hpow]
  exact Nat.max_eq_right Nat.one_le_two_pow

private theorem chainAsertWork_honest_schedule (start level : Nat) :
    ∀ (n h : Nat),
      chainAsertWork start level h (start + h) ((List.range n).map (fun i => start + h + i + 1)) =
        n * asertOfX level 0
  | 0, h => by simp [chainAsertWork]
  | n + 1, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, chainAsertWork]
    have hhead : asertDiff start level h (start + h) = asertOfX level 0 := by
      unfold asertDiff
      congr 1
      omega
    have htail_eq :
        List.map ((fun i => start + h + i + 1) ∘ (· + 1)) (List.range n) =
          (List.range n).map (fun i => start + (h + 1) + i + 1) := by
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp]
      omega
    have ht0 : start + h + 0 + 1 = start + (h + 1) := by omega
    rw [hhead, ht0, htail_eq, chainAsertWork_honest_schedule start level n (h + 1)]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private def asertRaw (level : Nat) (x : Int) : Nat :=
  let q : Int := x.ediv 1024
  let r : Nat := (x.emod 1024).toNat
  let e : Int := (level : Int) + q - 10
  if 0 ≤ e then
    (1024 + r) * 2 ^ e.toNat
  else
    (1024 + r) / 2 ^ (-e).toNat

private theorem asertOfX_le_one_add_raw (level : Nat) (x : Int) :
    asertOfX level x ≤ 1 + asertRaw level x := by
  unfold asertOfX asertRaw
  dsimp only
  omega

private def negWorkSum (level : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => negWorkSum level n + asertOfX level (-((n + 1 : Nat) : Int))

private def negRawSum (level : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => negRawSum level n + asertRaw level (-((n + 1 : Nat) : Int))

private theorem negWorkSum_le (level : Nat) :
    ∀ n : Nat, negWorkSum level n ≤ n + negRawSum level n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [negWorkSum, negRawSum]
    have ih := negWorkSum_le level n
    have hstep := asertOfX_le_one_add_raw level (-((n + 1 : Nat) : Int))
    omega

private theorem negRawSum_mono (level : Nat) {m n : Nat} (hle : m ≤ n) :
    negRawSum level m ≤ negRawSum level n := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    simp only [negRawSum]
    omega

private theorem chainAsertWork_replicate_neg (start level T_off : Nat) :
    ∀ (m h : Nat), h + m = T_off →
      chainAsertWork start level h (start + T_off) (List.replicate m (start + T_off)) =
        negWorkSum level m
  | 0, h, _ => by simp [chainAsertWork, negWorkSum]
  | m + 1, h, heq => by
    simp only [List.replicate_succ, chainAsertWork, negWorkSum]
    have hhead : asertDiff start level h (start + T_off) =
        asertOfX level (-((m + 1 : Nat) : Int)) := by
      unfold asertDiff
      congr 1
      omega
    rw [hhead, chainAsertWork_replicate_neg start level T_off m (h + 1) (by omega), Nat.add_comm]

private def sumRev1024 : Nat → Nat
  | 0 => 0
  | t + 1 => sumRev1024 t + (2047 - t)

private theorem two_mul_sumRev1024 :
    ∀ t : Nat, t ≤ 1024 → 2 * sumRev1024 t = t * (4095 - t)
  | 0, _ => rfl
  | t + 1, hle => by
    simp only [sumRev1024, Nat.mul_add]
    rw [two_mul_sumRev1024 t (by omega)]
    have h1 : (t + 1) * (4095 - (t + 1)) = t * (4094 - t) + (4094 - t) := by
      have hsub1 : 4095 - (t + 1) = 4094 - t := by omega
      rw [hsub1, Nat.add_mul, Nat.one_mul]
    have h2 : t * (4095 - t) = t * (4094 - t) + t := by
      have hsub : 4095 - t = (4094 - t) + 1 := by omega
      rw [hsub, Nat.mul_add, Nat.mul_one]
    omega

private theorem sumRev1024_full : sumRev1024 1024 = 1572352 := by
  have h := two_mul_sumRev1024 1024 (Nat.le_refl 1024)
  omega

private def sumRevDiv (d : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => sumRevDiv d t + (2047 - t) / 2 ^ d

private theorem pow_mul_sumRevDiv_le (d : Nat) :
    ∀ t : Nat, 2 ^ d * sumRevDiv d t ≤ sumRev1024 t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    simp only [sumRevDiv, sumRev1024, Nat.mul_add]
    have ih := pow_mul_sumRevDiv_le d t
    have hdiv := Nat.mul_div_le (2047 - t) (2 ^ d)
    omega

private theorem sumRevDiv_full_le (d : Nat) :
    sumRevDiv d 1024 ≤ 1572352 / 2 ^ d := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
  rw [← sumRev1024_full]
  exact pow_mul_sumRevDiv_le d 1024

private theorem sumRevDiv_zero_of_ge12 (d : Nat) (hd : 12 ≤ d) :
    ∀ t : Nat, sumRevDiv d t = 0
  | 0 => rfl
  | t + 1 => by
    simp only [sumRevDiv, sumRevDiv_zero_of_ge12 d hd t, Nat.zero_add]
    apply Nat.div_eq_of_lt
    have h2 : 2048 < 2 ^ 12 := by decide
    have hp : 2 ^ 12 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega

private theorem asertRaw_neg_bucket (level B t : Nat) (ht : t < 1024) :
    let x : Int := -((1024 * B + t + 1 : Nat) : Int)
    let e : Int := (level : Int) + (-((B + 1 : Nat) : Int)) - 10
    asertRaw level x =
      if 0 ≤ e then (2047 - t) * 2 ^ e.toNat else (2047 - t) / 2 ^ (-e).toNat := by
  dsimp only
  unfold asertRaw
  dsimp only
  have ⟨hs1, hs2, hs3⟩ := ediv_emod_1024 (-((1024 * B + t + 1 : Nat) : Int))
  have hq : (-((1024 * B + t + 1 : Nat) : Int)).ediv 1024 = -((B + 1 : Nat) : Int) := by omega
  have hr : (-((1024 * B + t + 1 : Nat) : Int)).emod 1024 = ((1023 - t : Nat) : Int) := by omega
  have hrn : ((-((1024 * B + t + 1 : Nat) : Int)).emod 1024).toNat = 1023 - t := by omega
  rw [hq, hrn]
  have hadd : 1024 + (1023 - t) = 2047 - t := by omega
  rw [hadd]

private theorem negRawSum_bucket_pos (level B : Nat) (hlev : 10 ≤ level)
    (hB : B + 1 ≤ level - 10) :
    ∀ t : Nat, t ≤ 1024 →
      negRawSum level (1024 * B + t) =
        negRawSum level (1024 * B) + sumRev1024 t * 2 ^ ((level - 10) - (B + 1))
  | 0, _ => by simp [sumRev1024]
  | t + 1, ht => by
    have hstep : 1024 * B + (t + 1) = (1024 * B + t) + 1 := by omega
    rw [hstep, negRawSum, negRawSum_bucket_pos level B hlev hB t (by omega)]
    have hraw := asertRaw_neg_bucket level B t (by omega)
    have he : 0 ≤ (level : Int) + (-((B + 1 : Nat) : Int)) - 10 := by omega
    have hen : ((level : Int) + (-((B + 1 : Nat) : Int)) - 10).toNat = (level - 10) - (B + 1) := by omega
    dsimp only at hraw
    simp only [he, ↓reduceIte, hen] at hraw
    rw [hraw, sumRev1024, Nat.add_mul, Nat.add_assoc]

private theorem negRawSum_bucket_neg (level B : Nat) (hlev : 10 ≤ level)
    (hB : level - 10 < B + 1) :
    ∀ t : Nat, t ≤ 1024 →
      negRawSum level (1024 * B + t) =
        negRawSum level (1024 * B) + sumRevDiv ((B + 1) - (level - 10)) t
  | 0, _ => by simp [sumRevDiv]
  | t + 1, ht => by
    have hstep : 1024 * B + (t + 1) = (1024 * B + t) + 1 := by omega
    rw [hstep, negRawSum, negRawSum_bucket_neg level B hlev hB t (by omega)]
    have hraw := asertRaw_neg_bucket level B t (by omega)
    have hne : ¬ (0 ≤ (level : Int) + (-((B + 1 : Nat) : Int)) - 10) := by omega
    have hen : (-((level : Int) + (-((B + 1 : Nat) : Int)) - 10)).toNat = (B + 1) - (level - 10) := by omega
    dsimp only at hraw
    simp only [hne, ↓reduceIte, hen] at hraw
    rw [hraw, sumRevDiv, Nat.add_assoc]

private theorem negRawSum_pos_buckets (level : Nat) (hlev : 10 ≤ level) :
    ∀ k : Nat, k ≤ level - 10 →
      negRawSum level (1024 * k) = 1572352 * (2 ^ (level - 10) - 2 ^ ((level - 10) - k))
  | 0, _ => by simp [negRawSum]
  | k + 1, hk => by
    have hmul : 1024 * (k + 1) = 1024 * k + 1024 := by omega
    rw [hmul, negRawSum_bucket_pos level k hlev hk 1024 (Nat.le_refl 1024),
        negRawSum_pos_buckets level hlev k (by omega), sumRev1024_full]
    have hpow_step : 2 ^ ((level - 10) - k) = 2 * 2 ^ ((level - 10) - (k + 1)) := by
      have heq : (level - 10) - k = ((level - 10) - (k + 1)) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    have hpow_le : 2 ^ ((level - 10) - k) ≤ 2 ^ (level - 10) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hsub_step :
        (2 ^ (level - 10) - 2 ^ ((level - 10) - k)) + 2 ^ ((level - 10) - (k + 1)) =
          2 ^ (level - 10) - 2 ^ ((level - 10) - (k + 1)) := by omega
    rw [← Nat.mul_add, hsub_step]

private def negTailBound : Nat → Nat
  | 0 => 0
  | d + 1 => negTailBound d + 1572352 / 2 ^ (d + 1)

private theorem negTailBound_11_le : negTailBound 11 ≤ 1572352 := by
  decide

private theorem negRawSum_neg_buckets (level : Nat) (hlev : 10 ≤ level) :
    ∀ d : Nat,
      negRawSum level (1024 * ((level - 10) + d)) ≤
        negRawSum level (1024 * (level - 10)) + negTailBound d
  | 0 => by simp [negTailBound]
  | d + 1 => by
    have hmul : 1024 * ((level - 10) + (d + 1)) = 1024 * ((level - 10) + d) + 1024 := by omega
    rw [hmul, negRawSum_bucket_neg level ((level - 10) + d) hlev (by omega) 1024 (Nat.le_refl 1024)]
    have hsub : (level - 10) + d + 1 - (level - 10) = d + 1 := by omega
    rw [hsub]
    have ih := negRawSum_neg_buckets level hlev d
    have hdiv := sumRevDiv_full_le (d + 1)
    simp only [negTailBound]
    omega

private theorem negRawSum_const_after_11 (level : Nat) (hlev : 10 ≤ level) :
    ∀ j : Nat,
      negRawSum level (1024 * ((level - 10) + 11 + j)) =
        negRawSum level (1024 * ((level - 10) + 11))
  | 0 => rfl
  | j + 1 => by
    have hmul : 1024 * ((level - 10) + 11 + (j + 1)) =
        1024 * ((level - 10) + 11 + j) + 1024 := by omega
    rw [hmul, negRawSum_bucket_neg level ((level - 10) + 11 + j) hlev (by omega) 1024 (Nat.le_refl 1024)]
    rw [sumRevDiv_zero_of_ge12 _ (by omega), Nat.add_zero]
    exact negRawSum_const_after_11 level hlev j

private theorem negRawSum_universal_bound (level m : Nat) (hlev : 10 ≤ level) :
    negRawSum level m ≤ 1536 * 2 ^ level := by
  let M : Nat := level - 10
  let B : Nat := max (M + 11) (m / 1024 + 1)
  have hm_le : m ≤ 1024 * B := by
    have hB : m / 1024 + 1 ≤ B := Nat.le_max_right _ _
    omega
  have hB_ge : M + 11 ≤ B := Nat.le_max_left _ _
  have hB_eq : B = M + 11 + (B - (M + 11)) := by omega
  have h1 := negRawSum_mono level hm_le
  rw [hB_eq, negRawSum_const_after_11 level hlev (B - (M + 11))] at h1
  have h2 := negRawSum_neg_buckets level hlev 11
  have h3 := negRawSum_pos_buckets level hlev M (Nat.le_refl M)
  have hM0 : M - M = 0 := Nat.sub_self M
  rw [hM0, Nat.pow_zero] at h3
  have htail := negTailBound_11_le
  have hposM : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have htele : 1572352 * (2 ^ M - 1) + 1572352 = 1572352 * 2 ^ M := by
    calc 1572352 * (2 ^ M - 1) + 1572352
        = 1572352 * (2 ^ M - 1) + 1572352 * 1 := by rw [Nat.mul_one]
      _ = 1572352 * ((2 ^ M - 1) + 1) := by rw [← Nat.mul_add]
      _ = 1572352 * 2 ^ M := by congr 1; omega
  have hcoeff : 1572352 * 2 ^ M ≤ 1536 * 2 ^ level := by
    have hpow : 1536 * 2 ^ level = (1536 * 1024) * 2 ^ M := by
      have hlev_eq : level = 10 + M := by omega
      have h1024 : 1024 = 2 ^ 10 := by decide
      rw [hlev_eq, Nat.pow_add, ← h1024, Nat.mul_assoc]
    rw [hpow]
    exact Nat.mul_le_mul_right (2 ^ M) (by decide)
  have hstep1 : negRawSum level m ≤ negRawSum level (1024 * (level - 10)) + negTailBound 11 :=
    Nat.le_trans h1 h2
  have hstep2 : negRawSum level (1024 * (level - 10)) + negTailBound 11 ≤ 1572352 * 2 ^ M := by
    rw [h3]
    exact Nat.le_trans (Nat.add_le_add_left htail _) (Nat.le_of_eq htele)
  exact Nat.le_trans (Nat.le_trans hstep1 hstep2) hcoeff

/-- **Sharp Refutation Theorem (`asert_timestampJump_refutes_lengthForkChoice`)**:
Even enforcing timestamp monotonicity (`prevT ≤ t`) and `LEAD = 8` (`t ≤ start + H + 8`), for any
`10 ≤ level` the timestamp-jumping adversarial schedule `advTs := List.replicate (H + 8) (start + H + 8)`
is strictly *longer* than the honest `H`-block schedule (`H + 8 > H`), yet its total cumulative ASERT
work is bounded by `1537 * 2^level + (H + 7)` (vs. honest work `≥ H * 2^level`). Consequently,
longest-chain (`c.length`) fork choice is unsound under Kindelia ASERT! -/
theorem asert_timestampJump_refutes_lengthForkChoice
    (start level H : Nat) (hlev : 10 ≤ level) :
    let honestTs := (List.range H).map (fun i => start + i + 1)
    let advTs := List.replicate (H + 8) (start + H + 8)
    (∀ t ∈ advTs, start ≤ t ∧ t ≤ start + H + 8) ∧
    isMonotoneTs start advTs ∧
    honestTs.length < advTs.length ∧
    H * 2 ^ level ≤ chainAsertWork start level 0 start honestTs ∧
    chainAsertWork start level 0 start advTs ≤ 1537 * 2 ^ level + (H + 7) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht
    exact ⟨by omega, Nat.le_refl _⟩
  · exact isMonotoneTs_replicate start (start + H + 8) (by omega) (H + 8)
  · simp
  · have hhon := chainAsertWork_honest_schedule start level H 0
    have h0 : asertOfX level 0 = 2 ^ level := asertOfX_zero level hlev
    rw [Nat.add_zero, h0] at hhon
    rw [hhon]
    exact Nat.le_refl _
  · have hsplit : List.replicate (H + 8) (start + H + 8) =
        (start + H + 8) :: List.replicate (H + 7) (start + H + 8) := rfl
    rw [hsplit, chainAsertWork]
    have hhead : asertDiff start level 0 start = 2 ^ level := by
      have h0 : asertDiff start level 0 start = asertOfX level 0 := by
        unfold asertDiff; congr 1; omega
      rw [h0, asertOfX_zero level hlev]
    have htail :
        chainAsertWork start level 1 (start + (H + 8)) (List.replicate (H + 7) (start + (H + 8))) =
          negWorkSum level (H + 7) :=
      chainAsertWork_replicate_neg start level (H + 8) (H + 7) 1 (by omega)
    have hassoc : start + H + 8 = start + (H + 8) := by omega
    rw [hhead, hassoc, htail]
    have h1 := negWorkSum_le level (H + 7)
    have h2 := negRawSum_universal_bound level (H + 7) hlev
    omega

/-- Corollary: for any `10 ≤ level` and `1539 ≤ H`, the strictly longer timestamp-jump schedule
`advTs` requires strictly *less* cumulative ASERT work than the shorter honest schedule `honestTs`. -/
theorem asert_timestampJump_strictly_cheaper
    (start level H : Nat) (hlev : 10 ≤ level) (hH : 1539 ≤ H) :
    let honestTs := (List.range H).map (fun i => start + i + 1)
    let advTs := List.replicate (H + 8) (start + H + 8)
    honestTs.length < advTs.length ∧
    chainAsertWork start level 0 start advTs < chainAsertWork start level 0 start honestTs := by
  have ⟨_, _, hlen, hhon, hadv⟩ := asert_timestampJump_refutes_lengthForkChoice start level H hlev
  refine ⟨hlen, ?_⟩
  have hpow : 1024 ≤ 2 ^ level := by
    calc 1024 = 2 ^ 10 := by decide
      _ ≤ 2 ^ level := Nat.pow_le_pow_right (by decide) hlev
  have hgap : 1024 * (H - 1537) ≤ (H - 1537) * 2 ^ level := by
    rw [Nat.mul_comm (H - 1537) (2 ^ level)]
    exact Nat.mul_le_mul_right (H - 1537) hpow
  have hmul_sub : H * 2 ^ level = 1537 * 2 ^ level + (H - 1537) * 2 ^ level := by
    rw [← Nat.add_mul]
    exact congrArg (· * 2 ^ level) (by omega)
  have hlin : H + 7 < 1024 * (H - 1537) := by omega
  have hlt : 1537 * 2 ^ level + (H + 7) < H * 2 ^ level := by omega
  exact Nat.lt_of_le_of_lt hadv (Nat.lt_of_lt_of_le hlt hhon)

end Kindliad.Chain
