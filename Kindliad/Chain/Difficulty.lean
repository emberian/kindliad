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

end Kindliad.Chain
