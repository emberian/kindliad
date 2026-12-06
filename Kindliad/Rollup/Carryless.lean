import Kindliad.Tactics

/-!
# Binary-Field Carryless Arithmetic (`*~`, `*^~`) & `GF(2^64)` Pentanomial Reduction

Formal specification and algebraic metatheory for `SpecMode::Rollup`'s total 64-bit carryless
multiplication opcodes (`*~` = `clmulLo`, `*^~` = `clmulHi`, matching ARM64 `PMULL` and x86-64
`PCLMULQDQ` bit-for-bit) and fast `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` field
multiplication:

1. **Exact 128-Bit Polynomial Product (`clmul128`) & 64-Bit Split (`clmulLo`, `clmulHi`)**:
   - Bitwise convolution formula (`clmul128_getLsbD`);
   - Identity & zero laws (`clmul128_zero_left`, `clmul128_zero_right`, `clmul128_one_left`,
     `clmul128_one_right`);
   - $\mathbb{F}_2$-bilinearity over `^^^` (`clmul128_xor_left`, `clmul128_xor_right`);
   - Commutativity (`clmul128_comm`);
   - Degree bound (`clmul128_getLsbD_127`: degree `≤ 63 + 63 = 126 < 127`, so `clmulHi` bit 63
     is unconditionally `false`).
2. **Exact Textbook Polynomial Long Division (`polyMod64`) Modulo `X^64 + X^4 + X^3 + X + 1`**:
   - Constructive Euclidean division (`polyMod64_euclidean`) and remainder uniqueness
     (`polyMod64_unique`), proving `X^64 ≡ X^4 + X^3 + X + 1` (`polyMod64_x64`) and
     $\mathbb{F}_2$-linearity (`polyMod64_xor`).
3. **Fast Pentanomial `GF(2^64)` Multiplication (`gf2_64_mul`) & Full Ring Laws**:
   - Implemented via 2 carryless multiplies + shifts/XORs (`lo = a *~ b`, `hi = a *^~ b`,
     `q = (hi >>> 60) ^^^ (hi >>> 61)`, `lo ^^^ ((hi ^^^ q) *~ 0x1b)`), alongside pure-shift
     reduction (`gf2_64_mul_shifts`), 3-clmul shift-free reduction (`gf2_64_mul_clmulOnly`), and
     the 64-iteration shift-and-XOR bit loop (`gf2_64_mul_bitLoop`) without `clmul`;
   - Proves exact reduction equivalence (`gf2_64_mul_eq_polyMod`, `gf2_64_mul_shifts_eq`,
     `gf2_64_mul_clmulOnly_eq`, `gf2_64_mul_eq_bitLoop`), commutativity (`gf2_64_mul_comm`),
     distributivity (`gf2_64_mul_distrib`, `gf2_64_mul_distrib_left`, `gf2_64_mul_distrib_right`),
     and associativity (`gf2_64_mul_assoc`), with pure kernel-checked proofs and zero
     `Classical.choice`.
-/

namespace Kindliad.Rollup

open Kindliad.Tactics
open scoped Kindliad.Tactics.BvBitSimps

/-! ## §1. Finite Boolean XOR-Range Algebra & `BitVec` Helpers -/

/-- Fold `xor` across `f 0, f 1, ..., f (n - 1)`. -/
def xorRange (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xor (xorRange f n) (f n)

private theorem xorRange_congr {f g : Nat → Bool} {n : Nat}
    (h : ∀ i < n, f i = g i) : xorRange f n = xorRange g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem xorRange_false (n : Nat) : xorRange (fun _ => false) n = false := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xorRange, ih]

private theorem xorRange_eq_false_of_all_false {f : Nat → Bool} {n : Nat}
    (h : ∀ i < n, f i = false) : xorRange f n = false :=
  (xorRange_congr h).trans (xorRange_false n)

private theorem xorRange_extend {f : Nat → Bool} {n m : Nat}
    (hle : n ≤ m) (hzero : ∀ i, n ≤ i → i < m → f i = false) :
    xorRange f m = xorRange f n := by
  induction hle with
  | refl => rfl
  | @step k hnk ih =>
    simp only [xorRange, hzero k hnk (Nat.lt_succ_self k), Bool.xor_false]
    exact ih (fun i hni hik => hzero i hni (Nat.lt_succ_of_lt hik))

private theorem xorRange_succ_shift (f : Nat → Bool) (n : Nat) :
    xor (f 0) (xorRange (fun j => f (j + 1)) n) = xorRange f (n + 1) := by
  induction n with
  | zero => simp [xorRange]
  | succ k ih =>
    change xor (f 0) (xor (xorRange (fun j => f (j + 1)) k) (f (k + 1))) =
      xor (xorRange f (k + 1)) (f (k + 1))
    rw [← Bool.xor_assoc, ih]

private theorem xorRange_rev (f : Nat → Bool) :
    ∀ n : Nat, xorRange (fun i => f (n - 1 - i)) n = xorRange f n
  | 0 => rfl
  | n + 1 => by
    have h0 : n + 1 - 1 - n = 0 := by omega
    have hshift : ∀ i < n, f (n + 1 - 1 - i) = f (n - 1 - i + 1) := by
      intro i hi
      congr 1
      omega
    change xor (xorRange (fun i => f (n + 1 - 1 - i)) n) (f (n + 1 - 1 - n)) = xorRange f (n + 1)
    rw [h0, xorRange_congr hshift, xorRange_rev (fun j => f (j + 1)) n, Bool.xor_comm,
        xorRange_succ_shift f n]

private theorem redConst_getLsbD_ge5 {w : Nat} {i : Nat} (h : 5 ≤ i) :
    (0x1b#w : BitVec w).getLsbD i = false := by
  by_cases hiw : i < w
  · have hlt : (0x1b#w).toNat < 2 ^ 5 := by
      have : (0x1b#w).toNat = 27 % 2 ^ w := BitVec.toNat_ofNat 27 w
      have hle : 27 % 2 ^ w ≤ 27 := Nat.mod_le 27 (2 ^ w)
      omega
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h))
  · exact bv_getLsbD_ge _ (by omega)

/-! ## §2. 128-Bit Carryless Multiplication (`clmul128`) & 64-Bit `Rollup` Opcodes (`clmulLo`, `clmulHi`) -/

/-- Partial 128-bit carryless product summing `a[i] * (b <<< i)` over `0 ≤ i < n`. -/
def clmul128Aux (a b : BitVec 64) : Nat → BitVec 128
  | 0 => 0#128
  | n + 1 =>
    let prev := clmul128Aux a b n
    if a.getLsbD n then
      prev ^^^ ((b.setWidth 128) <<< n)
    else
      prev

/-- Full 128-bit carryless polynomial product in `GF(2)[X]` (`PMULL` / `PCLMULQDQ` exact model). -/
def clmul128 (a b : BitVec 64) : BitVec 128 :=
  clmul128Aux a b 64

/-- Low 64 bits of carryless multiplication (`*~` in `SpecMode::Rollup`, matching `PMULL`/`PCLMULQDQ`). -/
@[inline] def clmulLo (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec ((clmul128 a.toBitVec b.toBitVec).setWidth 64)

/-- High 64 bits of carryless multiplication (`*^~` in `SpecMode::Rollup`, matching `PMULL`/`PCLMULQDQ`). -/
@[inline] def clmulHi (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (((clmul128 a.toBitVec b.toBitVec) >>> 64).setWidth 64)

private theorem clmul128Aux_getLsbD (a b : BitVec 64) (k : Nat) (hk : k < 128) :
    ∀ n : Nat,
      (clmul128Aux a b n).getLsbD k =
        xorRange (fun i => a.getLsbD i && (decide (i ≤ k) && b.getLsbD (k - i))) n
  | 0 => by simp [clmul128Aux, xorRange]
  | n + 1 => by
    simp only [clmul128Aux, xorRange]
    cases ha : a.getLsbD n
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
      exact clmul128Aux_getLsbD a b k hk n
    · simp only [↓reduceIte, Bool.true_and, BitVec.getLsbD_xor]
      rw [clmul128Aux_getLsbD a b k hk n, bv_getLsbD_shl _ n k hk]
      by_cases hnk : n ≤ k
      · rw [ite_pos hnk, bv_getLsbD_setWidth b (k - n) (by omega)]
        simp [hnk]
      · simp [hnk]

/-- **Exact Bitwise Convolution Formula (`clmul128_getLsbD`)**:
Bit `k < 128` of `clmul128 a b` equals the `GF(2)` sum `⨁_{0 ≤ i < 64, i ≤ k} (a[i] ∧ b[k - i])`. -/
theorem clmul128_getLsbD (a b : BitVec 64) (k : Nat) (hk : k < 128) :
    (clmul128 a b).getLsbD k =
      xorRange (fun i => a.getLsbD i && (decide (i ≤ k) && b.getLsbD (k - i))) 64 :=
  clmul128Aux_getLsbD a b k hk 64

private theorem clmul128Aux_zero_left (b : BitVec 64) :
    ∀ n : Nat, clmul128Aux 0#64 b n = 0#128
  | 0 => rfl
  | n + 1 => by simp [clmul128Aux, clmul128Aux_zero_left b n]

/-- Left zero annihilator: `0 *~ b = 0`. -/
theorem clmul128_zero_left (b : BitVec 64) : clmul128 0#64 b = 0#128 :=
  clmul128Aux_zero_left b 64

private theorem clmul128Aux_zero_right (a : BitVec 64) :
    ∀ n : Nat, clmul128Aux a 0#64 n = 0#128
  | 0 => rfl
  | n + 1 => by
    simp only [clmul128Aux, clmul128Aux_zero_right a n]
    have h0 : (0#64 : BitVec 64).setWidth 128 = 0#128 := rfl
    rw [h0]
    cases a.getLsbD n <;> simp

/-- Right zero annihilator: `a *~ 0 = 0`. -/
theorem clmul128_zero_right (a : BitVec 64) : clmul128 a 0#64 = 0#128 :=
  clmul128Aux_zero_right a 64

private theorem clmul128Aux_one_left (b : BitVec 64) :
    ∀ n : Nat, 1 ≤ n → clmul128Aux 1#64 b n = b.setWidth 128
  | 0, h => nomatch h
  | 1, _ => by simp [clmul128Aux]
  | n + 2, _ => by
    have hbit : (1#64 : BitVec 64).getLsbD (n + 1) = false := by
      simp [BitVec.getLsbD_one]
    simp only [clmul128Aux, hbit, Bool.false_eq_true, ↓reduceIte]
    exact clmul128Aux_one_left b (n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- Left multiplicative identity: `1 *~ b = zeroExtend b`. -/
theorem clmul128_one_left (b : BitVec 64) : clmul128 1#64 b = b.setWidth 128 :=
  clmul128Aux_one_left b 64 (by decide)

private theorem clmul128Aux_xor_left (a1 a2 b : BitVec 64) :
    ∀ n : Nat, clmul128Aux (a1 ^^^ a2) b n = clmul128Aux a1 b n ^^^ clmul128Aux a2 b n
  | 0 => by simp [clmul128Aux]
  | n + 1 => by
    simp only [clmul128Aux, BitVec.getLsbD_xor, clmul128Aux_xor_left a1 a2 b n]
    cases a1.getLsbD n <;> cases a2.getLsbD n
    · simp
    · simp [BitVec.xor_assoc]
    · simp [bv_xor_comm_assoc]
    · simp [bv_xor_four]

/-- **Left `GF(2)`-Distributivity (`clmul128_xor_left`)**:
`clmul128 (a1 ^^^ a2) b = clmul128 a1 b ^^^ clmul128 a2 b`. -/
theorem clmul128_xor_left (a1 a2 b : BitVec 64) :
    clmul128 (a1 ^^^ a2) b = clmul128 a1 b ^^^ clmul128 a2 b :=
  clmul128Aux_xor_left a1 a2 b 64

private theorem setWidth_xor_shiftLeft (b1 b2 : BitVec 64) (n : Nat) :
    ((b1 ^^^ b2).setWidth 128) <<< n =
      ((b1.setWidth 128) <<< n) ^^^ ((b2.setWidth 128) <<< n) := by
  bv_bit_ext k hk [BitVec.getLsbD_shiftLeft]
  by_cases hkn : k < n <;> simp [hkn, show k - n < 128 by omega]

private theorem clmul128Aux_xor_right (a b1 b2 : BitVec 64) :
    ∀ n : Nat, clmul128Aux a (b1 ^^^ b2) n = clmul128Aux a b1 n ^^^ clmul128Aux a b2 n
  | 0 => by simp [clmul128Aux]
  | n + 1 => by
    simp only [clmul128Aux, clmul128Aux_xor_right a b1 b2 n]
    cases a.getLsbD n
    · simp
    · simp only [↓reduceIte, setWidth_xor_shiftLeft]
      exact bv_xor_interleave _ _ _ _

/-- **Right `GF(2)`-Distributivity (`clmul128_xor_right`)**:
`clmul128 a (b1 ^^^ b2) = clmul128 a b1 ^^^ clmul128 a b2`. -/
theorem clmul128_xor_right (a b1 b2 : BitVec 64) :
    clmul128 a (b1 ^^^ b2) = clmul128 a b1 ^^^ clmul128 a b2 :=
  clmul128Aux_xor_right a b1 b2 64

/-- **Commutativity (`clmul128_comm`)**: `clmul128 a b = clmul128 b a`. -/
theorem clmul128_comm (a b : BitVec 64) : clmul128 a b = clmul128 b a := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [clmul128_getLsbD a b k hk, clmul128_getLsbD b a k hk]
  let fa : Nat → Bool := fun i => a.getLsbD i && (decide (i ≤ k) && b.getLsbD (k - i))
  let fb : Nat → Bool := fun i => b.getLsbD i && (decide (i ≤ k) && a.getLsbD (k - i))
  have hExtA : xorRange fa 64 = xorRange fa (k + 1) := by
    by_cases h64 : 64 ≤ k + 1
    · exact (xorRange_extend h64 fun i h64i _ => by
        simp [fa, bv_getLsbD_ge a h64i]).symm
    · have hle : k + 1 ≤ 64 := by omega
      exact xorRange_extend hle fun i hki _ => by
        have hnot : ¬ (i ≤ k) := by omega
        simp [fa, hnot]
  have hExtB : xorRange fb 64 = xorRange fb (k + 1) := by
    by_cases h64 : 64 ≤ k + 1
    · exact (xorRange_extend h64 fun i h64i _ => by
        simp [fb, bv_getLsbD_ge b h64i]).symm
    · have hle : k + 1 ≤ 64 := by omega
      exact xorRange_extend hle fun i hki _ => by
        have hnot : ¬ (i ≤ k) := by omega
        simp [fb, hnot]
  rw [hExtA, hExtB, ← xorRange_rev fb (k + 1)]
  apply xorRange_congr
  intro i hi
  have hik : i ≤ k := by omega
  have hki : k - i ≤ k := by omega
  have hsub1 : k + 1 - 1 - i = k - i := by omega
  have hsub2 : k - (k - i) = i := by omega
  simp only [fa, fb, hsub1, hik, hki, hsub2, decide_true, Bool.true_and, Bool.and_comm]

/-- Right multiplicative identity: `a *~ 1 = zeroExtend a`. -/
theorem clmul128_one_right (a : BitVec 64) : clmul128 a 1#64 = a.setWidth 128 := by
  rw [clmul128_comm, clmul128_one_left]

/-- **High-Bit Degree Bound (`clmul128_getLsbD_127`)**:
Multiplying two polynomials of degree `≤ 63` yields degree `≤ 126 < 127`, so bit `127` is always
`false` (`0`). -/
theorem clmul128_getLsbD_127 (a b : BitVec 64) : (clmul128 a b).getLsbD 127 = false := by
  rw [clmul128_getLsbD a b 127 (by decide)]
  apply xorRange_eq_false_of_all_false
  intro i hi
  simp [bv_getLsbD_ge b (by omega : 64 ≤ 127 - i)]

/-- Bit `63` of `clmulHi a b` (`a *^~ b`) is unconditionally `false` (`clmulHi a b < 2^63`). -/
theorem clmulHi_msb_false (a b : UInt64) : (clmulHi a b).toBitVec.getLsbD 63 = false := by
  simp only [clmulHi, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  exact clmul128_getLsbD_127 a.toBitVec b.toBitVec

/-- Exact 128-bit reconstruction from the two 64-bit `SpecMode::Rollup` outputs `clmulLo` (`*~`)
and `clmulHi` (`*^~`). -/
theorem clmul128_reconstruct (a b : UInt64) :
    clmul128 a.toBitVec b.toBitVec =
      (clmulLo a b).toBitVec.setWidth 128 ^^^ ((clmulHi a b).toBitVec.setWidth 128 <<< 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_xor, bv_getLsbD_setWidth _ k hk, bv_getLsbD_shl _ 64 k hk]
  simp only [clmulLo, clmulHi, UInt64.toBitVec_ofBitVec]
  by_cases h64 : k < 64
  · have hnot : ¬ (64 ≤ k) := by omega
    rw [ite_neg hnot, bv_getLsbD_setWidth _ k h64, Bool.xor_false]
  · have hge : 64 ≤ k := by omega
    have hlo0 : ((clmul128 a.toBitVec b.toBitVec).setWidth 64).getLsbD k = false :=
      bv_getLsbD_ge _ hge
    rw [ite_pos hge, hlo0, Bool.false_xor, bv_getLsbD_setWidth _ (k - 64) (by omega),
        bv_getLsbD_setWidth _ (k - 64) (by omega), BitVec.getLsbD_ushiftRight]
    have hadd : 64 + (k - 64) = k := by omega
    rw [hadd]

/-- Commutativity and bilinearity lifted to `clmulLo` (`*~`) and `clmulHi` (`*^~`). -/
theorem clmulLo_comm (a b : UInt64) : clmulLo a b = clmulLo b a := by
  simp [clmulLo, clmul128_comm]

theorem clmulHi_comm (a b : UInt64) : clmulHi a b = clmulHi b a := by
  simp [clmulHi, clmul128_comm]

theorem clmulLo_zero_left (b : UInt64) : clmulLo 0 b = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp [clmulLo, clmul128_zero_left]

theorem clmulLo_zero_right (a : UInt64) : clmulLo a 0 = 0 := by
  rw [clmulLo_comm, clmulLo_zero_left]

theorem clmulHi_zero_left (b : UInt64) : clmulHi 0 b = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp [clmulHi, clmul128_zero_left]

theorem clmulHi_zero_right (a : UInt64) : clmulHi a 0 = 0 := by
  rw [clmulHi_comm, clmulHi_zero_left]

theorem clmulLo_one_left (b : UInt64) : clmulLo 1 b = b := by
  bv_bit_ext k hk [clmulLo, clmul128_one_left]
  simp [show k < 128 by omega]

theorem clmulLo_one_right (a : UInt64) : clmulLo a 1 = a := by
  rw [clmulLo_comm, clmulLo_one_left]

theorem clmulHi_one_left (b : UInt64) : clmulHi 1 b = 0 := by
  bv_bit_ext k hk [clmulHi, clmul128_one_left]
  simp [show 64 + k < 128 by omega]

theorem clmulHi_one_right (a : UInt64) : clmulHi a 1 = 0 := by
  rw [clmulHi_comm, clmulHi_one_left]

theorem clmulLo_xor_left (a1 a2 b : UInt64) :
    clmulLo (a1 ^^^ a2) b = clmulLo a1 b ^^^ clmulLo a2 b := by
  bv_bit_ext [clmulLo, clmul128_xor_left]

theorem clmulLo_xor_right (a b1 b2 : UInt64) :
    clmulLo a (b1 ^^^ b2) = clmulLo a b1 ^^^ clmulLo a b2 := by
  rw [clmulLo_comm, clmulLo_xor_left, clmulLo_comm b1 a, clmulLo_comm b2 a]

theorem clmulHi_xor_left (a1 a2 b : UInt64) :
    clmulHi (a1 ^^^ a2) b = clmulHi a1 b ^^^ clmulHi a2 b := by
  bv_bit_ext [clmulHi, clmul128_xor_left]

theorem clmulHi_xor_right (a b1 b2 : UInt64) :
    clmulHi a (b1 ^^^ b2) = clmulHi a b1 ^^^ clmulHi a b2 := by
  rw [clmulHi_comm, clmulHi_xor_left, clmulHi_comm b1 a, clmulHi_comm b2 a]

/-! ## §3. Exact Polynomial Reduction Modulo `X^64 + X^4 + X^3 + X + 1` in `GF(2)[X]` -/

/-- Pentanomial low-order reduction constant `R(X) = X^4 + X^3 + X + 1 = 0x1b`. -/
abbrev gf2_64_redConst : UInt64 := 0x1b

/-- Irreducible pentanomial `P(X) = X^64 + X^4 + X^3 + X + 1` represented in 128 bits. -/
def gf2_64_modPoly128 : BitVec 128 :=
  (1#128 <<< 64) ^^^ 0x1b#128

/-- Exact product `q(X) * P(X) = q(X) * X^64 + q(X) * (X^4 + X^3 + X + 1)` in `GF(2)[X]`
for any `q : BitVec 64` (degree `≤ 63 + 64 = 127`, fitting cleanly in `BitVec 128`). -/
def polyMulP (q : BitVec 64) : BitVec 128 :=
  (q.setWidth 128 <<< 64) ^^^ clmul128 q 0x1b#64

/-- Top-down textbook binary polynomial long-division remainder step modulo `P(X)`, eliminating
coefficients from degree `64 + k - 1` down to `64`. -/
def polyModAux : Nat → BitVec 128 → BitVec 128
  | 0, p => p
  | k + 1, p =>
    let p' := if p.getLsbD (64 + k) then p ^^^ (gf2_64_modPoly128 <<< k) else p
    polyModAux k p'

/-- Matching top-down polynomial long-division quotient accumulator. -/
def polyDivAux : Nat → BitVec 128 → BitVec 64 → BitVec 64
  | 0, _, q => q
  | k + 1, p, q =>
    if p.getLsbD (64 + k) then
      polyDivAux k (p ^^^ (gf2_64_modPoly128 <<< k)) (q ^^^ (1#64 <<< k))
    else
      polyDivAux k p q

/-- Exact textbook polynomial remainder `p mod (X^64 + X^4 + X^3 + X + 1)` in `GF(2)[X]`. -/
def polyMod64 (p : BitVec 128) : BitVec 64 :=
  (polyModAux 64 p).setWidth 64

/-- Exact textbook polynomial quotient `p / (X^64 + X^4 + X^3 + X + 1)` in `GF(2)[X]`. -/
def polyDiv64 (p : BitVec 128) : BitVec 64 :=
  polyDivAux 64 p 0#64

private theorem polyMulP_zero : polyMulP 0#64 = 0#128 := by
  simp [polyMulP, clmul128_zero_left]

private theorem polyMulP_xor (q1 q2 : BitVec 64) :
    polyMulP (q1 ^^^ q2) = polyMulP q1 ^^^ polyMulP q2 := by
  unfold polyMulP
  rw [clmul128_xor_left, setWidth_xor_shiftLeft]
  exact bv_xor_interleave _ _ _ _

private theorem pow2_getLsbD {w : Nat} (k r : Nat) (hk : k < w) (hr : r < w) :
    (1#w <<< k).getLsbD r = decide (r = k) := by
  rw [bv_getLsbD_shl (1#w) k r hr]
  by_cases hrk : r = k
  · subst hrk
    have h0 : 0 < w := by omega
    simp [h0]
  · by_cases hkr : k ≤ r
    · have hne : r - k ≠ 0 := by omega
      simp [hkr, hne, hrk]
    · simp [hkr, hrk]

private theorem clmul128_pow2_left (k : Nat) (hk : k < 64) (b : BitVec 64) :
    clmul128 (1#64 <<< k) b = (b.setWidth 128) <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [clmul128_getLsbD (1#64 <<< k) b j hj, bv_getLsbD_shl _ k j hj]
  have hsingle : ∀ m, m ≤ 64 →
      xorRange (fun i => (1#64 <<< k).getLsbD i && (decide (i ≤ j) && b.getLsbD (j - i))) m =
        if k < m then decide (k ≤ j) && b.getLsbD (j - k) else false := by
    intro m hm
    induction m with
    | zero => simp [xorRange]
    | succ r ih =>
      simp only [xorRange, ih (Nat.le_of_succ_le hm), pow2_getLsbD k r hk (by omega)]
      by_cases hrk : r = k
      · subst hrk
        have hnot : ¬ (r < r) := Nat.lt_irrefl r
        have hlt : r < r + 1 := Nat.lt_succ_self r
        simp [hnot, hlt]
      · by_cases hkr : k < r
        · have hkr1 : k < r + 1 := by omega
          rw [ite_pos hkr, ite_pos hkr1, decide_eq_false hrk, Bool.false_and, Bool.xor_false]
        · have hkr1 : ¬ (k < r + 1) := by omega
          rw [ite_neg hkr, ite_neg hkr1, decide_eq_false hrk, Bool.false_and, Bool.xor_false]
  rw [hsingle 64 (Nat.le_refl 64), ite_pos hk]
  by_cases hkj : k ≤ j
  · rw [ite_pos hkj, bv_getLsbD_setWidth b (j - k) (by omega)]
    simp [hkj]
  · simp [hkj]

private theorem polyMulP_pow2 (k : Nat) (hk : k < 64) :
    polyMulP (1#64 <<< k) = gf2_64_modPoly128 <<< k := by
  unfold polyMulP gf2_64_modPoly128
  rw [clmul128_pow2_left k hk 0x1b#64]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_xor, bv_getLsbD_shl _ 64 j hj, bv_getLsbD_shl _ k j hj,
      bv_getLsbD_shl _ k j hj]
  by_cases hkj : k ≤ j
  · rw [ite_pos hkj, ite_pos hkj, BitVec.getLsbD_xor, bv_getLsbD_shl _ 64 (j - k) (by omega),
        bv_getLsbD_setWidth (0x1b#64) (j - k) (by omega)]
    have h1b : (0x1b#64 : BitVec 64).getLsbD (j - k) = (0x1b#128 : BitVec 128).getLsbD (j - k) := by
      have : (0x1b#128 : BitVec 128) = (0x1b#64).setWidth 128 := rfl
      rw [this, bv_getLsbD_setWidth _ (j - k) (by omega)]
    rw [h1b]
    congr 1
    by_cases h64 : 64 ≤ j
    · rw [ite_pos h64, bv_getLsbD_setWidth _ (j - 64) (by omega),
          pow2_getLsbD k (j - 64) hk (by omega)]
      by_cases h64k : 64 ≤ j - k
      · rw [ite_pos h64k, BitVec.getLsbD_one]
        by_cases hjk : j - 64 = k
        · have h0 : j - k - 64 = 0 := by omega
          simp [hjk, h0]
        · have h0 : j - k - 64 ≠ 0 := by omega
          simp [hjk, h0]
      · rw [ite_neg h64k]
        have hne : j - 64 ≠ k := by omega
        simp [hne]
    · rw [ite_neg h64]
      have h64k : ¬ (64 ≤ j - k) := by omega
      rw [ite_neg h64k]
  · rw [ite_neg hkj, ite_neg hkj, Bool.xor_false]
    by_cases h64 : 64 ≤ j
    · rw [ite_pos h64, bv_getLsbD_setWidth _ (j - 64) (by omega),
          pow2_getLsbD k (j - 64) hk (by omega)]
      have hne : j - 64 ≠ k := by omega
      simp [hne]
    · rw [ite_neg h64]

private theorem modPoly128_shift_getLsbD_ge (k j : Nat) (hk : k < 64) (hj : 64 + k < j) :
    (gf2_64_modPoly128 <<< k).getLsbD j = false := by
  by_cases hj128 : j < 128
  · rw [bv_getLsbD_shl gf2_64_modPoly128 k j hj128, ite_pos (by omega : k ≤ j)]
    unfold gf2_64_modPoly128
    rw [BitVec.getLsbD_xor, bv_getLsbD_shl (1#128) 64 (j - k) (by omega),
        ite_pos (by omega : 64 ≤ j - k), BitVec.getLsbD_one, redConst_getLsbD_ge5 (by omega)]
    have hne : j - k - 64 ≠ 0 := by omega
    simp [hne]
  · exact bv_getLsbD_ge _ (by omega)

private theorem modPoly128_shift_getLsbD_self (k : Nat) (hk : k < 64) :
    (gf2_64_modPoly128 <<< k).getLsbD (64 + k) = true := by
  rw [bv_getLsbD_shl gf2_64_modPoly128 k (64 + k) (by omega), ite_pos (by omega : k ≤ 64 + k)]
  have hsub : 64 + k - k = 64 := by omega
  rw [hsub]
  unfold gf2_64_modPoly128
  rw [BitVec.getLsbD_xor, bv_getLsbD_shl (1#128) 64 64 (by decide), ite_pos (Nat.le_refl 64),
      redConst_getLsbD_ge5 (by decide)]
  decide

private theorem polyModAux_invariant :
    ∀ (k : Nat) (_hk : k ≤ 64) (p : BitVec 128) (q : BitVec 64),
      (∀ j, 64 + k ≤ j → p.getLsbD j = false) →
      (∀ j, 64 ≤ j → (polyModAux k p).getLsbD j = false) ∧
      polyMulP (polyDivAux k p q) ^^^ polyModAux k p = polyMulP q ^^^ p
  | 0, _, p, q, hhi => ⟨hhi, rfl⟩
  | k + 1, hk, p, q, hhi => by
    have hk64 : k < 64 := by omega
    simp only [polyModAux, polyDivAux]
    cases hbit : p.getLsbD (64 + k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply polyModAux_invariant k (by omega) p q
      intro j hj
      by_cases heq : j = 64 + k
      · subst heq; exact hbit
      · exact hhi j (by omega)
    · simp only [↓reduceIte]
      have hhi' : ∀ j, 64 + k ≤ j → (p ^^^ (gf2_64_modPoly128 <<< k)).getLsbD j = false := by
        intro j hj
        rw [BitVec.getLsbD_xor]
        by_cases heq : j = 64 + k
        · subst heq
          rw [hbit, modPoly128_shift_getLsbD_self k hk64]; rfl
        · rw [hhi j (by omega), modPoly128_shift_getLsbD_ge k j hk64 (by omega)]; rfl
      have ⟨hz, heq⟩ := polyModAux_invariant k (by omega)
        (p ^^^ (gf2_64_modPoly128 <<< k)) (q ^^^ (1#64 <<< k)) hhi'
      refine ⟨hz, ?_⟩
      rw [heq, polyMulP_xor, polyMulP_pow2 k hk64]
      exact bv_xor_four (polyMulP q) p (gf2_64_modPoly128 <<< k)

/-- **Exact Euclidean Division Identity (`polyMod64_euclidean`)**:
Every `p : BitVec 128` decomposes as `p = polyDiv64 p * P(X) + polyMod64 p` in `GF(2)[X]`. -/
theorem polyMod64_euclidean (p : BitVec 128) :
    p = polyMulP (polyDiv64 p) ^^^ (polyMod64 p).setWidth 128 := by
  have hhi0 : ∀ j, 64 + 64 ≤ j → p.getLsbD j = false := fun j hj => bv_getLsbD_ge p hj
  have ⟨hz, heq⟩ := polyModAux_invariant 64 (Nat.le_refl 64) p 0#64 hhi0
  have hlow : (polyMod64 p).setWidth 128 = polyModAux 64 p := by
    bv_bit_ext j hj [polyMod64]
    by_cases h64 : j < 64
    · simp [h64]
    · simp [h64, hz j (by omega)]
  rw [hlow]
  rw [polyMulP_zero, BitVec.zero_xor] at heq
  exact heq.symm

/-- Constructive search for the highest set bit `< n` of `d : BitVec 64` (zero `Classical.choice`). -/
private def highestBitAux (d : BitVec 64) : Nat → Option Nat
  | 0 => none
  | k + 1 => if d.getLsbD k then some k else highestBitAux d k

private theorem highestBitAux_spec (d : BitVec 64) :
    ∀ n : Nat,
      (∀ m, highestBitAux d n = some m →
        m < n ∧ d.getLsbD m = true ∧ ∀ j, m < j → j < n → d.getLsbD j = false) ∧
      (highestBitAux d n = none → ∀ j < n, d.getLsbD j = false)
  | 0 => ⟨fun _ h => (nomatch h), fun _ _ hj => (nomatch hj)⟩
  | k + 1 => by
    obtain ⟨ihs, ihn⟩ := highestBitAux_spec d k
    refine ⟨?_, ?_⟩
    · intro m hm
      simp only [highestBitAux] at hm
      cases hdk : d.getLsbD k
      · simp only [hdk, Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨hmk, hdm, hhi⟩ := ihs m hm
        refine ⟨Nat.lt_succ_of_lt hmk, hdm, fun j hmj hjk => ?_⟩
        by_cases hjk' : j = k
        · subst hjk'; exact hdk
        · exact hhi j hmj (by omega)
      · simp only [hdk, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        exact ⟨Nat.lt_succ_self k, hdk, fun j hkj hjk => by omega⟩
    · intro hnone j hj
      simp only [highestBitAux] at hnone
      cases hdk : d.getLsbD k
      · simp only [hdk, Bool.false_eq_true, ↓reduceIte] at hnone
        by_cases hjk : j = k
        · subst hjk; exact hdk
        · exact ihn hnone j (by omega)
      · simp [hdk] at hnone

private theorem clmul128_redConst_getLsbD_zero_above (d : BitVec 64) (m : Nat)
    (hm : m < 64) (hhi : ∀ j, m < j → j < 64 → d.getLsbD j = false) :
    (clmul128 d 0x1b#64).getLsbD (64 + m) = false := by
  rw [clmul128_getLsbD d 0x1b#64 (64 + m) (by omega)]
  apply xorRange_eq_false_of_all_false
  intro i hi
  by_cases him : m < i
  · simp [hhi i him hi]
  · simp [redConst_getLsbD_ge5 (w := 64) (by omega : 5 ≤ 64 + m - i)]

private theorem polyMulP_eq_low_implies_zero {d r : BitVec 64}
    (h : polyMulP d = r.setWidth 128) : d = 0#64 ∧ r = 0#64 := by
  have hd : d = 0#64 := by
    cases hhb : highestBitAux d 64 with
    | none =>
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp [(highestBitAux_spec d 64).2 hhb j hj]
    | some m =>
      obtain ⟨hm64, hdm, hhi⟩ := (highestBitAux_spec d 64).1 m hhb
      exfalso
      have hbit := congrArg (fun v : BitVec 128 => v.getLsbD (64 + m)) h
      have hr : (r.setWidth 128).getLsbD (64 + m) = false := by
        rw [bv_getLsbD_setWidth r (64 + m) (by omega), bv_getLsbD_ge r (by omega)]
      have hl : (polyMulP d).getLsbD (64 + m) = true := by
        unfold polyMulP
        rw [BitVec.getLsbD_xor, clmul128_redConst_getLsbD_zero_above d m hm64 hhi,
            Bool.xor_false, bv_getLsbD_shl _ 64 (64 + m) (by omega), ite_pos (by omega),
            bv_getLsbD_setWidth d (64 + m - 64) (by omega)]
        have hsub : 64 + m - 64 = m := by omega
        rw [hsub, hdm]
      rw [hl, hr] at hbit
      cases hbit
  subst hd
  rw [polyMulP_zero] at h
  have hr : r = 0#64 := by
    bv_bit_ext j hj
    simpa [show j < 128 by omega] using (congrArg (fun v : BitVec 128 => v.getLsbD j) h).symm
  exact ⟨rfl, hr⟩

/-- **Uniqueness of Remainder Modulo `X^64 + X^4 + X^3 + X + 1` (`polyMod64_unique`)**:
Whenever `p = q * P(X) + r` in `GF(2)[X]` with `deg r < 64`, `polyMod64 p = r` and `polyDiv64 p = q`. -/
theorem polyMod64_unique {p : BitVec 128} {q r : BitVec 64}
    (heq : p = polyMulP q ^^^ r.setWidth 128) :
    polyMod64 p = r ∧ polyDiv64 p = q := by
  have heuc := polyMod64_euclidean p
  have hdiff : polyMulP (polyDiv64 p ^^^ q) = (polyMod64 p ^^^ r).setWidth 128 := by
    rw [polyMulP_xor]
    have hset : (polyMod64 p ^^^ r).setWidth 128 =
        (polyMod64 p).setWidth 128 ^^^ r.setWidth 128 := by bv_bit_ext
    rw [hset]
    exact bv_xor_eq_iff (heuc.symm.trans heq)
  obtain ⟨hq0, hr0⟩ := polyMulP_eq_low_implies_zero hdiff
  exact ⟨bv_eq_of_xor_eq_zero hr0, bv_eq_of_xor_eq_zero hq0⟩

/-- **Defining Congruence (`polyMod64_x64`)**: `X^64 ≡ X^4 + X^3 + X + 1` in `GF(2)[X] / (P)`. -/
theorem polyMod64_x64 : polyMod64 (1#128 <<< 64) = 0x1b#64 := by
  refine (polyMod64_unique (q := 1#64) (r := 0x1b#64) ?_).1
  unfold polyMulP
  rw [clmul128_one_left]
  bv_bit_ext j hj [BitVec.getLsbD_shiftLeft]
  by_cases h64 : j < 64 <;> simp [h64, show j - 64 < 128 by omega]

theorem polyMod64_modPoly : polyMod64 gf2_64_modPoly128 = 0#64 := by
  refine (polyMod64_unique (q := 1#64) (r := 0#64) ?_).1
  have h1 : (1#64 : BitVec 64) = 1#64 <<< 0 := rfl
  rw [h1, polyMulP_pow2 0 (by decide)]
  simp

theorem polyMod64_of_low (r : BitVec 64) : polyMod64 (r.setWidth 128) = r := by
  refine (polyMod64_unique (q := 0#64) (r := r) ?_).1
  rw [polyMulP_zero, BitVec.zero_xor]

/-- `polyMod64` is `GF(2)`-linear over `^^^`. -/
theorem polyMod64_xor (p1 p2 : BitVec 128) :
    polyMod64 (p1 ^^^ p2) = polyMod64 p1 ^^^ polyMod64 p2 := by
  refine (polyMod64_unique (q := polyDiv64 p1 ^^^ polyDiv64 p2)
    (r := polyMod64 p1 ^^^ polyMod64 p2) ?_).1
  rw [polyMulP_xor]
  have hset : (polyMod64 p1 ^^^ polyMod64 p2).setWidth 128 =
      (polyMod64 p1).setWidth 128 ^^^ (polyMod64 p2).setWidth 128 := by bv_bit_ext
  rw [hset, bv_xor_interleave, ← polyMod64_euclidean p1, ← polyMod64_euclidean p2]

/-! ## §4. Fast `GF(2^64)` Pentanomial Multiplication (`gf2_64_mul`) & Full Ring Laws -/

/-- **Fast `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` Multiplication (`gf2_64_mul`)**:
Uses **2 carryless multiplies + shifts/XORs** (`~6` NanoBend `Rollup` ops vs `~320` ops for a
64-iteration bit loop without `clmul`):
1. Full 128-bit carryless product `(lo, hi) = (a *~ b, a *^~ b)` (where `hi` has bit 63 = 0);
2. 3-bit carry correction `q = (hi >>> 60) ^^^ (hi >>> 61)` (= `clmulHi hi 0x1b`);
3. Single low carryless reduction `lo ^^^ ((hi ^^^ q) *~ 0x1b)`. -/
def gf2_64_mul (a b : UInt64) : UInt64 :=
  let lo := clmulLo a b
  let hi := clmulHi a b
  let q  := (hi >>> 60) ^^^ (hi >>> 61)
  lo ^^^ clmulLo (hi ^^^ q) gf2_64_redConst

/-- Pure-shift reduction variant using only the initial `(a *~ b, a *^~ b)` pair + shifts/XORs. -/
def gf2_64_mul_shifts (a b : UInt64) : UInt64 :=
  let lo := clmulLo a b
  let hi := clmulHi a b
  let t  := hi ^^^ (hi >>> 60) ^^^ (hi >>> 61)
  lo ^^^ t ^^^ (t <<< 1) ^^^ (t <<< 3) ^^^ (t <<< 4)

/-- 3-clmul shift-free variant using `clmulHi hi 0x1b` directly. -/
def gf2_64_mul_clmulOnly (a b : UInt64) : UInt64 :=
  let lo := clmulLo a b
  let hi := clmulHi a b
  let m0 := clmulLo hi gf2_64_redConst
  let m1 := clmulHi hi gf2_64_redConst
  lo ^^^ m0 ^^^ clmulLo m1 gf2_64_redConst

private theorem clmul128_redConst_bits (x : BitVec 64) (k : Nat) (hk : k < 128) :
    (clmul128 x 0x1b#64).getLsbD k =
      xor (xor (xor (x.getLsbD k)
        (if 1 ≤ k then x.getLsbD (k - 1) else false))
        (if 3 ≤ k then x.getLsbD (k - 3) else false))
        (if 4 ≤ k then x.getLsbD (k - 4) else false) := by
  have h1b : (0x1b#64 : BitVec 64) =
      (((1#64 <<< 0) ^^^ (1#64 <<< 1)) ^^^ (1#64 <<< 3)) ^^^ (1#64 <<< 4) := by decide
  rw [clmul128_comm, h1b, clmul128_xor_left, clmul128_xor_left, clmul128_xor_left,
      clmul128_pow2_left 0 (by decide), clmul128_pow2_left 1 (by decide),
      clmul128_pow2_left 3 (by decide), clmul128_pow2_left 4 (by decide)]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      bv_getLsbD_shl _ 0 k hk, bv_getLsbD_shl _ 1 k hk,
      bv_getLsbD_shl _ 3 k hk, bv_getLsbD_shl _ 4 k hk]
  rw [ite_pos (Nat.zero_le k), Nat.sub_zero, bv_getLsbD_setWidth x k hk]
  have step (s : Nat) :
      (if s ≤ k then (x.setWidth 128).getLsbD (k - s) else false) =
      if s ≤ k then x.getLsbD (k - s) else false := by
    by_cases hsk : s ≤ k
    · rw [ite_pos hsk, ite_pos hsk, bv_getLsbD_setWidth x (k - s) (by omega)]
    · rw [ite_neg hsk, ite_neg hsk]
  rw [step 1, step 3, step 4]

private theorem clmulHi_redConst_of_msb_false (hi : UInt64)
    (hmsb : hi.toBitVec.getLsbD 63 = false) :
    clmulHi hi gf2_64_redConst = (hi >>> 60) ^^^ (hi >>> 61) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h60 : (60 : UInt64) = (60 : Nat).toUInt64 := rfl
  have h61 : (61 : UInt64) = (61 : Nat).toUInt64 := rfl
  rw [UInt64.toBitVec_xor, h60, h61, u64_toBitVec_shr_nat hi 60 (by decide),
      u64_toBitVec_shr_nat hi 61 (by decide), BitVec.getLsbD_xor,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  simp only [clmulHi, gf2_64_redConst, UInt64.toBitVec_ofBitVec]
  rw [bv_getLsbD_setWidth _ k hk, BitVec.getLsbD_ushiftRight]
  have h1b : (0x1b : UInt64).toBitVec = 0x1b#64 := rfl
  rw [h1b, clmul128_redConst_bits hi.toBitVec (64 + k) (by omega)]
  have hge64 : hi.toBitVec.getLsbD (64 + k) = false := bv_getLsbD_ge hi.toBitVec (by omega)
  have hsub1 : hi.toBitVec.getLsbD (64 + k - 1) = false := by
    by_cases hk0 : k = 0
    · subst hk0; exact hmsb
    · exact bv_getLsbD_ge hi.toBitVec (by omega)
  have hsub3 : 64 + k - 3 = 61 + k := by omega
  have hsub4 : 64 + k - 4 = 60 + k := by omega
  rw [hge64, ite_pos (by omega : 1 ≤ 64 + k), ite_pos (by omega : 3 ≤ 64 + k),
      ite_pos (by omega : 4 ≤ 64 + k), hsub1, hsub3, hsub4,
      Bool.false_xor, Bool.false_xor, Bool.xor_comm]

private theorem clmulHi_low3_redConst (q : UInt64)
    (hlow : ∀ j, 3 ≤ j → q.toBitVec.getLsbD j = false) :
    clmulHi q gf2_64_redConst = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [clmulHi, gf2_64_redConst, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_zero]
  rw [bv_getLsbD_setWidth _ k hk, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  have h1b : (0x1b : UInt64).toBitVec = 0x1b#64 := rfl
  rw [h1b, clmul128_redConst_bits q.toBitVec (64 + k) (by omega)]
  rw [hlow (64 + k) (by omega), ite_pos (by omega : 1 ≤ 64 + k),
      ite_pos (by omega : 3 ≤ 64 + k), ite_pos (by omega : 4 ≤ 64 + k),
      hlow (64 + k - 1) (by omega), hlow (64 + k - 3) (by omega), hlow (64 + k - 4) (by omega)]
  rfl

private theorem shift60_61_low3 (hi : UInt64) (hmsb : hi.toBitVec.getLsbD 63 = false) :
    ∀ j, 3 ≤ j → (((hi >>> 60) ^^^ (hi >>> 61)).toBitVec).getLsbD j = false := by
  intro j hj
  have h60 : (60 : UInt64) = (60 : Nat).toUInt64 := rfl
  have h61 : (61 : UInt64) = (61 : Nat).toUInt64 := rfl
  rw [UInt64.toBitVec_xor, h60, h61, u64_toBitVec_shr_nat hi 60 (by decide),
      u64_toBitVec_shr_nat hi 61 (by decide), BitVec.getLsbD_xor,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  have hb60 : hi.toBitVec.getLsbD (60 + j) = false := by
    by_cases hj3 : j = 3
    · subst hj3; exact hmsb
    · exact bv_getLsbD_ge hi.toBitVec (by omega)
  have hb61 : hi.toBitVec.getLsbD (61 + j) = false := bv_getLsbD_ge hi.toBitVec (by omega)
  rw [hb60, hb61]; rfl

/-- **Exact Pentanomial Reduction Theorem (`gf2_64_mul_eq_polyMod`)**:
`gf2_64_mul a b` computes the exact remainder of `clmul128 a b` modulo
`X^64 + X^4 + X^3 + X + 1` in `GF(2)[X]`. -/
theorem gf2_64_mul_eq_polyMod (a b : UInt64) :
    (gf2_64_mul a b).toBitVec = polyMod64 (clmul128 a.toBitVec b.toBitVec) := by
  let lo := clmulLo a b
  let hi := clmulHi a b
  let q  := (hi >>> 60) ^^^ (hi >>> 61)
  have hmsb : hi.toBitVec.getLsbD 63 = false := clmulHi_msb_false a b
  have hq_hi : clmulHi hi gf2_64_redConst = q := clmulHi_redConst_of_msb_false hi hmsb
  have hq_lo : clmulHi q gf2_64_redConst = 0 :=
    clmulHi_low3_redConst q (shift60_61_low3 hi hmsb)
  have hhi_t : clmulHi (hi ^^^ q) gf2_64_redConst = q := by
    rw [clmulHi_xor_left, hq_hi, hq_lo, UInt64.xor_zero]
  have hrec_t : clmul128 (hi ^^^ q).toBitVec 0x1b#64 =
      (clmulLo (hi ^^^ q) gf2_64_redConst).toBitVec.setWidth 128 ^^^
      (q.toBitVec.setWidth 128 <<< 64) := by
    have h := clmul128_reconstruct (hi ^^^ q) gf2_64_redConst
    rw [hhi_t] at h
    exact h
  symm
  refine (polyMod64_unique (q := (hi ^^^ q).toBitVec) (r := (gf2_64_mul a b).toBitVec) ?_).1
  unfold polyMulP
  rw [hrec_t, clmul128_reconstruct a b]
  change (lo.toBitVec.setWidth 128) ^^^ (hi.toBitVec.setWidth 128 <<< 64) =
    ((hi ^^^ q).toBitVec.setWidth 128 <<< 64) ^^^
      ((clmulLo (hi ^^^ q) gf2_64_redConst).toBitVec.setWidth 128 ^^^
        (q.toBitVec.setWidth 128 <<< 64)) ^^^
      (lo ^^^ clmulLo (hi ^^^ q) gf2_64_redConst).toBitVec.setWidth 128
  bv_bit_ext k hk [BitVec.getLsbD_shiftLeft]
  by_cases h64 : k < 64
  · simp [h64]
  · simp [h64, show k - 64 < 128 by omega]
    ac_rfl

/-- Exact equality between `gf2_64_mul` and the pure-shift reduction variant `gf2_64_mul_shifts`. -/
theorem gf2_64_mul_shifts_eq (a b : UInt64) :
    gf2_64_mul_shifts a b = gf2_64_mul a b := by
  unfold gf2_64_mul_shifts gf2_64_mul
  dsimp only
  have hassoc : clmulHi a b ^^^ ((clmulHi a b >>> 60) ^^^ (clmulHi a b >>> 61)) =
      clmulHi a b ^^^ (clmulHi a b >>> 60) ^^^ (clmulHi a b >>> 61) := by
    apply UInt64.eq_of_toBitVec_eq; simp [BitVec.xor_assoc]
  rw [hassoc]
  have ht : ∀ t : UInt64,
      clmulLo t gf2_64_redConst = t ^^^ (t <<< 1) ^^^ (t <<< 3) ^^^ (t <<< 4) := by
    intro t
    bv_bit_ext k hk [clmulLo, gf2_64_redConst]
    rw [show (1 : UInt64) = (1 : Nat).toUInt64 from rfl,
        show (3 : UInt64) = (3 : Nat).toUInt64 from rfl,
        show (4 : UInt64) = (4 : Nat).toUInt64 from rfl,
        u64_toBitVec_shl_nat t 1 (by decide), u64_toBitVec_shl_nat t 3 (by decide),
        u64_toBitVec_shl_nat t 4 (by decide),
        bv_getLsbD_shl _ 1 k hk, bv_getLsbD_shl _ 3 k hk, bv_getLsbD_shl _ 4 k hk]
    exact clmul128_redConst_bits t.toBitVec k (by omega)
  rw [ht]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.xor_assoc]

/-- Exact equality between `gf2_64_mul` and the shift-free 3-clmul variant `gf2_64_mul_clmulOnly`. -/
theorem gf2_64_mul_clmulOnly_eq (a b : UInt64) :
    gf2_64_mul_clmulOnly a b = gf2_64_mul a b := by
  unfold gf2_64_mul_clmulOnly gf2_64_mul
  dsimp only
  have hq : clmulHi (clmulHi a b) gf2_64_redConst = (clmulHi a b >>> 60) ^^^ (clmulHi a b >>> 61) :=
    clmulHi_redConst_of_msb_false (clmulHi a b) (clmulHi_msb_false a b)
  rw [hq, clmulLo_xor_left (clmulHi a b)]
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.xor_assoc]

/-- **Commutativity in `GF(2^64)` (`gf2_64_mul_comm`)**: `gf2_64_mul a b = gf2_64_mul b a`. -/
theorem gf2_64_mul_comm (a b : UInt64) : gf2_64_mul a b = gf2_64_mul b a := by
  apply UInt64.eq_of_toBitVec_eq
  rw [gf2_64_mul_eq_polyMod, gf2_64_mul_eq_polyMod, clmul128_comm]

/-- **Left Distributivity in `GF(2^64)` (`gf2_64_mul_distrib_left`)**. -/
theorem gf2_64_mul_distrib_left (a1 a2 b : UInt64) :
    gf2_64_mul (a1 ^^^ a2) b = gf2_64_mul a1 b ^^^ gf2_64_mul a2 b := by
  apply UInt64.eq_of_toBitVec_eq
  rw [gf2_64_mul_eq_polyMod, UInt64.toBitVec_xor, UInt64.toBitVec_xor,
      clmul128_xor_left, polyMod64_xor, ← gf2_64_mul_eq_polyMod, ← gf2_64_mul_eq_polyMod]

/-- **Right Distributivity in `GF(2^64)` (`gf2_64_mul_distrib_right`)**. -/
theorem gf2_64_mul_distrib_right (a b1 b2 : UInt64) :
    gf2_64_mul a (b1 ^^^ b2) = gf2_64_mul a b1 ^^^ gf2_64_mul a b2 := by
  rw [gf2_64_mul_comm, gf2_64_mul_distrib_left, gf2_64_mul_comm b1 a, gf2_64_mul_comm b2 a]

/-- **Combined Distributivity in `GF(2^64)` (`gf2_64_mul_distrib`)**. -/
theorem gf2_64_mul_distrib (a b c : UInt64) :
    gf2_64_mul (a ^^^ b) c = gf2_64_mul a c ^^^ gf2_64_mul b c ∧
    gf2_64_mul a (b ^^^ c) = gf2_64_mul a b ^^^ gf2_64_mul a c :=
  ⟨gf2_64_mul_distrib_left a b c, gf2_64_mul_distrib_right a b c⟩

theorem gf2_64_mul_zero_left (b : UInt64) : gf2_64_mul 0 b = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  rw [gf2_64_mul_eq_polyMod, UInt64.toBitVec_zero, clmul128_zero_left]
  exact polyMod64_of_low 0#64

theorem gf2_64_mul_zero_right (a : UInt64) : gf2_64_mul a 0 = 0 := by
  rw [gf2_64_mul_comm, gf2_64_mul_zero_left]

theorem gf2_64_mul_one_left (b : UInt64) : gf2_64_mul 1 b = b := by
  apply UInt64.eq_of_toBitVec_eq
  rw [gf2_64_mul_eq_polyMod, UInt64.toBitVec_one, clmul128_one_left, polyMod64_of_low]

theorem gf2_64_mul_one_right (a : UInt64) : gf2_64_mul a 1 = a := by
  rw [gf2_64_mul_comm, gf2_64_mul_one_left]

/-! ## §5. Reference 64-Iteration Bit-Loop (`gf2_64_mul_bitLoop`) & Associativity (`gf2_64_mul_assoc`) -/

/-- Multiplication by `X` (`2 : UInt64`) in `GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`. -/
@[inline] def gf2_64_mulX (x : UInt64) : UInt64 :=
  if x.toBitVec.getLsbD 63 then (x <<< 1) ^^^ gf2_64_redConst else x <<< 1

/-- Textbook 64-iteration shift-and-XOR bit-loop for `GF(2^64)` multiplication (`~320` ops without
`clmul`, compared to `~6` ops in `gf2_64_mul` with `*~` / `*^~`). -/
def gf2_64_bitLoopAux (a : UInt64) : Nat → UInt64 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, cur, acc =>
    let idx := 63 - n
    let acc' := if a.toBitVec.getLsbD idx then acc ^^^ cur else acc
    gf2_64_bitLoopAux a n (gf2_64_mulX cur) acc'

/-- Reference 64-iteration `GF(2^64)` multiplier without carryless multiply. -/
def gf2_64_mul_bitLoop (a b : UInt64) : UInt64 :=
  gf2_64_bitLoopAux a 64 b 0

private theorem mulX_euclidean (x : UInt64) :
    (x.toBitVec.setWidth 128) <<< 1 =
      polyMulP (if x.toBitVec.getLsbD 63 then 1#64 else 0#64) ^^^
      (gf2_64_mulX x).toBitVec.setWidth 128 := by
  have h1 : (1 : UInt64) = (1 : Nat).toUInt64 := rfl
  unfold gf2_64_mulX polyMulP gf2_64_redConst
  cases hx63 : x.toBitVec.getLsbD 63
  · simp only [Bool.false_eq_true, ↓reduceIte, clmul128_zero_left]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [bv_getLsbD_shl _ 1 k hk, BitVec.getLsbD_xor, BitVec.getLsbD_xor, BitVec.getLsbD_zero,
        Bool.xor_false, bv_getLsbD_shl _ 64 k hk, bv_getLsbD_setWidth _ k hk]
    have h0 : (if 64 ≤ k then ((0#64).setWidth 128).getLsbD (k - 64) else false) = false := by
      by_cases h64 : 64 ≤ k
      · rw [ite_pos h64, bv_getLsbD_setWidth _ (k - 64) (by omega), BitVec.getLsbD_zero]
      · rw [ite_neg h64]
    rw [h0, Bool.false_xor]
    by_cases h1k : 1 ≤ k
    · rw [ite_pos h1k, bv_getLsbD_setWidth x.toBitVec (k - 1) (by omega)]
      by_cases hk64 : k < 64
      · rw [h1, u64_toBitVec_shl_nat x 1 (by decide), bv_getLsbD_shl _ 1 k hk64, ite_pos h1k]
      · rw [bv_getLsbD_ge _ (by omega : 64 ≤ k)]
        by_cases heq64 : k = 64
        · subst heq64; exact hx63
        · exact bv_getLsbD_ge x.toBitVec (by omega)
    · rw [ite_neg h1k, h1, u64_toBitVec_shl_nat x 1 (by decide),
          bv_getLsbD_shl _ 1 k (by omega), ite_neg h1k]
  · simp only [↓reduceIte, clmul128_one_left]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [bv_getLsbD_shl _ 1 k hk, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
        bv_getLsbD_shl _ 64 k hk, bv_getLsbD_setWidth _ k hk, bv_getLsbD_setWidth _ k hk]
    have h1b : (0x1b : UInt64).toBitVec = 0x1b#64 := rfl
    by_cases hk64 : k < 64
    · rw [ite_neg (by omega : ¬ (64 ≤ k)), Bool.false_xor, UInt64.toBitVec_xor, h1,
          u64_toBitVec_shl_nat x 1 (by decide), h1b, BitVec.getLsbD_xor,
          bv_getLsbD_shl _ 1 k hk64]
      by_cases h1k : 1 ≤ k
      · rw [ite_pos h1k, ite_pos h1k, bv_getLsbD_setWidth x.toBitVec (k - 1) (by omega)]
        cases x.toBitVec.getLsbD (k - 1) <;> cases (0x1b#64).getLsbD k <;> rfl
      · rw [ite_neg h1k, ite_neg h1k]
        cases (0x1b#64).getLsbD k <;> rfl
    · have hge64 : 64 ≤ k := by omega
      have h1k : 1 ≤ k := by omega
      rw [ite_pos h1k, ite_pos hge64, bv_getLsbD_setWidth x.toBitVec (k - 1) (by omega),
          bv_getLsbD_setWidth (1#64) (k - 64) (by omega),
          bv_getLsbD_ge (0x1b#64) hge64, bv_getLsbD_ge _ hge64,
          Bool.xor_false, Bool.xor_false, BitVec.getLsbD_one]
      by_cases heq64 : k = 64
      · subst heq64; simp [hx63]
      · have hne : k - 64 ≠ 0 := by omega
        simp [hne, bv_getLsbD_ge x.toBitVec (by omega : 64 ≤ k - 1)]

/-- `gf2_64_mulX` equals `gf2_64_mul 2` (multiplication by `X`). -/
theorem gf2_64_mulX_eq_mul_two (x : UInt64) : gf2_64_mulX x = gf2_64_mul 2 x := by
  apply UInt64.eq_of_toBitVec_eq
  rw [gf2_64_mul_eq_polyMod]
  have h2 : (2 : UInt64).toBitVec = 1#64 <<< 1 := by decide
  rw [h2, clmul128_pow2_left 1 (by decide) x.toBitVec]
  exact ((polyMod64_unique (mulX_euclidean x)).1).symm

/-- `polyMod64` commutes with shifting by `1` (multiplication by `X`). -/
private theorem polyMod64_shift1 (p : BitVec 128) (hmsb : p.getLsbD 127 = false) :
    polyMod64 (p <<< 1) = (gf2_64_mulX (UInt64.ofBitVec (polyMod64 p))).toBitVec := by
  have hdecomp := polyMod64_euclidean p
  let q := polyDiv64 p
  let r := polyMod64 p
  have hq63 : q.getLsbD 63 = false := by
    have hbit := congrArg (fun v : BitVec 128 => v.getLsbD 127) hdecomp
    rw [hmsb] at hbit
    unfold polyMulP at hbit
    have hr127 : (r.setWidth 128).getLsbD 127 = false := by
      rw [bv_getLsbD_setWidth r 127 (by decide), bv_getLsbD_ge r (by decide)]
    have hcl127 : (clmul128 q 0x1b#64).getLsbD 127 = false := clmul128_getLsbD_127 q 0x1b#64
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, hr127, hcl127, Bool.xor_false, Bool.xor_false,
        bv_getLsbD_shl _ 64 127 (by decide), ite_pos (by decide),
        bv_getLsbD_setWidth q 63 (by decide)] at hbit
    exact hbit.symm
  have hmulX : (r.setWidth 128) <<< 1 =
      polyMulP (if r.getLsbD 63 then 1#64 else 0#64) ^^^
      (gf2_64_mulX (UInt64.ofBitVec r)).toBitVec.setWidth 128 := by
    simpa [UInt64.toBitVec_ofBitVec] using mulX_euclidean (UInt64.ofBitVec r)
  have hshift_mulP : (polyMulP q) <<< 1 = polyMulP (q <<< 1) := by
    unfold polyMulP
    have hcl_shift : (clmul128 q 0x1b#64) <<< 1 = clmul128 (q <<< 1) 0x1b#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [bv_getLsbD_shl _ 1 k hk, clmul128_redConst_bits (q <<< 1) k hk]
      have shBit (j : Nat) : (q <<< 1).getLsbD j = if 1 ≤ j then q.getLsbD (j - 1) else false := by
        by_cases hj64 : j < 64
        · exact bv_getLsbD_shl q 1 j hj64
        · rw [bv_getLsbD_ge _ (by omega : 64 ≤ j), ite_pos (by omega)]
          by_cases heq64 : j = 64
          · subst heq64; exact hq63.symm
          · exact (bv_getLsbD_ge q (by omega)).symm
      by_cases h1k : 1 ≤ k
      · rw [ite_pos h1k, clmul128_redConst_bits q (k - 1) (by omega), shBit k, ite_pos h1k]
        have s1 : (if 1 ≤ k then (q <<< 1).getLsbD (k - 1) else false) =
                  (if 1 ≤ k - 1 then q.getLsbD (k - 1 - 1) else false) := by
          rw [ite_pos h1k, shBit (k - 1)]
        have s3 : (if 3 ≤ k then (q <<< 1).getLsbD (k - 3) else false) =
                  (if 3 ≤ k - 1 then q.getLsbD (k - 1 - 3) else false) := by
          by_cases h4k : 4 ≤ k
          · have h3k : 3 ≤ k := by omega
            have h3k1 : 3 ≤ k - 1 := by omega
            have h1k3 : 1 ≤ k - 3 := by omega
            have hsub : k - 3 - 1 = k - 1 - 3 := by omega
            rw [ite_pos h3k, ite_pos h3k1, shBit (k - 3), ite_pos h1k3, hsub]
          · by_cases h3k : 3 ≤ k
            · have hk3 : k = 3 := by omega
              subst hk3; simp
            · rw [ite_neg h3k, ite_neg (by omega : ¬ (3 ≤ k - 1))]
        have s4 : (if 4 ≤ k then (q <<< 1).getLsbD (k - 4) else false) =
                  (if 4 ≤ k - 1 then q.getLsbD (k - 1 - 4) else false) := by
          by_cases h5k : 5 ≤ k
          · have h4k : 4 ≤ k := by omega
            have h4k1 : 4 ≤ k - 1 := by omega
            have h1k4 : 1 ≤ k - 4 := by omega
            have hsub : k - 4 - 1 = k - 1 - 4 := by omega
            rw [ite_pos h4k, ite_pos h4k1, shBit (k - 4), ite_pos h1k4, hsub]
          · by_cases h4k : 4 ≤ k
            · have hk4 : k = 4 := by omega
              subst hk4; simp
            · rw [ite_neg h4k, ite_neg (by omega : ¬ (4 ≤ k - 1))]
        rw [s1, s3, s4]
      · have hk0 : k = 0 := by omega
        subst hk0; simp
    rw [← hcl_shift]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [bv_getLsbD_shl ((q.setWidth 128 <<< 64) ^^^ clmul128 q 0x1b#64) 1 k hk,
        BitVec.getLsbD_xor, BitVec.getLsbD_xor, bv_getLsbD_shl ((q <<< 1).setWidth 128) 64 k hk,
        bv_getLsbD_shl (clmul128 q 0x1b#64) 1 k hk]
    by_cases h1k : 1 ≤ k
    · rw [ite_pos h1k, ite_pos h1k, bv_getLsbD_shl (q.setWidth 128) 64 (k - 1) (by omega)]
      congr 1
      by_cases h64 : 64 ≤ k
      · rw [ite_pos h64, bv_getLsbD_setWidth (q <<< 1) (k - 64) (by omega),
            bv_getLsbD_shl q 1 (k - 64) (by omega)]
        by_cases heq64 : k = 64
        · subst heq64; simp
        · rw [ite_pos (by omega : 64 ≤ k - 1), ite_pos (by omega : 1 ≤ k - 64),
              bv_getLsbD_setWidth q (k - 1 - 64) (by omega)]
          have hsub : k - 64 - 1 = k - 1 - 64 := by omega
          rw [hsub]
      · rw [ite_neg h64, ite_neg (by omega : ¬ (64 ≤ k - 1))]
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  refine (polyMod64_unique (q := (q <<< 1) ^^^ (if r.getLsbD 63 then 1#64 else 0#64))
    (r := (gf2_64_mulX (UInt64.ofBitVec r)).toBitVec) ?_).1
  rw [polyMulP_xor, BitVec.xor_assoc, ← hmulX, ← hshift_mulP]
  conv => lhs; rw [hdecomp]
  bv_bit_ext k hk [BitVec.getLsbD_shiftLeft]
  dsimp only [q, r]
  by_cases h1k : k < 1 <;> simp [h1k]

/-- `gf2_64_mul` commutes with `gf2_64_mulX` (multiplication by `X`). -/
theorem gf2_64_mul_mulX_right (a b : UInt64) :
    gf2_64_mul a (gf2_64_mulX b) = gf2_64_mulX (gf2_64_mul a b) := by
  apply UInt64.eq_of_toBitVec_eq
  rw [gf2_64_mul_eq_polyMod]
  have h1 : (1 : UInt64) = (1 : Nat).toUInt64 := rfl
  have hshift_cl : clmul128 a.toBitVec (b <<< 1).toBitVec =
      (clmul128 a.toBitVec b.toBitVec <<< 1) ^^^
        (if b.toBitVec.getLsbD 63 then (a.toBitVec.setWidth 128) <<< 64 else 0#128) := by
    rw [h1, u64_toBitVec_shl_nat b 1 (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [clmul128_comm a.toBitVec (b.toBitVec <<< 1), clmul128_comm a.toBitVec b.toBitVec,
        clmul128_getLsbD (b.toBitVec <<< 1) a.toBitVec k hk,
        BitVec.getLsbD_xor, bv_getLsbD_shl _ 1 k hk]
    by_cases h1k : 1 ≤ k
    · rw [ite_pos h1k, clmul128_getLsbD b.toBitVec a.toBitVec (k - 1) (by omega)]
      have hterm :
          xorRange (fun i => (b.toBitVec <<< 1).getLsbD i && (decide (i ≤ k) && a.toBitVec.getLsbD (k - i))) 64 =
          xorRange (fun j => b.toBitVec.getLsbD j && (decide (j ≤ k - 1) && a.toBitVec.getLsbD (k - 1 - j))) 63 := by
        rw [← xorRange_succ_shift _ 63]
        rw [bv_getLsbD_shl b.toBitVec 1 0 (by decide), ite_neg (by decide)]
        simp only [Bool.false_and, Bool.false_xor]
        apply xorRange_congr
        intro j hj
        rw [bv_getLsbD_shl b.toBitVec 1 (j + 1) (by omega), ite_pos (by omega)]
        have hsub : j + 1 - 1 = j := by omega
        have hsubk : k - (j + 1) = k - 1 - j := by omega
        rw [hsub, hsubk]
        by_cases hjk : j + 1 ≤ k
        · have hjk' : j ≤ k - 1 := by omega
          simp [hjk, hjk']
        · have hjk' : ¬ (j ≤ k - 1) := by omega
          simp [hjk, hjk']
      rw [hterm]
      have hsplit64 :
          xorRange (fun j => b.toBitVec.getLsbD j && (decide (j ≤ k - 1) && a.toBitVec.getLsbD (k - 1 - j))) 64 =
          xor (xorRange (fun j => b.toBitVec.getLsbD j && (decide (j ≤ k - 1) && a.toBitVec.getLsbD (k - 1 - j))) 63)
              (b.toBitVec.getLsbD 63 && (decide (63 ≤ k - 1) && a.toBitVec.getLsbD (k - 1 - 63))) := rfl
      rw [hsplit64]
      cases hb63 : b.toBitVec.getLsbD 63
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [bv_getLsbD_shl _ 64 k hk]
        by_cases h64 : 64 ≤ k
        · have h63 : 63 ≤ k - 1 := by omega
          have hsub64 : k - 1 - 63 = k - 64 := by omega
          rw [ite_pos h64, bv_getLsbD_setWidth a.toBitVec (k - 64) (by omega)]
          simp only [h63, hsub64, decide_true, Bool.true_and]
          cases (xorRange (fun j => b.toBitVec.getLsbD j && (decide (j ≤ k - 1) && a.toBitVec.getLsbD (k - 1 - j))) 63) <;>
          cases a.toBitVec.getLsbD (k - 64) <;> rfl
        · have h63 : ¬ (63 ≤ k - 1) := by omega
          rw [ite_neg h64]
          simp [h63]
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [ite_neg (by decide), Bool.false_xor]
      have hl : xorRange (fun i => (b.toBitVec <<< 1).getLsbD i && (decide (i ≤ 0) && a.toBitVec.getLsbD (0 - i))) 64 = false := by
        apply xorRange_eq_false_of_all_false
        intro i _
        by_cases hi0 : i = 0
        · subst hi0
          rw [bv_getLsbD_shl b.toBitVec 1 0 (by decide), ite_neg (by decide)]; rfl
        · have hnot : ¬ (i ≤ 0) := by omega
          simp [hnot]
      rw [hl]
      cases b.toBitVec.getLsbD 63
      · simp
      · simp only [↓reduceIte]
        rw [bv_getLsbD_shl _ 64 0 (by decide), ite_neg (by decide)]
  cases hb63 : b.toBitVec.getLsbD 63
  · have hmulx : gf2_64_mulX b = b <<< 1 := by unfold gf2_64_mulX; rw [hb63]; rfl
    rw [hmulx, hshift_cl, hb63]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero]
    rw [polyMod64_shift1 _ (clmul128_getLsbD_127 a.toBitVec b.toBitVec),
        ← gf2_64_mul_eq_polyMod, UInt64.ofBitVec_toBitVec]
  · have hmulx : gf2_64_mulX b = (b <<< 1) ^^^ gf2_64_redConst := by
      unfold gf2_64_mulX; rw [hb63]; rfl
    rw [hmulx, UInt64.toBitVec_xor, clmul128_xor_right, hshift_cl, hb63]
    simp only [↓reduceIte]
    have hmulP : ((a.toBitVec.setWidth 128) <<< 64) ^^^ clmul128 a.toBitVec gf2_64_redConst.toBitVec =
        polyMulP a.toBitVec := rfl
    rw [BitVec.xor_assoc, hmulP, polyMod64_xor]
    have hmod0 : polyMod64 (polyMulP a.toBitVec) = 0#64 := by
      refine (polyMod64_unique (q := a.toBitVec) (r := 0#64) ?_).1
      simp
    rw [hmod0, BitVec.xor_zero, polyMod64_shift1 _ (clmul128_getLsbD_127 a.toBitVec b.toBitVec),
        ← gf2_64_mul_eq_polyMod, UInt64.ofBitVec_toBitVec]

theorem gf2_64_mul_mulX_left (a b : UInt64) :
    gf2_64_mul (gf2_64_mulX a) b = gf2_64_mulX (gf2_64_mul a b) := by
  rw [gf2_64_mul_comm, gf2_64_mul_mulX_right, gf2_64_mul_comm]

/-- Iterate `gf2_64_mulX` `k` times on `b`: computes `X^k * b` in `GF(2^64)`. -/
private def iterMulX : Nat → UInt64 → UInt64
  | 0, x => x
  | k + 1, x => gf2_64_mulX (iterMulX k x)

private theorem gf2_64_mul_iterMulX_left (k : Nat) (a b : UInt64) :
    gf2_64_mul (iterMulX k a) b = iterMulX k (gf2_64_mul a b) := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [iterMulX, gf2_64_mul_mulX_left, ih]

private theorem iterMulX_one_eq_shl (k : Nat) (hk : k < 64) :
    iterMulX k 1 = (1 : UInt64) <<< k.toUInt64 := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hn : n < 64 := by omega
    rw [iterMulX, ih hn]
    have hmsb : ((1 : UInt64) <<< n.toUInt64).toBitVec.getLsbD 63 = false := by
      rw [u64_toBitVec_shl_nat 1 n hn, UInt64.toBitVec_one, pow2_getLsbD n 63 hn (by decide)]
      have hne : 63 ≠ n := by omega
      simp [hne]
    simp only [gf2_64_mulX, hmsb, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change (((1 : UInt64) <<< n.toUInt64) <<< (1 : Nat).toUInt64).toBitVec.getLsbD j =
      ((1 : UInt64) <<< (n + 1).toUInt64).toBitVec.getLsbD j
    rw [u64_toBitVec_shl_nat _ 1 (by decide), u64_toBitVec_shl_nat 1 n hn,
        u64_toBitVec_shl_nat 1 (n + 1) hk, UInt64.toBitVec_one,
        bv_getLsbD_shl _ 1 j hj, pow2_getLsbD (n + 1) j hk hj]
    by_cases h1j : 1 ≤ j
    · rw [ite_pos h1j, pow2_getLsbD n (j - 1) hn (by omega)]
      by_cases hjn : j - 1 = n
      · have hjn' : j = n + 1 := by omega
        simp [hjn']
      · have hjn' : j ≠ n + 1 := by omega
        simp [hjn, hjn']
    · rw [ite_neg h1j]
      have hne : j ≠ n + 1 := by omega
      simp [hne]

/-- Prefix of `a` keeping bits `< n`, used to induct over `a`'s 64 bits. -/
private def prefixMask (a : UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 =>
    let prev := prefixMask a n
    if a.toBitVec.getLsbD n then prev ^^^ ((1 : UInt64) <<< n.toUInt64) else prev

private theorem prefixMask_64 (a : UInt64) : prefixMask a 64 = a := by
  have hbit : ∀ n ≤ 64, ∀ j < 64,
      (prefixMask a n).toBitVec.getLsbD j = if j < n then a.toBitVec.getLsbD j else false := by
    intro n hn
    induction n with
    | zero => intro j _; simp [prefixMask]
    | succ k ih =>
      intro j hj
      simp only [prefixMask]
      have hk64 : k < 64 := by omega
      cases hak : a.toBitVec.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte, ih (by omega) j hj]
        by_cases hjk : j = k
        · subst hjk; simp [hak]
        · by_cases hlt : j < k
          · have hlt1 : j < k + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬ (j < k + 1) := by omega
            simp [hlt, hlt1]
      · simp only [↓reduceIte, UInt64.toBitVec_xor, BitVec.getLsbD_xor, ih (by omega) j hj]
        rw [u64_toBitVec_shl_nat 1 k hk64, UInt64.toBitVec_one, pow2_getLsbD k j hk64 hj]
        by_cases hjk : j = k
        · subst hjk; simp [hak]
        · by_cases hlt : j < k
          · have hlt1 : j < k + 1 := by omega
            simp [hlt, hjk, hlt1]
          · have hnot1 : ¬ (j < k + 1) := by omega
            simp [hlt, hjk, hnot1]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simpa [hj] using hbit 64 (Nat.le_refl 64) j hj

/-- **Associativity in `GF(2^64)` (`gf2_64_mul_assoc`)**:
`gf2_64_mul (gf2_64_mul a b) c = gf2_64_mul a (gf2_64_mul b c)`. -/
theorem gf2_64_mul_assoc (a b c : UInt64) :
    gf2_64_mul (gf2_64_mul a b) c = gf2_64_mul a (gf2_64_mul b c) := by
  have haux : ∀ n ≤ 64,
      gf2_64_mul (gf2_64_mul (prefixMask a n) b) c =
        gf2_64_mul (prefixMask a n) (gf2_64_mul b c) := by
    intro n hn
    induction n with
    | zero => simp [prefixMask, gf2_64_mul_zero_left]
    | succ k ih =>
      have hk64 : k < 64 := by omega
      simp only [prefixMask]
      cases a.toBitVec.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)
      · simp only [↓reduceIte]
        rw [gf2_64_mul_distrib_left, gf2_64_mul_distrib_left, gf2_64_mul_distrib_left,
            ih (by omega)]
        congr 1
        rw [← iterMulX_one_eq_shl k hk64, gf2_64_mul_iterMulX_left, gf2_64_mul_iterMulX_left,
            gf2_64_mul_iterMulX_left, gf2_64_mul_one_left, gf2_64_mul_one_left]
  simpa [prefixMask_64 a] using haux 64 (Nat.le_refl 64)

private theorem gf2_64_bitLoopAux_spec (a b : UInt64) :
    ∀ (n : Nat) (_hn : n ≤ 64) (acc : UInt64),
      gf2_64_bitLoopAux a n (iterMulX (64 - n) b) acc =
        acc ^^^ gf2_64_mul (a ^^^ prefixMask a (64 - n)) b
  | 0, _, acc => by
    simp [gf2_64_bitLoopAux, prefixMask_64, UInt64.xor_self, gf2_64_mul_zero_left]
  | n + 1, hn, acc => by
    have hidx : 63 - n = 64 - (n + 1) := by omega
    have hsucc : 64 - n = (64 - (n + 1)) + 1 := by omega
    have hlt64 : 64 - (n + 1) < 64 := by omega
    simp only [gf2_64_bitLoopAux, hidx]
    have hcur : gf2_64_mulX (iterMulX (64 - (n + 1)) b) = iterMulX (64 - n) b := by
      rw [hsucc]; rfl
    rw [hcur]
    have hih := gf2_64_bitLoopAux_spec a b n (by omega)
    cases hbit : a.toBitVec.getLsbD (64 - (n + 1))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hih acc]
      have hp : prefixMask a (64 - n) = prefixMask a (64 - (n + 1)) := by
        rw [hsucc, prefixMask, hbit]; rfl
      rw [hp]
    · simp only [↓reduceIte]
      rw [hih (acc ^^^ iterMulX (64 - (n + 1)) b)]
      have hp : prefixMask a (64 - n) =
          prefixMask a (64 - (n + 1)) ^^^ ((1 : UInt64) <<< (64 - (n + 1)).toUInt64) := by
        rw [hsucc, prefixMask, hbit]; rfl
      rw [hp, ← iterMulX_one_eq_shl (64 - (n + 1)) hlt64]
      have hxor : a ^^^ (prefixMask a (64 - (n + 1)) ^^^ iterMulX (64 - (n + 1)) 1) =
          (a ^^^ prefixMask a (64 - (n + 1))) ^^^ iterMulX (64 - (n + 1)) 1 := by
        apply UInt64.eq_of_toBitVec_eq; simp [BitVec.xor_assoc]
      rw [hxor, gf2_64_mul_distrib_left, gf2_64_mul_iterMulX_left, gf2_64_mul_one_left]
      bv_bit_ext

/-- **Exact Equivalence to 64-Iteration Bit-Loop (`gf2_64_mul_eq_bitLoop`)**:
`gf2_64_mul a b` (`~6` `Rollup` ops using `*~` and `*^~`) produces the exact same 64-bit field
product as the 64-iteration shift-and-XOR bit-loop `gf2_64_mul_bitLoop a b` (`~320` ops without
carryless multiply). -/
theorem gf2_64_mul_eq_bitLoop (a b : UInt64) :
    gf2_64_mul a b = gf2_64_mul_bitLoop a b := by
  unfold gf2_64_mul_bitLoop
  have h := gf2_64_bitLoopAux_spec a b 64 (Nat.le_refl 64) 0
  simp only [Nat.sub_self, iterMulX, prefixMask, UInt64.zero_xor, UInt64.xor_zero] at h
  exact h.symm

/-! ## §6. Kernel-Checked `PMULL` / `PCLMULQDQ` & `GF(2^64)` Known-Answer Tests -/

/-- AES/polynomial KAT: `(X^6 + X^4 + X^2 + X + 1) * (X^7 + X + 1) = 0x57 *~ 0x83 = 0x2b79`. -/
theorem clmul128_kat_aes_byte :
    clmulLo 0x57 0x83 = 0x2b79 ∧ clmulHi 0x57 0x83 = 0 := by
  decide +kernel

/-- Top-bit boundary KAT: `X^63 * X^63 = X^126` (`clmulLo = 0`, `clmulHi = 1 <<< 62`, bit 63 = 0). -/
theorem clmul128_kat_top_bit :
    clmulLo ((1 : UInt64) <<< 63) ((1 : UInt64) <<< 63) = 0 ∧
    clmulHi ((1 : UInt64) <<< 63) ((1 : UInt64) <<< 63) = ((1 : UInt64) <<< 62) := by
  decide +kernel

/-- `X^63 * X = X^64 ≡ X^4 + X^3 + X + 1 = 0x1b` in `GF(2^64)`. -/
theorem gf2_64_mul_kat_x64 :
    gf2_64_mul ((1 : UInt64) <<< 63) 2 = 0x1b := by
  decide +kernel

/-- `X^63 * X^63 = X^126 ≡ X^63 + X^62 + X^6 + X^4 + X^3 + X = 0xc00000000000005a` in `GF(2^64)`. -/
theorem gf2_64_mul_kat_x126 :
    gf2_64_mul ((1 : UInt64) <<< 63) ((1 : UInt64) <<< 63) = 0xc00000000000005a := by
  decide +kernel

/-- Cross-word `PMULL` / `PCLMULQDQ` KAT matching hardware 64×64→128 carryless multiply. -/
theorem clmul128_kat_full64 :
    clmulLo 0x0123456789abcdef 0xfedcba9876543210 = 0x40a0789828c810f0 ∧
    clmulHi 0x0123456789abcdef 0xfedcba9876543210 = 0x00e038d8688850b0 := by
  decide +kernel

end Kindliad.Rollup
