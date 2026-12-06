/-!
# Bytes and Hashes

Little-endian 64-bit integers, 32-byte SHA3-256 digests (`Hash`), bit-order and 256-bit integer
views matching Kindelia's `SPEC.md` §3 (`clang/bytes.c` and `clang/hash.c`), and one-pass
`ByteArray` stream readers and writers with roundtrip bijectivity theorems.
-/

namespace Kindliad

/-- Pack 8 bytes in little-endian order into a `UInt64`. -/
@[inline] def ofLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 |||
  (b1.toUInt64 <<< 8) |||
  (b2.toUInt64 <<< 16) |||
  (b3.toUInt64 <<< 24) |||
  (b4.toUInt64 <<< 32) |||
  (b5.toUInt64 <<< 40) |||
  (b6.toUInt64 <<< 48) |||
  (b7.toUInt64 <<< 56)

/-- Append a `UInt64` in 8 little-endian bytes (`bytes_push_u64` in `clang/bytes.c`). -/
def putU64LE (b : ByteArray) (n : UInt64) : ByteArray :=
  b.push n.toUInt8
   |>.push (n >>> 8).toUInt8
   |>.push (n >>> 16).toUInt8
   |>.push (n >>> 24).toUInt8
   |>.push (n >>> 32).toUInt8
   |>.push (n >>> 40).toUInt8
   |>.push (n >>> 48).toUInt8
   |>.push (n >>> 56).toUInt8

/-- Encode a single `UInt64` as 8 little-endian bytes. -/
def u64ToBytesLE (n : UInt64) : ByteArray :=
  putU64LE ByteArray.empty n

/-- Read a little-endian `UInt64` at byte offset `off`, if 8 bytes remain. -/
def getU64LE? (b : ByteArray) (off : Nat) : Option (UInt64 × Nat) :=
  if h : off + 8 ≤ b.size then
    let v := ofLE64
      b[off] b[off + 1] b[off + 2] b[off + 3]
      b[off + 4] b[off + 5] b[off + 6] b[off + 7]
    some (v, off + 8)
  else
    none

theorem putU64LE_size (b : ByteArray) (n : UInt64) :
    (putU64LE b n).size = b.size + 8 := by
  simp [putU64LE, ByteArray.size_push]

theorem u64ToBytesLE_size (n : UInt64) : (u64ToBytesLE n).size = 8 := by
  simpa [u64ToBytesLE] using putU64LE_size ByteArray.empty n

private theorem u64_eq_of_bytes (a b : UInt64)
    (h0 : a.toUInt8 = b.toUInt8)
    (h1 : (a >>> 8).toUInt8 = (b >>> 8).toUInt8)
    (h2 : (a >>> 16).toUInt8 = (b >>> 16).toUInt8)
    (h3 : (a >>> 24).toUInt8 = (b >>> 24).toUInt8)
    (h4 : (a >>> 32).toUInt8 = (b >>> 32).toUInt8)
    (h5 : (a >>> 40).toUInt8 = (b >>> 40).toUInt8)
    (h6 : (a >>> 48).toUInt8 = (b >>> 48).toUInt8)
    (h7 : (a >>> 56).toUInt8 = (b >>> 56).toUInt8) : a = b := by
  have bit_eq (k : UInt64) (r : Nat) (hr : r < 8)
      (hk : (a >>> k).toUInt8 = (b >>> k).toUInt8) :
      ((a >>> k).toBitVec)[r]'(by omega) = ((b >>> k).toBitVec)[r]'(by omega) := by
    have hv := congrArg UInt8.toBitVec hk
    have hbit := congrArg (fun v : BitVec 8 => v[r]'hr) hv
    simpa [UInt64.toBitVec_toUInt8] using hbit
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  if i < 8 then
    simpa using bit_eq 0 i (by omega) (by simpa using h0)
  else if i < 16 then
    have := bit_eq 8 (i - 8) (by omega) h1
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 8 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this
  else if i < 24 then
    have := bit_eq 16 (i - 16) (by omega) h2
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 16 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this
  else if i < 32 then
    have := bit_eq 24 (i - 24) (by omega) h3
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 24 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this
  else if i < 40 then
    have := bit_eq 32 (i - 32) (by omega) h4
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 32 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this
  else if i < 48 then
    have := bit_eq 40 (i - 40) (by omega) h5
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 40 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this
  else if i < 56 then
    have := bit_eq 48 (i - 48) (by omega) h6
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 48 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this
  else
    have := bit_eq 56 (i - 56) (by omega) h7
    simpa [UInt64.toBitVec_shiftRight, Nat.add_sub_of_le (by omega : 56 ≤ i), BitVec.getLsbD_eq_getElem, hi] using this

theorem ofLE64_put (n : UInt64) :
    ofLE64
      n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8
      (n >>> 32).toUInt8 (n >>> 40).toUInt8 (n >>> 48).toUInt8 (n >>> 56).toUInt8 = n := by
  have byteOf (x0 x1 x2 x3 x4 x5 x6 x7 : UInt8) :
      (ofLE64 x0 x1 x2 x3 x4 x5 x6 x7).toUInt8 = x0 ∧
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
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ :=
    byteOf n.toUInt8 (n >>> 8).toUInt8 (n >>> 16).toUInt8 (n >>> 24).toUInt8
      (n >>> 32).toUInt8 (n >>> 40).toUInt8 (n >>> 48).toUInt8 (n >>> 56).toUInt8
  exact u64_eq_of_bytes _ _ b0 b1 b2 b3 b4 b5 b6 b7

theorem getU64LE?_u64ToBytesLE (n : UInt64) :
    getU64LE? (u64ToBytesLE n) 0 = some (n, 8) := by
  have hsize : (u64ToBytesLE n).size = 8 := u64ToBytesLE_size n
  unfold getU64LE?
  have hle : 0 + 8 ≤ (u64ToBytesLE n).size := by omega
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  have h0 : (u64ToBytesLE n)[0]'(by omega) = n.toUInt8 := rfl
  have h1 : (u64ToBytesLE n)[1]'(by omega) = (n >>> 8).toUInt8 := rfl
  have h2 : (u64ToBytesLE n)[2]'(by omega) = (n >>> 16).toUInt8 := rfl
  have h3 : (u64ToBytesLE n)[3]'(by omega) = (n >>> 24).toUInt8 := rfl
  have h4 : (u64ToBytesLE n)[4]'(by omega) = (n >>> 32).toUInt8 := rfl
  have h5 : (u64ToBytesLE n)[5]'(by omega) = (n >>> 40).toUInt8 := rfl
  have h6 : (u64ToBytesLE n)[6]'(by omega) = (n >>> 48).toUInt8 := rfl
  have h7 : (u64ToBytesLE n)[7]'(by omega) = (n >>> 56).toUInt8 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, ofLE64_put]

/-- A 32-byte digest, address, key, or block/transaction identifier (`Hash` in `clang/hash.c`). -/
structure Hash where
  bytes : ByteArray
  size_eq : bytes.size = 32
  deriving DecidableEq

namespace Hash

/-- 32 zero bytes (the `prev` of block 0). -/
def zero : Hash :=
  ⟨⟨Array.replicate 32 0⟩, by simp [ByteArray.size]⟩

instance : Inhabited Hash := ⟨zero⟩

instance : Repr Hash where
  reprPrec h n := reprPrec h.bytes.data n

theorem ext {a b : Hash} (h : a.bytes = b.bytes) : a = b := by
  cases a; cases b; cases h; rfl

/-- Byte `i` (`0 ≤ i < 32`) of a `Hash`. -/
@[inline] def byte (h : Hash) (i : Fin 32) : UInt8 :=
  h.bytes[i.val]'(by have := h.size_eq; omega)

/-- Bit `i` of a `Hash` (`SPEC.md` §3, `hash_bit` in `clang/hash.c`):
bit `i % 8` from the low bit of byte `i / 8`. Returns `false` for `i ≥ 256`. -/
@[inline] def bit (h : Hash) (i : Nat) : Bool :=
  if hi : i < 256 then
    let b := h.bytes[i / 8]'(by have := h.size_eq; omega)
    decide (((b >>> (i % 8).toUInt8) &&& 1) = 1)
  else
    false

/-- Sum of all 32 bytes (`hash_sum` in `clang/sign.c`). -/
def byteSum (h : Hash) : Nat :=
  (List.finRange 32).foldl (fun acc i => acc + (h.byte i).toNat) 0

/-- Limb `i` (`i ∈ 0..3`) of a `Hash` as a little-endian `UInt64` (`hash_numb` in `clang/hash.c`). -/
def limb (h : Hash) (i : Fin 4) : UInt64 :=
  let base := 8 * i.val
  have hb : base + 8 ≤ h.bytes.size := by have := h.size_eq; omega
  ofLE64
    h.bytes[base] h.bytes[base + 1] h.bytes[base + 2] h.bytes[base + 3]
    h.bytes[base + 4] h.bytes[base + 5] h.bytes[base + 6] h.bytes[base + 7]

/-- Build a `Hash` from four little-endian `UInt64` limbs (`hash_from` in `clang/hash.c`). -/
def ofLimbs (n0 n1 n2 n3 : UInt64) : Hash :=
  let b := putU64LE (putU64LE (putU64LE (putU64LE ByteArray.empty n0) n1) n2) n3
  ⟨b, by simp [b, putU64LE_size]⟩

/-- Interpret a 32-byte `Hash` as a 256-bit unsigned integer, low byte first (`SPEC.md` §3, PoW). -/
def toNatLE (h : Hash) : Nat :=
  (h.limb ⟨0, by omega⟩).toNat +
  (h.limb ⟨1, by omega⟩).toNat * (2 ^ 64) +
  (h.limb ⟨2, by omega⟩).toNat * (2 ^ 128) +
  (h.limb ⟨3, by omega⟩).toNat * (2 ^ 192)

theorem toNatLE_lt (h : Hash) : h.toNatLE < 2 ^ 256 := by
  unfold toNatLE
  have h0 := (h.limb ⟨0, by omega⟩).toNat_lt
  have h1 := (h.limb ⟨1, by omega⟩).toNat_lt
  have h2 := (h.limb ⟨2, by omega⟩).toNat_lt
  have h3 := (h.limb ⟨3, by omega⟩).toNat_lt
  omega

/-- Append a 32-byte `Hash` to a `ByteArray`. -/
def put (b : ByteArray) (h : Hash) : ByteArray :=
  b ++ h.bytes

/-- Read a 32-byte `Hash` from `b` at offset `off`. -/
def get? (b : ByteArray) (off : Nat) : Option (Hash × Nat) :=
  if h : off + 32 ≤ b.size then
    let slice := b.extract off (off + 32)
    some (⟨slice, by simp [slice, ByteArray.size_extract, Nat.min_eq_left h]⟩, off + 32)
  else
    none

theorem put_size (b : ByteArray) (h : Hash) : (put b h).size = b.size + 32 := by
  simp [put, ByteArray.size_append, h.size_eq]

end Hash

/-- Take a slice `[off, off + len)` from `b`, if `off + len ≤ b.size`. -/
def getBytes? (b : ByteArray) (off len : Nat) : Option (ByteArray × Nat) :=
  if off + len ≤ b.size then
    some (b.extract off (off + len), off + len)
  else
    none

end Kindliad
