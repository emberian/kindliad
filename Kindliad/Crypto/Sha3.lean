import Kindliad.Bytes

/-!
# SHA3-256 (FIPS 202)

Kindelia's sole cryptographic primitive (`SPEC.md` §2–§4, `clang/hash.c`).
Total, axiom-free implementation over 25 unboxed `UInt64` lanes with unrolled `round` and
structural block absorption. Verified on NIST FIPS 202 test vectors (including the 135-byte
single-byte multi-rate padding boundary where `0x06` and `0x80` XOR into `0x86`).
-/

namespace Kindliad.Crypto

def roundConstants : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

@[inline] def rotl64 (v n : UInt64) : UInt64 :=
  (v <<< n) ||| (v >>> (64 - n))

/-- Keccak-f[1600] state: 25 unboxed `UInt64` lanes (`a<x + 5y>`). -/
structure KeccakState where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  a4 : UInt64
  a5 : UInt64
  a6 : UInt64
  a7 : UInt64
  a8 : UInt64
  a9 : UInt64
  a10 : UInt64
  a11 : UInt64
  a12 : UInt64
  a13 : UInt64
  a14 : UInt64
  a15 : UInt64
  a16 : UInt64
  a17 : UInt64
  a18 : UInt64
  a19 : UInt64
  a20 : UInt64
  a21 : UInt64
  a22 : UInt64
  a23 : UInt64
  a24 : UInt64
  deriving DecidableEq, Repr, Inhabited

def KeccakState.zero : KeccakState :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- One round of Keccak-f[1600]: θ, ρ, π, χ, ι. -/
@[inline] def keccakRound (s : KeccakState) (rc : UInt64) : KeccakState :=
  let ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
       a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ := s
  let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
  let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
  let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
  let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
  let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  let b0 := a0 ^^^ d0
  let b1 := rotl64 (a6 ^^^ d1) 44
  let b2 := rotl64 (a12 ^^^ d2) 43
  let b3 := rotl64 (a18 ^^^ d3) 21
  let b4 := rotl64 (a24 ^^^ d4) 14
  let b5 := rotl64 (a3 ^^^ d3) 28
  let b6 := rotl64 (a9 ^^^ d4) 20
  let b7 := rotl64 (a10 ^^^ d0) 3
  let b8 := rotl64 (a16 ^^^ d1) 45
  let b9 := rotl64 (a22 ^^^ d2) 61
  let b10 := rotl64 (a1 ^^^ d1) 1
  let b11 := rotl64 (a7 ^^^ d2) 6
  let b12 := rotl64 (a13 ^^^ d3) 25
  let b13 := rotl64 (a19 ^^^ d4) 8
  let b14 := rotl64 (a20 ^^^ d0) 18
  let b15 := rotl64 (a4 ^^^ d4) 27
  let b16 := rotl64 (a5 ^^^ d0) 36
  let b17 := rotl64 (a11 ^^^ d1) 10
  let b18 := rotl64 (a17 ^^^ d2) 15
  let b19 := rotl64 (a23 ^^^ d3) 56
  let b20 := rotl64 (a2 ^^^ d2) 62
  let b21 := rotl64 (a8 ^^^ d3) 55
  let b22 := rotl64 (a14 ^^^ d4) 39
  let b23 := rotl64 (a15 ^^^ d0) 41
  let b24 := rotl64 (a21 ^^^ d1) 2
  ⟨(b0 ^^^ (~~~b1 &&& b2)) ^^^ rc,
   b1 ^^^ (~~~b2 &&& b3),
   b2 ^^^ (~~~b3 &&& b4),
   b3 ^^^ (~~~b4 &&& b0),
   b4 ^^^ (~~~b0 &&& b1),
   b5 ^^^ (~~~b6 &&& b7),
   b6 ^^^ (~~~b7 &&& b8),
   b7 ^^^ (~~~b8 &&& b9),
   b8 ^^^ (~~~b9 &&& b5),
   b9 ^^^ (~~~b5 &&& b6),
   b10 ^^^ (~~~b11 &&& b12),
   b11 ^^^ (~~~b12 &&& b13),
   b12 ^^^ (~~~b13 &&& b14),
   b13 ^^^ (~~~b14 &&& b10),
   b14 ^^^ (~~~b10 &&& b11),
   b15 ^^^ (~~~b16 &&& b17),
   b16 ^^^ (~~~b17 &&& b18),
   b17 ^^^ (~~~b18 &&& b19),
   b18 ^^^ (~~~b19 &&& b15),
   b19 ^^^ (~~~b15 &&& b16),
   b20 ^^^ (~~~b21 &&& b22),
   b21 ^^^ (~~~b22 &&& b23),
   b22 ^^^ (~~~b23 &&& b24),
   b23 ^^^ (~~~b24 &&& b20),
   b24 ^^^ (~~~b20 &&& b21)⟩

/-- Full 24-round Keccak-f[1600] permutation, unrolled over the 24 FIPS 202 round constants
so kernel reduction (`decide`) runs in 24 flat steps without `Array.foldl` recursion depth. -/
def keccakF1600 (s : KeccakState) : KeccakState :=
  let s := keccakRound s 0x0000000000000001
  let s := keccakRound s 0x0000000000008082
  let s := keccakRound s 0x800000000000808a
  let s := keccakRound s 0x8000000080008000
  let s := keccakRound s 0x000000000000808b
  let s := keccakRound s 0x0000000080000001
  let s := keccakRound s 0x8000000080008081
  let s := keccakRound s 0x8000000000008009
  let s := keccakRound s 0x000000000000008a
  let s := keccakRound s 0x0000000000000088
  let s := keccakRound s 0x0000000080008009
  let s := keccakRound s 0x000000008000000a
  let s := keccakRound s 0x000000008000808b
  let s := keccakRound s 0x800000000000008b
  let s := keccakRound s 0x8000000000008089
  let s := keccakRound s 0x8000000000008003
  let s := keccakRound s 0x8000000000008002
  let s := keccakRound s 0x8000000000000080
  let s := keccakRound s 0x000000000000800a
  let s := keccakRound s 0x800000008000000a
  let s := keccakRound s 0x8000000080008081
  let s := keccakRound s 0x8000000000008080
  let s := keccakRound s 0x0000000080000001
  keccakRound s 0x8000000080008008

/-- SHA3-256 sponge rate in bytes (`1088 / 8 = 136`). -/
abbrev sha3Rate : Nat := 136

@[inline] private def loadLane (m : ByteArray) (off : Nat) : UInt64 :=
  if h : off + 8 ≤ m.size then
    ofLE64 m[off] m[off + 1] m[off + 2] m[off + 3] m[off + 4] m[off + 5] m[off + 6] m[off + 7]
  else
    0

/-- XOR one 136-byte block at `off` into lanes `0..16`, then permute. -/
def absorbBlock (s : KeccakState) (m : ByteArray) (off : Nat) : KeccakState :=
  keccakF1600
    ⟨s.a0 ^^^ loadLane m (off + 0),
     s.a1 ^^^ loadLane m (off + 8),
     s.a2 ^^^ loadLane m (off + 16),
     s.a3 ^^^ loadLane m (off + 24),
     s.a4 ^^^ loadLane m (off + 32),
     s.a5 ^^^ loadLane m (off + 40),
     s.a6 ^^^ loadLane m (off + 48),
     s.a7 ^^^ loadLane m (off + 56),
     s.a8 ^^^ loadLane m (off + 64),
     s.a9 ^^^ loadLane m (off + 72),
     s.a10 ^^^ loadLane m (off + 80),
     s.a11 ^^^ loadLane m (off + 88),
     s.a12 ^^^ loadLane m (off + 96),
     s.a13 ^^^ loadLane m (off + 104),
     s.a14 ^^^ loadLane m (off + 112),
     s.a15 ^^^ loadLane m (off + 120),
     s.a16 ^^^ loadLane m (off + 128),
     s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24⟩

private def absorbBlocks (m : ByteArray) : Nat → Nat → KeccakState → KeccakState
  | 0, _, s => s
  | n + 1, off, s => absorbBlocks m n (off + sha3Rate) (absorbBlock s m off)

/-- Construct the final 136-byte padded block (`0x06` domain byte XORed with `0x80` at byte 135,
matching FIPS 202 SHA3-256 and `hash_of` in `clang/hash.c`). -/
def padFinalBlock (msg : ByteArray) : ByteArray :=
  let fullBytes := (msg.size / sha3Rate) * sha3Rate
  let tail := msg.extract fullBytes msg.size
  let padZeros := sha3Rate - 1 - tail.size
  let b := (tail.push 0x06) ++ ⟨Array.replicate padZeros 0⟩
  b.set! (sha3Rate - 1) (b[sha3Rate - 1]! ^^^ 0x80)

/-- SHA3-256 (`FIPS 202`, `H` in Kindelia `SPEC.md` §2–§3). -/
def sha3_256 (msg : ByteArray) : Hash :=
  let s := absorbBlocks msg (msg.size / sha3Rate) 0 KeccakState.zero
  let s := absorbBlock s (padFinalBlock msg) 0
  Hash.ofLimbs s.a0 s.a1 s.a2 s.a3

/-- `H(h | u64_le n)`: 40-byte hash used for contract addresses `H(maker | salt)` and PoW tries
`H(core | nonc)` (`hash_with` in `clang/hash.c`). -/
def hashWith (h : Hash) (n : UInt64) : Hash :=
  sha3_256 (putU64LE h.bytes n)

/-! ### NIST FIPS 202 Known-Answer Tests -/

/-- NIST FIPS 202: `SHA3-256("")`. -/
theorem sha3_256_empty_kat :
    (sha3_256 ByteArray.empty).bytes.data =
      #[0xa7, 0xff, 0xc6, 0xf8, 0xbf, 0x1e, 0xd7, 0x66,
        0x51, 0xc1, 0x47, 0x56, 0xa0, 0x61, 0xd6, 0x62,
        0xf5, 0x80, 0xff, 0x4d, 0xe4, 0x3b, 0x49, 0xfa,
        0x82, 0xd8, 0x0a, 0x4b, 0x80, 0xf8, 0x43, 0x4a] := by
  decide +kernel

/-- NIST FIPS 202: `SHA3-256("abc")`. -/
theorem sha3_256_abc_kat :
    (sha3_256 "abc".toUTF8).bytes.data =
      #[0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2,
        0x04, 0x5c, 0x17, 0x2d, 0x6b, 0xd3, 0x90, 0xbd,
        0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d, 0x52, 0x5b,
        0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32] := by
  decide +kernel

/-- Boundary KAT at 135 bytes (`rate - 1`): `0x06` and `0x80` collide onto byte 135 as `0x86`. -/
theorem sha3_256_135_zeros_kat :
    (sha3_256 ⟨Array.replicate 135 0⟩).bytes.data =
      #[0x7d, 0x08, 0x0d, 0x7b, 0xa9, 0x78, 0xa7, 0x5c,
        0x8a, 0x7d, 0x1f, 0x9b, 0xe5, 0x66, 0xc8, 0x59,
        0x08, 0x45, 0x09, 0xc9, 0xc2, 0xb4, 0x92, 0x84,
        0x35, 0xc2, 0x25, 0xd5, 0x77, 0x7d, 0x98, 0xe3] := by
  decide +kernel

end Kindliad.Crypto
