import Kindliad.Bytes
import Kindliad.Crypto.Sha3

/-!
# Constant-Sum Winternitz One-Time Signatures (`WOTS+C`)

Formal specification and constructive security reductions for Kindelia's 32-chain, 8-bit,
constant-sum-4080 Winternitz signature scheme (`SPEC.md` §4 and §10, `clang/sign.c`):

1. **Pigeonhole Floor vs Constructive `HashBreak`**: `collision_is_free` proves at full 256-bit
   digest width why `"or a collision exists"` in `Prop` is vacuous, while `Type`-valued `HashBreak`
   is non-trivial (`hashBreak_not_free`).
2. **Completeness & Constant-Sum Non-Domination**: `verifies_sign` and `constantSum_incomparable`.
3. **Constructive Unforgeability Extractor (`extractBreak`)**: `Type`-valued, `Classical.choice`-free
   extractor turning any second valid message under a one-time key into an explicit collision of `H`
   or an explicit preimage of one of the 32 revealed chain links.
4. **Checksum/Constant-Sum Omission Floor (`brokenVerify_forward_forge`)**: dropping `byteSum = 4080`
   admits forward-hash forgeries on any coordinatewise dominating digest with zero hash breaks.
5. **16-Byte Single-Block Chain Tweak & Multi-Target Accounting**: `tweakedInput` (`16 + 32 = 48 < 136`
   bytes, costing the exact same single `keccakF1600` permutation per step as untweaked WOTS) with
   `tweakedInput_injective` and `tweaked_query_hits_at_most_one` (`≤ 1` active step position per query
   vs `32 * 255 * numKeys` untweaked).
6. **Wallet Durable Persist-Before-Release Latch & Seed-Only Restore Dilemma**:
   `durableWallet_never_double_signs` across arbitrary crashes and `restore_dilemma`.
-/

namespace Kindliad.Crypto

/-- A cryptographic hash function mapping arbitrary `ByteArray`s to 32-byte `Hash` digests. -/
abbrev HashFn := ByteArray → Hash

/-- Constant digest byte sum required by Kindelia's checksum-free Winternitz rule (`32 * 255 / 2`). -/
abbrev signSum : Nat := 4080

/-! ## §1. `Hash` Extensionality, Constructive `HashBreak`, and 256-Bit Pigeonhole Floor -/

theorem byteArray_ext {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

theorem hash_ext_byte {a b : Hash} (h : ∀ i : Fin 32, a.byte i = b.byte i) : a = b := by
  apply Hash.ext
  apply byteArray_ext (a.size_eq.trans b.size_eq.symm)
  intro i ha _
  have hi : i < 32 := by have := a.size_eq; omega
  exact h ⟨i, hi⟩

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

theorem toNatLE_injective {a b : Hash} (h : a.toNatLE = b.toNatLE) : a = b := by
  unfold Hash.toNatLE at h
  have ha0 := (a.limb ⟨0, by omega⟩).toNat_lt
  have ha1 := (a.limb ⟨1, by omega⟩).toNat_lt
  have ha2 := (a.limb ⟨2, by omega⟩).toNat_lt
  have ha3 := (a.limb ⟨3, by omega⟩).toNat_lt
  have hb0 := (b.limb ⟨0, by omega⟩).toNat_lt
  have hb1 := (b.limb ⟨1, by omega⟩).toNat_lt
  have hb2 := (b.limb ⟨2, by omega⟩).toNat_lt
  have hb3 := (b.limb ⟨3, by omega⟩).toNat_lt
  have hl0 : a.limb ⟨0, by omega⟩ = b.limb ⟨0, by omega⟩ := UInt64.toNat_inj.mp (by omega)
  have hl1 : a.limb ⟨1, by omega⟩ = b.limb ⟨1, by omega⟩ := UInt64.toNat_inj.mp (by omega)
  have hl2 : a.limb ⟨2, by omega⟩ = b.limb ⟨2, by omega⟩ := UInt64.toNat_inj.mp (by omega)
  have hl3 : a.limb ⟨3, by omega⟩ = b.limb ⟨3, by omega⟩ := UInt64.toNat_inj.mp (by omega)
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

/-- Constructive (`Type`-valued) explicit break of a hash function `H : ByteArray → D`:
either two distinct byte strings colliding under `H`, or an explicit preimage of a target in
`targets`. Because `HashBreak` lives in `Type` and extractors are built without `Classical.choice`,
every reduction must compute concrete witness bytes from its inputs. -/
inductive HashBreak {D : Type} (H : ByteArray → D) (targets : D → Prop) : Type where
  | collision (x y : ByteArray) (hne : x ≠ y) (heq : H x = H y)
  | preimage (target : D) (ht : targets target) (pre : ByteArray) (hpre : H pre = target)

/-- `HashBreak` is non-trivial: an injective oracle with empty target set admits zero breaks. -/
theorem hashBreak_not_free_of_injective {D : Type} {H : ByteArray → D}
    (hinj : Function.Injective H) :
    HashBreak H (fun _ => False) → False := by
  intro b
  cases b with
  | collision x y hne heq => exact hne (hinj heq)
  | preimage _ ht _ _ => exact ht

/-- Concrete instantiation: the identity oracle has no `HashBreak` with empty targets. -/
theorem hashBreak_not_free :
    HashBreak (fun b : ByteArray => b) (fun _ => False) → False :=
  hashBreak_not_free_of_injective (fun _ _ h => h)

/-- 1-bit pigeonhole warmup: `"∃ x y, x ≠ y ∧ H x = H y"` in `Prop` holds unconditionally. -/
theorem collision_is_free_bool (H : ByteArray → Bool) :
    ∃ x y : ByteArray, x ≠ y ∧ H x = H y := by
  let b0 : ByteArray := ⟨#[]⟩
  let b1 : ByteArray := ⟨#[0]⟩
  let b2 : ByteArray := ⟨#[1]⟩
  have h01 : b0 ≠ b1 := by decide
  have h02 : b0 ≠ b2 := by decide
  have h12 : b1 ≠ b2 := by decide
  if ha : H b0 = H b1 then
    exact ⟨b0, b1, h01, ha⟩
  else if hb : H b0 = H b2 then
    exact ⟨b0, b2, h02, hb⟩
  else
    refine ⟨b1, b2, h12, ?_⟩
    revert ha hb
    cases H b0 <;> cases H b1 <;> cases H b2 <;> simp

private theorem fin_pigeonhole :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => nomatch f ⟨0, Nat.zero_lt_one⟩
  | n + 1, f => by
    let lastVal := f (Fin.last (n + 1))
    match hhit : (List.finRange (n + 1)).find? (fun i => f i.castSucc == lastVal) with
    | some i =>
      have hbeq : (f i.castSucc == lastVal) = true :=
        List.find?_some (p := fun j : Fin (n + 1) => f j.castSucc == lastVal) hhit
      have heq : f i.castSucc = lastVal := eq_of_beq hbeq
      refine ⟨i.castSucc, Fin.last (n + 1), ?_, heq⟩
      intro hsame
      have hlt : i.val < n + 1 := i.isLt
      have hval : i.val = n + 1 := congrArg Fin.val hsame
      omega
    | none =>
      have hmiss : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal := by
        intro i heq
        have hfalse := List.find?_eq_none.mp hhit i (List.mem_finRange i)
        exact hfalse (beq_iff_eq.mpr heq)
      let g : Fin (n + 1) → Fin n := fun i =>
        let fi := f i.castSucc
        if hlt : fi.val < lastVal.val then
          ⟨fi.val, by have := lastVal.isLt; omega⟩
        else
          have hne_i : fi.val ≠ lastVal.val := fun hv => hmiss i (Fin.ext hv)
          ⟨fi.val - 1, by have := fi.isLt; omega⟩
      obtain ⟨i, j, hij, hg⟩ := fin_pigeonhole n g
      refine ⟨i.castSucc, j.castSucc, fun hc => hij (Fin.castSucc_inj.mp hc), ?_⟩
      have hgi : (g i).val = (g j).val := congrArg Fin.val hg
      have hni : (f i.castSucc).val ≠ lastVal.val := fun hv => hmiss i (Fin.ext hv)
      have hnj : (f j.castSucc).val ≠ lastVal.val := fun hv => hmiss j (Fin.ext hv)
      dsimp only [g] at hgi
      if h1 : (f i.castSucc).val < lastVal.val then
        if h2 : (f j.castSucc).val < lastVal.val then
          simp [h1, h2] at hgi
          exact Fin.ext hgi
        else
          simp [h1, h2] at hgi; omega
      else
        if h2 : (f j.castSucc).val < lastVal.val then
          simp [h1, h2] at hgi; omega
        else
          simp [h1, h2] at hgi
          exact Fin.ext (by omega)

/-- **Full-Width Pigeonhole Floor (`collision_is_free`)**:
For *every* 256-bit hash function `H : ByteArray → Hash`, `"∃ x y, x ≠ y ∧ H x = H y"` in `Prop`
is unconditionally true by finite pigeonhole! Consequently, any security theorem phrased with a
`Prop` escape clause `"… ∨ ∃ x y, x ≠ y ∧ H x = H y"` is vacuous; `kindliad` requires constructive
`Type`-valued `HashBreak` extractors instead. -/
theorem collision_is_free (H : HashFn) :
    ∃ x y : ByteArray, x ≠ y ∧ H x = H y := by
  let encodeIdx : Nat → ByteArray := fun k => ⟨Array.replicate k 0⟩
  obtain ⟨i, j, hij, hcode⟩ :=
    fin_pigeonhole (2 ^ 256) (fun i => ⟨(H (encodeIdx i.val)).toNatLE, (H (encodeIdx i.val)).toNatLE_lt⟩)
  refine ⟨encodeIdx i.val, encodeIdx j.val, ?_, toNatLE_injective (congrArg Fin.val hcode)⟩
  intro hbytes
  apply hij
  apply Fin.ext
  have hsize := congrArg ByteArray.size hbytes
  have h1 : (encodeIdx i.val).size = i.val := Array.size_replicate
  have h2 : (encodeIdx j.val).size = j.val := Array.size_replicate
  omega

/-! ## §2. Kindelia §4 Winternitz OTS Specification -/

/-- A 1,024-byte Winternitz signature consisting of 32 chain links (`Sign` in `clang/sign.c`). -/
structure Signature where
  links : Array Hash
  size_eq : links.size = 32
  deriving DecidableEq, Repr

namespace Signature

/-- Link `i` (`0 ≤ i < 32`) of a Winternitz signature. -/
@[inline] def link (sig : Signature) (i : Fin 32) : Hash :=
  sig.links[i.val]'(by have := sig.size_eq; omega)

/-- Build a `Signature` from its 32 chain links. -/
def ofFn (f : Fin 32 → Hash) : Signature :=
  ⟨((List.finRange 32).map f).toArray, by simp [List.length_finRange]⟩

@[simp] theorem link_ofFn (f : Fin 32 → Hash) (i : Fin 32) :
    (ofFn f).link i = f i := by
  show ((List.finRange 32).map f)[i.val]'(by simp [List.length_finRange]) = f i
  simp [List.getElem_finRange]

theorem ext {s1 s2 : Signature} (h : ∀ i : Fin 32, s1.link i = s2.link i) : s1 = s2 := by
  cases s1 with | mk a1 h1 =>
  cases s2 with | mk a2 h2 =>
  congr 1
  apply Array.ext (h1.trans h2.symm)
  intro i hi1 _
  have hi : i < 32 := by omega
  exact h ⟨i, hi⟩

instance : Inhabited Signature := ⟨ofFn (fun _ => Hash.zero)⟩

end Signature

private def concat32Prefix (f : Fin 32 → Hash) : Nat → ByteArray
  | 0 => ByteArray.emptyWithCapacity 1024
  | k + 1 =>
    let prev := concat32Prefix f k
    if hk : k < 32 then Hash.put prev (f ⟨k, hk⟩) else prev

/-- Concatenate 32 `Hash`es into a pre-sized 1,024-byte `ByteArray` (`RC = 1` linear append). -/
def concat32 (f : Fin 32 → Hash) : ByteArray :=
  concat32Prefix f 32

private theorem concat32Prefix_size (f : Fin 32 → Hash) :
    ∀ k, k ≤ 32 → (concat32Prefix f k).size = 32 * k
  | 0, _ => rfl
  | k + 1, hle => by
    have hk : k < 32 := by omega
    simp only [concat32Prefix, hk, ↓reduceDIte, Hash.put_size, concat32Prefix_size f k (by omega)]
    omega

theorem concat32_size (f : Fin 32 → Hash) : (concat32 f).size = 1024 :=
  concat32Prefix_size f 32 (Nat.le_refl 32)

private theorem byteArray_congr_getElem {a b : ByteArray} (h : a = b) (i : Nat) (ha : i < a.size) :
    a[i]'ha = b[i]'(h ▸ ha) := by
  subst h; rfl

private theorem concat32Prefix_getElem (f : Fin 32 → Hash) :
    ∀ (n : Nat) (hn : n ≤ 32) (i : Fin 32) (j : Fin 32),
      (hi : i.val < n) →
      (concat32Prefix f n)[32 * i.val + j.val]'(by
        rw [concat32Prefix_size f n hn]; have := j.isLt; omega) =
        (f i).byte j
  | 0, _, _, _, hi => nomatch hi
  | k + 1, hle, i, j, hi => by
    have hk : k < 32 := by omega
    simp only [concat32Prefix, hk, ↓reduceDIte, Hash.put]
    have hsize_k : (concat32Prefix f k).size = 32 * k := concat32Prefix_size f k (by omega)
    if hik : i.val < k then
      have hidx : 32 * i.val + j.val < (concat32Prefix f k).size := by have := j.isLt; omega
      rw [ByteArray.getElem_append_left hidx]
      exact concat32Prefix_getElem f k (by omega) i j hik
    else
      have hieq : i = ⟨k, hk⟩ := by apply Fin.ext; dsimp only; omega
      subst hieq
      have hge : (concat32Prefix f k).size ≤ 32 * k + j.val := by omega
      rw [ByteArray.getElem_append_right hge]
      have hsub : 32 * k + j.val - (concat32Prefix f k).size = j.val := by omega
      simp only [hsub, Hash.byte]

theorem concat32_getElem (f : Fin 32 → Hash) (i j : Fin 32) :
    (concat32 f)[32 * i.val + j.val]'(by rw [concat32_size]; have := i.isLt; have := j.isLt; omega) =
      (f i).byte j :=
  concat32Prefix_getElem f 32 (Nat.le_refl 32) i j i.isLt

theorem concat32_injective {f g : Fin 32 → Hash} (h : concat32 f = concat32 g) : f = g := by
  funext i
  apply hash_ext_byte
  intro j
  rw [← concat32_getElem f i j, ← concat32_getElem g i j]
  exact byteArray_congr_getElem h (32 * i.val + j.val)
    (by rw [concat32_size]; have := i.isLt; have := j.isLt; omega)

/-- Serialize a `Signature` as 1,024 bytes (`link 0 | .. | link 31`). -/
def Signature.toBytes (sig : Signature) : ByteArray :=
  concat32 sig.link

theorem Signature.toBytes_size (sig : Signature) : sig.toBytes.size = 1024 :=
  concat32_size sig.link

theorem Signature.toBytes_injective {s1 s2 : Signature} (h : s1.toBytes = s2.toBytes) : s1 = s2 :=
  Signature.ext (congrFun (concat32_injective h))

/-- Iterated chain hashing `H^n(x)` (`hash_chain` in `clang/sign.c`). -/
def chainWalk (H : HashFn) : Nat → Hash → Hash
  | 0, x => x
  | n + 1, x => H (chainWalk H n x).bytes

theorem chainWalk_add (H : HashFn) (a b : Nat) (x : Hash) :
    chainWalk H (a + b) x = chainWalk H a (chainWalk H b x) := by
  induction a with
  | zero => simp [chainWalk]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [chainWalk, ih]

/-- 33-byte seed `secret | byte i` hashed to derive chain `i`'s secret root. -/
def partInput (secret : Hash) (i : Fin 32) : ByteArray :=
  secret.bytes.push i.val.toUInt8

theorem partInput_size (secret : Hash) (i : Fin 32) : (partInput secret i).size = 33 := by
  simp [partInput, ByteArray.size_push, secret.size_eq]

/-- Chain `i`'s secret base `part i = H(secret | byte i)` (`sign_part` in `clang/sign.c`). -/
def part (H : HashFn) (secret : Hash) (i : Fin 32) : Hash :=
  H (partInput secret i)

/-- Chain `i`'s public endpoint `top i = H^255(part i)`. -/
def top (H : HashFn) (secret : Hash) (i : Fin 32) : Hash :=
  chainWalk H 255 (part H secret i)

/-- Account public key `H(top 0 | .. | top 31)` (1,024 bytes hashed, `sign_key` in `clang/sign.c`). -/
def pubkey (H : HashFn) (secret : Hash) : Hash :=
  H (concat32 (top H secret))

/-- Sign digest `d` with `secret`: `link i = H^{d[i]}(part i)` (`sign_make` in `clang/sign.c`). -/
def sign (H : HashFn) (secret : Hash) (d : Hash) : Signature :=
  Signature.ofFn (fun i => chainWalk H (d.byte i).toNat (part H secret i))

/-- Walk each signature link forward `255 - d[i]` steps toward the chain top. -/
def openTops (H : HashFn) (sig : Signature) (d : Hash) : Fin 32 → Hash :=
  fun i => chainWalk H (255 - (d.byte i).toNat) (sig.link i)

/-- Reconstruct the signer key `H(H^{255 - d[0]}(link 0) | .. | H^{255 - d[31]}(link 31))`
(`sign_open` in `clang/sign.c`). -/
def openKey (H : HashFn) (sig : Signature) (d : Hash) : Hash :=
  H (concat32 (openTops H sig d))

/-- Verification of `(d, sig)` against `pk` when `d` is already computed (`SPEC.md` §4 & §7). -/
def verifiesDigest (H : HashFn) (pk : Hash) (d : Hash) (sig : Signature) : Prop :=
  d.byteSum = signSum ∧ openKey H sig d = pk

/-- Full message verification: `d = H msgBytes` sums to `4,080` and `sig` opens to `pk`. -/
def verifies (H : HashFn) (pk : Hash) (msgBytes : ByteArray) (sig : Signature) : Prop :=
  verifiesDigest H pk (H msgBytes) sig

/-- Executable Boolean signature checker. -/
def check (H : HashFn) (pk : Hash) (msgBytes : ByteArray) (sig : Signature) : Bool :=
  let d := H msgBytes
  (d.byteSum == signSum) && (openKey H sig d == pk)

theorem check_iff_verifies (H : HashFn) (pk : Hash) (msgBytes : ByteArray) (sig : Signature) :
    check H pk msgBytes sig = true ↔ verifies H pk msgBytes sig := by
  simp [check, verifies, verifiesDigest]

/-- Concrete SHA3-256 instantiations (`SPEC.md` §2 & §4). -/
abbrev partSha3 := part sha3_256
abbrev topSha3 := top sha3_256
abbrev pubkeySha3 := pubkey sha3_256
abbrev signSha3 := sign sha3_256
abbrev openKeySha3 := openKey sha3_256
abbrev verifiesSha3 := verifies sha3_256
abbrev checkSha3 := check sha3_256

/-! ## §3. Completeness & Strict Constant-Sum Incomparability -/

/-- **Completeness (`verifies_sign`)**: Any message whose digest bytes sum to `4,080` is accepted
when signed with `secret` under `pubkey H secret`. -/
theorem verifies_sign (H : HashFn) (secret : Hash) (msg : ByteArray)
    (hsum : (H msg).byteSum = signSum) :
    verifies H (pubkey H secret) msg (sign H secret (H msg)) := by
  refine ⟨hsum, ?_⟩
  unfold openKey pubkey
  apply congrArg H
  apply congrArg concat32
  funext i
  unfold openTops top sign
  rw [Signature.link_ofFn, ← chainWalk_add]
  have hle : ((H msg).byte i).toNat ≤ 255 := Nat.lt_succ_iff.mp ((H msg).byte i).toNat_lt
  have h255 : 255 - ((H msg).byte i).toNat + ((H msg).byte i).toNat = 255 := by omega
  rw [h255]

private theorem foldl_add_shift (f : Fin 32 → Nat) (l : List (Fin 32)) (a b : Nat) :
    l.foldl (fun acc i => acc + f i) (a + b) = a + l.foldl (fun acc i => acc + f i) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [Nat.add_assoc, ih (b + f x)]

private theorem sum_le_of_le (f g : Fin 32 → Nat) (l : List (Fin 32))
    (hle : ∀ i ∈ l, f i ≤ g i) :
    l.foldl (fun acc i => acc + f i) 0 ≤ l.foldl (fun acc i => acc + g i) 0 := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [← Nat.add_zero (f y), foldl_add_shift f ys (f y) 0]
    rw [← Nat.add_zero (g y), foldl_add_shift g ys (g y) 0]
    have hy := hle y List.mem_cons_self
    have hys := ih (fun i hi => hle i (List.mem_cons_of_mem y hi))
    omega

private theorem sum_strict_gt (f g : Fin 32 → Nat) (l : List (Fin 32))
    (hle : ∀ i ∈ l, f i ≤ g i) (hlt : ∃ i ∈ l, f i < g i) :
    l.foldl (fun acc i => acc + f i) 0 < l.foldl (fun acc i => acc + g i) 0 := by
  induction l with
  | nil => rcases hlt with ⟨_, hm, _⟩; cases hm
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [← Nat.add_zero (f x), foldl_add_shift f xs (f x) 0]
    rw [← Nat.add_zero (g x), foldl_add_shift g xs (g x) 0]
    have hle_xs : ∀ i ∈ xs, f i ≤ g i := fun i hi => hle i (List.mem_cons_of_mem x hi)
    have hle_sum := sum_le_of_le f g xs hle_xs
    if hx : f x < g x then
      clear hlt
      omega
    else
      have hfx : f x = g x := by
        clear hlt
        have := hle x List.mem_cons_self
        omega
      have hlt_xs : ∃ i ∈ xs, f i < g i := by
        rcases hlt with ⟨i, hi, hlti⟩
        cases hi with
        | head => exact absurd hlti hx
        | tail _ hm => exact ⟨i, hm, hlti⟩
      have hstrict := ih hle_xs hlt_xs
      clear hlt hlt_xs
      rw [hfx]
      omega

/-- Constructive search for the first chain index `i : Fin 32` satisfying `p`. -/
def findFin32 (p : Fin 32 → Bool) : Option (Fin 32) :=
  (List.finRange 32).find? p

theorem findFin32_some {p : Fin 32 → Bool} {i : Fin 32} (h : findFin32 p = some i) :
    p i = true :=
  List.find?_some h

theorem findFin32_none {p : Fin 32 → Bool} (h : findFin32 p = none) :
    ∀ i : Fin 32, p i = false := by
  intro i
  have hneg := List.find?_eq_none.mp h i (List.mem_finRange i)
  cases hp : p i
  · rfl
  · exact absurd hp hneg

/-- Constructive (`Type`-valued, `0 Classical.choice`) finder of a chain index `i : Fin 32` where
`(d'.byte i).toNat < (d.byte i).toNat` whenever `d ≠ d'` share equal `byteSum`. -/
def findStrictDrop (d d' : Hash) (hne : d ≠ d') (hsum : d.byteSum = d'.byteSum) :
    { i : Fin 32 // (d'.byte i).toNat < (d.byte i).toNat } :=
  match hf : findFin32 (fun i => decide ((d'.byte i).toNat < (d.byte i).toNat)) with
  | some i => ⟨i, of_decide_eq_true (findFin32_some hf)⟩
  | none =>
    False.elim (by
      have hge : ∀ i : Fin 32, (d.byte i).toNat ≤ (d'.byte i).toNat := by
        intro i
        have hnotlt : ¬ ((d'.byte i).toNat < (d.byte i).toNat) :=
          of_decide_eq_false (findFin32_none hf i)
        omega
      have hex : ∃ i ∈ List.finRange 32, (d.byte i).toNat < (d'.byte i).toNat := by
        match hgt : findFin32 (fun i => decide ((d.byte i).toNat < (d'.byte i).toNat)) with
        | some i => exact ⟨i, List.mem_finRange i, of_decide_eq_true (findFin32_some hgt)⟩
        | none =>
          exfalso
          apply hne
          apply hash_ext_byte
          intro i
          have hle := hge i
          have hnotgt : ¬ ((d.byte i).toNat < (d'.byte i).toNat) :=
            of_decide_eq_false (findFin32_none hgt i)
          exact UInt8.toNat_inj.mp (by omega)
      have hlt := sum_strict_gt
        (fun i => (d.byte i).toNat) (fun i => (d'.byte i).toNat)
        (List.finRange 32) (fun i _ => hge i) hex
      clear hex
      unfold Hash.byteSum at hsum
      omega)

/-- **Strict Constant-Sum Incomparability (`constantSum_incomparable`)**:
For any distinct digests `d ≠ d'` with `d.byteSum = d'.byteSum`, some chain index `i` satisfies
`(d'.byte i).toNat < (d.byte i).toNat` (forcing any forgery on `d'` from `d` to invert at least one
hash step along chain `i`). -/
theorem constantSum_incomparable {d d' : Hash}
    (hne : d ≠ d') (hsum : d.byteSum = d'.byteSum) :
    ∃ i : Fin 32, (d'.byte i).toNat < (d.byte i).toNat :=
  let ⟨i, hi⟩ := findStrictDrop d d' hne hsum
  ⟨i, hi⟩

/-! ## §4. Constructive 1-Time WOTS+C Unforgeability Extractor & Negative Floor -/

/-- The revealed chain-link targets of an honestly signed digest `d` (specifically links at
chains with `1 ≤ d[i]`, whose preimages along the chain were never revealed by signing `d`). -/
def revealedTargets (H : HashFn) (secret : Hash) (d : Hash) (y : Hash) : Prop :=
  ∃ i : Fin 32, 1 ≤ (d.byte i).toNat ∧ y = (sign H secret d).link i

/-- Given `x ≠ y` whose `k`-step chain walks collide, constructively extract a concrete colliding
byte-array pair `(u, v)` with `u ≠ v ∧ H u = H v`. -/
def walkCollision (H : HashFn) : (k : Nat) → (x y : Hash) →
    x ≠ y → chainWalk H k x = chainWalk H k y →
    { p : ByteArray × ByteArray // p.1 ≠ p.2 ∧ H p.1 = H p.2 }
  | 0, _, _, hne, heq => False.elim (hne heq)
  | k + 1, x, y, hne, heq =>
    if hnext : chainWalk H k x = chainWalk H k y then
      walkCollision H k x y hne hnext
    else
      ⟨((chainWalk H k x).bytes, (chainWalk H k y).bytes),
        fun hbytes => hnext (Hash.ext hbytes), heq⟩

/-- **Constructive WOTS+C Unforgeability Extractor (`extractBreak`, `Type`, `0 Classical.choice`)**:
Given `secret`, an honestly signed message `m` (`(H m).byteSum = 4,080`), and any distinct
`m' ≠ m` with `verifies H (pubkey H secret) m' sig'`, explicitly computes a `HashBreak` of `H`:
1. a message-digest collision `H m' = H m` with `m' ≠ m`,
2. a 1,024-byte `pubkey` compression collision `concat32 tops' ≠ concat32 tops`,
3. a direct preimage `z.bytes` of the revealed chain link `(sign H secret (H m)).link i`, or
4. an intra-chain step collision extracted along chain `i`. -/
def extractBreak (H : HashFn) (secret : Hash) (m m' : ByteArray) (sig' : Signature)
    (hne : m' ≠ m) (hsumM : (H m).byteSum = signSum)
    (hver : verifies H (pubkey H secret) m' sig') :
    HashBreak H (revealedTargets H secret (H m)) :=
  let d := H m
  let d' := H m'
  if hdm : d' = d then
    HashBreak.collision m' m hne hdm
  else
    let tops := top H secret
    let tops' := openTops H sig' d'
    match hf : findFin32 (fun i => decide (tops' i ≠ tops i)) with
    | some i =>
      have hne_i : tops' i ≠ tops i := of_decide_eq_true (findFin32_some hf)
      have hne_bytes : concat32 tops' ≠ concat32 tops :=
        fun hc => hne_i (congrFun (concat32_injective hc) i)
      HashBreak.collision (concat32 tops') (concat32 tops) hne_bytes hver.2
    | none =>
      have hall_top : ∀ i : Fin 32, tops' i = tops i := by
        intro i
        exact Decidable.of_not_not (of_decide_eq_false (findFin32_none hf i))
      let ⟨i, hlt⟩ := findStrictDrop d d' (Ne.symm hdm) (by rw [hsumM, hver.1])
      let gap := (d.byte i).toNat - (d'.byte i).toNat
      have hgap_pos : 1 ≤ gap := Nat.sub_pos_of_lt hlt
      let z := chainWalk H (gap - 1) (sig'.link i)
      let target := (sign H secret d).link i
      if hpre : H z.bytes = target then
        HashBreak.preimage target ⟨i, Nat.lt_of_le_of_lt (Nat.zero_le _) hlt, rfl⟩ z.bytes hpre
      else
        let yAtDi := chainWalk H gap (sig'.link i)
        have hy_eq : yAtDi = H z.bytes := by
          show chainWalk H gap (sig'.link i) = H (chainWalk H (gap - 1) (sig'.link i)).bytes
          have hgs : gap = (gap - 1) + 1 := (Nat.sub_add_cancel hgap_pos).symm
          conv => lhs; rw [hgs]
          rfl
        have hne_di : yAtDi ≠ target := by rw [hy_eq]; exact hpre
        have htop_match : chainWalk H (255 - (d.byte i).toNat) yAtDi =
                          chainWalk H (255 - (d.byte i).toNat) target := by
          have hdb : (d.byte i).toNat ≤ 255 := Nat.lt_succ_iff.mp (d.byte i).toNat_lt
          have h1 : 255 - (d.byte i).toNat + gap = 255 - (d'.byte i).toNat := by
            show 255 - (d.byte i).toNat + ((d.byte i).toNat - (d'.byte i).toNat) =
                 255 - (d'.byte i).toNat
            omega
          have h2 : 255 - (d.byte i).toNat + (d.byte i).toNat = 255 := by omega
          have htarget_def : target = chainWalk H (d.byte i).toNat (part H secret i) := by
            simp [target, sign]
          calc
            chainWalk H (255 - (d.byte i).toNat) yAtDi
                = chainWalk H (255 - (d.byte i).toNat + gap) (sig'.link i) :=
                  (chainWalk_add H _ _ _).symm
            _   = chainWalk H (255 - (d'.byte i).toNat) (sig'.link i) := by rw [h1]
            _   = tops' i := rfl
            _   = tops i := hall_top i
            _   = chainWalk H 255 (part H secret i) := rfl
            _   = chainWalk H (255 - (d.byte i).toNat + (d.byte i).toNat) (part H secret i) := by
                  rw [h2]
            _   = chainWalk H (255 - (d.byte i).toNat) target := by
                  rw [htarget_def, chainWalk_add]
        let ⟨⟨u, v⟩, hne_uv, heq_uv⟩ :=
          walkCollision H (255 - (d.byte i).toNat) yAtDi target hne_di htop_match
        HashBreak.collision u v hne_uv heq_uv

/-- Symmetric two-signature extractor (`0 Classical.choice`, requires no `secret`):
any two distinct messages `(m, sig)` and `(m', sig')` verifying under the same public key `pk`
constructively yield a collision of `H` or a preimage of one of `sig`'s revealed chain links. -/
def extractBreakTwoSigs (H : HashFn) (pk : Hash)
    (m : ByteArray) (sig : Signature) (m' : ByteArray) (sig' : Signature)
    (hne : m' ≠ m) (hv : verifies H pk m sig) (hv' : verifies H pk m' sig') :
    HashBreak H (fun y => ∃ i : Fin 32, 1 ≤ ((H m).byte i).toNat ∧ y = sig.link i) :=
  let d := H m
  let d' := H m'
  if hdm : d' = d then
    HashBreak.collision m' m hne hdm
  else
    let tops := openTops H sig d
    let tops' := openTops H sig' d'
    match hf : findFin32 (fun i => decide (tops' i ≠ tops i)) with
    | some i =>
      have hne_i : tops' i ≠ tops i := of_decide_eq_true (findFin32_some hf)
      have hne_bytes : concat32 tops' ≠ concat32 tops :=
        fun hc => hne_i (congrFun (concat32_injective hc) i)
      HashBreak.collision (concat32 tops') (concat32 tops) hne_bytes (hv'.2.trans hv.2.symm)
    | none =>
      have hall_top : ∀ i : Fin 32, tops' i = tops i := by
        intro i
        exact Decidable.of_not_not (of_decide_eq_false (findFin32_none hf i))
      let ⟨i, hlt⟩ := findStrictDrop d d' (Ne.symm hdm) (hv.1.trans hv'.1.symm)
      let gap := (d.byte i).toNat - (d'.byte i).toNat
      have hgap_pos : 1 ≤ gap := Nat.sub_pos_of_lt hlt
      let z := chainWalk H (gap - 1) (sig'.link i)
      let target := sig.link i
      if hpre : H z.bytes = target then
        HashBreak.preimage target ⟨i, Nat.lt_of_le_of_lt (Nat.zero_le _) hlt, rfl⟩ z.bytes hpre
      else
        let yAtDi := chainWalk H gap (sig'.link i)
        have hy_eq : yAtDi = H z.bytes := by
          show chainWalk H gap (sig'.link i) = H (chainWalk H (gap - 1) (sig'.link i)).bytes
          have hgs : gap = (gap - 1) + 1 := (Nat.sub_add_cancel hgap_pos).symm
          conv => lhs; rw [hgs]
          rfl
        have hne_di : yAtDi ≠ target := by rw [hy_eq]; exact hpre
        have htop_match : chainWalk H (255 - (d.byte i).toNat) yAtDi =
                          chainWalk H (255 - (d.byte i).toNat) target := by
          have hdb : (d.byte i).toNat ≤ 255 := Nat.lt_succ_iff.mp (d.byte i).toNat_lt
          have h1 : 255 - (d.byte i).toNat + gap = 255 - (d'.byte i).toNat := by
            show 255 - (d.byte i).toNat + ((d.byte i).toNat - (d'.byte i).toNat) =
                 255 - (d'.byte i).toNat
            omega
          calc
            chainWalk H (255 - (d.byte i).toNat) yAtDi
                = chainWalk H (255 - (d.byte i).toNat + gap) (sig'.link i) :=
                  (chainWalk_add H _ _ _).symm
            _   = chainWalk H (255 - (d'.byte i).toNat) (sig'.link i) := by rw [h1]
            _   = tops' i := rfl
            _   = tops i := hall_top i
            _   = chainWalk H (255 - (d.byte i).toNat) target := rfl
        let ⟨⟨u, v⟩, hne_uv, heq_uv⟩ :=
          walkCollision H (255 - (d.byte i).toNat) yAtDi target hne_di htop_match
        HashBreak.collision u v hne_uv heq_uv

/-- Broken verifier omitting the `byteSum = 4,080` constant-sum requirement. -/
def brokenVerify (H : HashFn) (pk : Hash) (d : Hash) (sig : Signature) : Prop :=
  openKey H sig d = pk

/-- Constructive forward-hash forgery from a known signature `sig` onto any dominating `d'`. -/
def forwardForgeSig (H : HashFn) (sig : Signature) (d d' : Hash) : Signature :=
  Signature.ofFn (fun i => chainWalk H ((d'.byte i).toNat - (d.byte i).toNat) (sig.link i))

/-- **Negative Floor (`brokenVerify_forward_forge`)**:
Omitting `d.byteSum = 4,080` lets an attacker who sees `sig = sign H secret d` forge a valid
signature on *any* coordinatewise larger digest `d'` purely by hashing forward — requiring zero
collisions and zero preimages for *every* `H`! -/
theorem brokenVerify_forward_forge (H : HashFn) (secret : Hash) (d d' : Hash)
    (hle : ∀ i : Fin 32, (d.byte i).toNat ≤ (d'.byte i).toNat) :
    brokenVerify H (pubkey H secret) d' (forwardForgeSig H (sign H secret d) d d') := by
  unfold brokenVerify openKey pubkey
  apply congrArg H
  apply congrArg concat32
  funext i
  unfold openTops top forwardForgeSig sign
  rw [Signature.link_ofFn, Signature.link_ofFn, ← chainWalk_add, ← chainWalk_add]
  have h1 : (d'.byte i).toNat ≤ 255 := Nat.lt_succ_iff.mp (d'.byte i).toNat_lt
  have h2 := hle i
  have hsum :
      255 - (d'.byte i).toNat + ((d'.byte i).toNat - (d.byte i).toNat) + (d.byte i).toNat = 255 := by
    omega
  rw [hsum]

/-! ## §5. 16-Byte Single-Block Chain Tweak vs Untweaked Multi-Target Accounting -/

/-- Unboxed 112-bit public tweak prefix (`8 + 4 + 2 = 14` bytes), forming a 16-byte addressable
tweak header together with `(chainIdx : Fin 32, stepIdx : Fin 255)`. -/
structure PubTweak where
  w0 : UInt64
  w1 : UInt32
  w2 : UInt16
  deriving DecidableEq, Repr, Inhabited

/-- Pack `(w1, w2, chainIdx, stepIdx)` losslessly into the second 64-bit little-endian tweak word. -/
@[inline] def packTweakWord1 (pk : PubTweak) (chainIdx : Fin 32) (stepIdx : Fin 255) : UInt64 :=
  pk.w1.toUInt64 |||
  (pk.w2.toUInt64 <<< 32) |||
  (chainIdx.val.toUInt8.toUInt64 <<< 48) |||
  (stepIdx.val.toUInt8.toUInt64 <<< 56)

private theorem packTweakWord1_inj {pk1 pk2 : PubTweak} {i1 i2 : Fin 32} {s1 s2 : Fin 255}
    (hw0 : pk1.w0 = pk2.w0)
    (hw1 : packTweakWord1 pk1 i1 s1 = packTweakWord1 pk2 i2 s2) :
    pk1 = pk2 ∧ i1 = i2 ∧ s1 = s2 := by
  have unp (pk : PubTweak) (i : Fin 32) (s : Fin 255) :
      (packTweakWord1 pk i s).toUInt32 = pk.w1 ∧
      (packTweakWord1 pk i s >>> 32).toUInt16 = pk.w2 ∧
      (packTweakWord1 pk i s >>> 48).toUInt8 = i.val.toUInt8 ∧
      (packTweakWord1 pk i s >>> 56).toUInt8 = s.val.toUInt8 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply UInt32.eq_of_toBitVec_eq; ext k hk
      simp [packTweakWord1, UInt64.toBitVec_toUInt32, UInt16.toBitVec_toUInt64, UInt8.toBitVec_toUInt64]
    · apply UInt16.eq_of_toBitVec_eq; ext k hk
      have h1 : 32 + k < 64 := by omega
      have h2 : ¬ (32 + k < 32) := by omega
      have h3 : 32 + k - 32 = k := by omega
      have h4 : k < 64 := by omega
      have h5 : 32 + k < 48 := by omega
      have h6 : 32 + k < 56 := by omega
      simp [packTweakWord1, UInt64.toBitVec_toUInt16, UInt32.toBitVec_toUInt64,
            UInt16.toBitVec_toUInt64, UInt8.toBitVec_toUInt64, h1, h2, h3, h4, h5, h6,
            BitVec.getLsbD_eq_getElem hk]
    · apply UInt8.eq_of_toBitVec_eq; ext k hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> try omega
      all_goals simp [packTweakWord1, UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt64,
                      UInt16.toBitVec_toUInt64, UInt8.toBitVec_toUInt64]
    · apply UInt8.eq_of_toBitVec_eq; ext k hk
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> try omega
      all_goals simp [packTweakWord1, UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt64,
                      UInt16.toBitVec_toUInt64, UInt8.toBitVec_toUInt64]
  obtain ⟨l1, l2, l3, l4⟩ := unp pk1 i1 s1
  obtain ⟨r1, r2, r3, r4⟩ := unp pk2 i2 s2
  have hb1 : pk1.w1 = pk2.w1 := l1 ▸ r1 ▸ congrArg UInt64.toUInt32 hw1
  have hb2 : pk1.w2 = pk2.w2 := l2 ▸ r2 ▸ congrArg (fun x : UInt64 => (x >>> 32).toUInt16) hw1
  have hci : i1.val.toUInt8 = i2.val.toUInt8 :=
    l3 ▸ r3 ▸ congrArg (fun x : UInt64 => (x >>> 48).toUInt8) hw1
  have hsi : s1.val.toUInt8 = s2.val.toUInt8 :=
    l4 ▸ r4 ▸ congrArg (fun x : UInt64 => (x >>> 56).toUInt8) hw1
  have hi : i1 = i2 := by
    apply Fin.ext
    have h := congrArg UInt8.toNat hci
    have := i1.isLt; have := i2.isLt
    simp [Nat.toUInt8] at h
    omega
  have hs : s1 = s2 := by
    apply Fin.ext
    have h := congrArg UInt8.toNat hsi
    have := s1.isLt; have := s2.isLt
    simp [Nat.toUInt8] at h
    omega
  cases pk1; cases pk2
  cases hw0; cases hb1; cases hb2
  exact ⟨rfl, hi, hs⟩

/-- 16-byte addressable tweak header `w0 (8B LE) | packTweakWord1 (8B LE)`. -/
def encodeTweakHeader (pk : PubTweak) (chainIdx : Fin 32) (stepIdx : Fin 255) : ByteArray :=
  putU64LE (putU64LE (ByteArray.emptyWithCapacity 48) pk.w0) (packTweakWord1 pk chainIdx stepIdx)

theorem encodeTweakHeader_size (pk : PubTweak) (i : Fin 32) (s : Fin 255) :
    (encodeTweakHeader pk i s).size = 16 := by
  have hempty : (ByteArray.emptyWithCapacity 48).size = 0 := rfl
  simp [encodeTweakHeader, putU64LE_size, hempty]

/-- 48-byte domain-separated chain-step input (`16B` tweak header + `32B` chain link). -/
def tweakedInput (pk : PubTweak) (chainIdx : Fin 32) (stepIdx : Fin 255) (link : Hash) :
    ByteArray :=
  Hash.put (encodeTweakHeader pk chainIdx stepIdx) link

/-- Single tweaked chain step `H(tweakedInput pk chainIdx stepIdx link)`. -/
def tweakedChainStep (H : HashFn) (pk : PubTweak) (chainIdx : Fin 32) (stepIdx : Fin 255)
    (link : Hash) : Hash :=
  H (tweakedInput pk chainIdx stepIdx link)

/-- **Single-Block Rate Fit (`tweakedInput_single_block`)**:
`tweakedInput` is `16 + 32 = 48` bytes — strictly below SHA3-256's 136-byte sponge rate (`sha3Rate`),
so `sha3_256 (tweakedInput pk i s x)` executes zero intermediate block absorptions and costs the
**exact same single `keccakF1600` permutation per step** as untweaked 32-byte hashing! -/
theorem tweakedInput_single_block (pk : PubTweak) (i : Fin 32) (s : Fin 255) (x : Hash) :
    (tweakedInput pk i s x).size = 48 ∧ 48 < sha3Rate := by
  refine ⟨?_, by decide⟩
  simp [tweakedInput, Hash.put_size, encodeTweakHeader_size]

/-- Direct confirmation against `sha3_256`: any message of size `< sha3Rate` (`136`) runs directly
through `absorbBlock KeccakState.zero (padFinalBlock msg) 0` (one `keccakF1600` call). -/
theorem sha3_256_single_permutation_of_lt_rate (msg : ByteArray) (hlt : msg.size < sha3Rate) :
    sha3_256 msg =
      let s := absorbBlock KeccakState.zero (padFinalBlock msg) 0
      Hash.ofLimbs s.a0 s.a1 s.a2 s.a3 := by
  have hdiv : msg.size / sha3Rate = 0 := Nat.div_eq_of_lt hlt
  unfold sha3_256
  rw [hdiv]
  rfl

private theorem byteArray_ext_data {a b : ByteArray} (hd : a.data = b.data) : a = b := by
  cases a; cases b; cases hd; rfl

private theorem putU64LE_eq_append (a : ByteArray) (n : UInt64) :
    putU64LE a n = a ++ u64ToBytesLE n := by
  apply byteArray_ext_data
  apply Array.ext'
  simp [putU64LE, u64ToBytesLE, ByteArray.data_append, ByteArray.data_push]

private theorem getU64LE?_mid (pre : ByteArray) (n : UInt64) (post : ByteArray) :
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

private theorem hash_get?_end (pre : ByteArray) (x : Hash) :
    Hash.get? (pre ++ x.bytes) pre.size = some (x, pre.size + 32) := by
  have hsz : pre.size + 32 ≤ (pre ++ x.bytes).size := by
    simp [ByteArray.size_append, x.size_eq]
  unfold Hash.get?
  rw [dite_eq_left_of_eq_true (eq_true hsz)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  apply Hash.ext
  apply byteArray_ext (by simp [ByteArray.size_extract, x.size_eq])
  intro j hj1 hj2
  rw [ByteArray.getElem_extract hj1, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem tweakedInput_words (pk : PubTweak) (i : Fin 32) (s : Fin 255) (x : Hash) :
    getU64LE? (tweakedInput pk i s x) 0 = some (pk.w0, 8) ∧
    getU64LE? (tweakedInput pk i s x) 8 = some (packTweakWord1 pk i s, 16) ∧
    Hash.get? (tweakedInput pk i s x) 16 = some (x, 48) := by
  have he0 : ByteArray.emptyWithCapacity 48 = ByteArray.empty :=
    byteArray_ext_data rfl
  have hhdr : Hash.get? (tweakedInput pk i s x) 16 = some (x, 48) := by
    simpa [tweakedInput, Hash.put, encodeTweakHeader_size] using
      hash_get?_end (encodeTweakHeader pk i s) x
  have hcanon :
      tweakedInput pk i s x =
        ByteArray.empty ++ u64ToBytesLE pk.w0 ++ u64ToBytesLE (packTweakWord1 pk i s) ++ x.bytes := by
    simp [tweakedInput, encodeTweakHeader, Hash.put, he0, putU64LE_eq_append]
  have hempsz : ByteArray.empty.size = 0 := rfl
  refine ⟨?_, ?_, hhdr⟩
  · rw [hcanon]
    have p0 := getU64LE?_mid ByteArray.empty pk.w0
      (u64ToBytesLE (packTweakWord1 pk i s) ++ x.bytes)
    simpa [ByteArray.append_assoc, hempsz] using p0
  · rw [hcanon]
    have p1 := getU64LE?_mid (ByteArray.empty ++ u64ToBytesLE pk.w0)
      (packTweakWord1 pk i s) x.bytes
    simpa [ByteArray.append_assoc, ByteArray.size_append, hempsz, u64ToBytesLE_size] using p1

/-- **Domain-Separation Injectivity (`tweakedInput_injective`)**:
`tweakedInput` is injective in all four components `(pk, chainIdx, stepIdx, link)`. -/
theorem tweakedInput_injective {pk1 pk2 : PubTweak} {i1 i2 : Fin 32} {s1 s2 : Fin 255}
    {x1 x2 : Hash}
    (h : tweakedInput pk1 i1 s1 x1 = tweakedInput pk2 i2 s2 x2) :
    pk1 = pk2 ∧ i1 = i2 ∧ s1 = s2 ∧ x1 = x2 := by
  have ⟨ha0, ha1, hax⟩ := tweakedInput_words pk1 i1 s1 x1
  have ⟨hb0, hb1, hbx⟩ := tweakedInput_words pk2 i2 s2 x2
  rw [h] at ha0 ha1 hax
  have hw0 : pk1.w0 = pk2.w0 := congrArg Prod.fst (Option.some.inj (ha0.symm.trans hb0))
  have hw1 : packTweakWord1 pk1 i1 s1 = packTweakWord1 pk2 i2 s2 :=
    congrArg Prod.fst (Option.some.inj (ha1.symm.trans hb1))
  have hx : x1 = x2 := congrArg Prod.fst (Option.some.inj (hax.symm.trans hbx))
  obtain ⟨rfl, rfl, rfl⟩ := packTweakWord1_inj hw0 hw1
  exact ⟨rfl, rfl, rfl, hx⟩

/-- Distinct `(pk, chainIdx, stepIdx)` triples have strictly disjoint input domains. -/
theorem tweakedInput_domain_disjoint {pk1 pk2 : PubTweak} {i1 i2 : Fin 32} {s1 s2 : Fin 255}
    (hne : (pk1, i1, s1) ≠ (pk2, i2, s2)) (x1 x2 : Hash) :
    tweakedInput pk1 i1 s1 x1 ≠ tweakedInput pk2 i2 s2 x2 := by
  intro heq
  obtain ⟨rfl, rfl, rfl, _⟩ := tweakedInput_injective heq
  exact hne rfl

/-- Total active step positions across `numKeys` keys (`32 * 255 * numKeys = 8,160 * numKeys`). -/
def untweakedTargetSetSize (numKeys : Nat) : Nat :=
  32 * 255 * numKeys

private def stepPositionsForKey (pk : PubTweak) : List (PubTweak × Fin 32 × Fin 255) :=
  (List.finRange 32).flatMap fun i =>
    (List.finRange 255).map fun s => (pk, i, s)

/-- Enumerate all `(pk, chainIdx, stepIdx)` positions across a key list `keys`. -/
def allStepPositions (keys : List PubTweak) : List (PubTweak × Fin 32 × Fin 255) :=
  keys.flatMap stepPositionsForKey

private theorem flatMap_const_len {α β : Type} (k : Nat) (l : List α) (f : α → List β)
    (hf : ∀ x ∈ l, (f x).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    rw [hf y List.mem_cons_self, ih (fun z hz => hf z (List.mem_cons_of_mem y hz))]
    omega

theorem allStepPositions_length (keys : List PubTweak) :
    (allStepPositions keys).length = untweakedTargetSetSize keys.length := by
  have hper : ∀ pk ∈ keys, (stepPositionsForKey pk).length = 32 * 255 := by
    intro pk _
    have h := flatMap_const_len 255 (List.finRange 32)
      (fun i => (List.finRange 255).map fun s => (pk, i, s))
      (fun _ _ => by simp [List.length_finRange])
    simpa [stepPositionsForKey, List.length_finRange, Nat.mul_comm] using h
  simpa [allStepPositions, untweakedTargetSetSize, Nat.mul_assoc] using
    flatMap_const_len (32 * 255) keys stepPositionsForKey hper

/-- Does a 48-byte query `q` match the 16-byte domain header of position `(pk, i, s)`? -/
def queryMatchesPosition (q : ByteArray) (pos : PubTweak × Fin 32 × Fin 255) : Bool :=
  (q.size == 48) &&
  (getU64LE? q 0 == some (pos.1.w0, 8)) &&
  (getU64LE? q 8 == some (packTweakWord1 pos.1 pos.2.1 pos.2.2, 16))

theorem tweakedInput_matches_self (pk : PubTweak) (i : Fin 32) (s : Fin 255) (x : Hash) :
    queryMatchesPosition (tweakedInput pk i s x) (pk, i, s) = true := by
  have hsize := (tweakedInput_single_block pk i s x).1
  have ⟨hw0, hw1, _⟩ := tweakedInput_words pk i s x
  simp [queryMatchesPosition, hsize, hw0, hw1]

private theorem countP_le_one_of_unique {α : Type} (p : α → Bool) (l : List α)
    (hnd : l.Nodup) (huniq : ∀ a b, p a = true → p b = true → a = b) :
    l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons]
    cases hpx : p x
    · simp [ih hnd_xs]
    · have hzero : xs.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        have hxy := huniq x y hpx hpy
        subst hxy
        exact hx_not_mem hy
      simp [hzero]

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx (hinj y x hfy ▸ hy)

private theorem nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup)
    (hdisj : ∀ x y, x ≠ y → ∀ b, b ∈ f x → b ∈ f y → False) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self, ih hnd_xs (fun y hy => hf y (List.mem_cons_of_mem x hy)), ?_⟩
    intro b hb1 b' hb2 hbb
    subst hbb
    rcases List.mem_flatMap.mp hb2 with ⟨y, hy_xs, hby⟩
    have hxy : x ≠ y := fun h => hx_not_mem (h ▸ hy_xs)
    exact hdisj x y hxy b hb1 hby

private theorem allStepPositions_nodup {keys : List PubTweak} (hnd : keys.Nodup) :
    (allStepPositions keys).Nodup := by
  unfold allStepPositions
  apply nodup_flatMap_disjoint hnd
  · intro pk _
    unfold stepPositionsForKey
    apply nodup_flatMap_disjoint (List.nodup_finRange 32)
    · intro i _
      exact nodup_map_of_inj
        (fun s1 s2 h => by injection h with _ h2; injection h2)
        (List.nodup_finRange 255)
    · intro i1 i2 hi b hb1 hb2
      rcases List.mem_map.mp hb1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hb2 with ⟨_, _, heq⟩
      injection heq with _ h2
      injection h2 with hi_eq _
      exact hi hi_eq.symm
  · intro pk1 pk2 hpk b hb1 hb2
    unfold stepPositionsForKey at hb1 hb2
    rcases List.mem_flatMap.mp hb1 with ⟨_, _, hb1'⟩
    rcases List.mem_map.mp hb1' with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hb2 with ⟨_, _, hb2'⟩
    rcases List.mem_map.mp hb2' with ⟨_, _, heq⟩
    injection heq with hpk_eq _
    exact hpk hpk_eq.symm

/-- **Tweaked vs Untweaked Multi-Target Theorem (`tweaked_query_hits_at_most_one`)**:
Across any duplicate-free list `keys` of `numKeys` public tweaks (`8,160 * numKeys` total step
positions in `allStepPositions keys`), ANY single hash query `q : ByteArray` matches **at most `1`**
step position under `tweakedInput`, eliminating the `32 * 255 * numKeys` multi-target factor at
zero extra Keccak permutation cost! -/
theorem tweaked_query_hits_at_most_one {keys : List PubTweak} (hnd : keys.Nodup) (q : ByteArray) :
    (allStepPositions keys).countP (queryMatchesPosition q) ≤ 1 ∧
    (allStepPositions keys).length = untweakedTargetSetSize keys.length := by
  refine ⟨countP_le_one_of_unique (queryMatchesPosition q) (allStepPositions keys)
    (allStepPositions_nodup hnd) ?_, allStepPositions_length keys⟩
  intro ⟨pk1, i1, s1⟩ ⟨pk2, i2, s2⟩ hp1 hp2
  unfold queryMatchesPosition at hp1 hp2
  simp only [Bool.and_eq_true, beq_iff_eq] at hp1 hp2
  have hw0 : pk1.w0 = pk2.w0 := congrArg Prod.fst (Option.some.inj (hp1.1.2.symm.trans hp2.1.2))
  have hw1 : packTweakWord1 pk1 i1 s1 = packTweakWord1 pk2 i2 s2 :=
    congrArg Prod.fst (Option.some.inj (hp1.2.symm.trans hp2.2))
  obtain ⟨rfl, rfl, rfl⟩ := packTweakWord1_inj hw0 hw1
  rfl

/-! ## §6. Wallet Durable Persist-Before-Release Latch & Seed-Only Restore Dilemma -/

/-- Kindelia §10 deterministic key derivation input: `wallet (32B) | start (8B) | level (8B) | n (8B)`
(`56` bytes hashed, `SPEC.md` §10 line 722). -/
def walletSecretInput (walletSeed : Hash) (start level idx : UInt64) : ByteArray :=
  putU64LE (putU64LE (putU64LE walletSeed.bytes start) level) idx

theorem walletSecretInput_size (walletSeed : Hash) (start level idx : UInt64) :
    (walletSecretInput walletSeed start level idx).size = 56 := by
  simp [walletSecretInput, putU64LE_size, walletSeed.size_eq]

/-- Derive secret `idx` of a deterministic wallet on network `(start, level)`. -/
def walletSecret (H : HashFn) (walletSeed : Hash) (start level : UInt64) (idx : Nat) : Hash :=
  H (walletSecretInput walletSeed start level idx.toUInt64)

/-- Durable wallet record on persistent storage: `latchedIdx` advances *before* any signature
bytes for `idx` leave the wallet, and `latchedLog` stores `(idx, msgBytes)` so unlanded transactions
can be re-broadcast identically without ever signing a second message under `idx`. -/
structure DurableWallet where
  seed       : Hash
  netStart   : UInt64
  netLevel   : UInt64
  latchedIdx : Nat
  latchedLog : List (Nat × ByteArray)

namespace DurableWallet

/-- Fresh wallet initialized at key index `0` with empty log. -/
def init (seed : Hash) (netStart netLevel : UInt64) : DurableWallet :=
  ⟨seed, netStart, netLevel, 0, []⟩

/-- Well-formedness invariant of the durable wallet state: every logged `(idx, _)` has
`idx < latchedIdx`, and logged indices are pairwise distinct (`m1 = m2` for equal `idx`). -/
def Inv (w : DurableWallet) : Prop :=
  (∀ idx m, (idx, m) ∈ w.latchedLog → idx < w.latchedIdx) ∧
  (∀ idx m1 m2, (idx, m1) ∈ w.latchedLog → (idx, m2) ∈ w.latchedLog → m1 = m2)

/-- Persist-before-release `signTx`: latches `(w.latchedIdx, msgBytes)` and advances
`latchedIdx := w.latchedIdx + 1` into the durable state returned alongside the signature. -/
def signTx (H : HashFn) (w : DurableWallet) (msgBytes : ByteArray) :
    DurableWallet × Nat × Hash × Signature :=
  let idx := w.latchedIdx
  let sk := walletSecret H w.seed w.netStart w.netLevel idx
  let pk := pubkey H sk
  let sig := sign H sk (H msgBytes)
  let w' : DurableWallet :=
    { w with latchedIdx := idx + 1, latchedLog := (idx, msgBytes) :: w.latchedLog }
  (w', idx, pk, sig)

/-- Concrete two-phase crash transitions of a persist-before-release wallet (`SPEC.md` §10):
- `preFsyncOrTornTail`: crash occurs before `fsync` commits the new line (or a torn incomplete last
  line is truncated on restart before any signature bytes left the host), leaving `w` intact;
- `postFsyncPreRelease`: `fsync` committed `(w.latchedIdx, pendingMsg)` and incremented `latchedIdx`
  on disk, and the crash occurred *before* the signature packet was emitted onto the network.
Notice `Inv` is NOT assumed in `Crash` — `Inv` preservation across crashes is proved! -/
inductive Crash : DurableWallet → DurableWallet → Prop where
  | preFsyncOrTornTail (w : DurableWallet) : Crash w w
  | postFsyncPreRelease (w : DurableWallet) (pendingMsg : ByteArray) :
      Crash w { w with
        latchedIdx := w.latchedIdx + 1
        latchedLog := (w.latchedIdx, pendingMsg) :: w.latchedLog }

theorem inv_latchStep {w : DurableWallet} (hinv : Inv w) (msg : ByteArray) :
    Inv { w with latchedIdx := w.latchedIdx + 1, latchedLog := (w.latchedIdx, msg) :: w.latchedLog } := by
  obtain ⟨hbound, huniq⟩ := hinv
  refine ⟨?_, ?_⟩
  · intro idx m hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hold
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (hbound idx m hold) (Nat.lt_succ_self _)
  · intro idx m1 m2 hm1 hm2
    simp only [List.mem_cons, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩ | hold1
    · rcases hm2 with ⟨_, rfl⟩ | hold2
      · rfl
      · exact absurd (hbound _ _ hold2) (Nat.lt_irrefl _)
    · rcases hm2 with ⟨rfl, rfl⟩ | hold2
      · exact absurd (hbound _ _ hold1) (Nat.lt_irrefl _)
      · exact huniq idx m1 m2 hold1 hold2

theorem crash_preserves_inv {w w' : DurableWallet} (hinv : Inv w) (hc : Crash w w') : Inv w' := by
  cases hc with
  | preFsyncOrTornTail => exact hinv
  | postFsyncPreRelease pendingMsg => exact inv_latchStep hinv pendingMsg

/-- Execution trace of a `DurableWallet` across arbitrary signing, re-broadcasting of latched
unlanded transactions (`SPEC.md` §10), and `Crash` events, tracking all `(keyIdx, msgBytes)`
pairs ever released to the network. -/
inductive Trace (H : HashFn) (seed : Hash) (start level : UInt64) :
    DurableWallet → List (Nat × ByteArray) → Prop where
  | init : Trace H seed start level (init seed start level) []
  | signNew {w emitted} (msg : ByteArray) :
      Trace H seed start level w emitted →
      Trace H seed start level (signTx H w msg).1 ((w.latchedIdx, msg) :: emitted)
  | rebroadcast {w emitted idx msg} :
      Trace H seed start level w emitted →
      (idx, msg) ∈ w.latchedLog →
      Trace H seed start level w ((idx, msg) :: emitted)
  | crash {w w' emitted} :
      Trace H seed start level w emitted →
      Crash w w' →
      Trace H seed start level w' emitted

private theorem trace_inv_and_emitted_logged {H : HashFn} {seed : Hash} {start level : UInt64}
    {w : DurableWallet} {emitted : List (Nat × ByteArray)}
    (htr : Trace H seed start level w emitted) :
    Inv w ∧ ∀ idx m, (idx, m) ∈ emitted → (idx, m) ∈ w.latchedLog := by
  induction htr with
  | init =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro _ _ hm; cases hm
    · intro _ _ _ hm _; cases hm
    · intro _ _ hm; cases hm
  | @signNew w0 em msg _ ih =>
    obtain ⟨hinv, hem⟩ := ih
    refine ⟨inv_latchStep hinv msg, ?_⟩
    intro idx m hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    simp only [signTx, List.mem_cons, Prod.mk.injEq]
    rcases hm with ⟨rfl, rfl⟩ | hold
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (hem idx m hold)
  | @rebroadcast w0 em idx0 msg0 _ hmem ih =>
    obtain ⟨hinv, hem⟩ := ih
    refine ⟨hinv, ?_⟩
    intro idx m hm
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hold
    · exact hmem
    · exact hem idx m hold
  | @crash w0 w1 em _ hcrash ih =>
    obtain ⟨hinv, hem⟩ := ih
    refine ⟨crash_preserves_inv hinv hcrash, ?_⟩
    cases hcrash with
    | preFsyncOrTornTail => exact hem
    | postFsyncPreRelease _ =>
      intro idx m hm
      exact List.mem_cons_of_mem _ (hem idx m hm)

end DurableWallet

/-- **Durable Latch Safety (`durableWallet_never_double_signs`)**:
Across arbitrary `signNew`, `rebroadcast`, and `Crash` events, `DurableWallet` NEVER releases
signatures on two distinct messages `m1 ≠ m2` under the same one-time key index `idx`! -/
theorem durableWallet_never_double_signs
    {H : HashFn} {seed : Hash} {start level : UInt64}
    {w : DurableWallet} {emitted : List (Nat × ByteArray)}
    (htr : DurableWallet.Trace H seed start level w emitted)
    {idx : Nat} {m1 m2 : ByteArray}
    (hm1 : (idx, m1) ∈ emitted) (hm2 : (idx, m2) ∈ emitted) :
    m1 = m2 := by
  obtain ⟨⟨_, huniq⟩, hem⟩ := DurableWallet.trace_inv_and_emitted_logged htr
  exact huniq idx m1 m2 (hem idx m1 hm1) (hem idx m2 hm2)

/-- Abstract wallet interface to state the seed-only restore impossibility (`SPEC.md` §7 & §10). -/
structure AbstractWallet (Key Req : Type) where
  State  : Type
  init   : State
  curKey : State → Key
  signTx : State → Req → State × ByteArray
  crash  : State → State → Prop

namespace AbstractWallet
variable {Key Req : Type} (W : AbstractWallet Key Req)

inductive Hist : W.State → List (Key × ByteArray) → Prop where
  | init : Hist W.init []
  | sign {w l} (req : Req) :
      Hist w l → Hist (W.signTx w req).1 ((W.curKey w, (W.signTx w req).2) :: l)
  | crash {w w' l} : Hist w l → W.crash w w' → Hist w' l

/-- One-time signing discipline: no key ever signs two distinct byte payloads. -/
def NeverDoubleSigns : Prop :=
  ∀ w l, Hist W w l → ∀ k m1 m2, (k, m1) ∈ l → (k, m2) ∈ l → m1 = m2

/-- Request faithfulness: signing `req` emits the payload `encode req`. -/
def Serves (encode : Req → ByteArray) : Prop :=
  ∀ w l req, Hist W w l → (W.signTx w req).2 = encode req

end AbstractWallet

/-- **Seed-Only Restore Dilemma (`restore_dilemma`)**:
If disk loss can reset a wallet back to its seed-only initial state (`∀ w, W.crash w W.init`,
while an unlanded transaction signed before disk loss may still be in flight), no wallet can
simultaneously satisfy `NeverDoubleSigns` and `Serves encode` across two distinct requests
(`encode r1 ≠ encode r2`)! -/
theorem restore_dilemma {Key Req : Type} (W : AbstractWallet Key Req)
    (encode : Req → ByteArray)
    (honce : W.NeverDoubleSigns)
    (hseedReset : ∀ w, W.crash w W.init)
    (hserves : W.Serves encode)
    (r1 r2 : Req) (hdistinct : encode r1 ≠ encode r2) :
    False := by
  have h0 : AbstractWallet.Hist W W.init [] := .init
  have h1 : AbstractWallet.Hist W (W.signTx W.init r1).1
      [(W.curKey W.init, (W.signTx W.init r1).2)] := .sign r1 h0
  have h2 : AbstractWallet.Hist W W.init
      [(W.curKey W.init, (W.signTx W.init r1).2)] := .crash h1 (hseedReset _)
  have h3 : AbstractWallet.Hist W (W.signTx W.init r2).1
      ((W.curKey W.init, (W.signTx W.init r2).2) ::
        [(W.curKey W.init, (W.signTx W.init r1).2)]) := .sign r2 h2
  have heq : (W.signTx W.init r1).2 = (W.signTx W.init r2).2 :=
    honce _ _ h3 (W.curKey W.init) _ _ (by simp) (by simp)
  rw [hserves W.init [] r1 h0, hserves W.init _ r2 h2] at heq
  exact hdistinct heq

end Kindliad.Crypto

/-! ## §7. Two-Signature Reuse: Minimum Envelope, Zero-Break Forward Forgery, and Forgery-Set Expansion -/

namespace Kindliad.Crypto

private theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- Construct a 32-byte `Hash` from its 32 byte values. -/
def hashOfBytes (f : Fin 32 → UInt8) : Hash :=
  ⟨⟨((List.finRange 32).map f).toArray⟩, by simp [ByteArray.size, List.length_finRange]⟩

@[simp] theorem hashOfBytes_byte (f : Fin 32 → UInt8) (i : Fin 32) :
    (hashOfBytes f).byte i = f i := by
  show ((List.finRange 32).map f)[i.val]'(by simp [List.length_finRange]) = f i
  simp [List.getElem_finRange]

/-- Coordinatewise minimum envelope exposed by releasing two signatures `(d1, d2)` under one key. -/
def minEnvelope (d1 d2 : Hash) : Hash :=
  hashOfBytes fun i =>
    if (d1.byte i).toNat ≤ (d2.byte i).toNat then d1.byte i else d2.byte i

theorem minEnvelope_byte_toNat (d1 d2 : Hash) (i : Fin 32) :
    ((minEnvelope d1 d2).byte i).toNat = min (d1.byte i).toNat (d2.byte i).toNat := by
  rw [minEnvelope, hashOfBytes_byte]
  if h : (d1.byte i).toNat ≤ (d2.byte i).toNat then
    simp [h, Nat.min_eq_left h]
  else
    simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]

/-- L1 byte distance `∑ |d1[i] - d2[i]|` across all 32 digest coordinates. -/
def l1ByteDist (d1 d2 : Hash) : Nat :=
  (List.finRange 32).foldl
    (fun acc i => acc + ((d1.byte i).toNat - (d2.byte i).toNat) + ((d2.byte i).toNat - (d1.byte i).toNat))
    0

/-- Constructive zero-break forward-hash forger for any 3rd digest `d3` dominating `minEnvelope d1 d2`. -/
def twoSigForgeSig (H : HashFn) (sig1 : Signature) (d1 : Hash) (sig2 : Signature) (d2 : Hash)
    (d3 : Hash) : Signature :=
  Signature.ofFn fun i =>
    if (d1.byte i).toNat ≤ (d2.byte i).toNat then
      chainWalk H ((d3.byte i).toNat - (d1.byte i).toNat) (sig1.link i)
    else
      chainWalk H ((d3.byte i).toNat - (d2.byte i).toNat) (sig2.link i)

/-- **Sharp Refutation Theorem (`twoSig_forward_forge_valid`)**:
For *every* hash function `H`, *every* secret, and *every* 3rd message `m3` whose digest
`d3 = H m3` sums to `4,080` and dominates `minEnvelope d1 d2`, `twoSigForgeSig` produces a
valid WOTS+C signature with **zero collisions and zero preimages**. -/
theorem twoSig_forward_forge_valid (H : HashFn) (secret : Hash) (d1 d2 : Hash) (m3 : ByteArray)
    (hsum3 : (H m3).byteSum = signSum)
    (hdom : ∀ i : Fin 32, min (d1.byte i).toNat (d2.byte i).toNat ≤ ((H m3).byte i).toNat) :
    verifies H (pubkey H secret) m3
      (twoSigForgeSig H (sign H secret d1) d1 (sign H secret d2) d2 (H m3)) := by
  refine ⟨hsum3, ?_⟩
  unfold openKey pubkey
  apply congrArg H
  apply congrArg concat32
  funext i
  unfold openTops top twoSigForgeSig sign
  rw [Signature.link_ofFn]
  have hdomi := hdom i
  have hm3le : ((H m3).byte i).toNat ≤ 255 := Nat.lt_succ_iff.mp ((H m3).byte i).toNat_lt
  if h12 : (d1.byte i).toNat ≤ (d2.byte i).toNat then
    simp only [h12, ↓reduceIte, Signature.link_ofFn, ← chainWalk_add]
    have hle1 : (d1.byte i).toNat ≤ ((H m3).byte i).toNat := by
      simpa [Nat.min_eq_left h12] using hdomi
    have hsum : 255 - ((H m3).byte i).toNat + (((H m3).byte i).toNat - (d1.byte i).toNat +
        (d1.byte i).toNat) = 255 := by omega
    rw [hsum]
  else
    simp only [h12, ↓reduceIte, Signature.link_ofFn, ← chainWalk_add]
    have hle2 : (d2.byte i).toNat ≤ ((H m3).byte i).toNat := by
      simpa [Nat.min_eq_right (Nat.le_of_not_le h12)] using hdomi
    have hsum : 255 - ((H m3).byte i).toNat + (((H m3).byte i).toNat - (d2.byte i).toNat +
        (d2.byte i).toNat) = 255 := by omega
    rw [hsum]

private theorem foldl_sum_cons (f : Fin 32 → Nat) (x : Fin 32) (xs : List (Fin 32)) :
    (x :: xs).foldl (fun acc i => acc + f i) 0 = f x + xs.foldl (fun acc i => acc + f i) 0 := by
  simp only [List.foldl_cons, Nat.zero_add]
  simpa [Nat.add_zero] using foldl_add_shift f xs (f x) 0

private theorem foldl_sum_add (f g : Fin 32 → Nat) (l : List (Fin 32)) :
    l.foldl (fun acc i => acc + (f i + g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [foldl_sum_cons (fun i => f i + g i), foldl_sum_cons f, foldl_sum_cons g, ih]
    omega

private theorem foldl_sum_const (c : Nat) (l : List (Fin 32)) :
    l.foldl (fun acc _ => acc + c) 0 = c * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_sum_cons (fun _ => c), ih, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem foldl_sum_congr (f g : Fin 32 → Nat) (l : List (Fin 32))
    (h : ∀ i ∈ l, f i = g i) :
    l.foldl (fun acc i => acc + f i) 0 = l.foldl (fun acc i => acc + g i) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [foldl_sum_cons f, foldl_sum_cons g, h x List.mem_cons_self,
      ih (fun i hi => h i (List.mem_cons_of_mem x hi))]

private theorem foldl_sum_mul (c : Nat) (f : Fin 32 → Nat) (l : List (Fin 32)) :
    l.foldl (fun acc i => acc + c * f i) 0 = c * l.foldl (fun acc i => acc + f i) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_sum_cons (fun i => c * f i), foldl_sum_cons f, ih, Nat.mul_add]

private theorem foldl_sum_le_255_countP (f : Fin 32 → Nat) (l : List (Fin 32))
    (hle : ∀ i ∈ l, f i ≤ 255) :
    l.foldl (fun acc i => acc + (255 - f i)) 0 ≤
      255 * l.countP (fun i => decide (f i < 255)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [foldl_sum_cons (fun i => 255 - f i), List.countP_cons]
    have hx := hle x List.mem_cons_self
    have hih := ih (fun i hi => hle i (List.mem_cons_of_mem x hi))
    if hlt : f x < 255 then
      have hd : decide (f x < 255) = true := decide_eq_true hlt
      rw [hd]
      simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]
      omega
    else
      have hd : decide (f x < 255) = false := decide_eq_false hlt
      rw [hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

private theorem foldl_sum_headroom_split (f : Fin 32 → Nat) (p : Fin 32) (l : List (Fin 32))
    (hnd : l.Nodup) (hle : ∀ i ∈ l, f i ≤ 255) :
    l.foldl (fun acc i => acc + (255 - f i)) 0 ≤
      (if p ∈ l then 255 - f p else 0) +
      255 * l.countP (fun i => decide (i ≠ p ∧ f i < 255)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    rw [foldl_sum_cons (fun i => 255 - f i), List.countP_cons]
    have hx := hle x List.mem_cons_self
    have hih := ih hnd_xs (fun i hi => hle i (List.mem_cons_of_mem x hi))
    if hxp : x = p then
      subst hxp
      have hd : decide (x ≠ x ∧ f x < 255) = false := decide_eq_false (fun h => h.1 rfl)
      rw [hd]
      simp only [List.mem_cons_self, ↓reduceIte, Bool.false_eq_true, hx_not_mem] at hih ⊢
      omega
    else
      have hmem : (p ∈ x :: xs) ↔ (p ∈ xs) := by
        simp [List.mem_cons, Ne.symm hxp]
      if hlt : f x < 255 then
        have hd : decide (x ≠ p ∧ f x < 255) = true := decide_eq_true ⟨hxp, hlt⟩
        rw [hd]
        simp only [hmem, ↓reduceIte, Nat.mul_add, Nat.mul_one]
        omega
      else
        have hd : decide (x ≠ p ∧ f x < 255) = false := decide_eq_false (fun h => hlt h.2)
        rw [hd]
        simp only [hmem, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Exact identity relating exposed envelope slack `4,080 - (minEnvelope d1 d2).byteSum`
to the L1 distance `l1ByteDist d1 d2`. -/
theorem two_mul_slack_eq_l1ByteDist (d1 d2 : Hash)
    (hs1 : d1.byteSum = signSum) (hs2 : d2.byteSum = signSum) :
    2 * (signSum - (minEnvelope d1 d2).byteSum) = l1ByteDist d1 d2 := by
  let diffFn : Fin 32 → Nat :=
    fun i => ((d1.byte i).toNat - (d2.byte i).toNat) + ((d2.byte i).toNat - (d1.byte i).toNat)
  have hpoint : ∀ i ∈ List.finRange 32,
      2 * ((minEnvelope d1 d2).byte i).toNat + diffFn i =
      (d1.byte i).toNat + (d2.byte i).toNat := by
    intro i _
    dsimp only [diffFn]
    rw [minEnvelope_byte_toNat]
    omega
  have hsum := foldl_sum_congr _ _ (List.finRange 32) hpoint
  rw [foldl_sum_add (fun i => 2 * ((minEnvelope d1 d2).byte i).toNat) diffFn,
      foldl_sum_mul 2 (fun i => ((minEnvelope d1 d2).byte i).toNat),
      foldl_sum_add (fun i => (d1.byte i).toNat) (fun i => (d2.byte i).toNat)] at hsum
  have hl1 : l1ByteDist d1 d2 = (List.finRange 32).foldl (fun acc i => acc + diffFn i) 0 := by
    simp only [l1ByteDist, diffFn, Nat.add_assoc]
  unfold Hash.byteSum at hs1 hs2 ⊢
  rw [← hl1, hs1, hs2] at hsum
  omega

/-- Single-unit constant-sum perturbation of `d`: decrement byte `p` by `1` and increment byte `q` by `1`. -/
private def bumpDigest (d : Hash) (p q : Fin 32) : Hash :=
  hashOfBytes fun i =>
    if i = p then UInt8.ofNat ((d.byte p).toNat - 1)
    else if i = q then UInt8.ofNat ((d.byte q).toNat + 1)
    else d.byte i

private theorem bumpDigest_byte (d : Hash) (p q i : Fin 32) :
    (bumpDigest d p q).byte i =
      if i = p then UInt8.ofNat ((d.byte p).toNat - 1)
      else if i = q then UInt8.ofNat ((d.byte q).toNat + 1)
      else d.byte i := by
  unfold bumpDigest
  exact hashOfBytes_byte _ i

private theorem bumpDigest_byteSum (d : Hash) (p q : Fin 32)
    (hpq : q ≠ p) (hp : 1 ≤ (d.byte p).toNat) (hq : (d.byte q).toNat < 255) :
    (bumpDigest d p q).byteSum = d.byteSum := by
  have haux : ∀ (l : List (Fin 32)), l.Nodup →
      l.foldl (fun acc i => acc + ((bumpDigest d p q).byte i).toNat) 0 + (if p ∈ l then 1 else 0) =
        l.foldl (fun acc i => acc + (d.byte i).toNat) 0 + (if q ∈ l then 1 else 0) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hih := ih hnd_xs
      rw [foldl_sum_cons (fun i => ((bumpDigest d p q).byte i).toNat),
          foldl_sum_cons (fun i => (d.byte i).toNat), bumpDigest_byte]
      if hxp : x = p then
        subst x
        have hpx : ¬ (p = q) := Ne.symm hpq
        have hqp_mem : (q ∈ p :: xs) ↔ (q ∈ xs) := by simp [List.mem_cons, hpq]
        have hlt : (d.byte p).toNat - 1 < 256 := by have := (d.byte p).toNat_lt; omega
        simp only [↓reduceIte, List.mem_cons_self, hx_not_mem, hqp_mem,
          uint8_toNat_ofNat_lt hlt] at hih ⊢
        omega
      else if hxq : x = q then
        subst x
        have hpq_mem : (p ∈ q :: xs) ↔ (p ∈ xs) := by simp [List.mem_cons, Ne.symm hpq]
        have hlt : (d.byte q).toNat + 1 < 256 := by omega
        simp only [hxp, ↓reduceIte, List.mem_cons_self, hx_not_mem, hpq_mem,
          uint8_toNat_ofNat_lt hlt] at hih ⊢
        omega
      else
        have hp_mem : (p ∈ x :: xs) ↔ (p ∈ xs) := by simp [List.mem_cons, Ne.symm hxp]
        have hq_mem : (q ∈ x :: xs) ↔ (q ∈ xs) := by simp [List.mem_cons, Ne.symm hxq]
        simp only [hxp, hxq, ↓reduceIte, hp_mem, hq_mem]
        omega
  have h := haux (List.finRange 32) (List.nodup_finRange 32)
  simp only [List.mem_finRange, ↓reduceIte] at h
  unfold Hash.byteSum
  omega

private theorem filter_ne_nodup_length {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), l.Nodup → l.length ≤ (l.filter (fun x => decide (x ≠ a))).length + 1
  | [], _ => by simp
  | x :: xs, hnd => by
    obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    rw [List.filter_cons, List.length_cons]
    if hxa : x = a then
      subst hxa
      have hd : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
      have hall : xs.filter (fun y => decide (y ≠ x)) = xs := by
        rw [List.filter_eq_self]
        intro y hy
        exact decide_eq_true (fun h => hx_not_mem (h ▸ hy))
      rw [hd, hall]
      simp
    else
      have hd : decide (x ≠ a) = true := decide_eq_true hxa
      have hih := filter_ne_nodup_length a xs hnd_xs
      rw [hd]
      simp only [↓reduceIte, List.length_cons]
      omega

/-- **Sharp Refutation Theorem (`twoSig_always_expands_forgeable_set`)**:
For *any* two distinct valid digests `d1 ≠ d2` with `byteSum = 4,080`:
1. `1 ≤ signSum - (minEnvelope d1 d2).byteSum` (strictly positive exposed slack);
2. At least `17` coordinates satisfy `(minEnvelope d1 d2).byte i < 255`;
3. There exists a duplicate-free list of **at least 15 brand-new third digests `d3 ∉ {d1, d2}`**
   with `d3.byteSum = 4,080` dominating `minEnvelope d1 d2` — every one constructively forgeable
   via `twoSigForgeSig` with zero collisions and zero preimages! -/
theorem twoSig_always_expands_forgeable_set (d1 d2 : Hash)
    (hne : d1 ≠ d2) (hs1 : d1.byteSum = signSum) (hs2 : d2.byteSum = signSum) :
    1 ≤ signSum - (minEnvelope d1 d2).byteSum ∧
    17 ≤ (List.finRange 32).countP (fun i => decide (((minEnvelope d1 d2).byte i).toNat < 255)) ∧
    ∃ thirdDigests : List Hash,
      thirdDigests.Nodup ∧ 15 ≤ thirdDigests.length ∧
      ∀ d3 ∈ thirdDigests,
        d3 ≠ d1 ∧ d3 ≠ d2 ∧ d3.byteSum = signSum ∧
        ∀ i : Fin 32, min (d1.byte i).toNat (d2.byte i).toNat ≤ (d3.byte i).toNat := by
  let ⟨p, hp_lt⟩ := findStrictDrop d1 d2 hne (hs1.trans hs2.symm)
  have hmin_lt : (minEnvelope d1 d2).byteSum < signSum := by
    rw [← hs1]
    apply sum_strict_gt
      (fun i => ((minEnvelope d1 d2).byte i).toNat)
      (fun i => (d1.byte i).toNat)
      (List.finRange 32)
    · intro i _
      rw [minEnvelope_byte_toNat]
      exact Nat.min_le_left _ _
    · refine ⟨p, List.mem_finRange p, ?_⟩
      rw [minEnvelope_byte_toNat]
      omega
  have hslack : 1 ≤ signSum - (minEnvelope d1 d2).byteSum := by omega
  have hcount17 :
      17 ≤ (List.finRange 32).countP (fun i => decide (((minEnvelope d1 d2).byte i).toNat < 255)) := by
    have hsum255 :
        (minEnvelope d1 d2).byteSum +
          (List.finRange 32).foldl (fun acc i => acc + (255 - ((minEnvelope d1 d2).byte i).toNat)) 0 =
        8160 := by
      unfold Hash.byteSum
      rw [← foldl_sum_add]
      have hcongr := foldl_sum_congr
        (fun i => ((minEnvelope d1 d2).byte i).toNat + (255 - ((minEnvelope d1 d2).byte i).toNat))
        (fun _ => 255) (List.finRange 32) (fun i _ => by
          have := ((minEnvelope d1 d2).byte i).toNat_lt; omega)
      rw [hcongr, foldl_sum_const, List.length_finRange]
    have hle := foldl_sum_le_255_countP
      (fun i => ((minEnvelope d1 d2).byte i).toNat) (List.finRange 32)
      (fun i _ => by have := ((minEnvelope d1 d2).byte i).toNat_lt; omega)
    dsimp [signSum] at hmin_lt
    omega
  refine ⟨hslack, hcount17, ?_⟩
  let qList : List (Fin 32) :=
    (List.finRange 32).filter (fun i => decide (i ≠ p ∧ (d1.byte i).toNat < 255))
  have hq_len : 16 ≤ qList.length := by
    have hsum255 :
        d1.byteSum +
          (List.finRange 32).foldl (fun acc i => acc + (255 - (d1.byte i).toNat)) 0 = 8160 := by
      unfold Hash.byteSum
      rw [← foldl_sum_add]
      have hcongr := foldl_sum_congr
        (fun i => (d1.byte i).toNat + (255 - (d1.byte i).toNat))
        (fun _ => 255) (List.finRange 32) (fun i _ => by
          have := (d1.byte i).toNat_lt; omega)
      rw [hcongr, foldl_sum_const, List.length_finRange]
    have hsplit := foldl_sum_headroom_split
      (fun i => (d1.byte i).toNat) p (List.finRange 32) (List.nodup_finRange 32)
      (fun i _ => by have := (d1.byte i).toNat_lt; omega)
    simp only [List.mem_finRange, ↓reduceIte] at hsplit
    have hcnt : qList.length =
        (List.finRange 32).countP (fun i => decide (i ≠ p ∧ (d1.byte i).toNat < 255)) := by
      simp [qList, List.countP_eq_length_filter]
    dsimp [signSum] at hs1
    omega
  have hq_nodup : qList.Nodup := (List.nodup_finRange 32).filter _
  have hq_props : ∀ q ∈ qList, q ≠ p ∧ (d1.byte q).toNat < 255 := by
    intro q hq
    have h := (List.mem_filter.mp hq).2
    exact of_decide_eq_true h
  let allDigests : List Hash := qList.map (bumpDigest d1 p)
  have hall_nodup : allDigests.Nodup := by
    have hpair : ∀ q1 ∈ qList, ∀ q2 ∈ qList, bumpDigest d1 p q1 = bumpDigest d1 p q2 → q1 = q2 := by
      intro q1 hq1 q2 hq2 heq
      if h12 : q1 = q2 then
        exact h12
      else
        exfalso
        obtain ⟨hq1p, hq1lt⟩ := hq_props q1 hq1
        have hb := congrArg (fun h : Hash => (h.byte q1).toNat) heq
        simp only [bumpDigest_byte, hq1p, ↓reduceIte, h12] at hb
        have hlt256 : (d1.byte q1).toNat + 1 < 256 := by omega
        rw [uint8_toNat_ofNat_lt hlt256] at hb
        omega
    have nodup_map_on : ∀ (l : List (Fin 32)), l.Nodup →
        (∀ a ∈ l, ∀ b ∈ l, bumpDigest d1 p a = bumpDigest d1 p b → a = b) →
        (l.map (bumpDigest d1 p)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hinj
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hxs (fun a ha b hb h =>
          hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) h)⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
        have hyx := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
        exact hx (hyx ▸ hy)
    exact nodup_map_on qList hq_nodup hpair
  let thirdDigests : List Hash := allDigests.filter (fun d => decide (d ≠ d2))
  refine ⟨thirdDigests, hall_nodup.filter _, ?_, ?_⟩
  · have hlen := filter_ne_nodup_length d2 allDigests hall_nodup
    have hall_len : allDigests.length = qList.length := List.length_map _
    dsimp only [thirdDigests]
    omega
  · intro d3 hd3
    obtain ⟨hd3_all, hd3_ne2_b⟩ := List.mem_filter.mp hd3
    have hd3_ne2 : d3 ≠ d2 := of_decide_eq_true hd3_ne2_b
    rcases List.mem_map.mp hd3_all with ⟨q, hq, rfl⟩
    obtain ⟨hqp, hqlt⟩ := hq_props q hq
    have hp1 : 1 ≤ (d1.byte p).toNat := by omega
    have hne1 : bumpDigest d1 p q ≠ d1 := by
      intro heq
      have hb := congrArg (fun h : Hash => (h.byte p).toNat) heq
      simp only [bumpDigest_byte, ↓reduceIte] at hb
      have hlt256 : (d1.byte p).toNat - 1 < 256 := by have := (d1.byte p).toNat_lt; omega
      rw [uint8_toNat_ofNat_lt hlt256] at hb
      omega
    refine ⟨hne1, hd3_ne2, (bumpDigest_byteSum d1 p q hqp hp1 hqlt).trans hs1, ?_⟩
    intro i
    rw [bumpDigest_byte]
    if hip : i = p then
      subst hip
      have hlt256 : (d1.byte i).toNat - 1 < 256 := by have := (d1.byte i).toNat_lt; omega
      simp only [↓reduceIte, uint8_toNat_ofNat_lt hlt256]
      omega
    else if hiq : i = q then
      subst hiq
      have hlt256 : (d1.byte i).toNat + 1 < 256 := by omega
      simp only [hip, ↓reduceIte, uint8_toNat_ofNat_lt hlt256]
      omega
    else
      simp only [hip, hiq, ↓reduceIte]
      exact Nat.min_le_left _ _

end Kindliad.Crypto
