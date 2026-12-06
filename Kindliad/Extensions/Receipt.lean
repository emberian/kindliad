import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.Chain.Difficulty
import Kindliad.Chain.ForkChoice

/-!
# Off-Wire `WitnessedReceipt` Chain & Keccak-Only Fast-Sync Proof Interface

Formal specification and constructive security reductions for Kindliad's off-wire receipt chain
and fast-sync checkpoint verification (`DIVERGENCE.md` §1):

1. **Zero Wire Overhead (`WitnessedReceipt`) & Explicit Header/State Trust Boundary**: Keeps
   Kindelia's 112-byte PoW `Chain.BlockHead` (`prev | time | nonc | mine | pack`) 100% untouched on
   wire (`0` extra header bytes on the 1-second mining critical path). Because Kindelia's 112-byte
   header omits state and receipt roots, PoW header sync (`headerCheckpointSync net`) authenticates
   the valid header chain (`Chain.validChain net hdrs = true` from genesis `height = 0`,
   `prev = Hash.zero`, `parentTime = net.start`) and cumulative ASERT PoW work
   (`Chain.cumWork net hdrs ≥ claimedWork`), while off-wire `WitnessedReceipt` histories and
   `postStateRoot` are authenticated by deterministic block replay from genesis (`replayReceipts`)
   or an explicit pinned checkpoint hash (`receiptChainTip`).
2. **Canonical 169-Byte Encoding (`toBytes`, `ofBytes?`)**: Exact fixed-width byte layout with
   roundtrip decoding (`ofBytes?_toBytes`) and injectivity (`toBytes_injective`).
3. **Constructive Receipt-Chain Collision Extractor (`receiptChain_collision_extractor`)**:
   `Type`-valued, `Classical.choice`-free extractor turning any two distinct `ChainLinked`
   receipt histories sharing `receiptChainTip H` into an explicit colliding `ByteArray` pair
   under `H` via `1 ≠ 169` domain-length separation and backward induction.
4. **Keccak-Only Fast-Sync Checkpoints (`SyncProof`, `headerCheckpointSync net`)**: Succinct
   chain-work checkpoint interface parameterized over `net : Chain.NetParams` using only `H`
   (`sha3_256`), paired with constructive soundness against `Chain.validChain` and `Chain.cumWork`
   (`headerCheckpointSync_sound`) and the negative floor theorem (`acceptAllSync_unsound`).
-/

namespace Kindliad.Extensions

/-! ## §1. Off-Wire `WitnessedReceipt` & Canonical 169-Byte Encoding -/

/-- Domain-separation tag `0x52` (`'R'`) prefixing every 169-byte `WitnessedReceipt` encoding. -/
def receiptDomainTag : ByteArray := ⟨#[0x52]⟩

/-- 1-byte domain-separation tag `0x00` hashed as the empty receipt-chain genesis tip. -/
def emptyChainTag : ByteArray := ⟨#[0x00]⟩

/-- Off-wire per-block execution receipt derived deterministically during block replay while
keeping the on-wire `Chain.BlockHead` strictly 112 bytes (`Chain.BlockHead.toBytes_size`). -/
structure WitnessedReceipt where
  height : UInt64
  prevReceipt : Hash
  blockHash : Hash
  preStateRoot : Hash
  postStateRoot : Hash
  effectsRoot : Hash
  deriving DecidableEq, Repr, Inhabited

/-- On-wire block headers remain strictly 112 bytes (`0` extra header bytes added by off-wire
receipt derivation). -/
theorem offWire_zero_header_overhead (hdr : Chain.BlockHead) (_r : WitnessedReceipt) :
    hdr.toBytes.size = Chain.headBytes ∧ Chain.headBytes = 112 :=
  ⟨hdr.toBytes_size, rfl⟩

namespace WitnessedReceipt

/-- Canonical 169-byte domain-separated encoding:
`0x52 (1B) | height (8B LE) | prevReceipt (32B) | blockHash (32B) | preStateRoot (32B) | postStateRoot (32B) | effectsRoot (32B)`. -/
def toBytes (r : WitnessedReceipt) : ByteArray :=
  ⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes ++
    r.preStateRoot.bytes ++ r.postStateRoot.bytes ++ r.effectsRoot.bytes

theorem toBytes_size (r : WitnessedReceipt) : r.toBytes.size = 169 := by
  have htag : (⟨#[0x52]⟩ : ByteArray).size = 1 := rfl
  simp only [toBytes, ByteArray.size_append, htag, u64ToBytesLE_size,
    r.prevReceipt.size_eq, r.blockHash.size_eq, r.preStateRoot.size_eq,
    r.postStateRoot.size_eq, r.effectsRoot.size_eq]

/-- Parse a 169-byte domain-separated slice back into a `WitnessedReceipt`. -/
def ofBytes? (b : ByteArray) : Option WitnessedReceipt := do
  if b.size != 169 then none
  if h0 : 0 < b.size then
    if b[0]'h0 != 0x52 then none
    let (height, off) ← getU64LE? b 1
    let (prevReceipt, off) ← Hash.get? b off
    let (blockHash, off) ← Hash.get? b off
    let (preStateRoot, off) ← Hash.get? b off
    let (postStateRoot, off) ← Hash.get? b off
    let (effectsRoot, _) ← Hash.get? b off
    pure { height, prevReceipt, blockHash, preStateRoot, postStateRoot, effectsRoot }
  else
    none

private theorem byteArray_ext_data {a b : ByteArray} (hd : a.data = b.data) : a = b := by
  cases a; cases b; cases hd; rfl

private theorem byteArray_ext_local {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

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

theorem ofBytes?_toBytes (r : WitnessedReceipt) : ofBytes? r.toBytes = some r := by
  have hsz : r.toBytes.size = 169 := r.toBytes_size
  have htag : (⟨#[0x52]⟩ : ByteArray).size = 1 := rfl
  have hempsz : ByteArray.empty.size = 0 := rfl
  have assoc_emp (x : ByteArray) : x ++ ByteArray.empty = x :=
    byteArray_ext_data (by simp)
  have hpos : 0 < r.toBytes.size := by omega
  have hb0 : r.toBytes[0]'hpos = 0x52 := by
    have hsplit : r.toBytes = ⟨#[0x52]⟩ ++
        (u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes ++
          r.preStateRoot.bytes ++ r.postStateRoot.bytes ++ r.effectsRoot.bytes) := by
      simp [toBytes, ByteArray.append_assoc]
    have h0lt : 0 < (⟨#[0x52]⟩ : ByteArray).size := by rw [htag]; omega
    have hcongr : r.toBytes[0]'hpos = (⟨#[0x52]⟩ : ByteArray)[0]'h0lt := by
      revert hpos
      rw [hsplit]
      intro hpos'
      exact ByteArray.getElem_append_left h0lt
    exact hcongr
  unfold ofBytes?
  have hne169 : (r.toBytes.size != 169) = false := by rw [hsz]; decide
  rw [hne169]
  simp only [Bool.false_eq_true, ↓reduceIte, hpos, ↓reduceDIte]
  have hb0ne : ((r.toBytes[0]'hpos) != 0x52) = false := by rw [hb0]; decide
  rw [hb0ne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have p0 : getU64LE?
      (⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++
        (r.prevReceipt.bytes ++ r.blockHash.bytes ++ r.preStateRoot.bytes ++
          r.postStateRoot.bytes ++ r.effectsRoot.bytes)) 1 =
      some (r.height, 9) := by
    simpa [htag] using
      u64_get?_mid ⟨#[0x52]⟩ r.height
        (r.prevReceipt.bytes ++ r.blockHash.bytes ++ r.preStateRoot.bytes ++
          r.postStateRoot.bytes ++ r.effectsRoot.bytes)
  have p1 : Hash.get?
      ((⟨#[0x52]⟩ ++ u64ToBytesLE r.height) ++ r.prevReceipt.bytes ++
        (r.blockHash.bytes ++ r.preStateRoot.bytes ++ r.postStateRoot.bytes ++
          r.effectsRoot.bytes)) 9 =
      some (r.prevReceipt, 41) := by
    simpa [ByteArray.size_append, htag, u64ToBytesLE_size] using
      hash_get?_mid (⟨#[0x52]⟩ ++ u64ToBytesLE r.height) r.prevReceipt
        (r.blockHash.bytes ++ r.preStateRoot.bytes ++ r.postStateRoot.bytes ++
          r.effectsRoot.bytes)
  have p2 : Hash.get?
      ((⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes) ++ r.blockHash.bytes ++
        (r.preStateRoot.bytes ++ r.postStateRoot.bytes ++ r.effectsRoot.bytes)) 41 =
      some (r.blockHash, 73) := by
    simpa [ByteArray.size_append, htag, u64ToBytesLE_size, r.prevReceipt.size_eq] using
      hash_get?_mid (⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes) r.blockHash
        (r.preStateRoot.bytes ++ r.postStateRoot.bytes ++ r.effectsRoot.bytes)
  have p3 : Hash.get?
      ((⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes) ++
        r.preStateRoot.bytes ++ (r.postStateRoot.bytes ++ r.effectsRoot.bytes)) 73 =
      some (r.preStateRoot, 105) := by
    simpa [ByteArray.size_append, htag, u64ToBytesLE_size, r.prevReceipt.size_eq,
        r.blockHash.size_eq] using
      hash_get?_mid
        (⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes)
        r.preStateRoot (r.postStateRoot.bytes ++ r.effectsRoot.bytes)
  have p4 : Hash.get?
      ((⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes ++
        r.preStateRoot.bytes) ++ r.postStateRoot.bytes ++ r.effectsRoot.bytes) 105 =
      some (r.postStateRoot, 137) := by
    simpa [ByteArray.size_append, htag, u64ToBytesLE_size, r.prevReceipt.size_eq,
        r.blockHash.size_eq, r.preStateRoot.size_eq] using
      hash_get?_mid
        (⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes ++
          r.preStateRoot.bytes)
        r.postStateRoot r.effectsRoot.bytes
  have p5 : Hash.get?
      ((⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes ++
        r.preStateRoot.bytes ++ r.postStateRoot.bytes) ++ r.effectsRoot.bytes ++
        ByteArray.empty) 137 =
      some (r.effectsRoot, 169) := by
    simpa [ByteArray.size_append, htag, u64ToBytesLE_size, r.prevReceipt.size_eq,
        r.blockHash.size_eq, r.preStateRoot.size_eq, r.postStateRoot.size_eq] using
      hash_get?_mid
        (⟨#[0x52]⟩ ++ u64ToBytesLE r.height ++ r.prevReceipt.bytes ++ r.blockHash.bytes ++
          r.preStateRoot.bytes ++ r.postStateRoot.bytes)
        r.effectsRoot ByteArray.empty
  rw [assoc_emp] at p5
  unfold toBytes
  simp only [ByteArray.append_assoc] at p0 p1 p2 p3 p4 p5 ⊢
  change (do
    let (height, off) ← getU64LE? _ 1
    let (prevReceipt, off) ← Hash.get? _ off
    let (blockHash, off) ← Hash.get? _ off
    let (preStateRoot, off) ← Hash.get? _ off
    let (postStateRoot, off) ← Hash.get? _ off
    let (effectsRoot, _) ← Hash.get? _ off
    pure { height, prevReceipt, blockHash, preStateRoot, postStateRoot, effectsRoot }) = some r
  rw [p0]
  dsimp only [Bind.bind, Option.bind]
  rw [p1]
  dsimp only [Bind.bind, Option.bind]
  rw [p2]
  dsimp only [Bind.bind, Option.bind]
  rw [p3]
  dsimp only [Bind.bind, Option.bind]
  rw [p4]
  dsimp only [Bind.bind, Option.bind]
  rw [p5]
  rfl

private theorem append_inj_right {a1 a2 b1 b2 : ByteArray}
    (hb : b1.size = b2.size) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  have htot : (a1 ++ b1).size = (a2 ++ b2).size := congrArg ByteArray.size heq
  simp only [ByteArray.size_append] at htot
  have ha : a1.size = a2.size := by omega
  refine ⟨?_, ?_⟩
  · apply byteArray_ext_local ha
    intro i hi1 hi2
    have h1 : i < (a1 ++ b1).size := by simp [ByteArray.size_append]; omega
    have h2 : i < (a2 ++ b2).size := by simp [ByteArray.size_append]; omega
    have hidx : (a1 ++ b1)[i]'h1 = (a2 ++ b2)[i]'h2 := by
      revert h1 h2; rw [heq]; intro _ _; rfl
    rw [ByteArray.getElem_append_left hi1, ByteArray.getElem_append_left hi2] at hidx
    exact hidx
  · apply byteArray_ext_local hb
    intro j hj1 hj2
    have h1 : a1.size + j < (a1 ++ b1).size := by simp [ByteArray.size_append]; omega
    have h2 : a2.size + j < (a2 ++ b2).size := by simp [ByteArray.size_append]; omega
    have hidx : (a1 ++ b1)[a1.size + j]'h1 = (a2 ++ b2)[a2.size + j]'h2 := by
      revert h1 h2
      rw [heq, ha]
      intro _ _; rfl
    rw [ByteArray.getElem_append_right (Nat.le_add_right _ _),
        ByteArray.getElem_append_right (Nat.le_add_right _ _)] at hidx
    simpa using hidx

private theorem u64ToBytesLE_injective {a b : UInt64}
    (heq : u64ToBytesLE a = u64ToBytesLE b) : a = b := by
  have hlist : (u64ToBytesLE a).data.toList = (u64ToBytesLE b).data.toList :=
    congrArg (fun x => x.data.toList) heq
  change [a.toUInt8, (a >>> 8).toUInt8, (a >>> 16).toUInt8, (a >>> 24).toUInt8,
          (a >>> 32).toUInt8, (a >>> 40).toUInt8, (a >>> 48).toUInt8, (a >>> 56).toUInt8] =
         [b.toUInt8, (b >>> 8).toUInt8, (b >>> 16).toUInt8, (b >>> 24).toUInt8,
          (b >>> 32).toUInt8, (b >>> 40).toUInt8, (b >>> 48).toUInt8, (b >>> 56).toUInt8] at hlist
  simp only [List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have e0 : a.toUInt8.toNat = b.toUInt8.toNat := congrArg UInt8.toNat h0
  have e1 : (a >>> 8).toUInt8.toNat = (b >>> 8).toUInt8.toNat := congrArg UInt8.toNat h1
  have e2 : (a >>> 16).toUInt8.toNat = (b >>> 16).toUInt8.toNat := congrArg UInt8.toNat h2
  have e3 : (a >>> 24).toUInt8.toNat = (b >>> 24).toUInt8.toNat := congrArg UInt8.toNat h3
  have e4 : (a >>> 32).toUInt8.toNat = (b >>> 32).toUInt8.toNat := congrArg UInt8.toNat h4
  have e5 : (a >>> 40).toUInt8.toNat = (b >>> 40).toUInt8.toNat := congrArg UInt8.toNat h5
  have e6 : (a >>> 48).toUInt8.toNat = (b >>> 48).toUInt8.toNat := congrArg UInt8.toNat h6
  have e7 : (a >>> 56).toUInt8.toNat = (b >>> 56).toUInt8.toNat := congrArg UInt8.toNat h7
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at e0 e1 e2 e3 e4 e5 e6 e7
  change (a.toNat / 256) % 256 = (b.toNat / 256) % 256 at e1
  change (a.toNat / 65536) % 256 = (b.toNat / 65536) % 256 at e2
  change (a.toNat / 16777216) % 256 = (b.toNat / 16777216) % 256 at e3
  change (a.toNat / 4294967296) % 256 = (b.toNat / 4294967296) % 256 at e4
  change (a.toNat / 1099511627776) % 256 = (b.toNat / 1099511627776) % 256 at e5
  change (a.toNat / 281474976710656) % 256 = (b.toNat / 281474976710656) % 256 at e6
  change (a.toNat / 72057594037927936) % 256 = (b.toNat / 72057594037927936) % 256 at e7
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  exact UInt64.toNat_inj.mp (by omega)

/-- `WitnessedReceipt.toBytes` is injective. -/
theorem toBytes_injective {r1 r2 : WitnessedReceipt} (heq : r1.toBytes = r2.toBytes) : r1 = r2 := by
  unfold toBytes at heq
  obtain ⟨heq, heff⟩ := append_inj_right (r1.effectsRoot.size_eq.trans r2.effectsRoot.size_eq.symm) heq
  obtain ⟨heq, hpost⟩ := append_inj_right (r1.postStateRoot.size_eq.trans r2.postStateRoot.size_eq.symm) heq
  obtain ⟨heq, hpre⟩ := append_inj_right (r1.preStateRoot.size_eq.trans r2.preStateRoot.size_eq.symm) heq
  obtain ⟨heq, hblk⟩ := append_inj_right (r1.blockHash.size_eq.trans r2.blockHash.size_eq.symm) heq
  obtain ⟨heq, hprev⟩ := append_inj_right (r1.prevReceipt.size_eq.trans r2.prevReceipt.size_eq.symm) heq
  obtain ⟨_, hht⟩ := append_inj_right ((u64ToBytesLE_size r1.height).trans (u64ToBytesLE_size r2.height).symm) heq
  cases r1; cases r2
  have := u64ToBytesLE_injective hht
  have := Hash.ext hprev
  have := Hash.ext hblk
  have := Hash.ext hpre
  have := Hash.ext hpost
  have := Hash.ext heff
  subst_vars
  rfl

end WitnessedReceipt

/-! ## §2. `receiptDigest`, `receiptChainTip`, `ChainLinked`, & Constructive Collision Extractor -/

/-- Digest of a single 169-byte domain-separated `WitnessedReceipt` under hash oracle `H`. -/
def receiptDigest (H : Crypto.HashFn) (r : WitnessedReceipt) : Hash :=
  H r.toBytes

/-- Tip commitment of a chronological receipt history `rs`:
hashes the 1-byte `emptyChainTag` (`#[0x00]`) when empty, and folds each receipt into
`receiptDigest H r` (`H r.toBytes`, 169 bytes) on non-empty histories. -/
def receiptChainTip (H : Crypto.HashFn) (rs : List WitnessedReceipt) : Hash :=
  rs.foldl (fun _ r => receiptDigest H r) (H emptyChainTag)

@[simp] theorem receiptChainTip_nil (H : Crypto.HashFn) :
    receiptChainTip H [] = H emptyChainTag := rfl

@[simp] theorem receiptChainTip_append_singleton (H : Crypto.HashFn)
    (init : List WitnessedReceipt) (r : WitnessedReceipt) :
    receiptChainTip H (init ++ [r]) = receiptDigest H r := by
  simp [receiptChainTip]

/-- Chronological `prevReceipt` and height linkage starting from `(expectedPrev, expectedHeight)`. -/
def ChainLinkedFrom (H : Crypto.HashFn) (expectedPrev : Hash) (expectedHeight : Nat) :
    List WitnessedReceipt → Prop
  | [] => True
  | r :: rs =>
    r.prevReceipt = expectedPrev ∧
    r.height.toNat = expectedHeight ∧
    ChainLinkedFrom H (receiptDigest H r) (expectedHeight + 1) rs

/-- Canonical chronological linkage of an off-wire receipt history `rs`:
- `r_0.prevReceipt = Hash.zero`,
- `r_{i+1}.prevReceipt = receiptDigest H r_i`, and
- `r_i.height.toNat = i`. -/
def ChainLinked (H : Crypto.HashFn) (rs : List WitnessedReceipt) : Prop :=
  ChainLinkedFrom H Hash.zero 0 rs

/-- Expected `prevReceipt` field for the next receipt appended onto `rs` starting from `base`. -/
def nextPrevReceipt (H : Crypto.HashFn) (base : Hash) (rs : List WitnessedReceipt) : Hash :=
  rs.foldl (fun _ r => receiptDigest H r) base

theorem chainLinkedFrom_append_singleton (H : Crypto.HashFn) :
    ∀ (init : List WitnessedReceipt) (r : WitnessedReceipt) (prev : Hash) (h : Nat),
      ChainLinkedFrom H prev h (init ++ [r]) ↔
        ChainLinkedFrom H prev h init ∧
        r.prevReceipt = nextPrevReceipt H prev init ∧
        r.height.toNat = h + init.length
  | [], r, prev, h => by
    simp [ChainLinkedFrom, nextPrevReceipt]
  | x :: xs, r, prev, h => by
    simp only [List.cons_append, ChainLinkedFrom, nextPrevReceipt, List.foldl_cons,
      List.length_cons]
    rw [chainLinkedFrom_append_singleton H xs r (receiptDigest H x) (h + 1)]
    have hadd : h + 1 + xs.length = h + (xs.length + 1) := by omega
    rw [hadd]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3⟩, h4, h5⟩,
           fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

theorem chainLinked_append_singleton (H : Crypto.HashFn)
    (init : List WitnessedReceipt) (r : WitnessedReceipt) :
    ChainLinked H (init ++ [r]) ↔
      ChainLinked H init ∧
      r.prevReceipt = nextPrevReceipt H Hash.zero init ∧
      r.height.toNat = init.length := by
  simpa [ChainLinked] using chainLinkedFrom_append_singleton H init r Hash.zero 0

/-- Indexed characterization of `ChainLinked`: genesis pins `Hash.zero`, each step links to
`receiptDigest H rs[i]`, and receipt `i` has `height.toNat = i`. -/
theorem chainLinked_indexed {H : Crypto.HashFn} {rs : List WitnessedReceipt}
    (hlink : ChainLinked H rs) :
    (∀ (h0 : 0 < rs.length), rs[0].prevReceipt = Hash.zero) ∧
    (∀ (i : Nat) (hi : i + 1 < rs.length),
      rs[i + 1].prevReceipt = receiptDigest H (rs[i]'(Nat.lt_of_succ_lt hi))) ∧
    (∀ (i : Nat) (hi : i < rs.length), rs[i].height.toNat = i) := by
  have hgen : ∀ (xs : List WitnessedReceipt) (prev : Hash) (base : Nat),
      ChainLinkedFrom H prev base xs →
      (∀ (h0 : 0 < xs.length), xs[0].prevReceipt = prev) ∧
      (∀ (i : Nat) (hi : i + 1 < xs.length),
        xs[i + 1].prevReceipt = receiptDigest H (xs[i]'(Nat.lt_of_succ_lt hi))) ∧
      (∀ (i : Nat) (hi : i < xs.length), xs[i].height.toNat = base + i) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _
      exact ⟨fun h0 => by simp at h0, fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
    | cons x rest ih =>
      intro prev base hcons
      rcases hcons with ⟨hp, hh, htail⟩
      obtain ⟨ih0, ihadj, ihht⟩ := ih (receiptDigest H x) (base + 1) htail
      refine ⟨fun _ => hp, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          have h0 : 0 < rest.length := by simp at hi; omega
          exact ih0 h0
        | succ k =>
          have hk : k + 1 < rest.length := by simp at hi; omega
          exact ihadj k hk
      · intro i hi
        cases i with
        | zero => simpa using hh
        | succ k =>
          have hk : k < rest.length := by simp at hi; omega
          have h1 := ihht k hk
          simp only [List.getElem_cons_succ]
          omega
  obtain ⟨g0, gadj, ght⟩ := hgen rs Hash.zero 0 hlink
  exact ⟨g0, gadj, fun i hi => by simpa using ght i hi⟩

/-- Constructive `Type`-valued snoc decomposition (`xs = []` vs `xs = init ++ [last]`) as a
parameterized inductive (non-indexed, so pattern matching compiles directly to `casesOn` with
zero `Classical.choice`). -/
inductive SnocView {α : Type} (xs : List α) : Type where
  | nil (h : xs = [])
  | snoc (init : List α) (last : α) (h : xs = init ++ [last])

/-- Compute the `SnocView` of `xs` by structural recursion (`0` axioms). -/
def snocView {α : Type} : (xs : List α) → SnocView xs
  | [] => .nil rfl
  | x :: xs =>
    match snocView xs with
    | .nil h => .snoc [] x (congrArg (x :: ·) h)
    | .snoc init last h => .snoc (x :: init) last (congrArg (x :: ·) h)

private theorem nextPrevReceipt_eq_tip_of_ne_nil (H : Crypto.HashFn)
    {rs : List WitnessedReceipt} (hne : rs ≠ []) :
    nextPrevReceipt H Hash.zero rs = receiptChainTip H rs := by
  cases rs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

private def extractChainCollisionAux (H : Crypto.HashFn) :
    (fuel : Nat) → (rs1 rs2 : List WitnessedReceipt) →
    rs1.length ≤ fuel →
    ChainLinked H rs1 → ChainLinked H rs2 →
    rs1 ≠ rs2 →
    receiptChainTip H rs1 = receiptChainTip H rs2 →
    Crypto.HashBreak H (fun _ => False)
  | 0, rs1, rs2, hfuel, _, _, hne, htip =>
    match snocView rs1 with
    | .nil h1 =>
      match snocView rs2 with
      | .nil h2 => False.elim (hne (h1.trans h2.symm))
      | .snoc init2 r2 h2 =>
        have hsz : emptyChainTag ≠ r2.toBytes := by
          intro heq
          have hs := congrArg ByteArray.size heq
          have ha : emptyChainTag.size = 1 := rfl
          have hb : r2.toBytes.size = 169 := r2.toBytes_size
          omega
        have hh : H emptyChainTag = H r2.toBytes := by
          rw [h1, h2, receiptChainTip_nil, receiptChainTip_append_singleton] at htip
          exact htip
        Crypto.HashBreak.collision emptyChainTag r2.toBytes hsz hh
    | .snoc init1 r1 h1 =>
      False.elim (by
        rw [h1, List.length_append] at hfuel
        change init1.length + 1 ≤ 0 at hfuel
        exact Nat.not_succ_le_zero _ hfuel)
  | fuel + 1, rs1, rs2, hfuel, hlink1, hlink2, hne, htip =>
    match snocView rs1 with
    | .nil h1 =>
      match snocView rs2 with
      | .nil h2 => False.elim (hne (h1.trans h2.symm))
      | .snoc init2 r2 h2 =>
        have hsz : emptyChainTag ≠ r2.toBytes := by
          intro heq
          have hs := congrArg ByteArray.size heq
          have ha : emptyChainTag.size = 1 := rfl
          have hb : r2.toBytes.size = 169 := r2.toBytes_size
          omega
        have hh : H emptyChainTag = H r2.toBytes := by
          rw [h1, h2, receiptChainTip_nil, receiptChainTip_append_singleton] at htip
          exact htip
        Crypto.HashBreak.collision emptyChainTag r2.toBytes hsz hh
    | .snoc init1 r1 h1 =>
      match snocView rs2 with
      | .nil h2 =>
        have hsz : r1.toBytes ≠ emptyChainTag := by
          intro heq
          have hs := congrArg ByteArray.size heq
          have ha : r1.toBytes.size = 169 := r1.toBytes_size
          have hb : emptyChainTag.size = 1 := rfl
          omega
        have hh : H r1.toBytes = H emptyChainTag := by
          rw [h1, h2, receiptChainTip_append_singleton, receiptChainTip_nil] at htip
          exact htip
        Crypto.HashBreak.collision r1.toBytes emptyChainTag hsz hh
      | .snoc init2 r2 h2 =>
        if hr : r1 = r2 then
          have hinit_ne : init1 ≠ init2 := by
            intro hi
            apply hne
            rw [h1, h2, hi, hr]
          have hlink1' : ChainLinked H (init1 ++ [r1]) := h1 ▸ hlink1
          have hlink2' : ChainLinked H (init2 ++ [r2]) := h2 ▸ hlink2
          have ⟨hl1, hp1, hh1⟩ := (chainLinked_append_singleton H init1 r1).mp hlink1'
          have ⟨hl2, hp2, hh2⟩ := (chainLinked_append_singleton H init2 r2).mp hlink2'
          have hlen_eq : init1.length = init2.length := by
            have hht : r1.height.toNat = r2.height.toNat := by rw [hr]
            omega
          have hne_nil1 : init1 ≠ [] := by
            intro he1
            apply hinit_ne
            subst he1
            cases init2 with
            | nil => rfl
            | cons _ _ => exact False.elim (Nat.noConfusion hlen_eq)
          have hne_nil2 : init2 ≠ [] := by
            intro he2
            apply hinit_ne
            subst he2
            cases init1 with
            | nil => rfl
            | cons _ _ => exact False.elim (Nat.noConfusion hlen_eq)
          have htip_init : receiptChainTip H init1 = receiptChainTip H init2 := by
            rw [← nextPrevReceipt_eq_tip_of_ne_nil H hne_nil1,
                ← nextPrevReceipt_eq_tip_of_ne_nil H hne_nil2,
                ← hp1, ← hp2, hr]
          have hfuel' : init1.length ≤ fuel := by
            rw [h1, List.length_append] at hfuel
            exact Nat.le_of_succ_le_succ hfuel
          extractChainCollisionAux H fuel init1 init2 hfuel' hl1 hl2 hinit_ne htip_init
        else
          have hbytes_ne : r1.toBytes ≠ r2.toBytes :=
            fun hb => hr (WitnessedReceipt.toBytes_injective hb)
          have hh : H r1.toBytes = H r2.toBytes := by
            rw [h1, h2, receiptChainTip_append_singleton, receiptChainTip_append_singleton] at htip
            exact htip
          Crypto.HashBreak.collision r1.toBytes r2.toBytes hbytes_ne hh

/-- **Constructive Receipt-Chain Collision Extractor (`receiptChain_collision_extractor`,
`Type`-valued, `0 Classical.choice`)**:
Given any two distinct `ChainLinked` off-wire receipt histories `rs1 ≠ rs2` sharing
`receiptChainTip H rs1 = receiptChainTip H rs2`, constructively computes an explicit colliding
pair of `ByteArray`s under `H` (`Crypto.HashBreak H (fun _ => False)`):
1. `1 ≠ 169` domain-length separation when one history is empty and the other is non-empty,
2. `WitnessedReceipt.toBytes_injective` when their terminal receipts differ, or
3. backward induction along `prevReceipt` and `height` when their terminal receipts coincide. -/
def receiptChain_collision_extractor (H : Crypto.HashFn)
    (rs1 rs2 : List WitnessedReceipt)
    (hlink1 : ChainLinked H rs1) (hlink2 : ChainLinked H rs2)
    (hne : rs1 ≠ rs2)
    (htip : receiptChainTip H rs1 = receiptChainTip H rs2) :
    Crypto.HashBreak H (fun _ => False) :=
  extractChainCollisionAux H rs1.length rs1 rs2 (Nat.le_refl _) hlink1 hlink2 hne htip

/-- Deterministic per-block transition tuple emitted during off-wire replay. -/
structure ReplayBlockOutcome where
  blockHash : Hash
  preStateRoot : Hash
  postStateRoot : Hash
  effectsRoot : Hash
  deriving DecidableEq, Repr, Inhabited

/-- Append one deterministic `WitnessedReceipt` onto an existing receipt chain `acc`. -/
def appendReplayReceipt (H : Crypto.HashFn) (acc : List WitnessedReceipt)
    (out : ReplayBlockOutcome) : List WitnessedReceipt :=
  let prev := nextPrevReceipt H Hash.zero acc
  let r : WitnessedReceipt := {
    height := acc.length.toUInt64
    prevReceipt := prev
    blockHash := out.blockHash
    preStateRoot := out.preStateRoot
    postStateRoot := out.postStateRoot
    effectsRoot := out.effectsRoot
  }
  acc ++ [r]

/-- Deterministically replay a sequence of block outcomes into a chronological receipt history. -/
def replayReceipts (H : Crypto.HashFn) (outs : List ReplayBlockOutcome) : List WitnessedReceipt :=
  outs.foldl (appendReplayReceipt H) []

theorem appendReplayReceipt_chainLinked (H : Crypto.HashFn) (acc : List WitnessedReceipt)
    (out : ReplayBlockOutcome) (hlink : ChainLinked H acc) (hfit : acc.length < 2 ^ 64) :
    ChainLinked H (appendReplayReceipt H acc out) := by
  unfold appendReplayReceipt
  rw [chainLinked_append_singleton]
  refine ⟨hlink, rfl, ?_⟩
  exact Nat.mod_eq_of_lt hfit

theorem replayReceipts_length (H : Crypto.HashFn) (outs : List ReplayBlockOutcome) :
    (replayReceipts H outs).length = outs.length := by
  have hgen : ∀ (xs : List ReplayBlockOutcome) (acc : List WitnessedReceipt),
      (xs.foldl (appendReplayReceipt H) acc).length = acc.length + xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, appendReplayReceipt, List.length_append,
        List.length_cons, List.length_nil]
      omega
  simpa [replayReceipts] using hgen outs []

theorem replayReceipts_chainLinked (H : Crypto.HashFn) (outs : List ReplayBlockOutcome)
    (hfit : outs.length < 2 ^ 64) :
    ChainLinked H (replayReceipts H outs) := by
  have hgen : ∀ (xs : List ReplayBlockOutcome) (acc : List WitnessedReceipt),
      ChainLinked H acc → acc.length + xs.length ≤ 2 ^ 64 →
      ChainLinked H (xs.foldl (appendReplayReceipt H) acc) := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x rest ih =>
      intro acc hacc hbound
      simp only [List.length_cons] at hbound
      simp only [List.foldl_cons]
      apply ih (appendReplayReceipt H acc x)
      · exact appendReplayReceipt_chainLinked H acc x hacc (by omega)
      · simp only [appendReplayReceipt, List.length_append, List.length_cons, List.length_nil]
        omega
  exact hgen outs [] trivial (by simp; omega)

/-! ## §3. Keccak-Only Fast-Sync Proof Interface (`SyncProof`) & Soundness Floor -/

/-- Number of 1-second Kindelia blocks per 365-day year (`31,536,000`). -/
abbrev blocksPerYear : Nat := 31536000

/-- Succinct fast-sync checkpoint proof interface parameterized over digest type `D`
(specialized at `D = Hash` as `SyncProof`, where `ByteArray → Hash` is `Crypto.HashFn`).
Allows a joining node to verify cumulative ASERT PoW work and off-wire state/receipt checkpoints
across 31.5M blocks/year using only `H` (`sha3_256` / Keccak-f[1600]) without full block replay. -/
structure SyncProofOf (D : Type) where
  State : Type
  Proof : Type
  stateRoot : State → D
  /-- Genuine PoW chain relation: `ValidChain H startRoot tipHash actualWork` holds when a valid
  chain under `H` leads from `startRoot` to `tipHash` with cumulative work `actualWork`. -/
  ValidChain : (ByteArray → D) → (startRoot tipHash : D) → (actualWork : Nat) → Prop
  /-- Keccak-only fast-sync checkpoint verifier. -/
  verify : (ByteArray → D) → (startRoot tipHash : D) → (claimedWork : Nat) → Proof → Bool

/-- Kindliad's concrete 256-bit SHA3-256 fast-sync checkpoint interface (`D = Hash`, so
`verify : Crypto.HashFn → (startRoot tipHash : Hash) → (claimedWork : Nat) → Proof → Bool`). -/
abbrev SyncProof := SyncProofOf Hash

/-- Constructive (`Type`-valued) soundness witness for an accepted `SyncProofOf D`:
either genuine PoW chain work is `≥ claimedWork`, or an explicit `Crypto.HashBreak` of `H`
is extracted. -/
inductive SyncSoundnessWitness {D : Type} (sp : SyncProofOf D) (H : ByteArray → D)
    (startRoot tipHash : D) (claimedWork : Nat) : Type where
  | genuine (actualWork : Nat) (hge : claimedWork ≤ actualWork)
      (hvalid : sp.ValidChain H startRoot tipHash actualWork)
  | hashBreak (brk : Crypto.HashBreak H (fun _ => False))

/-- Constructive soundness of a fast-sync checkpoint system `sp` under hash oracle `H`. -/
def SyncProofOf.Sound {D : Type} (sp : SyncProofOf D) (H : ByteArray → D) : Type :=
  ∀ (startRoot tipHash : D) (claimedWork : Nat) (proof : sp.Proof),
    sp.verify H startRoot tipHash claimedWork proof = true →
    SyncSoundnessWitness sp H startRoot tipHash claimedWork

/-- Broken fast-sync verifier that ignores `Proof` and unconditionally accepts any claimed work
on a system whose only empty genesis self-transition carries `0` PoW work. -/
def acceptAllSync {D : Type} (Proof : Type := Unit) : SyncProofOf D where
  State := D
  Proof := Proof
  stateRoot := id
  ValidChain := fun _ startRoot tipHash work => startRoot = tipHash ∧ work = 0
  verify := fun _ _ _ _ _ => true

/-- **Negative Floor (`acceptAllSync_unsound`)**:
A verifier that ignores `Proof` and unconditionally accepts (`acceptAllSync`) fails soundness
on every injective hash `H : ByteArray → D` (`0 Classical.choice`). -/
theorem acceptAllSync_unsound {D : Type} (d0 : D) {Proof : Type} (p0 : Proof)
    {H : ByteArray → D} (hinj : Function.Injective H) :
    (acceptAllSync (D := D) Proof).Sound H → False := by
  intro hsound
  match hsound d0 d0 1 p0 rfl with
  | .genuine actualWork hge ⟨_, hw0⟩ =>
    omega
  | .hashBreak brk =>
    exact Crypto.hashBreak_not_free_of_injective hinj brk

/-- General proof-ignoring negative floor: *any* `sp : SyncProofOf D` whose `verify` ignores
`Proof` and accepts at least one `(startRoot, tipHash, claimedWork)` exceeding all genuine
chains fails soundness on an injective hash `H`. -/
theorem verifier_ignoring_proof_unsound {D : Type} (sp : SyncProofOf D)
    {H : ByteArray → D} (hinj : Function.Injective H)
    (hignore : ∀ s t w p1 p2, sp.verify H s t w p1 = sp.verify H s t w p2)
    (startRoot tipHash : D) (claimedWork : Nat) (p0 p1 : sp.Proof)
    (hacc : sp.verify H startRoot tipHash claimedWork p0 = true)
    (hunder : ∀ actualWork, sp.ValidChain H startRoot tipHash actualWork →
      actualWork < claimedWork) :
    sp.Sound H → False := by
  intro hsound
  have hacc1 : sp.verify H startRoot tipHash claimedWork p1 = true := by
    rw [← hignore startRoot tipHash claimedWork p0 p1]
    exact hacc
  match hsound startRoot tipHash claimedWork p1 hacc1 with
  | .genuine actualWork hge hvalid =>
    have hlt := hunder actualWork hvalid
    omega
  | .hashBreak brk =>
    exact Crypto.hashBreak_not_free_of_injective hinj brk

/-- Concrete hypothesis-free witness confirming `acceptAllSync_unsound` is non-vacuous
(instantiated at `D = ByteArray`, `H = id`). -/
theorem acceptAllSync_unsound_id :
    (acceptAllSync (D := ByteArray) Unit).Sound (fun b : ByteArray => b) → False :=
  acceptAllSync_unsound ByteArray.empty () (fun _ _ h => h)

/-! ### Concrete Positive `SyncProof` Instance Bound to `Chain.NetParams` & `Chain.validChain` -/

/-- Oracle-parameterized two-stage PoW header hash `H(H(headCoreBytes hdr) | nonc)`, matching
`Chain.headHash` when `H = Crypto.sha3_256`. -/
def headHashWith (H : Crypto.HashFn) (hdr : Chain.BlockHead) : Hash :=
  H (Chain.headHashBytes (H (Chain.headCoreBytes hdr)) hdr.nonc)

theorem headHashWith_sha3 (hdr : Chain.BlockHead) :
    headHashWith Crypto.sha3_256 hdr = Chain.headHash hdr := rfl

/-- Tip PoW hash of a header chain starting from `prevBlock`. -/
def headerChainTipFrom (prevBlock : Hash) (hdrs : Chain.HeaderChain) : Hash :=
  hdrs.foldl (fun _ b => Chain.headHash b) prevBlock

/-- Tip PoW hash of `hdrs` anchored at genesis `Hash.zero` (`Hash.zero` for `[]`, and
`Chain.headHash` of the final header for non-empty chains). -/
def headerChainTip (hdrs : Chain.HeaderChain) : Hash :=
  headerChainTipFrom Hash.zero hdrs

/-- Header-sync certificate carrying a chronological `Chain.HeaderChain` anchored at `net`'s real
genesis (`height = 0`, `prev = Hash.zero`, `parentTime = net.start.toNat`). Network parameters and
genesis anchors are fixed by `net : Chain.NetParams`, never chosen by the prover. -/
structure HeaderSyncCert where
  headers : Chain.HeaderChain
  deriving DecidableEq, Repr, Inhabited

/-- Single-pass oracle-parameterized header-chain verifier checking `prev` linkage, timestamp
monotonicity (`parentTime ≤ hdr.time.toNat`), and ASERT PoW difficulty from
`(height, prevBlock, parentTime, accWork)`, returning `some (tipHash, cumulativeWork)`. -/
def verifyHeaderChainFrom (H : Crypto.HashFn) (net : Chain.NetParams) :
    (height : Nat) → (prevBlock : Hash) → (parentTime accWork : Nat) →
    Chain.HeaderChain → Option (Hash × Nat)
  | _, prevBlock, _, accWork, [] =>
    some (prevBlock, accWork)
  | height, prevBlock, parentTime, accWork, hdr :: rest =>
    let bhash := headHashWith H hdr
    let diff := Chain.asertDiff net.start.toNat net.level.toNat height parentTime
    if (hdr.prev == prevBlock) &&
       decide (parentTime ≤ hdr.time.toNat) &&
       Chain.diffMeets diff bhash then
      verifyHeaderChainFrom H net (height + 1) bhash hdr.time.toNat (accWork + diff) rest
    else
      none

/-- Single-pass header-chain verifier anchored at real genesis
(`height = 0`, `prevBlock = Hash.zero`, `parentTime = net.start.toNat`, `accWork = 0`). -/
def verifyHeaderChain (H : Crypto.HashFn) (net : Chain.NetParams)
    (hdrs : Chain.HeaderChain) : Option (Hash × Nat) :=
  verifyHeaderChainFrom H net 0 Hash.zero net.start.toNat 0 hdrs

theorem verifyHeaderChainFrom_sha3_iff (net : Chain.NetParams) :
    ∀ (hdrs : Chain.HeaderChain) (height : Nat) (prevBlock : Hash)
      (parentTime accWork : Nat) (tipHash : Hash) (totalWork : Nat),
      verifyHeaderChainFrom Crypto.sha3_256 net height prevBlock parentTime accWork hdrs =
        some (tipHash, totalWork) ↔
      Chain.validChainFrom net height prevBlock parentTime hdrs = true ∧
      headerChainTipFrom prevBlock hdrs = tipHash ∧
      accWork + Chain.cumWorkFrom net height parentTime hdrs = totalWork
  | [], _, prevBlock, _, accWork, tipHash, totalWork => by
    simp only [verifyHeaderChainFrom, Option.some.injEq, Prod.mk.injEq,
      Chain.validChainFrom, headerChainTipFrom, List.foldl_nil, Chain.cumWorkFrom,
      Nat.add_zero, true_and]
  | hdr :: rest, height, prevBlock, parentTime, accWork, tipHash, totalWork => by
    unfold verifyHeaderChainFrom
    rw [headHashWith_sha3]
    change (if Chain.validHeaderStep net height prevBlock parentTime hdr then
        verifyHeaderChainFrom Crypto.sha3_256 net (height + 1) (Chain.headHash hdr)
          hdr.time.toNat
          (accWork + Chain.asertDiff net.start.toNat net.level.toNat height parentTime) rest
      else none) = some (tipHash, totalWork) ↔ _
    cases hstep : Chain.validHeaderStep net height prevBlock parentTime hdr with
    | false =>
      simp [Chain.validChainFrom, hstep]
    | true =>
      simp only [↓reduceIte, Chain.validChainFrom, hstep, Bool.true_and,
        headerChainTipFrom, List.foldl_cons, Chain.cumWorkFrom]
      rw [verifyHeaderChainFrom_sha3_iff net rest (height + 1) (Chain.headHash hdr)
        hdr.time.toNat
        (accWork + Chain.asertDiff net.start.toNat net.level.toNat height parentTime)
        tipHash totalWork]
      rw [Nat.add_assoc]
      exact Iff.rfl

theorem verifyHeaderChain_sha3_iff (net : Chain.NetParams) (hdrs : Chain.HeaderChain)
    (tipHash : Hash) (actualWork : Nat) :
    verifyHeaderChain Crypto.sha3_256 net hdrs = some (tipHash, actualWork) ↔
      Chain.validChain net hdrs = true ∧
      headerChainTip hdrs = tipHash ∧
      Chain.cumWork net hdrs = actualWork := by
  simpa [verifyHeaderChain, Chain.validChain, headerChainTip, Chain.cumWork] using
    verifyHeaderChainFrom_sha3_iff net hdrs 0 Hash.zero net.start.toNat 0 tipHash actualWork

/-- Positive `SyncProof` instance parameterized over fixed network parameters `net : Chain.NetParams`:
- `ValidChain` is defined genuinely against `Kindliad.Chain.ForkChoice` (`Chain.validChain net hdrs = true`,
  `headerChainTip hdrs = tipHash`, and `Chain.cumWork net hdrs ≥ actualWork`, anchored at real
  genesis `height = 0`, `prev = Hash.zero`, `parentTime = net.start.toNat`).
- `verify` runs the single-pass oracle-parameterized `verifyHeaderChain H net` using strictly `H`
  (Keccak-only at `H = Crypto.sha3_256`, zero pairings or trusted setup). -/
def headerCheckpointSync (net : Chain.NetParams) : SyncProof where
  State := Hash
  Proof := HeaderSyncCert
  stateRoot := id
  ValidChain := fun _ _startRoot tipHash actualWork =>
    ∃ hdrs : Chain.HeaderChain,
      Chain.validChain net hdrs = true ∧
      headerChainTip hdrs = tipHash ∧
      Chain.cumWork net hdrs ≥ actualWork
  verify := fun H _startRoot tipHash claimedWork cert =>
    match verifyHeaderChain H net cert.headers with
    | some (computedTip, actualWork) =>
      (computedTip == tipHash) && decide (claimedWork ≤ actualWork)
    | none => false

/-- **Positive Soundness (`headerCheckpointSync_sound`, `0 Classical.choice`)**:
For fixed network parameters `net : Chain.NetParams`, every proof accepted by
`(headerCheckpointSync net).verify Crypto.sha3_256` constructively witnesses a genuine valid header
chain `hdrs` from genesis (`Chain.validChain net hdrs = true`) ending at `headerChainTip hdrs = tipHash`
with cumulative ASERT work `Chain.cumWork net hdrs ≥ claimedWork`. -/
def headerCheckpointSync_sound (net : Chain.NetParams) :
    (headerCheckpointSync net).Sound Crypto.sha3_256 :=
  fun _startRoot tipHash claimedWork cert hver => by
    dsimp only [headerCheckpointSync] at hver
    revert hver
    cases hvc : verifyHeaderChain Crypto.sha3_256 net cert.headers with
    | none =>
      intro hfalse
      exact False.elim (Bool.noConfusion hfalse)
    | some pair =>
      rcases pair with ⟨computedTip, actualWork⟩
      intro hok
      have hand := Bool.and_eq_true_iff.mp hok
      have htip_eq : computedTip = tipHash := eq_of_beq hand.1
      have hge : claimedWork ≤ actualWork := of_decide_eq_true hand.2
      subst htip_eq
      have ⟨hval, htip, hwork⟩ :=
        (verifyHeaderChain_sha3_iff net cert.headers computedTip actualWork).mp hvc
      exact SyncSoundnessWitness.genuine actualWork hge
        ⟨cert.headers, hval, htip, Nat.le_of_eq hwork.symm⟩

/-- Unpacked corollary of `headerCheckpointSync_sound`: acceptance under `Crypto.sha3_256` directly
implies `Chain.validChain net cert.headers = true`, `headerChainTip cert.headers = tipHash`, and
`Chain.cumWork net cert.headers ≥ claimedWork`. -/
theorem headerCheckpointSync_authenticates_chain (net : Chain.NetParams)
    (startRoot tipHash : Hash) (claimedWork : Nat) (cert : HeaderSyncCert)
    (hver : (headerCheckpointSync net).verify Crypto.sha3_256 startRoot tipHash claimedWork cert = true) :
    Chain.validChain net cert.headers = true ∧
    headerChainTip cert.headers = tipHash ∧
    Chain.cumWork net cert.headers ≥ claimedWork := by
  dsimp only [headerCheckpointSync] at hver
  cases hvc : verifyHeaderChain Crypto.sha3_256 net cert.headers with
  | none => rw [hvc] at hver; cases hver
  | some pair =>
    rcases pair with ⟨computedTip, actualWork⟩
    rw [hvc] at hver
    have hand := Bool.and_eq_true_iff.mp hver
    have htip_eq : computedTip = tipHash := eq_of_beq hand.1
    have hge : claimedWork ≤ actualWork := of_decide_eq_true hand.2
    subst htip_eq
    obtain ⟨hval, htip, hwork⟩ :=
      (verifyHeaderChain_sha3_iff net cert.headers computedTip actualWork).mp hvc
    exact ⟨hval, htip, by omega⟩

/-- Raw header download across one 31.5M-block year requires `3,532,032,000` bytes (`> 3.5 GB`)
even before transaction bodies, motivating succinct Keccak-only `SyncProof` checkpoints. -/
theorem yearly_raw_headers_exceed_three_gigabytes :
    blocksPerYear * Chain.headBytes = 3532032000 ∧ 3000000000 < blocksPerYear * Chain.headBytes :=
  ⟨rfl, by decide⟩

end Kindliad.Extensions
