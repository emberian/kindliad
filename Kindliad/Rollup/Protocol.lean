import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.Ledger.Action
import Kindliad.Ledger.Sponsor
import Kindliad.Chain.Difficulty
import Kindliad.Chain.ForkChoice
import Kindliad.Extensions.Receipt

/-!
# `SpecMode::Rollup` Protocol Formalization: 8-Leaf `XMSS-micro` & Segregated Witness Pruning

Formal specification and constructive (`Type`-valued, `[propext, Quot.sound]`, `0 Classical.choice`)
security proofs for `SpecMode::Rollup`'s account-retry and data-availability architecture, matching
`rust/crates/kindliad-node` byte-for-byte:

1. **8-Leaf `XMSS-micro` Account Key & Zero-Leak Retry Security (`xmssMicro8_retry_security`)**:
   - Depth-3 binary Merkle tree (`xmssMicroRoot H leaves`) over 8 WOTS+C public keys
     (`leaves : Vector Hash 8`) with domain-separated 66-byte 2-to-1 nodes
     `H([0x58, 0x4D] ++ L ++ R)` (`< 136 = sha3Rate`, single Keccak permutation, length-disjoint
     from 64B `sponsorPreimage`, 65B/67B `Trie` nodes, and 1,024B WOTS `pubkey`s) and LSB-first
     leaf indexing `leafIdx : Fin 8`;
   - 60-byte deterministic wallet leaf secret derivation
     `H([0x58, 0x4D, 0x53] ++ masterSecret ++ start ++ level ++ epochIdx ++ leafIdx)`;
   - Completeness (`verifyXmssMicro_sign_eq_true`), constructive Merkle `authPath` binding
     extractor (`xmssMicro_authPath_binding`), and constructive **Multi-Attempt Retry Security
     Extractor (`xmssMicro8_retry_security`)**: signing up to 8 distinct replacement messages on
     distinct leaf indices preserves strict single-signature (`EUF-1-CMA` / `EUF-0-CMA`) WOTS
     security with ZERO 2-signature degradation;
   - Crash-safe `XmssWalletLatch` (`xmssWalletLatch_distinct_leaves`) connecting wallet retries to
     `xmssMicro8_retry_security`.
2. **Segregated Witness DA, `RollupEnvelope`, Binary-Merkle `witnessRoot`, & Archival Pruning**:
   - Exact `RollupTx` model with permanent `calldata` (`≤ 16,384` B), 160B inner commitment, 82B
     single-block domain-separated `rollupTxSighashPreimage` (`[0x52, 0x54]`), `witnessLen` (8B LE)
     serialized before `witnessHash = H(w)` (32B) matching `wire.rs::RollupTx::push_permanent`
     byte-for-byte, segregated `witness : Option ByteArray` (`some w` active up to `512 KiB/block`,
     `none` after archival pruning), and `RollupEnvelope` (`0x00` `.direct tx` / `0x01` `.sponsored fb`
     + `1,201`B sponsor trailer matching `wire.rs::RollupEnvelope`);
   - Exact binary-Merkle `witnessRoot` (`[0x57, 0x00]` empty, `[0x57, 0x50]` pad leaf,
     `[0x57, 0x4C] || u64LE(i) || wh` 42B leaf, `[0x57, 0x4E] || L || R` 66B node) with
     constructive `Type`-valued collision extractor (`witnessRoot_collision_extractor`) across all
     lengths and constructive witness-substitution extractors (`witness_binding_extractor`,
     `witness_binding_sighash_extractor`, `witnessCommitment_binding`);
   - Exact 208B `RollupBlockHead` (`prev | time | nonc | mine | pack | parentStateRoot |
     effectsRoot | witnessRoot`, 200B core + 40B PoW try), header + permanent-envelope chain
     verifier `verifyRollupHeaderChain` (enforcing ASERT PoW, `witnessRoot`, sender & sponsor
     `XMSS-micro` openings, and `fb.sponsorAddr != fb.tx.fromAddr`), and archival pruning theorems
     (`pruneWitness_preserves_consensus`, `pruneWitness_preserves_headerChain_and_permanentBytes`,
     `verifyRollupHeaderChain_pruneChainBeforeFinality`): pruning `witness := none` on finalized
     blocks `h + K < tip` preserves all header hashes, `verifyRollupHeaderChain`, cumulative ASERT
     work, lagged `parentStateRoot`, `effectsRoot`, and `witnessRoot` 100%, while bounding
     finalized permanent archival storage by `8 + 16,384 = 16,392` B/block (`≤ 517 GB/yr`) even
     when active blocks verify `512 KiB/block` (`~16.5 TB/yr`) of rollup proofs!
-/

namespace Kindliad.Rollup

/-! ## §1. ByteArray & Little-Endian Codec Helpers -/

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def u32ToBytesLE (n : UInt32) : ByteArray :=
  ByteArray.empty
    |>.push n.toUInt8
    |>.push (n >>> 8).toUInt8
    |>.push (n >>> 16).toUInt8
    |>.push (n >>> 24).toUInt8

theorem u32ToBytesLE_size (n : UInt32) : (u32ToBytesLE n).size = 4 := rfl

private theorem byteArray_ext_p {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

private theorem byteArray_ext_data_p {a b : ByteArray} (hd : a.data = b.data) : a = b := by
  cases a; cases b; cases hd; rfl

private theorem byteArray_congr_elem_p {a b : ByteArray} (h : a = b) (i : Nat) (ha : i < a.size) :
    a[i]'ha = b[i]'(h ▸ ha) := by
  subst h; rfl

private theorem byteArray_append_inj {a1 b1 a2 b2 : ByteArray}
    (hsize : a1.size = a2.size) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 ∧ b1 = b2 := by
  have hbsize : b1.size = b2.size := by
    have h := congrArg ByteArray.size heq
    simp only [ByteArray.size_append] at h
    omega
  refine ⟨?_, ?_⟩
  · apply byteArray_ext_p hsize
    intro i hi1 hi2
    have ha1 : i < (a1 ++ b1).size := by simp [ByteArray.size_append]; omega
    have h1 : (a1 ++ b1)[i]'ha1 = a1[i]'hi1 := ByteArray.getElem_append_left hi1
    have h2 : (a2 ++ b2)[i]'(heq ▸ ha1) = a2[i]'hi2 := ByteArray.getElem_append_left hi2
    exact h1.symm.trans ((byteArray_congr_elem_p heq i ha1).trans h2)
  · apply byteArray_ext_p hbsize
    intro i hi1 hi2
    have ha1 : a1.size + i < (a1 ++ b1).size := by simp [ByteArray.size_append]; omega
    have h1 : (a1 ++ b1)[a1.size + i]'ha1 = b1[i]'hi1 := by
      rw [ByteArray.getElem_append_right (Nat.le_add_right _ _)]
      congr 1; omega
    have h2 : (a2 ++ b2)[a2.size + i]'(by simp [ByteArray.size_append]; omega) = b2[i]'hi2 := by
      rw [ByteArray.getElem_append_right (Nat.le_add_right _ _)]
      congr 1; omega
    have hcong := byteArray_congr_elem_p heq (a1.size + i) ha1
    simp only [hsize] at hcong h1
    exact h1.symm.trans (hcong.trans h2)

private theorem u64ToBytesLE_inj_p {a b : UInt64} (h : u64ToBytesLE a = u64ToBytesLE b) : a = b := by
  have h1 := getU64LE?_u64ToBytesLE a
  have h2 := getU64LE?_u64ToBytesLE b
  rw [h] at h1
  exact (Prod.mk.inj (Option.some.inj (h1.symm.trans h2))).1

private theorem putU64LE_eq_append_p (a : ByteArray) (n : UInt64) :
    putU64LE a n = a ++ u64ToBytesLE n := by
  apply byteArray_ext_data_p
  apply Array.ext'
  simp [putU64LE, u64ToBytesLE, ByteArray.data_append, ByteArray.data_push]

private theorem byteArray_push_inj {a b : ByteArray} {x y : UInt8}
    (h : a.push x = b.push y) : a = b ∧ x = y := by
  cases a with | mk da =>
  cases b with | mk db =>
  have hlist : da.toList ++ [x] = db.toList ++ [y] := by
    have hd : da.push x = db.push y := congrArg ByteArray.data h
    simpa [Array.toList_push] using congrArg Array.toList hd
  have hlen : da.toList.length = db.toList.length := by
    have hs := congrArg List.length hlist
    simp only [List.length_append, List.length_singleton] at hs
    omega
  obtain ⟨hl, hr⟩ := List.append_inj hlist hlen
  have hx : x = y := (List.cons.inj hr).1
  have hda : da = db := Array.ext' hl
  subst hda hx
  exact ⟨rfl, rfl⟩

/-! ## §2. 8-Leaf `XMSS-micro` Merkle Tree, Completeness, & Constructive Retry Security -/

/-- 2-byte domain tag `[0x58, 0x4D]` (`"XM"`) for `XMSS-micro` 2-to-1 Merkle internal nodes. -/
def xmssNodeTag : ByteArray := ⟨#[0x58, 0x4D]⟩

/-- 3-byte domain tag `[0x58, 0x4D, 0x53]` (`"XMS"`) for wallet leaf secret derivation. -/
def xmssSecretTag : ByteArray := ⟨#[0x58, 0x4D, 0x53]⟩

/-- 66-byte domain-separated 2-to-1 internal node preimage `[0x58, 0x4D] ++ left ++ right`
(`< 136 = sha3Rate`, single Keccak permutation, length-disjoint from 64B `sponsorPreimage`,
65B/67B `Trie` nodes, and 1,024B WOTS `pubkey`s). -/
def xmssNodePreimage (l r : Hash) : ByteArray :=
  xmssNodeTag ++ l.bytes ++ r.bytes

/-- 2-to-1 `XMSS-micro` Merkle node hash `H([0x58, 0x4D] ++ l ++ r)`. -/
def xmssNodeHash (H : Crypto.HashFn) (l r : Hash) : Hash :=
  H (xmssNodePreimage l r)

theorem xmssNodePreimage_size (l r : Hash) :
    (xmssNodePreimage l r).size = 66 ∧ 66 < Crypto.sha3Rate := by
  refine ⟨?_, by decide⟩
  have ht : xmssNodeTag.size = 2 := rfl
  simp [xmssNodePreimage, ByteArray.size_append, ht, l.size_eq, r.size_eq]

theorem xmssNodePreimage_inj {l1 r1 l2 r2 : Hash}
    (h : xmssNodePreimage l1 r1 = xmssNodePreimage l2 r2) : l1 = l2 ∧ r1 = r2 := by
  unfold xmssNodePreimage at h
  have h1 : (xmssNodeTag ++ l1.bytes).size = (xmssNodeTag ++ l2.bytes).size := by
    simp [ByteArray.size_append, l1.size_eq, l2.size_eq]
  obtain ⟨hleft, hr⟩ := byteArray_append_inj h1 h
  obtain ⟨_, hl⟩ := byteArray_append_inj rfl hleft
  exact ⟨Hash.ext hl, Hash.ext hr⟩

/-- 60-byte deterministic wallet leaf secret derivation preimage (`SpecMode::Rollup`):
`[0x58, 0x4D, 0x53] ++ masterSecret (32B) ++ start (8B LE) ++ level (8B LE) ++ epochIdx (8B LE) ++ leafIdx (1B)`. -/
def xmssWalletSecretPreimage (masterSecret : Hash) (start level epochIdx : UInt64)
    (leafIdx : Fin 8) : ByteArray :=
  (putU64LE (putU64LE (putU64LE (xmssSecretTag ++ masterSecret.bytes) start) level) epochIdx).push
    leafIdx.val.toUInt8

/-- Derive WOTS+C secret for leaf `leafIdx : Fin 8` of epoch `epochIdx`. -/
def xmssWalletLeafSecret (H : Crypto.HashFn) (masterSecret : Hash) (start level epochIdx : UInt64)
    (leafIdx : Fin 8) : Hash :=
  H (xmssWalletSecretPreimage masterSecret start level epochIdx leafIdx)

theorem xmssWalletSecretPreimage_size (masterSecret : Hash) (start level epochIdx : UInt64)
    (leafIdx : Fin 8) :
    (xmssWalletSecretPreimage masterSecret start level epochIdx leafIdx).size = 60 ∧
    60 < Crypto.sha3Rate := by
  refine ⟨?_, by decide⟩
  have ht : xmssSecretTag.size = 3 := rfl
  simp [xmssWalletSecretPreimage, ByteArray.size_push, putU64LE_size, ByteArray.size_append,
    ht, masterSecret.size_eq]

theorem xmssWalletSecretPreimage_inj_leaf {masterSecret : Hash} {start level epochIdx : UInt64}
    {i j : Fin 8}
    (h : xmssWalletSecretPreimage masterSecret start level epochIdx i =
         xmssWalletSecretPreimage masterSecret start level epochIdx j) :
    i = j := by
  obtain ⟨_, hb⟩ := byteArray_push_inj h
  apply Fin.ext
  have hnat := congrArg UInt8.toNat hb
  have hi := i.isLt; have hj := j.isLt
  simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : i.val < 256),
    Nat.mod_eq_of_lt (by omega : j.val < 256)] at hnat
  exact hnat

/-- Level-0 (4 internal nodes) of an 8-leaf `XMSS-micro` tree. -/
@[inline] def xmssLevel0 (H : Crypto.HashFn) (leaves : Vector Hash 8) (j : Fin 4) : Hash :=
  xmssNodeHash H (leaves[2 * j.val]'(by omega)) (leaves[2 * j.val + 1]'(by omega))

/-- Level-1 (2 internal nodes) of an 8-leaf `XMSS-micro` tree. -/
@[inline] def xmssLevel1 (H : Crypto.HashFn) (leaves : Vector Hash 8) (j : Fin 2) : Hash :=
  xmssNodeHash H (xmssLevel0 H leaves ⟨2 * j.val, by omega⟩)
    (xmssLevel0 H leaves ⟨2 * j.val + 1, by omega⟩)

/-- 8-leaf `XMSS-micro` depth-3 binary Merkle account root over `leaves : Vector Hash 8`. -/
def xmssMicroRoot (H : Crypto.HashFn) (leaves : Vector Hash 8) : Hash :=
  xmssNodeHash H (xmssLevel1 H leaves ⟨0, by omega⟩) (xmssLevel1 H leaves ⟨1, by omega⟩)

/-- Derive the 8 WOTS+C public-key leaves from 8 leaf secrets. -/
def xmssLeavesOfSecrets (H : Crypto.HashFn) (secrets : Vector Hash 8) : Vector Hash 8 :=
  secrets.map (Crypto.pubkey H)

/-- Depth-3 authentication path `[sib0, sib1, sib2]` (bottom-up, LSB-first) for `idx : Fin 8`. -/
def xmssMicroAuthPath (H : Crypto.HashFn) (leaves : Vector Hash 8) (idx : Fin 8) : Vector Hash 3 :=
  let sib0Idx : Nat := if idx.val % 2 = 0 then idx.val + 1 else idx.val - 1
  let sib1Idx : Nat := if (idx.val / 2) % 2 = 0 then idx.val / 2 + 1 else idx.val / 2 - 1
  let sib2Idx : Nat := if idx.val / 4 = 0 then 1 else 0
  #v[leaves[sib0Idx]'(by dsimp only [sib0Idx]; have := idx.isLt; split <;> omega),
     xmssLevel0 H leaves ⟨sib1Idx, by dsimp only [sib1Idx]; have := idx.isLt; split <;> omega⟩,
     xmssLevel1 H leaves ⟨sib2Idx, by dsimp only [sib2Idx]; split <;> omega⟩]

/-- Recompute the depth-3 `XMSS-micro` root from a candidate `leaf`, `idx : Fin 8`, and
3-hash bottom-up `authPath` using LSB-first bit order (`(idx >>> d) &&& 1`). -/
def xmssMicroOpenRoot (H : Crypto.HashFn) (leaf : Hash) (idx : Fin 8)
    (authPath : Vector Hash 3) : Hash :=
  let h1 :=
    if idx.val % 2 == 1 then xmssNodeHash H authPath[0] leaf
    else xmssNodeHash H leaf authPath[0]
  let h2 :=
    if (idx.val / 2) % 2 == 1 then xmssNodeHash H authPath[1] h1
    else xmssNodeHash H h1 authPath[1]
  if (idx.val / 4) % 2 == 1 then xmssNodeHash H authPath[2] h2
  else xmssNodeHash H h2 authPath[2]

/-- An 8-leaf `XMSS-micro` signature: `(leafIdx : Fin 8, wotsSig : Signature, authPath : Vector Hash 3)`. -/
structure XmssMicroSig where
  leafIdx  : Fin 8
  wotsSig  : Crypto.Signature
  authPath : Vector Hash 3
  deriving DecidableEq

/-- Sign `msg` using leaf `idx : Fin 8` of an 8-leaf `XMSS-micro` key. -/
def signXmssMicro (H : Crypto.HashFn) (secrets : Vector Hash 8) (idx : Fin 8)
    (msg : ByteArray) : XmssMicroSig :=
  { leafIdx  := idx
    wotsSig  := Crypto.sign H secrets[idx.val] (H msg)
    authPath := xmssMicroAuthPath H (xmssLeavesOfSecrets H secrets) idx }

/-- Open a WOTS+C signature on `digest` (requiring `digest.byteSum == Crypto.signSum`) and fold
the 3-level `XMSS-micro` authentication path to its candidate account root
(`wire.rs::RollupAuth::open_root`). -/
def xmssOpenRoot? (H : Crypto.HashFn) (sig : XmssMicroSig) (digest : Hash) : Option Hash :=
  if digest.byteSum == Crypto.signSum then
    some (xmssMicroOpenRoot H (Crypto.openKey H sig.wotsSig digest) sig.leafIdx sig.authPath)
  else
    none

/-- Verify an `XMSS-micro` signature `(leafIdx, wotsSig, authPath)` against account `root`. -/
def verifyXmssMicro (H : Crypto.HashFn) (root : Hash) (msg : ByteArray)
    (sig : XmssMicroSig) : Bool :=
  let d := H msg
  let openedLeaf := Crypto.openKey H sig.wotsSig d
  (d.byteSum == Crypto.signSum) &&
  (xmssMicroOpenRoot H openedLeaf sig.leafIdx sig.authPath == root)

theorem xmssOpenRoot?_isSome_iff (H : Crypto.HashFn) (sig : XmssMicroSig) (digest : Hash) :
    (xmssOpenRoot? H sig digest).isSome = true ↔ digest.byteSum = Crypto.signSum := by
  unfold xmssOpenRoot?
  cases h : (digest.byteSum == Crypto.signSum)
  · have hne : digest.byteSum ≠ Crypto.signSum := beq_eq_false_iff_ne.mp h
    simp [hne]
  · have heq : digest.byteSum = Crypto.signSum := Nat.eq_of_beq_eq_true h
    simp [heq]

theorem xmssMicroOpenRoot_authPath (H : Crypto.HashFn) (leaves : Vector Hash 8) (idx : Fin 8) :
    xmssMicroOpenRoot H leaves[idx.val] idx (xmssMicroAuthPath H leaves idx) =
      xmssMicroRoot H leaves := by
  rcases idx with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [xmssMicroOpenRoot, xmssMicroAuthPath, xmssMicroRoot, xmssLevel0, xmssLevel1,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceBEq,
      Nat.one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  | n + 8, hv => omega

/-- **Completeness (`verifyXmssMicro_sign_eq_true`)**:
For every hash function `H`, every 8-leaf key `secrets`, every leaf index `idx : Fin 8`, and every
message `msg` whose digest sums to `4,080`, `signXmssMicro` verifies cleanly against `xmssMicroRoot`. -/
theorem verifyXmssMicro_sign_eq_true (H : Crypto.HashFn) (secrets : Vector Hash 8)
    (idx : Fin 8) (msg : ByteArray) (hsum : (H msg).byteSum = Crypto.signSum) :
    verifyXmssMicro H (xmssMicroRoot H (xmssLeavesOfSecrets H secrets)) msg
      (signXmssMicro H secrets idx msg) = true := by
  have hwots := Crypto.verifies_sign H secrets[idx.val] msg hsum
  have hleaf : (xmssLeavesOfSecrets H secrets)[idx.val] = Crypto.pubkey H secrets[idx.val] := by
    simp [xmssLeavesOfSecrets]
  unfold verifyXmssMicro signXmssMicro
  dsimp only
  have hsumEq : (Crypto.signSum == Crypto.signSum) = true := rfl
  rw [hwots.2, ← hleaf, xmssMicroOpenRoot_authPath, hsum, hsumEq,
      beq_self_eq_true (xmssMicroRoot H (xmssLeavesOfSecrets H secrets))]
  rfl

/-- Constructive (`Type`-valued) explicit hash collision under `H`. -/
structure Collision (H : Crypto.HashFn) : Type where
  x   : ByteArray
  y   : ByteArray
  hne : x ≠ y
  heq : H x = H y

def Collision.toHashBreak {H : Crypto.HashFn} (c : Collision H) :
    Crypto.HashBreak H (fun _ => False) :=
  .collision c.x c.y c.hne c.heq

/-- Constructive 2-to-1 node collision helper: if `xmssNodeHash H l1 r1 = xmssNodeHash H l2 r2`
while `(l1, r1) ≠ (l2, r2)`, emit an explicit 66-byte `Collision H`. -/
def xmssNode_collision_of_ne (H : Crypto.HashFn) {l1 r1 l2 r2 : Hash}
    (hne : (l1, r1) ≠ (l2, r2))
    (heq : xmssNodeHash H l1 r1 = xmssNodeHash H l2 r2) : Collision H :=
  ⟨xmssNodePreimage l1 r1, xmssNodePreimage l2 r2,
    fun hp => hne (by obtain ⟨hl, hr⟩ := xmssNodePreimage_inj hp; exact Prod.ext hl hr),
    heq⟩

private theorem xmssNode_ite_eq (H : Crypto.HashFn) (b : Bool) (cur sib : Hash) :
    xmssNodeHash H (if b = true then sib else cur) (if b = true then cur else sib) =
    if b = true then xmssNodeHash H sib cur else xmssNodeHash H cur sib := by
  cases b <;> rfl

private theorem xmssNode_branch_eq {bit : Bool} {cur sib tl tr : Hash}
    (heq : (if bit = true then sib else cur, if bit = true then cur else sib) = (tl, tr)) :
    cur = if bit = true then tr else tl := by
  obtain ⟨hl, hr⟩ := Prod.mk.inj heq
  cases bit
  · exact hl
  · exact hr

private theorem xmss_trueH2_eq (H : Crypto.HashFn) (leaves : Vector Hash 8) (idx : Fin 8) :
    (if ((idx.val / 4) % 2 == 1) = true then xmssLevel1 H leaves ⟨1, by omega⟩
     else xmssLevel1 H leaves ⟨0, by omega⟩) =
      xmssLevel1 H leaves ⟨idx.val / 4, by have := idx.isLt; omega⟩ := by
  rcases idx with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  | n + 8, hv => omega

private theorem xmss_trueH1_eq (H : Crypto.HashFn) (leaves : Vector Hash 8) (idx : Fin 8) :
    (if ((idx.val / 2) % 2 == 1) = true then
       xmssLevel0 H leaves ⟨2 * (idx.val / 4) + 1, by have := idx.isLt; omega⟩
     else
       xmssLevel0 H leaves ⟨2 * (idx.val / 4), by have := idx.isLt; omega⟩) =
      xmssLevel0 H leaves ⟨idx.val / 2, by have := idx.isLt; omega⟩ := by
  rcases idx with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte]
  | n + 8, hv => omega

private theorem xmss_trueLeaf_eq (leaves : Vector Hash 8) (idx : Fin 8) :
    (if (idx.val % 2 == 1) = true then
       leaves[2 * (idx.val / 2) + 1]'(by have := idx.isLt; omega)
     else
       leaves[2 * (idx.val / 2)]'(by have := idx.isLt; omega)) =
      leaves[idx.val] := by
  rcases idx with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceBEq,
      Bool.false_eq_true, ↓reduceIte]
  | n + 8, hv => omega

/-- **Constructive Merkle Binding Extractor (`xmssMicro_authPath_binding`, `Type`, `0 Classical.choice`)**:
If `openedLeaf ≠ leaves[idx]` opens via `authPath` to the exact root `xmssMicroRoot H leaves`,
constructively extract a 66-byte `Collision H` at level 2, level 1, or level 0! -/
def xmssMicro_authPath_binding (H : Crypto.HashFn) (leaves : Vector Hash 8) (idx : Fin 8)
    (openedLeaf : Hash) (authPath : Vector Hash 3)
    (hne : openedLeaf ≠ leaves[idx.val])
    (hroot : xmssMicroOpenRoot H openedLeaf idx authPath = xmssMicroRoot H leaves) :
    Collision H :=
  let b0 := idx.val % 2 == 1
  let b1 := (idx.val / 2) % 2 == 1
  let b2 := (idx.val / 4) % 2 == 1
  let h1 := if b0 then xmssNodeHash H authPath[0] openedLeaf else xmssNodeHash H openedLeaf authPath[0]
  let h2 := if b1 then xmssNodeHash H authPath[1] h1 else xmssNodeHash H h1 authPath[1]
  let l2 := if b2 then authPath[2] else h2
  let r2 := if b2 then h2 else authPath[2]
  let tl2 := xmssLevel1 H leaves ⟨0, by omega⟩
  let tr2 := xmssLevel1 H leaves ⟨1, by omega⟩
  have hroot2 : xmssNodeHash H l2 r2 = xmssNodeHash H tl2 tr2 := by
    dsimp only [l2, r2]
    rw [xmssNode_ite_eq]
    exact hroot
  if h2ne : (l2, r2) ≠ (tl2, tr2) then
    xmssNode_collision_of_ne H h2ne hroot2
  else
    have h2eq : h2 = xmssLevel1 H leaves ⟨idx.val / 4, by have := idx.isLt; omega⟩ :=
      (xmssNode_branch_eq (Decidable.of_not_not h2ne)).trans (xmss_trueH2_eq H leaves idx)
    let l1 := if b1 then authPath[1] else h1
    let r1 := if b1 then h1 else authPath[1]
    let tl1 := xmssLevel0 H leaves ⟨2 * (idx.val / 4), by have := idx.isLt; omega⟩
    let tr1 := xmssLevel0 H leaves ⟨2 * (idx.val / 4) + 1, by have := idx.isLt; omega⟩
    have hroot1 : xmssNodeHash H l1 r1 = xmssNodeHash H tl1 tr1 := by
      dsimp only [l1, r1]
      rw [xmssNode_ite_eq]
      exact h2eq
    if h1ne : (l1, r1) ≠ (tl1, tr1) then
      xmssNode_collision_of_ne H h1ne hroot1
    else
      have h1eq : h1 = xmssLevel0 H leaves ⟨idx.val / 2, by have := idx.isLt; omega⟩ :=
        (xmssNode_branch_eq (Decidable.of_not_not h1ne)).trans (xmss_trueH1_eq H leaves idx)
      let l0 := if b0 then authPath[0] else openedLeaf
      let r0 := if b0 then openedLeaf else authPath[0]
      let tl0 := leaves[2 * (idx.val / 2)]'(by have := idx.isLt; omega)
      let tr0 := leaves[2 * (idx.val / 2) + 1]'(by have := idx.isLt; omega)
      have hroot0 : xmssNodeHash H l0 r0 = xmssNodeHash H tl0 tr0 := by
        dsimp only [l0, r0]
        rw [xmssNode_ite_eq]
        exact h1eq
      have h0ne : (l0, r0) ≠ (tl0, tr0) := fun hp =>
        hne ((xmssNode_branch_eq hp).trans (xmss_trueLeaf_eq leaves idx))
      xmssNode_collision_of_ne H h0ne hroot0

private theorem foldl_sum_le_const (f : Fin 32 → Nat) (c : Nat) (l : List (Fin 32))
    (h : ∀ i ∈ l, f i = c) :
    l.foldl (fun acc i => acc + f i) 0 = c * l.length := by
  have hshift : ∀ (xs : List (Fin 32)) (init : Nat),
      (∀ i ∈ xs, f i = c) →
      xs.foldl (fun acc i => acc + f i) init = init + c * xs.length := by
    intro xs
    induction xs with
    | nil => intro init _; simp
    | cons x rest ih =>
      intro init hall
      simp only [List.foldl_cons, List.length_cons]
      rw [hall x List.mem_cons_self, ih (init + c) (fun i hi => hall i (List.mem_cons_of_mem x hi)),
          Nat.mul_add, Nat.mul_one]
      omega
  simpa using hshift l 0 h

/-- Constructive (`0 Classical.choice`) finder of a chain index `i : Fin 32` with `d[i] < 255`
whenever `d.byteSum = 4,080` (`4,080 < 32 * 255 = 8,160`). -/
def findLt255 (d : Hash) (hsum : d.byteSum = Crypto.signSum) :
    { i : Fin 32 // (d.byte i).toNat < 255 } :=
  match hf : Crypto.findFin32 (fun i => decide ((d.byte i).toNat < 255)) with
  | some i => ⟨i, of_decide_eq_true (Crypto.findFin32_some hf)⟩
  | none =>
    False.elim (by
      have hall : ∀ i ∈ List.finRange 32, (d.byte i).toNat = 255 := by
        intro i _
        have hnot : ¬ ((d.byte i).toNat < 255) :=
          of_decide_eq_false (Crypto.findFin32_none hf i)
        have hlt := (d.byte i).toNat_lt
        omega
      have h8160 : d.byteSum = 8160 := by
        unfold Hash.byteSum
        rw [foldl_sum_le_const (fun i => (d.byte i).toNat) 255 (List.finRange 32) hall,
            List.length_finRange]
      dsimp [Crypto.signSum] at hsum
      omega)

/-- Constructive 0-signature (`EUF-0-CMA`) WOTS+C unforgeability extractor (`Type`,
`0 Classical.choice`): forging ANY valid signature under an unqueried WOTS secret `secret`
yields either a 1,024-byte `pubkey` collision or an explicit preimage of one of `secret`'s 32
unrevealed chain tops `Crypto.top H secret i`. -/
def extractBreakZeroSig (H : Crypto.HashFn) (secret : Hash) (mStar : ByteArray)
    (sigStar : Crypto.Signature)
    (hver : Crypto.verifies H (Crypto.pubkey H secret) mStar sigStar) :
    Crypto.HashBreak H (fun y => ∃ i : Fin 32, y = Crypto.top H secret i) :=
  let dStar := H mStar
  let tops := Crypto.top H secret
  let topsStar := Crypto.openTops H sigStar dStar
  match hf : Crypto.findFin32 (fun i => decide (topsStar i ≠ tops i)) with
  | some i =>
    have hne_i : topsStar i ≠ tops i := of_decide_eq_true (Crypto.findFin32_some hf)
    have hne_bytes : Crypto.concat32 topsStar ≠ Crypto.concat32 tops :=
      fun hc => hne_i (congrFun (Crypto.concat32_injective hc) i)
    Crypto.HashBreak.collision (Crypto.concat32 topsStar) (Crypto.concat32 tops) hne_bytes hver.2
  | none =>
    have hall : ∀ i : Fin 32, topsStar i = tops i := by
      intro i
      exact Decidable.of_not_not (of_decide_eq_false (Crypto.findFin32_none hf i))
    let ⟨i, hlt255⟩ := findLt255 dStar hver.1
    let steps := 255 - (dStar.byte i).toNat
    have hsteps_pos : 1 ≤ steps := by omega
    let pre := Crypto.chainWalk H (steps - 1) (sigStar.link i)
    have hpre : H pre.bytes = tops i := by
      have hst : steps = (steps - 1) + 1 := (Nat.sub_add_cancel hsteps_pos).symm
      have hwalk : Crypto.chainWalk H steps (sigStar.link i) = H pre.bytes := by
        conv => lhs; rw [hst]
        rfl
      rw [← hwalk]
      exact hall i
    Crypto.HashBreak.preimage (tops i) ⟨i, rfl⟩ pre.bytes hpre

/-- Single-leaf unrevealed WOTS hash target set for leaf `j : Fin 8` given a wallet's retry log
`signed : List (Fin 8 × ByteArray)` of distinct leaves:
- If leaf `j` signed once (`(j, mj) ∈ signed`), targets are strictly the **single-signature**
  (`EUF-1-CMA`) `Crypto.revealedTargets H secrets[j] (H mj)` — ZERO 2-sig degradation!
- If leaf `j` was never signed, targets are the unrevealed chain tops `Crypto.top H secrets[j] i`
  (`EUF-0-CMA`). -/
def xmssLeafTargets (H : Crypto.HashFn) (secrets : Vector Hash 8)
    (signed : List (Fin 8 × ByteArray)) (j : Fin 8) (y : Hash) : Prop :=
  match signed.find? (fun p => decide (p.1 = j)) with
  | some (_, mj) => Crypto.revealedTargets H secrets[j.val] (H mj) y
  | none => ∃ i : Fin 32, y = Crypto.top H secrets[j.val] i

/-- Constructive (`Type`-valued, `0 Classical.choice`) security reduction target for 8-leaf
`XMSS-micro`: either a Merkle `authPath` `Collision H` or a single-signature (`EUF-1-CMA` /
`EUF-0-CMA`) `Crypto.HashBreak H` against the single WOTS leaf `secrets[j]`. -/
inductive XmssMicroBreak (H : Crypto.HashFn) (secrets : Vector Hash 8)
    (signed : List (Fin 8 × ByteArray)) (j : Fin 8) : Type where
  | merkleCollision (col : Collision H)
  | wotsLeafBreak (brk : Crypto.HashBreak H (xmssLeafTargets H secrets signed j))

/-- Monotone target-set lift for `Crypto.HashBreak` (`0 Classical.choice`). -/
def mapHashBreakTargets {D : Type} {H : ByteArray → D} {P Q : D → Prop}
    (f : ∀ y, P y → Q y) : Crypto.HashBreak H P → Crypto.HashBreak H Q
  | .collision x y hne heq => .collision x y hne heq
  | .preimage t ht pre hpre => .preimage t (f t ht) pre hpre

/-- **8-Leaf `XMSS-micro` Zero-Leak Retry Security Theorem (`xmssMicro8_retry_security`,
`Type`-valued, `[propext, Quot.sound]`, `0 Classical.choice`)**:
Suppose a wallet signs up to 8 replacement messages `m_0, ..., m_{k-1}` on **distinct** leaf
indices `i_0, ..., i_{k-1} : Fin 8` (`(signed.map Prod.fst).Nodup`, e.g. `WalletLatch` incrementing
`leafIdx` across fee spikes or equivocating RPCs!). If an adversary produces ANY valid signature
`sigStar = (j, wotsSig*, authPath*)` for ANY message `mStar` not signed on leaf `j`, we
constructively extract:
- EITHER an explicit 66-byte Merkle `authPath` `Collision H`,
- OR an explicit single-signature (`EUF-1-CMA` / `EUF-0-CMA`) `Winternitz.HashBreak H` against the
  single WOTS leaf `secrets[j]` (with ZERO 2-signature envelope degradation!). -/
def xmssMicro8_retry_security (H : Crypto.HashFn) (secrets : Vector Hash 8)
    (signed : List (Fin 8 × ByteArray))
    (_hdistinct : (signed.map Prod.fst).Nodup)
    (hsums : ∀ p ∈ signed, (H p.2).byteSum = Crypto.signSum)
    (mStar : ByteArray) (sigStar : XmssMicroSig)
    (hver : verifyXmssMicro H (xmssMicroRoot H (xmssLeavesOfSecrets H secrets)) mStar sigStar = true)
    (hfresh : ∀ m, (sigStar.leafIdx, m) ∈ signed → mStar ≠ m) :
    XmssMicroBreak H secrets signed sigStar.leafIdx :=
  let leaves := xmssLeavesOfSecrets H secrets
  let j := sigStar.leafIdx
  let dStar := H mStar
  let openedLeaf := Crypto.openKey H sigStar.wotsSig dStar
  have hverParts : dStar.byteSum = Crypto.signSum ∧
      xmssMicroOpenRoot H openedLeaf j sigStar.authPath = xmssMicroRoot H leaves := by
    unfold verifyXmssMicro at hver
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hver
    exact ⟨Nat.eq_of_beq_eq_true h1, eq_of_beq h2⟩
  if hleafNe : openedLeaf ≠ leaves[j.val] then
    .merkleCollision (xmssMicro_authPath_binding H leaves j openedLeaf sigStar.authPath
      hleafNe hverParts.2)
  else
    have hleafEq : openedLeaf = Crypto.pubkey H secrets[j.val] := by
      have h1 : openedLeaf = leaves[j.val] := Decidable.of_not_not hleafNe
      have h2 : leaves[j.val] = Crypto.pubkey H secrets[j.val] := by
        simp [leaves, xmssLeavesOfSecrets]
      exact h1.trans h2
    have hwotsVer : Crypto.verifies H (Crypto.pubkey H secrets[j.val]) mStar sigStar.wotsSig :=
      ⟨hverParts.1, hleafEq⟩
    match hfind : signed.find? (fun p => decide (p.1 = j)) with
    | some (idx', mj) =>
      have hmem : (idx', mj) ∈ signed := List.mem_of_find?_eq_some hfind
      have hdec : decide (idx' = j) = true :=
        List.find?_some (p := fun p : Fin 8 × ByteArray => decide (p.1 = j)) hfind
      have hidxEq : idx' = j := of_decide_eq_true hdec
      have hmemJ : (j, mj) ∈ signed := hidxEq ▸ hmem
      have hneMsg : mStar ≠ mj := hfresh mj hmemJ
      have hsumJ : (H mj).byteSum = Crypto.signSum := hsums (j, mj) hmemJ
      .wotsLeafBreak
        (mapHashBreakTargets
          (fun _ ht => by unfold xmssLeafTargets; rw [hfind]; exact ht)
          (Crypto.extractBreak H secrets[j.val] mj mStar sigStar.wotsSig hneMsg hsumJ hwotsVer))
    | none =>
      .wotsLeafBreak
        (mapHashBreakTargets
          (fun _ ht => by unfold xmssLeafTargets; rw [hfind]; exact ht)
          (extractBreakZeroSig H secrets[j.val] mStar sigStar.wotsSig hwotsVer))

private theorem filter_ne_length_lt {α : Type} [DecidableEq α] (x : α) :
    ∀ (u : List α), x ∈ u → (u.filter (fun z => !decide (z = x))).length < u.length
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [List.filter_cons, List.length_cons]
    by_cases hyx : y = x
    · subst hyx
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hle := List.length_filter_le (fun z => !decide (z = y)) ys
      omega
    · have hmem : x ∈ ys := by
        cases h with
        | head => exact False.elim (hyx rfl)
        | tail _ hm => exact hm
      have hlt := filter_ne_length_lt x ys hmem
      simp only [decide_eq_false hyx, Bool.not_false, ↓reduceIte, List.length_cons]
      omega

private theorem mem_filter_ne {α : Type} [DecidableEq α] {x y : α} {u : List α}
    (hyu : y ∈ u) (hne : y ≠ x) : y ∈ u.filter (fun z => !decide (z = x)) :=
  List.mem_filter.mpr ⟨hyu, by rw [decide_eq_false hne]; rfl⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l u : List α), l.Nodup → (∀ x ∈ l, x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnd, hsub => by
    obtain ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_u : x ∈ u := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ u.filter (fun z => !decide (z = x)) := fun y hy =>
      mem_filter_ne (hsub y (List.mem_cons_of_mem x hy)) (fun heq => hx_not_mem (heq ▸ hy))
    have ih := nodup_length_le_of_subset xs (u.filter (fun z => !decide (z = x))) hnd_xs hsub'
    have hlt := filter_ne_length_lt x u hx_u
    simp only [List.length_cons]
    omega

/-- Any duplicate-free retry log over `Fin 8` has at most 8 distinct replacement attempts. -/
theorem xmssMicro8_retry_count_le_8 (signed : List (Fin 8 × ByteArray))
    (hdistinct : (signed.map Prod.fst).Nodup) : signed.length ≤ 8 := by
  have hle := nodup_length_le_of_subset (signed.map Prod.fst) (List.finRange 8) hdistinct
    (fun x _ => List.mem_finRange x)
  simp only [List.length_map, List.length_finRange] at hle
  exact hle

/-- **Unique Single-Leaf Usage (`xmssMicro8_single_leaf_uniqueness`)**:
Because `(signed.map Prod.fst).Nodup`, whenever leaf `j` appears in `signed`, it was signed on at
most ONE message (`m' = mj`), guaranteeing that `xmssLeafTargets H secrets signed j` captures the
entire adversarial view of leaf `j` (`EUF-1-CMA` when used once, `EUF-0-CMA` when unused). -/
theorem xmssMicro8_single_leaf_uniqueness (signed : List (Fin 8 × ByteArray))
    (hdistinct : (signed.map Prod.fst).Nodup) (j : Fin 8) :
    (∀ idx' mj, signed.find? (fun p => decide (p.1 = j)) = some (idx', mj) →
      idx' = j ∧ ∀ m', (j, m') ∈ signed → m' = mj) ∧
    (signed.find? (fun p => decide (p.1 = j)) = none → ∀ m', (j, m') ∉ signed) := by
  refine ⟨?_, ?_⟩
  · intro idx' mj hfind
    have hdec : decide (idx' = j) = true :=
      List.find?_some (p := fun p : Fin 8 × ByteArray => decide (p.1 = j)) hfind
    have hidx : idx' = j := of_decide_eq_true hdec
    have hmem : (j, mj) ∈ signed := hidx ▸ List.mem_of_find?_eq_some hfind
    refine ⟨hidx, fun m' hm' => ?_⟩
    clear hfind hdec hidx
    induction signed with
    | nil => cases hmem
    | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hdistinct
      obtain ⟨hp_not_mem, hnd_rest⟩ := hdistinct
      simp only [List.mem_cons] at hmem hm'
      rcases hmem with rfl | hm_rest
      · rcases hm' with hpeq | hm'_rest
        · exact (Prod.mk.inj hpeq).2
        · exfalso
          exact hp_not_mem (List.mem_map.mpr ⟨(j, m'), hm'_rest, rfl⟩)
      · rcases hm' with rfl | hm'_rest
        · exfalso
          exact hp_not_mem (List.mem_map.mpr ⟨(j, mj), hm_rest, rfl⟩)
        · exact ih hnd_rest hm_rest hm'_rest
  · intro hnone m' hm'
    have hneg := List.find?_eq_none.mp hnone (j, m') hm'
    exact hneg (decide_eq_true rfl)

/-- **Negative Floor (`xmssMicro8_same_leaf_reuse_forges`)**:
In sharp contrast to distinct-leaf retries (`xmssMicro8_retry_security`), reusing the *same* leaf
`j : Fin 8` on two distinct digests `d1 ≠ d2` exposes `≥ 15` brand-new third digests forgeable
under `xmssMicroRoot` with **zero collisions and zero preimages**! -/
theorem xmssMicro8_same_leaf_reuse_forges (H : Crypto.HashFn) (secrets : Vector Hash 8) (j : Fin 8)
    (d1 d2 : Hash) (hne : d1 ≠ d2)
    (hs1 : d1.byteSum = Crypto.signSum) (hs2 : d2.byteSum = Crypto.signSum) :
    ∃ thirdDigests : List Hash,
      thirdDigests.Nodup ∧ 15 ≤ thirdDigests.length ∧
      ∀ d3 ∈ thirdDigests,
        d3 ≠ d1 ∧ d3 ≠ d2 ∧ d3.byteSum = Crypto.signSum ∧
        ∀ m3 : ByteArray, H m3 = d3 →
          verifyXmssMicro H (xmssMicroRoot H (xmssLeavesOfSecrets H secrets)) m3
            { leafIdx  := j
              wotsSig  := Crypto.twoSigForgeSig H
                (Crypto.sign H secrets[j.val] d1) d1
                (Crypto.sign H secrets[j.val] d2) d2 d3
              authPath := xmssMicroAuthPath H (xmssLeavesOfSecrets H secrets) j } = true := by
  obtain ⟨_, _, thirdDigests, hnd, hlen, hmem⟩ :=
    Crypto.twoSig_always_expands_forgeable_set d1 d2 hne hs1 hs2
  refine ⟨thirdDigests, hnd, hlen, fun d3 hd3 => ?_⟩
  obtain ⟨hne1, hne2, hsum3, hdom⟩ := hmem d3 hd3
  refine ⟨hne1, hne2, hsum3, fun m3 hm3 => ?_⟩
  have hv := Crypto.twoSig_forward_forge_valid H secrets[j.val] d1 d2 m3
    (hm3.symm ▸ hsum3) (fun i => hm3.symm ▸ hdom i)
  have hleaf : (xmssLeavesOfSecrets H secrets)[j.val] = Crypto.pubkey H secrets[j.val] := by
    simp [xmssLeavesOfSecrets]
  unfold verifyXmssMicro
  dsimp only
  have hopen : Crypto.openKey H
      (Crypto.twoSigForgeSig H (Crypto.sign H secrets[j.val] d1) d1
        (Crypto.sign H secrets[j.val] d2) d2 d3) d3 = Crypto.pubkey H secrets[j.val] := by
    simpa [Crypto.verifies, Crypto.verifiesDigest, hm3] using hv.2
  have hsumEq : (Crypto.signSum == Crypto.signSum) = true := rfl
  rw [hm3, hopen, ← hleaf, xmssMicroOpenRoot_authPath, hsum3, hsumEq,
      beq_self_eq_true (xmssMicroRoot H (xmssLeavesOfSecrets H secrets))]
  rfl

/-- Non-vacuity floor: `Collision H` is uninhabited for any injective oracle `H`. -/
theorem collision_not_free_of_injective {H : Crypto.HashFn} (hinj : Function.Injective H) :
    Collision H → False :=
  fun c => c.hne (hinj c.heq)

/-- Crash-safe durable epoch latch for 8-leaf `XMSS-micro` retries: advances `nextLeaf : Nat`
monotonically (`0..8`) before releasing any signature on leaf `nextLeaf`, ensuring every retry
within an epoch consumes a strictly distinct `Fin 8` leaf! -/
structure XmssWalletLatch where
  nextLeaf : Nat
  emitted  : List (Fin 8 × ByteArray)
  deriving DecidableEq

namespace XmssWalletLatch

def init : XmssWalletLatch := ⟨0, []⟩

def Inv (w : XmssWalletLatch) : Prop :=
  w.nextLeaf ≤ 8 ∧
  (w.emitted.map Prod.fst).Nodup ∧
  ∀ p ∈ w.emitted, p.1.val < w.nextLeaf

/-- Persist-before-release retry step: consumes leaf `w.nextLeaf` (`< 8`) and records
`(leaf, msg)` in `emitted` while advancing `nextLeaf := w.nextLeaf + 1`. -/
def latchRetry (w : XmssWalletLatch) (msg : ByteArray) : Option (XmssWalletLatch × Fin 8) :=
  if h : w.nextLeaf < 8 then
    let idx : Fin 8 := ⟨w.nextLeaf, h⟩
    some ({ nextLeaf := w.nextLeaf + 1, emitted := (idx, msg) :: w.emitted }, idx)
  else
    none

theorem init_inv : Inv init :=
  ⟨Nat.zero_le 8, List.nodup_nil, fun _ hm => nomatch hm⟩

/-- Every persisted retry preserves `Inv`, guaranteeing pairwise-distinct `Fin 8` leaf indices
across all up to 8 retries (`(w'.emitted.map Prod.fst).Nodup`)! -/
theorem latchRetry_preserves_inv {w w' : XmssWalletLatch} {msg : ByteArray} {idx : Fin 8}
    (hinv : Inv w) (hstep : latchRetry w msg = some (w', idx)) : Inv w' := by
  unfold latchRetry at hstep
  split at hstep
  · rename_i hlt
    injection hstep with hp
    injection hp with hw _
    subst hw
    obtain ⟨_, hnd, hlt_prev⟩ := hinv
    refine ⟨by dsimp only; omega, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_eq⟩
      have hplt := hlt_prev p hp_mem
      have hval : p.1.val = w.nextLeaf := congrArg Fin.val hp_eq
      omega
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hold
      · exact Nat.lt_succ_self w.nextLeaf
      · exact Nat.lt_trans (hlt_prev p hold) (Nat.lt_succ_self w.nextLeaf)
  · cases hstep

end XmssWalletLatch

/-! ## §3. Segregated `RollupTx`, Binary-Merkle `witnessRoot`, & Constructive Witness Binding -/

/-- Permanent archival byte cap per block (`16,384` B/block, matching `Ledger.blockSizeMax`). -/
abbrev rollupBlockSizeMax : Nat := Ledger.blockSizeMax

/-- Active segregated witness byte cap per block (`512 KiB = 524,288` B/block). -/
abbrev rollupWitnessMax : Nat := 524288

/-- Execution target of a `RollupTx` (`SpecMode::Rollup` byte-for-byte wire parity):
- `.code body`: inline NanoBend UTF-8 source (`[0x00] ++ u64LE(len) ++ body`),
- `.directCall fnIdx`: direct call to an existing Book entry (`[0x01] ++ u32LE(fnIdx)`). -/
inductive RollupTarget where
  | code (body : ByteArray)
  | directCall (fnIdx : UInt32)
  deriving DecidableEq

/-- Domain-separated preimage for `targetHash`. -/
def targetHashPreimage : RollupTarget → ByteArray
  | .code body => ⟨#[0x00]⟩ ++ u64ToBytesLE (UInt64.ofNat body.size) ++ body
  | .directCall fnIdx => ⟨#[0x01]⟩ ++ u32ToBytesLE fnIdx

/-- Target commitment `H(targetHashPreimage t)`. -/
def targetHash (H : Crypto.HashFn) (t : RollupTarget) : Hash :=
  H (targetHashPreimage t)

/-- Raw SHA3-256 commitment to segregated proof witness bytes (`witness_hash = H(tx.witness)`). -/
def witnessHashOf (H : Crypto.HashFn) (witnessBytes : ByteArray) : Hash :=
  H witnessBytes

/-- Raw SHA3-256 commitment to permanent binary calldata bytes (`calldata_hash = H(tx.calldata)`). -/
def calldataHashOf (H : Crypto.HashFn) (calldataBytes : ByteArray) : Hash :=
  H calldataBytes

/-- Segregated-witness `SpecMode::Rollup` transaction:
- Permanent fields (`fromAddr`, `nextKey`, `fees`, `work`, `size`, `salt`, `target`, `calldata`
  `≤ 16,384` B, `witnessHash`, `witnessLen`, `auth`) are retained forever;
- Segregated `witness : Option ByteArray` holds `some bytes` (`≤ 512 KiB`) at execution time and
  `none` after archival pruning on finalized blocks, while `witnessHash` stays permanently! -/
structure RollupTx where
  fromAddr    : Hash
  nextKey     : Hash
  fees        : UInt64
  work        : UInt64
  size        : UInt64
  salt        : UInt64
  target      : RollupTarget
  calldata    : ByteArray
  witnessHash : Hash
  witnessLen  : UInt64
  auth        : XmssMicroSig
  witness     : Option ByteArray
  deriving DecidableEq

namespace RollupTx

/-- Archival witness pruning: drops raw witness bytes (`witness := none`) while preserving every
permanent field including `calldata`, `witnessHash`, `witnessLen`, and `auth`. -/
def pruneWitness (tx : RollupTx) : RollupTx :=
  { tx with witness := none }

/-- Consistency invariant at execution time: any attached `some w` matches `tx.witnessHash` and
`tx.witnessLen`. -/
def witnessConsistent (H : Crypto.HashFn) (tx : RollupTx) : Prop :=
  ∀ w, tx.witness = some w → witnessHashOf H w = tx.witnessHash ∧ w.size = tx.witnessLen.toNat

/-- Active segregated witness byte count (`w.size` when unpruned, `0` once pruned). -/
def activeWitnessSize (tx : RollupTx) : Nat :=
  match tx.witness with
  | some w => w.size
  | none => 0

/-- Serialize `XmssMicroSig` (`1 + 1024 + 96 = 1121` bytes: `leafIdx | wotsSig | authPath`). -/
def encodeAuth (auth : XmssMicroSig) : ByteArray :=
  ⟨#[auth.leafIdx.val.toUInt8]⟩ ++ auth.wotsSig.toBytes ++
    auth.authPath[0].bytes ++ auth.authPath[1].bytes ++ auth.authPath[2].bytes

theorem encodeAuth_size (auth : XmssMicroSig) : (encodeAuth auth).size = 1121 := by
  have h1 : (⟨#[auth.leafIdx.val.toUInt8]⟩ : ByteArray).size = 1 := rfl
  simp only [encodeAuth, ByteArray.size_append, h1, Crypto.Signature.toBytes_size,
    auth.authPath[0].size_eq, auth.authPath[1].size_eq, auth.authPath[2].size_eq]

/-- Canonical serialization of permanent `RollupTx` fields (including `calldata`, `witnessLen`
(8B LE) before `witnessHash` (32B), and `auth`, and strictly excluding the 1-byte
`RollupEnvelope` discriminant tag and raw `witness : Option ByteArray`), matching
`wire.rs::RollupTx::push_permanent` byte-for-byte. -/
def permanentBytes (tx : RollupTx) : ByteArray :=
  let b := Hash.put (Hash.put ByteArray.empty tx.fromAddr) tx.nextKey
  let b := putU64LE (putU64LE (putU64LE (putU64LE b tx.fees) tx.work) tx.size) tx.salt
  let b := b ++ targetHashPreimage tx.target
  let b := putU64LE b (UInt64.ofNat tx.calldata.size) ++ tx.calldata
  let b := Hash.put (putU64LE b tx.witnessLen) tx.witnessHash
  b ++ encodeAuth tx.auth

/-- Permanent archival byte size of `tx` (excluding the 1-byte `RollupEnvelope` discriminant;
invariant under `pruneWitness`). -/
def permanentSize (tx : RollupTx) : Nat :=
  tx.permanentBytes.size

theorem permanentSize_eq (tx : RollupTx) :
    tx.permanentSize = 1265 + (targetHashPreimage tx.target).size + tx.calldata.size := by
  have he : ByteArray.empty.size = 0 := rfl
  simp only [permanentSize, permanentBytes, ByteArray.size_append, Hash.put_size,
    putU64LE_size, encodeAuth_size, he]
  omega

/-- Total stored bytes of `tx` (`permanentSize + activeWitnessSize`). -/
def storedBytes (tx : RollupTx) : Nat :=
  tx.permanentSize + tx.activeWitnessSize

@[simp] theorem pruneWitness_permanentBytes (tx : RollupTx) :
    tx.pruneWitness.permanentBytes = tx.permanentBytes := rfl

@[simp] theorem pruneWitness_permanentSize (tx : RollupTx) :
    tx.pruneWitness.permanentSize = tx.permanentSize := rfl

@[simp] theorem pruneWitness_witnessHash (tx : RollupTx) :
    tx.pruneWitness.witnessHash = tx.witnessHash := rfl

@[simp] theorem pruneWitness_activeWitnessSize (tx : RollupTx) :
    tx.pruneWitness.activeWitnessSize = 0 := rfl

@[simp] theorem pruneWitness_storedBytes (tx : RollupTx) :
    tx.pruneWitness.storedBytes = tx.permanentSize := by
  simp [storedBytes]

end RollupTx

/-- 160-byte inner transaction commitment:
`fromAddr (32) ++ nextKey (32) ++ targetHash (32) ++ calldataHash (32) ++ witnessHash (32)`. -/
def rollupTxInnerPreimage (H : Crypto.HashFn) (tx : RollupTx) : ByteArray :=
  tx.fromAddr.bytes ++ tx.nextKey.bytes ++ (targetHash H tx.target).bytes ++
    (calldataHashOf H tx.calldata).bytes ++ tx.witnessHash.bytes

theorem rollupTxInnerPreimage_size (H : Crypto.HashFn) (tx : RollupTx) :
    (rollupTxInnerPreimage H tx).size = 160 := by
  simp [rollupTxInnerPreimage, ByteArray.size_append, tx.fromAddr.size_eq, tx.nextKey.size_eq,
    (targetHash H tx.target).size_eq, (calldataHashOf H tx.calldata).size_eq,
    tx.witnessHash.size_eq]

/-- 82-byte network-bound `SpecMode::Rollup` sighash preimage (fits in 1 single SHA3-256 block
`< 136`, and strictly length-disjoint from 64B `sponsorPreimage` and `≥ 120`B V1 `txPreimage`!):
`[0x52, 0x54] ++ start (8 LE) ++ level (8 LE) ++ H(inner) (32) ++ fees (8 LE) ++ work (8 LE) ++ size (8 LE) ++ salt (8 LE)`. -/
def rollupTxSighashPreimage (H : Crypto.HashFn) (start level : UInt64) (tx : RollupTx) :
    ByteArray :=
  let inner := H (rollupTxInnerPreimage H tx)
  ⟨#[0x52, 0x54]⟩ ++ u64ToBytesLE start ++ u64ToBytesLE level ++ inner.bytes ++
    u64ToBytesLE tx.fees ++ u64ToBytesLE tx.work ++ u64ToBytesLE tx.size ++ u64ToBytesLE tx.salt

/-- Network-bound `RollupTx` sighash signed under the sender's 8-leaf `XMSS-micro` root. -/
def rollupTxSighash (H : Crypto.HashFn) (start level : UInt64) (tx : RollupTx) : Hash :=
  H (rollupTxSighashPreimage H start level tx)

theorem rollupTxSighashPreimage_size (H : Crypto.HashFn) (start level : UInt64) (tx : RollupTx) :
    (rollupTxSighashPreimage H start level tx).size = 82 ∧ 82 < Crypto.sha3Rate := by
  refine ⟨?_, by decide⟩
  have ht : (⟨#[0x52, 0x54]⟩ : ByteArray).size = 2 := rfl
  simp [rollupTxSighashPreimage, ByteArray.size_append, ht, u64ToBytesLE_size,
    (H (rollupTxInnerPreimage H tx)).size_eq]

/-- `rollupTxSighashPreimage` (`82` B) is structurally disjoint from V1 `txPreimage` (`≥ 120` B)
and `FeeBump` `sponsorPreimage` (`64` B) across all inputs. -/
theorem rollupTxSighashPreimage_disjoint (H : Crypto.HashFn) (start level : UInt64)
    (rtx : RollupTx) (v1tx : Ledger.Tx) (fb : Ledger.FeeBump) :
    rollupTxSighashPreimage H start level rtx ≠ Ledger.txPreimage start level v1tx ∧
    rollupTxSighashPreimage H start level rtx ≠ Ledger.sponsorPreimage start level fb := by
  have hr := (rollupTxSighashPreimage_size H start level rtx).1
  have hv := Ledger.txPreimage_size start level v1tx
  have hs := (Ledger.sponsorPreimage_disjoint_from_txPreimage start level fb v1tx).1
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · have := congrArg ByteArray.size heq; omega
  · have := congrArg ByteArray.size heq; omega

@[simp] theorem rollupTxSighash_pruneWitness (H : Crypto.HashFn) (start level : UInt64)
    (tx : RollupTx) :
    rollupTxSighash H start level tx.pruneWitness = rollupTxSighash H start level tx := rfl

/-- Detached `SpecMode::Rollup` fee-sponsor wrapper (`RollupEnvelope::Sponsored`, matching
`Sponsor.lean:202-220` with `rollupTxSighash` in place of V1 `txHash` and `XmssMicroSig` auth). -/
structure RollupFeeBump where
  tx             : RollupTx
  sponsorAddr    : Hash
  sponsorNextKey : Hash
  extraFee       : UInt64
  sponsorSalt    : UInt64
  sponsorAuth    : XmssMicroSig
  deriving DecidableEq

/-- 96-byte inner commitment `txSighash (32) ++ sponsorAddr (32) ++ sponsorNextKey (32)`. -/
def rollupSponsorInnerPreimage (H : Crypto.HashFn) (start level : UInt64)
    (fb : RollupFeeBump) : ByteArray :=
  (rollupTxSighash H start level fb.tx).bytes ++ fb.sponsorAddr.bytes ++ fb.sponsorNextKey.bytes

/-- 64-byte single-block sponsor sighash preimage
`start (8 LE) ++ level (8 LE) ++ H(inner) (32) ++ extraFee (8 LE) ++ sponsorSalt (8 LE)`. -/
def rollupSponsorPreimage (H : Crypto.HashFn) (start level : UInt64)
    (fb : RollupFeeBump) : ByteArray :=
  let inner := H (rollupSponsorInnerPreimage H start level fb)
  u64ToBytesLE start ++ u64ToBytesLE level ++ inner.bytes ++
    u64ToBytesLE fb.extraFee ++ u64ToBytesLE fb.sponsorSalt

theorem rollupSponsorPreimage_size_and_disjoint (H : Crypto.HashFn) (start level : UInt64)
    (fb : RollupFeeBump) (rtx : RollupTx) :
    (rollupSponsorInnerPreimage H start level fb).size = 96 ∧
    (rollupSponsorPreimage H start level fb).size = 64 ∧
    64 < Crypto.sha3Rate ∧
    rollupSponsorPreimage H start level fb ≠ rollupTxSighashPreimage H start level rtx := by
  have hi : (rollupSponsorInnerPreimage H start level fb).size = 96 := by
    simp [rollupSponsorInnerPreimage, ByteArray.size_append,
      (rollupTxSighash H start level fb.tx).size_eq, fb.sponsorAddr.size_eq,
      fb.sponsorNextKey.size_eq]
  have hs : (rollupSponsorPreimage H start level fb).size = 64 := by
    simp [rollupSponsorPreimage, ByteArray.size_append, u64ToBytesLE_size,
      (H (rollupSponsorInnerPreimage H start level fb)).size_eq]
  have hr := (rollupTxSighashPreimage_size H start level rtx).1
  refine ⟨hi, hs, by decide, fun heq => ?_⟩
  have := congrArg ByteArray.size heq
  omega

@[simp] theorem rollupSponsorPreimage_pruneWitness (H : Crypto.HashFn) (start level : UInt64)
    (fb : RollupFeeBump) :
    rollupSponsorPreimage H start level { fb with tx := fb.tx.pruneWitness } =
      rollupSponsorPreimage H start level fb := rfl

namespace RollupFeeBump

@[inline] abbrev inner (fb : RollupFeeBump) : RollupTx := fb.tx
@[inline] abbrev sponsor (fb : RollupFeeBump) : Hash := fb.sponsorAddr
@[inline] abbrev sponsorNext (fb : RollupFeeBump) : Hash := fb.sponsorNextKey

/-- Archival witness pruning inside a detached sponsor wrapper (`fb.tx.pruneWitness`). -/
def pruneWitness (fb : RollupFeeBump) : RollupFeeBump :=
  { fb with tx := fb.tx.pruneWitness }

/-- 1,201-byte detached sponsor trailer (`wire.rs::RollupEnvelope::push_permanent`):
`sponsorAddr (32) ++ sponsorNextKey (32) ++ u64LE(extraFee) (8) ++ u64LE(sponsorSalt) (8) ++ encodeAuth(sponsorAuth) (1121)`. -/
def sponsorTrailer (fb : RollupFeeBump) : ByteArray :=
  let b := Hash.put (Hash.put ByteArray.empty fb.sponsorAddr) fb.sponsorNextKey
  let b := putU64LE (putU64LE b fb.extraFee) fb.sponsorSalt
  b ++ RollupTx.encodeAuth fb.sponsorAuth

theorem sponsorTrailer_size (fb : RollupFeeBump) : fb.sponsorTrailer.size = 1201 := by
  have he : ByteArray.empty.size = 0 := rfl
  simp only [sponsorTrailer, ByteArray.size_append, Hash.put_size, putU64LE_size,
    RollupTx.encodeAuth_size, he]

@[simp] theorem pruneWitness_sponsorTrailer (fb : RollupFeeBump) :
    fb.pruneWitness.sponsorTrailer = fb.sponsorTrailer := rfl

end RollupFeeBump

/-- Fixed permanent wire bytes of `RollupEnvelope.direct` before `target` and `calldata`
(`tag(1) + 1,265 = 1,266`, matching `wire.rs::ROLLUP_TX_BASE_BYTES`). -/
abbrev rollupTxBaseBytes : Nat := 1266

/-- Permanent wire overhead added by `RollupEnvelope.sponsored` (`32 + 32 + 8 + 8 + 1121 = 1,201`,
matching `wire.rs::ROLLUP_SPONSOR_OVERHEAD_BYTES`). -/
abbrev rollupSponsorOverheadBytes : Nat := 1201

/-- `SpecMode::Rollup` block transaction envelope (`wire.rs::RollupEnvelope` byte-for-byte parity):
- `.direct tx`: `0x00` discriminant tag followed by `tx.permanentBytes`;
- `.sponsored fb`: `0x01` discriminant tag followed by `fb.tx.permanentBytes` and the `1,201`-byte
  detached sponsor trailer `fb.sponsorTrailer`. -/
inductive RollupEnvelope where
  | direct (tx : RollupTx)
  | sponsored (fb : RollupFeeBump)
  deriving DecidableEq

namespace RollupEnvelope

/-- Underlying `RollupTx` carried by the envelope (`wire.rs::RollupEnvelope::tx`). -/
@[inline] def tx : RollupEnvelope → RollupTx
  | .direct tx => tx
  | .sponsored fb => fb.tx

/-- Segregated witness commitment of the envelope (`e.tx.witnessHash`). -/
@[inline] def witnessHash (e : RollupEnvelope) : Hash :=
  e.tx.witnessHash

/-- Archival witness pruning on an envelope (`witness := none`). -/
def pruneWitness : RollupEnvelope → RollupEnvelope
  | .direct tx => .direct tx.pruneWitness
  | .sponsored fb => .sponsored fb.pruneWitness

/-- Canonical permanent wire encoding of a `RollupEnvelope` (matching
`wire.rs::RollupEnvelope::push_permanent` byte-for-byte, strictly excluding raw `witness`). -/
def permanentBytes : RollupEnvelope → ByteArray
  | .direct tx => ⟨#[0x00]⟩ ++ tx.permanentBytes
  | .sponsored fb => ⟨#[0x01]⟩ ++ fb.tx.permanentBytes ++ fb.sponsorTrailer

/-- Permanent wire byte count of an envelope (`wire.rs::RollupEnvelope::permanent_wire_bytes`). -/
def permanentSize (e : RollupEnvelope) : Nat :=
  e.permanentBytes.size

/-- Block size budget consumed by an envelope (`wire.rs::RollupEnvelope::budget_size`:
`tx.size` for `.direct`, `tx.size + 1,201` for `.sponsored`). -/
def budgetSize : RollupEnvelope → Nat
  | .direct tx => tx.size.toNat
  | .sponsored fb => fb.tx.size.toNat + rollupSponsorOverheadBytes

/-- Active segregated witness byte count of an envelope (`0` once pruned). -/
def activeWitnessSize (e : RollupEnvelope) : Nat :=
  e.tx.activeWitnessSize

/-- Total stored bytes of an envelope (`permanentSize + activeWitnessSize`). -/
def storedBytes (e : RollupEnvelope) : Nat :=
  e.permanentSize + e.activeWitnessSize

theorem direct_permanentSize (tx : RollupTx) :
    (RollupEnvelope.direct tx).permanentSize =
      rollupTxBaseBytes + (targetHashPreimage tx.target).size + tx.calldata.size := by
  have htag : (⟨#[0x00]⟩ : ByteArray).size = 1 := rfl
  have htx := tx.permanentSize_eq
  simp only [permanentSize, permanentBytes, ByteArray.size_append, htag, rollupTxBaseBytes]
  unfold RollupTx.permanentSize at htx
  omega

theorem sponsored_permanentSize (fb : RollupFeeBump) :
    (RollupEnvelope.sponsored fb).permanentSize =
      (RollupEnvelope.direct fb.tx).permanentSize + rollupSponsorOverheadBytes := by
  have h0 : (⟨#[0x00]⟩ : ByteArray).size = 1 := rfl
  have h1 : (⟨#[0x01]⟩ : ByteArray).size = 1 := rfl
  have htr := fb.sponsorTrailer_size
  simp only [permanentSize, permanentBytes, ByteArray.size_append, h0, h1, htr,
    rollupSponsorOverheadBytes]

@[simp] theorem pruneWitness_tx (e : RollupEnvelope) :
    e.pruneWitness.tx = e.tx.pruneWitness := by
  cases e <;> rfl

@[simp] theorem pruneWitness_witnessHash (e : RollupEnvelope) :
    e.pruneWitness.witnessHash = e.witnessHash := by
  cases e <;> rfl

@[simp] theorem pruneWitness_permanentBytes (e : RollupEnvelope) :
    e.pruneWitness.permanentBytes = e.permanentBytes := by
  cases e <;> rfl

@[simp] theorem pruneWitness_permanentSize (e : RollupEnvelope) :
    e.pruneWitness.permanentSize = e.permanentSize := by
  cases e <;> rfl

@[simp] theorem pruneWitness_budgetSize (e : RollupEnvelope) :
    e.pruneWitness.budgetSize = e.budgetSize := by
  cases e <;> rfl

@[simp] theorem pruneWitness_activeWitnessSize (e : RollupEnvelope) :
    e.pruneWitness.activeWitnessSize = 0 := by
  cases e <;> rfl

@[simp] theorem pruneWitness_storedBytes (e : RollupEnvelope) :
    e.pruneWitness.storedBytes = e.permanentSize := by
  simp [storedBytes]

end RollupEnvelope

private theorem rollupTxInnerPreimage_witnessHash_inj (H : Crypto.HashFn)
    {tx1 tx2 : RollupTx}
    (h : rollupTxInnerPreimage H tx1 = rollupTxInnerPreimage H tx2) :
    tx1.witnessHash = tx2.witnessHash := by
  unfold rollupTxInnerPreimage at h
  have hpre :
      (tx1.fromAddr.bytes ++ tx1.nextKey.bytes ++ (targetHash H tx1.target).bytes ++
        (calldataHashOf H tx1.calldata).bytes).size =
      (tx2.fromAddr.bytes ++ tx2.nextKey.bytes ++ (targetHash H tx2.target).bytes ++
        (calldataHashOf H tx2.calldata).bytes).size := by
    simp [ByteArray.size_append, tx1.fromAddr.size_eq, tx2.fromAddr.size_eq,
      tx1.nextKey.size_eq, tx2.nextKey.size_eq,
      (targetHash H tx1.target).size_eq, (targetHash H tx2.target).size_eq,
      (calldataHashOf H tx1.calldata).size_eq, (calldataHashOf H tx2.calldata).size_eq]
  exact Hash.ext (byteArray_append_inj hpre h).2

private theorem rollupTxSighashPreimage_inner_inj (H : Crypto.HashFn)
    {start level : UInt64} {tx1 tx2 : RollupTx}
    (h : rollupTxSighashPreimage H start level tx1 = rollupTxSighashPreimage H start level tx2) :
    H (rollupTxInnerPreimage H tx1) = H (rollupTxInnerPreimage H tx2) := by
  unfold rollupTxSighashPreimage at h
  have hpost_sz :
      (u64ToBytesLE tx1.fees ++ u64ToBytesLE tx1.work ++ u64ToBytesLE tx1.size ++
        u64ToBytesLE tx1.salt).size =
      (u64ToBytesLE tx2.fees ++ u64ToBytesLE tx2.work ++ u64ToBytesLE tx2.size ++
        u64ToBytesLE tx2.salt).size := by
    simp [ByteArray.size_append, u64ToBytesLE_size]
  have hpre_sz :
      (⟨#[0x52, 0x54]⟩ ++ u64ToBytesLE start ++ u64ToBytesLE level ++
        (H (rollupTxInnerPreimage H tx1)).bytes).size =
      (⟨#[0x52, 0x54]⟩ ++ u64ToBytesLE start ++ u64ToBytesLE level ++
        (H (rollupTxInnerPreimage H tx2)).bytes).size := by
    simp [ByteArray.size_append, u64ToBytesLE_size,
      (H (rollupTxInnerPreimage H tx1)).size_eq, (H (rollupTxInnerPreimage H tx2)).size_eq]
  have hreassoc :
      (⟨#[0x52, 0x54]⟩ ++ u64ToBytesLE start ++ u64ToBytesLE level ++
        (H (rollupTxInnerPreimage H tx1)).bytes) ++
        (u64ToBytesLE tx1.fees ++ u64ToBytesLE tx1.work ++ u64ToBytesLE tx1.size ++
          u64ToBytesLE tx1.salt) =
      (⟨#[0x52, 0x54]⟩ ++ u64ToBytesLE start ++ u64ToBytesLE level ++
        (H (rollupTxInnerPreimage H tx2)).bytes) ++
        (u64ToBytesLE tx2.fees ++ u64ToBytesLE tx2.work ++ u64ToBytesLE tx2.size ++
          u64ToBytesLE tx2.salt) := by
    simpa [ByteArray.append_assoc] using h
  obtain ⟨hfront, _⟩ := byteArray_append_inj hpre_sz hreassoc
  obtain ⟨_, hinner⟩ := byteArray_append_inj rfl hfront
  exact Hash.ext hinner

/-- **Constructive `txSighash` Witness-Binding Extractor (`witness_binding_sighash_extractor`,
`Type`, `[propext, Quot.sound]`, `0 Classical.choice`)**:
Substituting `witness' ≠ witness` under the same `rollupTxSighash` constructively extracts an
explicit `Collision H` (either `H witness' = H witness`, a 160B inner-preimage collision, or an
82B sighash-preimage collision)! -/
def witness_binding_sighash_extractor (H : Crypto.HashFn) (start level : UInt64)
    (tx1 tx2 : RollupTx) (w1 w2 : ByteArray)
    (hw1 : tx1.witnessHash = witnessHashOf H w1)
    (hw2 : tx2.witnessHash = witnessHashOf H w2)
    (hne : w1 ≠ w2)
    (hsig : rollupTxSighash H start level tx1 = rollupTxSighash H start level tx2) :
    Collision H :=
  if hwh : tx1.witnessHash = tx2.witnessHash then
    ⟨w1, w2, hne, hw1.symm.trans (hwh.trans hw2)⟩
  else if hinner : H (rollupTxInnerPreimage H tx1) = H (rollupTxInnerPreimage H tx2) then
    ⟨rollupTxInnerPreimage H tx1, rollupTxInnerPreimage H tx2,
      fun hp => hwh (rollupTxInnerPreimage_witnessHash_inj H hp), hinner⟩
  else
    ⟨rollupTxSighashPreimage H start level tx1, rollupTxSighashPreimage H start level tx2,
      fun hp => hinner (rollupTxSighashPreimage_inner_inj H hp), hsig⟩

/-! ### Exact Binary-Merkle `witnessRoot` (`SpecMode::Rollup` Wire Parity) & Collision Extractor -/

/-- 2-byte empty-list `witnessRoot` tag `[0x57, 0x00]`. -/
def witnessEmptyPreimage : ByteArray := ⟨#[0x57, 0x00]⟩

/-- 2-byte padding-leaf preimage `[0x57, 0x50]` (`"WP"`). -/
def witnessPadPreimage : ByteArray := ⟨#[0x57, 0x50]⟩

/-- 42-byte real leaf preimage `[0x57, 0x4C] ++ u64LE(idx) ++ wh` (`"WL"`). -/
def witnessLeafPreimage (idx : UInt64) (wh : Hash) : ByteArray :=
  ⟨#[0x57, 0x4C]⟩ ++ u64ToBytesLE idx ++ wh.bytes

/-- 66-byte internal node preimage `[0x57, 0x4E] ++ L ++ R` (`"WN"`). -/
def witnessNodePreimage (l r : Hash) : ByteArray :=
  ⟨#[0x57, 0x4E]⟩ ++ l.bytes ++ r.bytes

theorem witnessEmptyPreimage_size : witnessEmptyPreimage.size = 2 := rfl
theorem witnessPadPreimage_size : witnessPadPreimage.size = 2 := rfl

theorem witnessLeafPreimage_size (idx : UInt64) (wh : Hash) :
    (witnessLeafPreimage idx wh).size = 42 := by
  have ht : (⟨#[0x57, 0x4C]⟩ : ByteArray).size = 2 := rfl
  simp [witnessLeafPreimage, ByteArray.size_append, ht, u64ToBytesLE_size, wh.size_eq]

theorem witnessNodePreimage_size (l r : Hash) :
    (witnessNodePreimage l r).size = 66 := by
  have ht : (⟨#[0x57, 0x4E]⟩ : ByteArray).size = 2 := rfl
  simp [witnessNodePreimage, ByteArray.size_append, ht, l.size_eq, r.size_eq]

theorem witnessLeafPreimage_inj {i1 i2 : UInt64} {h1 h2 : Hash}
    (heq : witnessLeafPreimage i1 h1 = witnessLeafPreimage i2 h2) : i1 = i2 ∧ h1 = h2 := by
  unfold witnessLeafPreimage at heq
  have hpre : (⟨#[0x57, 0x4C]⟩ ++ u64ToBytesLE i1).size = (⟨#[0x57, 0x4C]⟩ ++ u64ToBytesLE i2).size := by
    simp [ByteArray.size_append, u64ToBytesLE_size]
  obtain ⟨hl, hr⟩ := byteArray_append_inj hpre heq
  obtain ⟨_, hi⟩ := byteArray_append_inj rfl hl
  exact ⟨u64ToBytesLE_inj_p hi, Hash.ext hr⟩

theorem witnessNodePreimage_inj {l1 r1 l2 r2 : Hash}
    (heq : witnessNodePreimage l1 r1 = witnessNodePreimage l2 r2) : l1 = l2 ∧ r1 = r2 := by
  unfold witnessNodePreimage at heq
  have hpre : (⟨#[0x57, 0x4E]⟩ ++ l1.bytes).size = (⟨#[0x57, 0x4E]⟩ ++ l2.bytes).size := by
    simp [ByteArray.size_append, l1.size_eq, l2.size_eq]
  obtain ⟨hl, hr⟩ := byteArray_append_inj hpre heq
  obtain ⟨_, hl'⟩ := byteArray_append_inj rfl hl
  exact ⟨Hash.ext hl', Hash.ext hr⟩

/-- Least exponent `d` with `n ≤ 2^d` (bounded by `n` steps, total without `Classical.choice`). -/
private def ceilLog2Aux : Nat → Nat → Nat → Nat
  | 0, _, d => d
  | fuel + 1, n, d => if n ≤ 2 ^ d then d else ceilLog2Aux fuel n (d + 1)

/-- Depth `d = ⌈log₂ n⌉` of the padded binary Merkle tree for `n` witnesses (`2^d = nextPow2 n`). -/
def witnessTreeDepth (n : Nat) : Nat :=
  ceilLog2Aux n n 0

private theorem ceilLog2Aux_ge : ∀ (fuel n d : Nat), n ≤ 2 ^ (d + fuel) →
    n ≤ 2 ^ (ceilLog2Aux fuel n d)
  | 0, n, d, h => by simpa [ceilLog2Aux] using h
  | fuel + 1, n, d, h => by
    unfold ceilLog2Aux
    by_cases hle : n ≤ 2 ^ d
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      have h' : n ≤ 2 ^ (d + 1 + fuel) := by
        have : d + 1 + fuel = d + (fuel + 1) := by omega
        rw [this]; exact h
      exact ceilLog2Aux_ge fuel n (d + 1) h'

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_le_two_pow n
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem witnessTreeDepth_pow_ge (n : Nat) : n ≤ 2 ^ witnessTreeDepth n :=
  ceilLog2Aux_ge n n 0 (by simpa using nat_le_two_pow n)

/-- Leaf preimage at slot `i` of a `witnessRoot` tree over `hs`: real 42B leaf if `i < hs.length`,
otherwise 2B `witnessPadPreimage`! -/
def witnessSlotPreimage (hs : List Hash) (i : Nat) : ByteArray :=
  match hs[i]? with
  | some h => witnessLeafPreimage (UInt64.ofNat i) h
  | none => witnessPadPreimage

/-- Exact recursive binary Merkle tree of depth `d` anchored at slot offset `off` over `hs`:
- Depth `0`: hashes slot `off` (`42B` real leaf if `off < hs.length`, `2B` pad leaf otherwise);
- Depth `d + 1`: hashes internal node `[0x57, 0x4E] ++ left ++ right` (66B) over the two
  half-ranges `[off, off + 2^d)` and `[off + 2^d, off + 2^(d+1))`. -/
def witnessSubtreeRoot (H : Crypto.HashFn) (hs : List Hash) : Nat → Nat → Hash
  | 0, off => H (witnessSlotPreimage hs off)
  | d + 1, off =>
    let l := witnessSubtreeRoot H hs d off
    let r := witnessSubtreeRoot H hs d (off + 2 ^ d)
    H (witnessNodePreimage l r)

/-- Exact binary-Merkle `witnessRoot` matching `kindliad-node` (`wire.rs`) byte-for-byte:
- `[] ↦ H([0x57, 0x00])` (2B);
- non-empty `hs` (`n ≥ 1`) ↦ depth-`⌈log₂ n⌉` padded binary Merkle root with 42B leaves
  `[0x57, 0x4C] || u64LE(i) || h_i`, 2B pad leaves `[0x57, 0x50]`, and 66B internal nodes
  `[0x57, 0x4E] || L || R`. -/
def witnessRoot (H : Crypto.HashFn) (hs : List Hash) : Hash :=
  match hs with
  | [] => H witnessEmptyPreimage
  | _ :: _ => witnessSubtreeRoot H hs (witnessTreeDepth hs.length) 0

/-- Constructive extractor along leftmost branch when two subtrees have strictly different depths
(`d1 ≠ d2`) yet equal hashes (`0 Classical.choice`). -/
private def extractDepthMismatchCollision (H : Crypto.HashFn) (hs1 hs2 : List Hash) :
    (d1 d2 off1 off2 : Nat) → d1 ≠ d2 →
    witnessSubtreeRoot H hs1 d1 off1 = witnessSubtreeRoot H hs2 d2 off2 →
    Collision H
  | 0, 0, _, _, hne, _ => False.elim (hne rfl)
  | 0, d2 + 1, off1, off2, _, heq =>
    let l2 := witnessSubtreeRoot H hs2 d2 off2
    let r2 := witnessSubtreeRoot H hs2 d2 (off2 + 2 ^ d2)
    have hsz : witnessSlotPreimage hs1 off1 ≠ witnessNodePreimage l2 r2 := by
      intro hp
      have hs := congrArg ByteArray.size hp
      rw [witnessNodePreimage_size] at hs
      unfold witnessSlotPreimage at hs
      cases hget : hs1[off1]? with
      | none =>
        rw [hget] at hs; simp [witnessPadPreimage_size] at hs
      | some w =>
        rw [hget] at hs; simp [witnessLeafPreimage_size] at hs
    ⟨witnessSlotPreimage hs1 off1, witnessNodePreimage l2 r2, hsz, heq⟩
  | d1 + 1, 0, off1, off2, _, heq =>
    let l1 := witnessSubtreeRoot H hs1 d1 off1
    let r1 := witnessSubtreeRoot H hs1 d1 (off1 + 2 ^ d1)
    have hsz : witnessNodePreimage l1 r1 ≠ witnessSlotPreimage hs2 off2 := by
      intro hp
      have hs := congrArg ByteArray.size hp
      rw [witnessNodePreimage_size] at hs
      unfold witnessSlotPreimage at hs
      cases hget : hs2[off2]? with
      | none =>
        rw [hget] at hs; simp [witnessPadPreimage_size] at hs
      | some w =>
        rw [hget] at hs; simp [witnessLeafPreimage_size] at hs
    ⟨witnessNodePreimage l1 r1, witnessSlotPreimage hs2 off2, hsz, heq⟩
  | d1 + 1, d2 + 1, off1, off2, hne, heq =>
    let l1 := witnessSubtreeRoot H hs1 d1 off1
    let r1 := witnessSubtreeRoot H hs1 d1 (off1 + 2 ^ d1)
    let l2 := witnessSubtreeRoot H hs2 d2 off2
    let r2 := witnessSubtreeRoot H hs2 d2 (off2 + 2 ^ d2)
    if hpair : (l1, r1) ≠ (l2, r2) then
      ⟨witnessNodePreimage l1 r1, witnessNodePreimage l2 r2,
        fun hp => hpair (by obtain ⟨hl, hr⟩ := witnessNodePreimage_inj hp; exact Prod.ext hl hr),
        heq⟩
    else
      have hlEq : l1 = l2 := (Prod.mk.inj (Decidable.of_not_not hpair)).1
      extractDepthMismatchCollision H hs1 hs2 d1 d2 off1 off2 (by omega) hlEq

/-- Constructive extractor descending an equal-depth `d` Merkle tree toward a differing leaf slot
`idx` (`off ≤ idx < off + 2^d`, `0 Classical.choice`). -/
private def extractSlotCollision (H : Crypto.HashFn) (hs1 hs2 : List Hash) :
    (d off idx : Nat) →
    off ≤ idx → idx < off + 2 ^ d →
    witnessSlotPreimage hs1 idx ≠ witnessSlotPreimage hs2 idx →
    witnessSubtreeRoot H hs1 d off = witnessSubtreeRoot H hs2 d off →
    Collision H
  | 0, off, idx, hlo, hhi, hslotNe, heq =>
    have hidx : idx = off := by simp at hhi; omega
    ⟨witnessSlotPreimage hs1 off, witnessSlotPreimage hs2 off, hidx ▸ hslotNe, heq⟩
  | d + 1, off, idx, hlo, hhi, hslotNe, heq =>
    let l1 := witnessSubtreeRoot H hs1 d off
    let r1 := witnessSubtreeRoot H hs1 d (off + 2 ^ d)
    let l2 := witnessSubtreeRoot H hs2 d off
    let r2 := witnessSubtreeRoot H hs2 d (off + 2 ^ d)
    if hpair : (l1, r1) ≠ (l2, r2) then
      ⟨witnessNodePreimage l1 r1, witnessNodePreimage l2 r2,
        fun hp => hpair (by obtain ⟨hl, hr⟩ := witnessNodePreimage_inj hp; exact Prod.ext hl hr),
        heq⟩
    else
      have hp := Prod.mk.inj (Decidable.of_not_not hpair)
      if hleft : idx < off + 2 ^ d then
        extractSlotCollision H hs1 hs2 d off idx hlo hleft hslotNe hp.1
      else
        extractSlotCollision H hs1 hs2 d (off + 2 ^ d) idx (by omega)
          (by rw [Nat.pow_succ] at hhi; omega) hslotNe hp.2

/-- Constructively find the first index `i` where `hs1[i]? ≠ hs2[i]?` whenever `hs1 ≠ hs2`. -/
private def findDiffSlot : (off : Nat) → (hs1 hs2 : List Hash) → hs1 ≠ hs2 →
    { i : Nat // i < max hs1.length hs2.length ∧ hs1[i]? ≠ hs2[i]? }
  | _, [], [], hne => False.elim (hne rfl)
  | _, [], _ :: _, _ => ⟨0, by simp, by simp⟩
  | _, _ :: _, [], _ => ⟨0, by simp, by simp⟩
  | off, a :: as, b :: bs, hne =>
    if hab : a = b then
      have htail : as ≠ bs := fun ht => hne (by rw [hab, ht])
      let ⟨j, hjLt, hjNe⟩ := findDiffSlot (off + 1) as bs htail
      ⟨j + 1, by simp only [List.length_cons] at hjLt ⊢; omega, by simpa using hjNe⟩
    else
      ⟨0, by simp, by simp [hab]⟩

private theorem witnessSlotPreimage_ne_of_getElem?_ne {hs1 hs2 : List Hash} {i : Nat}
    (h : hs1[i]? ≠ hs2[i]?) :
    witnessSlotPreimage hs1 i ≠ witnessSlotPreimage hs2 i := by
  unfold witnessSlotPreimage
  cases h1 : hs1[i]? <;> cases h2 : hs2[i]?
  · exact False.elim (h (by rw [h1, h2]))
  · intro hp
    have hs := congrArg ByteArray.size hp
    rw [witnessPadPreimage_size, witnessLeafPreimage_size] at hs
    omega
  · intro hp
    have hs := congrArg ByteArray.size hp
    rw [witnessLeafPreimage_size, witnessPadPreimage_size] at hs
    omega
  · intro hp
    obtain ⟨_, heq⟩ := witnessLeafPreimage_inj hp
    exact h (by rw [h1, h2, heq])

/-- **Constructive Binary-Merkle `witnessRoot` Collision Extractor (`witnessRoot_collision_extractor`,
`Type`-valued, `[propext, Quot.sound]`, `0 Classical.choice`)**:
Any two distinct lists of witness hashes `hs1 ≠ hs2` sharing the same `witnessRoot H` constructively
yield an explicit `Collision H` across ALL lengths (including empty vs non-empty, unequal tree
depths, and differing real-vs-pad or real-vs-real leaves)! -/
def witnessRoot_collision_extractor (H : Crypto.HashFn) (hs1 hs2 : List Hash)
    (hne : hs1 ≠ hs2) (hroot : witnessRoot H hs1 = witnessRoot H hs2) : Collision H :=
  match hs1, hs2, hne, hroot with
  | [], [], hne, _ => False.elim (hne rfl)
  | [], h2 :: t2, _, hroot =>
    let d2 := witnessTreeDepth (h2 :: t2).length
    match hd2 : d2 with
    | 0 =>
      have hsz : witnessEmptyPreimage ≠ witnessSlotPreimage (h2 :: t2) 0 := by
        intro hp
        have hs := congrArg ByteArray.size hp
        have hslot : witnessSlotPreimage (h2 :: t2) 0 = witnessLeafPreimage (UInt64.ofNat 0) h2 := rfl
        rw [hslot, witnessEmptyPreimage_size, witnessLeafPreimage_size] at hs
        omega
      ⟨witnessEmptyPreimage, witnessSlotPreimage (h2 :: t2) 0, hsz,
        by
          change H witnessEmptyPreimage = witnessSubtreeRoot H (h2 :: t2) d2 0 at hroot
          rw [hd2] at hroot
          exact hroot⟩
    | d' + 1 =>
      let l2 := witnessSubtreeRoot H (h2 :: t2) d' 0
      let r2 := witnessSubtreeRoot H (h2 :: t2) d' (0 + 2 ^ d')
      have hsz : witnessEmptyPreimage ≠ witnessNodePreimage l2 r2 := by
        intro hp
        have hs := congrArg ByteArray.size hp
        rw [witnessEmptyPreimage_size, witnessNodePreimage_size] at hs
        omega
      ⟨witnessEmptyPreimage, witnessNodePreimage l2 r2, hsz,
        by
          change H witnessEmptyPreimage = witnessSubtreeRoot H (h2 :: t2) d2 0 at hroot
          rw [hd2] at hroot
          exact hroot⟩
  | h1 :: t1, [], _, hroot =>
    let d1 := witnessTreeDepth (h1 :: t1).length
    match hd1 : d1 with
    | 0 =>
      have hsz : witnessSlotPreimage (h1 :: t1) 0 ≠ witnessEmptyPreimage := by
        intro hp
        have hs := congrArg ByteArray.size hp
        have hslot : witnessSlotPreimage (h1 :: t1) 0 = witnessLeafPreimage (UInt64.ofNat 0) h1 := rfl
        rw [hslot, witnessEmptyPreimage_size, witnessLeafPreimage_size] at hs
        omega
      ⟨witnessSlotPreimage (h1 :: t1) 0, witnessEmptyPreimage, hsz,
        by
          change witnessSubtreeRoot H (h1 :: t1) d1 0 = H witnessEmptyPreimage at hroot
          rw [hd1] at hroot
          exact hroot⟩
    | d' + 1 =>
      let l1 := witnessSubtreeRoot H (h1 :: t1) d' 0
      let r1 := witnessSubtreeRoot H (h1 :: t1) d' (0 + 2 ^ d')
      have hsz : witnessNodePreimage l1 r1 ≠ witnessEmptyPreimage := by
        intro hp
        have hs := congrArg ByteArray.size hp
        rw [witnessEmptyPreimage_size, witnessNodePreimage_size] at hs
        omega
      ⟨witnessNodePreimage l1 r1, witnessEmptyPreimage, hsz,
        by
          change witnessSubtreeRoot H (h1 :: t1) d1 0 = H witnessEmptyPreimage at hroot
          rw [hd1] at hroot
          exact hroot⟩
  | h1 :: t1, h2 :: t2, hne, hroot =>
    let l1 := h1 :: t1
    let l2 := h2 :: t2
    let d1 := witnessTreeDepth l1.length
    let d2 := witnessTreeDepth l2.length
    if hd : d1 ≠ d2 then
      extractDepthMismatchCollision H l1 l2 d1 d2 0 0 hd hroot
    else
      have hdeq : d1 = d2 := Decidable.of_not_not hd
      let ⟨idx, hidxLt, hidxNe⟩ := findDiffSlot 0 l1 l2 hne
      have hpow1 : l1.length ≤ 2 ^ d1 := witnessTreeDepth_pow_ge l1.length
      have hpow2 : l2.length ≤ 2 ^ d1 := hdeq ▸ witnessTreeDepth_pow_ge l2.length
      have hltPow : idx < 0 + 2 ^ d1 := by omega
      have hrootEq : witnessSubtreeRoot H l1 d1 0 = witnessSubtreeRoot H l2 d1 0 := by
        change witnessSubtreeRoot H l1 d1 0 = witnessSubtreeRoot H l2 d2 0 at hroot
        rw [← hdeq] at hroot
        exact hroot
      extractSlotCollision H l1 l2 d1 0 idx (Nat.zero_le idx) hltPow
        (witnessSlotPreimage_ne_of_getElem?_ne hidxNe) hrootEq

/-- **Constructive Witness-Substitution Extractor (`witness_binding_extractor`,
`Type`-valued, `[propext, Quot.sound]`, `0 Classical.choice`)**:
Given two transaction lists `txs1, txs2 : List RollupTx` whose block `witnessRoot`s coincide, if at
some index `i` transaction `txs1[i]` commits to `w1` and `txs2[i]` commits to `w2 ≠ w1`,
constructively extract an explicit `Collision H` (instantiable directly at `H = Crypto.sha3_256`)! -/
def witness_binding_extractor (H : Crypto.HashFn) (txs1 txs2 : List RollupTx)
    (i : Nat) (hi1 : i < txs1.length) (hi2 : i < txs2.length)
    (w1 w2 : ByteArray)
    (hw1 : txs1[i].witnessHash = witnessHashOf H w1)
    (hw2 : txs2[i].witnessHash = witnessHashOf H w2)
    (hne : w1 ≠ w2)
    (hroot : witnessRoot H (txs1.map RollupTx.witnessHash) =
             witnessRoot H (txs2.map RollupTx.witnessHash)) :
    Collision H :=
  if hwh : txs1[i].witnessHash = txs2[i].witnessHash then
    ⟨w1, w2, hne, hw1.symm.trans (hwh.trans hw2)⟩
  else
    have hlistNe : txs1.map RollupTx.witnessHash ≠ txs2.map RollupTx.witnessHash := by
      intro heq
      apply hwh
      have hget : (txs1.map RollupTx.witnessHash)[i]'(by simp [hi1]) =
                  (txs2.map RollupTx.witnessHash)[i]'(by simp [hi2]) := by
        simp [heq]
      simpa using hget
    witnessRoot_collision_extractor H (txs1.map RollupTx.witnessHash)
      (txs2.map RollupTx.witnessHash) hlistNe hroot

/-- SHA3-256 specialization of `witness_binding_extractor` returning a `Crypto.HashBreak`. -/
def witness_binding_sha3_extractor (txs1 txs2 : List RollupTx)
    (i : Nat) (hi1 : i < txs1.length) (hi2 : i < txs2.length)
    (w1 w2 : ByteArray)
    (hw1 : txs1[i].witnessHash = witnessHashOf Crypto.sha3_256 w1)
    (hw2 : txs2[i].witnessHash = witnessHashOf Crypto.sha3_256 w2)
    (hne : w1 ≠ w2)
    (hroot : witnessRoot Crypto.sha3_256 (txs1.map RollupTx.witnessHash) =
             witnessRoot Crypto.sha3_256 (txs2.map RollupTx.witnessHash)) :
    Crypto.HashBreak Crypto.sha3_256 (fun _ => False) :=
  (witness_binding_extractor Crypto.sha3_256 txs1 txs2 i hi1 hi2 w1 w2 hw1 hw2 hne hroot).toHashBreak

/-- **Unified Constructive Witness-Commitment Binding (`witnessCommitment_binding`,
`Type`-valued, `[propext, Quot.sound]`, `0 Classical.choice`)**:
Substituting any `w2 ≠ w1` under *either* the same `rollupTxSighash` *or* the same block
`witnessRoot` constructively extracts an explicit `Collision H`. -/
def witnessCommitment_binding (H : Crypto.HashFn) (start level : UInt64)
    (txs1 txs2 : List RollupTx) (i : Nat) (hi1 : i < txs1.length) (hi2 : i < txs2.length)
    (w1 w2 : ByteArray)
    (hw1 : txs1[i].witnessHash = witnessHashOf H w1)
    (hw2 : txs2[i].witnessHash = witnessHashOf H w2)
    (hne : w1 ≠ w2)
    (hcommit :
      rollupTxSighash H start level (txs1[i]'hi1) = rollupTxSighash H start level (txs2[i]'hi2) ∨
      witnessRoot H (txs1.map RollupTx.witnessHash) =
        witnessRoot H (txs2.map RollupTx.witnessHash)) :
    Collision H :=
  if hsig : rollupTxSighash H start level (txs1[i]'hi1) =
            rollupTxSighash H start level (txs2[i]'hi2) then
    witness_binding_sighash_extractor H start level (txs1[i]'hi1) (txs2[i]'hi2) w1 w2 hw1 hw2 hne hsig
  else
    have hroot : witnessRoot H (txs1.map RollupTx.witnessHash) =
                 witnessRoot H (txs2.map RollupTx.witnessHash) :=
      hcommit.resolve_left hsig
    witness_binding_extractor H txs1 txs2 i hi1 hi2 w1 w2 hw1 hw2 hne hroot

/-! ## §4. 208-Byte `RollupBlockHead` & Archival Pruning Soundness -/

/-- Exact 208-byte `SpecMode::Rollup` block header (`prev | time | nonc | mine | pack |
parentStateRoot | effectsRoot | witnessRoot`), committing the lagged `h - 1` `parentStateRoot`
at `0 ns` mining critical-path latency alongside `effectsRoot` and `witnessRoot`. -/
structure RollupBlockHead where
  prev            : Hash
  time            : UInt64
  nonc            : UInt64
  mine            : Hash
  pack            : Hash
  parentStateRoot : Hash
  effectsRoot     : Hash
  witnessRoot     : Hash
  deriving DecidableEq, Repr, Inhabited

namespace RollupBlockHead

/-- 200-byte nonce-excluded header core (`prev | time | mine | pack | parentStateRoot |
effectsRoot | witnessRoot`). -/
def corePreimage (h : RollupBlockHead) : ByteArray :=
  let b := Hash.put ByteArray.empty h.prev
  let b := putU64LE b h.time
  let b := Hash.put b h.mine
  let b := Hash.put b h.pack
  let b := Hash.put b h.parentStateRoot
  let b := Hash.put b h.effectsRoot
  Hash.put b h.witnessRoot

theorem corePreimage_size (h : RollupBlockHead) : h.corePreimage.size = 200 := by
  have he : ByteArray.empty.size = 0 := rfl
  simp [corePreimage, Hash.put_size, putU64LE_size, he]

/-- Full 208-byte canonical wire encoding of `RollupBlockHead`. -/
def toBytes (h : RollupBlockHead) : ByteArray :=
  let b := Hash.put ByteArray.empty h.prev
  let b := putU64LE b h.time
  let b := putU64LE b h.nonc
  let b := Hash.put b h.mine
  let b := Hash.put b h.pack
  let b := Hash.put b h.parentStateRoot
  let b := Hash.put b h.effectsRoot
  Hash.put b h.witnessRoot

theorem toBytes_size (h : RollupBlockHead) : h.toBytes.size = 208 := by
  have he : ByteArray.empty.size = 0 := rfl
  simp [toBytes, Hash.put_size, putU64LE_size, he]

/-- Header core hash `H(corePreimage h)` (hashed once per block template). -/
def coreHash (H : Crypto.HashFn) (h : RollupBlockHead) : Hash :=
  H h.corePreimage

/-- Two-stage PoW header hash `H(coreHash H h | nonc)` (40B single Keccak block per nonce try!). -/
def headHash (H : Crypto.HashFn) (h : RollupBlockHead) : Hash :=
  H (putU64LE (h.coreHash H).bytes h.nonc)

end RollupBlockHead

/-- Permanent archival byte cap for a block's serialized permanent section
`u64LE(envelopes.length) || envelopes` (`8 + 16,384 = 16,392` B/block, matching
`wire.rs::RollupBlock::encode_permanent_section`). -/
abbrev rollupPackMax : Nat := 8 + rollupBlockSizeMax

/-- Permanent block payload preimage `u64LE(envelopes.length) ++ permanentBytes(env_0) ++ ...`,
matching `wire.rs::RollupBlock::encode_permanent_section` byte-for-byte and strictly excluding
segregated `witness : Option ByteArray` bytes! -/
def rollupPackPreimage (envelopes : List RollupEnvelope) : ByteArray :=
  envelopes.foldl (fun acc env => acc ++ env.permanentBytes)
    (putU64LE ByteArray.empty (UInt64.ofNat envelopes.length))

private theorem foldl_append_permanentBytes_size (envs : List RollupEnvelope) (init : ByteArray) :
    (envs.foldl (fun acc env => acc ++ env.permanentBytes) init).size =
      init.size + envs.foldl (fun acc env => acc + env.permanentSize) 0 := by
  have hshift : ∀ (xs : List RollupEnvelope) (accB : ByteArray) (accN : Nat),
      (xs.foldl (fun acc env => acc ++ env.permanentBytes) accB).size + accN =
        accB.size + xs.foldl (fun acc env => acc + env.permanentSize) accN := by
    intro xs
    induction xs with
    | nil => intro accB accN; simp
    | cons e rest ih =>
      intro accB accN
      simp only [List.foldl_cons]
      have hrec := ih (accB ++ e.permanentBytes) (accN + e.permanentSize)
      simp only [ByteArray.size_append, RollupEnvelope.permanentSize] at hrec ⊢
      omega
  have h0 := hshift envs init 0
  omega

theorem rollupPackPreimage_size (envelopes : List RollupEnvelope) :
    (rollupPackPreimage envelopes).size =
      8 + envelopes.foldl (fun acc env => acc + env.permanentSize) 0 := by
  unfold rollupPackPreimage
  rw [foldl_append_permanentBytes_size]
  have he : ByteArray.empty.size = 0 := rfl
  simp [putU64LE_size, he]

/-- Permanent envelope pack commitment `H(rollupPackPreimage envelopes)`. -/
def rollupPackTxs (H : Crypto.HashFn) (envelopes : List RollupEnvelope) : Hash :=
  H (rollupPackPreimage envelopes)

/-- A full `SpecMode::Rollup` block carrying lagged roots and segregated-witness envelopes
(`wire.rs::RollupBlock`). -/
structure RollupBlock where
  prev            : Hash
  time            : UInt64
  nonc            : UInt64
  mine            : Hash
  parentStateRoot : Hash
  effectsRoot     : Hash
  envelopes       : List RollupEnvelope
  deriving DecidableEq

namespace RollupBlock

/-- Convenience alias for `b.envelopes`. -/
@[inline] abbrev txns (b : RollupBlock) : List RollupEnvelope := b.envelopes

/-- Canonical binary-Merkle `witnessRoot` over `b.envelopes`' inner transactions
(`wire.rs::RollupBlock::computed_witness_root`). -/
def computedWitnessRoot (H : Crypto.HashFn) (b : RollupBlock) : Hash :=
  witnessRoot H (b.envelopes.map (fun env => env.tx.witnessHash))

/-- Project `RollupBlock` to its canonical 208-byte `RollupBlockHead` (`wire.rs::RollupBlock::head`). -/
def toHead (H : Crypto.HashFn) (b : RollupBlock) : RollupBlockHead where
  prev            := b.prev
  time            := b.time
  nonc            := b.nonc
  mine            := b.mine
  pack            := rollupPackTxs H b.envelopes
  parentStateRoot := b.parentStateRoot
  effectsRoot     := b.effectsRoot
  witnessRoot     := b.computedWitnessRoot H

/-- Archival witness pruning on a single block: sets `witness := none` on every envelope. -/
def pruneWitness (b : RollupBlock) : RollupBlock :=
  { b with envelopes := b.envelopes.map RollupEnvelope.pruneWitness }

/-- Sum of permanent wire bytes across `b.envelopes` (excluding the 8-byte count prefix). -/
def envelopePermanentSize (b : RollupBlock) : Nat :=
  b.envelopes.foldl (fun acc env => acc + env.permanentSize) 0

/-- Total permanent section wire bytes stored by `b`: `8`B count prefix + sum of
`env.permanentBytes.size` (`= (rollupPackPreimage b.envelopes).size`). -/
def permanentSize (b : RollupBlock) : Nat :=
  8 + b.envelopePermanentSize

theorem permanentSize_eq_packPreimage_size (b : RollupBlock) :
    b.permanentSize = (rollupPackPreimage b.envelopes).size :=
  (rollupPackPreimage_size b.envelopes).symm

/-- Total active segregated witness bytes currently retained by `b`. -/
def activeWitnessSize (b : RollupBlock) : Nat :=
  b.envelopes.foldl (fun acc env => acc + env.activeWitnessSize) 0

/-- Total bytes stored on disk for `b` (`permanentSize + activeWitnessSize`). -/
def storedBytes (b : RollupBlock) : Nat :=
  b.permanentSize + b.activeWitnessSize

/-- Block-level permanent envelope (`≤ 16,384` B, hence `permanentSize ≤ 8 + 16,384 = 16,392` B)
and active witness (`≤ 512 KiB`) size budgets (`wire.rs::RollupBlock::decode`). -/
def BudgetsOk (b : RollupBlock) : Prop :=
  b.envelopePermanentSize ≤ rollupBlockSizeMax ∧
  b.activeWitnessSize ≤ rollupWitnessMax

theorem BudgetsOk.permanentSize_le {b : RollupBlock} (h : b.BudgetsOk) :
    b.permanentSize ≤ rollupPackMax := by
  unfold permanentSize rollupPackMax
  exact Nat.add_le_add_left h.1 8

end RollupBlock

/-- Single-step PoW + ASERT validity for a `RollupBlockHead`. -/
def validRollupHeaderStep (H : Crypto.HashFn) (net : Chain.NetParams)
    (height : Nat) (prevHash : Hash) (parentTime : Nat) (b : RollupBlockHead) : Bool :=
  (b.prev == prevHash) &&
  decide (parentTime ≤ b.time.toNat) &&
  Chain.diffMeets (Chain.asertDiff net.start.toNat net.level.toNat height parentTime) (b.headHash H)

/-- Inductive header-chain validity walk for `List RollupBlockHead`. -/
def validRollupChainFrom (H : Crypto.HashFn) (net : Chain.NetParams) :
    Nat → Hash → Nat → List RollupBlockHead → Bool
  | _, _, _, [] => true
  | h, prevH, prevT, b :: bs =>
    validRollupHeaderStep H net h prevH prevT b &&
    validRollupChainFrom H net (h + 1) (b.headHash H) b.time.toNat bs

/-- Full `RollupBlockHead` chain validity from genesis (`height = 0`, `prev = Hash.zero`). -/
def validRollupChain (H : Crypto.HashFn) (net : Chain.NetParams)
    (hdrs : List RollupBlockHead) : Bool :=
  validRollupChainFrom H net 0 Hash.zero net.start.toNat hdrs

/-- Wire bound check on `RollupTarget` (`code.size ≤ 16,384` B for inline code). -/
def verifyRollupTargetSize : RollupTarget → Bool
  | .code body => decide (body.size ≤ rollupBlockSizeMax)
  | .directCall _ => true

/-- Permanent envelope static & `XMSS-micro` authentication check (`wire.rs::RollupBlock::decode`
+ `chain.rs::verify_rollup_header_chain` + `P2-2.3` self-sponsorship rejection
`fb.sponsorAddr != fb.tx.fromAddr`), strictly independent of segregated `tx.witness`! -/
def verifyRollupEnvelope (H : Crypto.HashFn) (start level : UInt64) (env : RollupEnvelope) : Bool :=
  let tx := env.tx
  verifyRollupTargetSize tx.target &&
  decide (tx.calldata.size ≤ rollupBlockSizeMax) &&
  decide (tx.work.toNat ≤ Ledger.blockWorkMax) &&
  decide ((RollupEnvelope.direct tx).permanentSize ≤ tx.size.toNat) &&
  decide (env.budgetSize ≤ rollupBlockSizeMax) &&
  decide (tx.witnessLen.toNat ≤ rollupWitnessMax) &&
  (xmssOpenRoot? H tx.auth (rollupTxSighash H start level tx)).isSome &&
  match env with
  | .direct _ => true
  | .sponsored fb =>
    (fb.sponsorAddr != fb.tx.fromAddr) &&
    decide (fb.tx.fees.toNat + fb.extraFee.toNat < UInt64.size) &&
    (xmssOpenRoot? H fb.sponsorAuth (H (rollupSponsorPreimage H start level fb))).isSome

@[simp] theorem verifyRollupEnvelope_pruneWitness (H : Crypto.HashFn) (start level : UInt64)
    (env : RollupEnvelope) :
    verifyRollupEnvelope H start level env.pruneWitness = verifyRollupEnvelope H start level env := by
  cases env <;> rfl

/-- Single-block header + permanent-envelope verification step (`chain.rs::verify_rollup_header_chain`). -/
def verifyRollupBlockStep (H : Crypto.HashFn) (net : Chain.NetParams)
    (height : Nat) (prevHash : Hash) (parentTime : Nat) (b : RollupBlock) : Bool :=
  validRollupHeaderStep H net height prevHash parentTime (b.toHead H) &&
  decide (b.envelopes.length ≤ rollupBlockSizeMax / rollupTxBaseBytes) &&
  decide (b.envelopes.foldl (fun acc env => acc + env.tx.work.toNat) 0 ≤ Ledger.blockWorkMax) &&
  decide (b.envelopes.foldl (fun acc env => acc + env.budgetSize) 0 ≤ rollupBlockSizeMax) &&
  decide (b.envelopes.foldl (fun acc env => acc + env.tx.witnessLen.toNat) 0 ≤ rollupWitnessMax) &&
  b.envelopes.all (verifyRollupEnvelope H net.start net.level)

/-- Inductive header + permanent-envelope chain walk (`chain.rs::verify_rollup_header_chain`,
enforcing `fb.sponsorAddr != fb.tx.fromAddr` on `.sponsored fb` per `P2-2.3`). -/
def verifyRollupHeaderChainFrom (H : Crypto.HashFn) (net : Chain.NetParams) :
    Nat → Hash → Nat → List RollupBlock → Bool
  | _, _, _, [] => true
  | h, prevH, prevT, b :: bs =>
    let rh := b.toHead H
    verifyRollupBlockStep H net h prevH prevT b &&
    verifyRollupHeaderChainFrom H net (h + 1) (rh.headHash H) rh.time.toNat bs

/-- Full `SpecMode::Rollup` header + permanent-envelope chain verification from genesis
(`height = 0`, `prev = Hash.zero`, `prevTime = net.start.toNat`), invariant under archival
witness pruning (`pruneChainBeforeFinality`). -/
def verifyRollupHeaderChain (H : Crypto.HashFn) (net : Chain.NetParams)
    (chain : List RollupBlock) : Bool :=
  verifyRollupHeaderChainFrom H net 0 Hash.zero net.start.toNat chain

/-- Cumulative ASERT PoW work across a `List RollupBlockHead` in unbounded `Nat`. -/
def rollupCumWorkFrom (net : Chain.NetParams) : Nat → Nat → List RollupBlockHead → Nat
  | _, _, [] => 0
  | h, prevT, b :: bs =>
    Chain.asertDiff net.start.toNat net.level.toNat h prevT +
      rollupCumWorkFrom net (h + 1) b.time.toNat bs

def rollupCumWork (net : Chain.NetParams) (hdrs : List RollupBlockHead) : Nat :=
  rollupCumWorkFrom net 0 net.start.toNat hdrs

/-- Prune witnesses (`witness := none`) on all finalized blocks at height `h` with `h + K < tip`
(`tip := chain.length`), leaving the `K` unfinalized tip blocks with their active witnesses intact. -/
def pruneChainFrom (K tip : Nat) : Nat → List RollupBlock → List RollupBlock
  | _, [] => []
  | h, b :: rest =>
    let b' := if h + K < tip then b.pruneWitness else b
    b' :: pruneChainFrom K tip (h + 1) rest

/-- Finality-window archival pruning of a `RollupBlock` chain (`h < tip - K`). -/
def pruneChainBeforeFinality (K : Nat) (chain : List RollupBlock) : List RollupBlock :=
  pruneChainFrom K chain.length 0 chain

private theorem foldl_permanentBytes_map_prune (envs : List RollupEnvelope) (init : ByteArray) :
    (envs.map RollupEnvelope.pruneWitness).foldl (fun acc env => acc ++ env.permanentBytes) init =
    envs.foldl (fun acc env => acc ++ env.permanentBytes) init := by
  induction envs generalizing init with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.map_cons, List.foldl_cons, RollupEnvelope.pruneWitness_permanentBytes]
    exact ih (init ++ env.permanentBytes)

private theorem foldl_permanentSize_map_prune (envs : List RollupEnvelope) (init : Nat) :
    (envs.map RollupEnvelope.pruneWitness).foldl (fun acc env => acc + env.permanentSize) init =
    envs.foldl (fun acc env => acc + env.permanentSize) init := by
  induction envs generalizing init with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.map_cons, List.foldl_cons, RollupEnvelope.pruneWitness_permanentSize]
    exact ih (init + env.permanentSize)

private theorem foldl_activeWitnessSize_map_prune (envs : List RollupEnvelope) (init : Nat) :
    (envs.map RollupEnvelope.pruneWitness).foldl (fun acc env => acc + env.activeWitnessSize) init =
    init := by
  induction envs generalizing init with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.map_cons, List.foldl_cons, RollupEnvelope.pruneWitness_activeWitnessSize,
      Nat.add_zero]
    exact ih init

private theorem foldl_work_map_prune (envs : List RollupEnvelope) (init : Nat) :
    (envs.map RollupEnvelope.pruneWitness).foldl (fun acc env => acc + env.tx.work.toNat) init =
    envs.foldl (fun acc env => acc + env.tx.work.toNat) init := by
  induction envs generalizing init with
  | nil => rfl
  | cons env rest ih =>
    have hw : env.pruneWitness.tx.work = env.tx.work := by cases env <;> rfl
    simp only [List.map_cons, List.foldl_cons, hw]
    exact ih (init + env.tx.work.toNat)

private theorem foldl_budgetSize_map_prune (envs : List RollupEnvelope) (init : Nat) :
    (envs.map RollupEnvelope.pruneWitness).foldl (fun acc env => acc + env.budgetSize) init =
    envs.foldl (fun acc env => acc + env.budgetSize) init := by
  induction envs generalizing init with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.map_cons, List.foldl_cons, RollupEnvelope.pruneWitness_budgetSize]
    exact ih (init + env.budgetSize)

private theorem foldl_witnessLen_map_prune (envs : List RollupEnvelope) (init : Nat) :
    (envs.map RollupEnvelope.pruneWitness).foldl (fun acc env => acc + env.tx.witnessLen.toNat) init =
    envs.foldl (fun acc env => acc + env.tx.witnessLen.toNat) init := by
  induction envs generalizing init with
  | nil => rfl
  | cons env rest ih =>
    have hw : env.pruneWitness.tx.witnessLen = env.tx.witnessLen := by cases env <;> rfl
    simp only [List.map_cons, List.foldl_cons, hw]
    exact ih (init + env.tx.witnessLen.toNat)

private theorem all_verifyRollupEnvelope_map_prune (H : Crypto.HashFn) (start level : UInt64)
    (envs : List RollupEnvelope) :
    (envs.map RollupEnvelope.pruneWitness).all (verifyRollupEnvelope H start level) =
    envs.all (verifyRollupEnvelope H start level) := by
  induction envs with
  | nil => rfl
  | cons env rest ih =>
    simp only [List.map_cons, List.all_cons, verifyRollupEnvelope_pruneWitness, ih]

/-- **Single-Block Archival Pruning Soundness (`pruneWitness_preserves_consensus`)**:
Replacing `witness := none` on every envelope in `b` leaves `b.toHead H` (and thus `headHash`,
`coreHash`, `pack`, `parentStateRoot`, `effectsRoot`, `witnessRoot`), every envelope's
`rollupTxSighash`, and `permanentSize` (`8 + sum`) 100% invariant, while reducing
`activeWitnessSize` to `0` and `storedBytes` to `b.permanentSize`! -/
theorem pruneWitness_preserves_consensus (H : Crypto.HashFn) (start level : UInt64)
    (b : RollupBlock) :
    b.pruneWitness.toHead H = b.toHead H ∧
    (b.pruneWitness.toHead H).headHash H = (b.toHead H).headHash H ∧
    (b.pruneWitness.toHead H).parentStateRoot = (b.toHead H).parentStateRoot ∧
    (b.pruneWitness.toHead H).effectsRoot = (b.toHead H).effectsRoot ∧
    (b.pruneWitness.toHead H).witnessRoot = (b.toHead H).witnessRoot ∧
    b.pruneWitness.envelopes.map (fun env => rollupTxSighash H start level env.tx) =
      b.envelopes.map (fun env => rollupTxSighash H start level env.tx) ∧
    b.pruneWitness.permanentSize = b.permanentSize ∧
    b.pruneWitness.activeWitnessSize = 0 ∧
    b.pruneWitness.storedBytes = b.permanentSize := by
  have hpack : rollupPackPreimage (b.envelopes.map RollupEnvelope.pruneWitness) =
      rollupPackPreimage b.envelopes := by
    unfold rollupPackPreimage
    rw [List.length_map, foldl_permanentBytes_map_prune]
  have hwhs :
      (b.envelopes.map RollupEnvelope.pruneWitness).map (fun env => env.tx.witnessHash) =
      b.envelopes.map (fun env => env.tx.witnessHash) := by
    rw [List.map_map]
    congr 1
    funext env
    cases env <;> rfl
  have hhead : b.pruneWitness.toHead H = b.toHead H := by
    unfold RollupBlock.pruneWitness RollupBlock.toHead RollupBlock.computedWitnessRoot rollupPackTxs
    dsimp only
    rw [hpack, hwhs]
  have hsigs :
      b.pruneWitness.envelopes.map (fun env => rollupTxSighash H start level env.tx) =
      b.envelopes.map (fun env => rollupTxSighash H start level env.tx) := by
    unfold RollupBlock.pruneWitness
    dsimp only
    rw [List.map_map]
    congr 1
    funext env
    cases env <;> rfl
  have hperm : b.pruneWitness.permanentSize = b.permanentSize := by
    unfold RollupBlock.permanentSize RollupBlock.envelopePermanentSize RollupBlock.pruneWitness
    dsimp only
    rw [foldl_permanentSize_map_prune]
  have hwit : b.pruneWitness.activeWitnessSize = 0 :=
    foldl_activeWitnessSize_map_prune b.envelopes 0
  refine ⟨hhead, congrArg (RollupBlockHead.headHash H) hhead,
    congrArg RollupBlockHead.parentStateRoot hhead,
    congrArg RollupBlockHead.effectsRoot hhead,
    congrArg RollupBlockHead.witnessRoot hhead,
    hsigs, hperm, hwit, ?_⟩
  unfold RollupBlock.storedBytes
  rw [hperm, hwit, Nat.add_zero]

@[simp] theorem verifyRollupBlockStep_pruneWitness (H : Crypto.HashFn) (net : Chain.NetParams)
    (height : Nat) (prevHash : Hash) (parentTime : Nat) (b : RollupBlock) :
    verifyRollupBlockStep H net height prevHash parentTime b.pruneWitness =
      verifyRollupBlockStep H net height prevHash parentTime b := by
  have hhead := (pruneWitness_preserves_consensus H net.start net.level b).1
  unfold verifyRollupBlockStep
  rw [hhead]
  unfold RollupBlock.pruneWitness
  dsimp only
  rw [List.length_map, foldl_work_map_prune, foldl_budgetSize_map_prune,
    foldl_witnessLen_map_prune, all_verifyRollupEnvelope_map_prune]

private theorem verifyRollupHeaderChainFrom_pruneChainFrom (H : Crypto.HashFn)
    (net : Chain.NetParams) (K tip : Nat) :
    ∀ (h : Nat) (prevH : Hash) (prevT : Nat) (chain : List RollupBlock),
      verifyRollupHeaderChainFrom H net h prevH prevT (pruneChainFrom K tip h chain) =
      verifyRollupHeaderChainFrom H net h prevH prevT chain
  | _, _, _, [] => rfl
  | h, prevH, prevT, b :: rest => by
    simp only [pruneChainFrom, verifyRollupHeaderChainFrom]
    by_cases hlt : h + K < tip
    · simp only [hlt, ↓reduceIte]
      have hhead := (pruneWitness_preserves_consensus H net.start net.level b).1
      rw [hhead, verifyRollupBlockStep_pruneWitness,
          verifyRollupHeaderChainFrom_pruneChainFrom H net K tip (h + 1) _ _ rest]
    · simp only [hlt, ↓reduceIte,
        verifyRollupHeaderChainFrom_pruneChainFrom H net K tip (h + 1) _ _ rest]

/-- **`verifyRollupHeaderChain` Archival Pruning Invariance (`verifyRollupHeaderChain_pruneChainBeforeFinality`)**:
Pruning segregated witnesses on finalized blocks (`h + K < chain.length`) leaves
`verifyRollupHeaderChain` 100% invariant across all chains. -/
theorem verifyRollupHeaderChain_pruneChainBeforeFinality (H : Crypto.HashFn)
    (net : Chain.NetParams) (K : Nat) (chain : List RollupBlock) :
    verifyRollupHeaderChain H net (pruneChainBeforeFinality K chain) =
      verifyRollupHeaderChain H net chain :=
  verifyRollupHeaderChainFrom_pruneChainFrom H net K chain.length 0 Hash.zero net.start.toNat chain

private theorem envelope_permanentSize_le_budgetSize {H : Crypto.HashFn} {start level : UInt64}
    {env : RollupEnvelope}
    (hok : verifyRollupEnvelope H start level env = true) :
    env.permanentSize ≤ env.budgetSize := by
  cases env with
  | direct tx =>
    unfold verifyRollupEnvelope at hok
    simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hok
    obtain ⟨_, _, _, hperm, _, _, _, _⟩ := hok
    exact hperm
  | sponsored fb =>
    unfold verifyRollupEnvelope at hok
    simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hok
    obtain ⟨_, _, _, hperm, _, _, _, _⟩ := hok
    rw [RollupEnvelope.sponsored_permanentSize]
    dsimp only [RollupEnvelope.tx, RollupEnvelope.budgetSize] at hperm ⊢
    exact Nat.add_le_add_right hperm rollupSponsorOverheadBytes

private theorem foldl_permanentSize_le_budgetSize :
    ∀ (envs : List RollupEnvelope) (init1 init2 : Nat),
      init1 ≤ init2 →
      (∀ e ∈ envs, e.permanentSize ≤ e.budgetSize) →
      envs.foldl (fun acc e => acc + e.permanentSize) init1 ≤
        envs.foldl (fun acc e => acc + e.budgetSize) init2
  | [], init1, init2, hinit, _ => hinit
  | e :: rest, init1, init2, hinit, hall => by
    simp only [List.foldl_cons]
    have he := hall e List.mem_cons_self
    exact foldl_permanentSize_le_budgetSize rest
      (init1 + e.permanentSize) (init2 + e.budgetSize) (by omega)
      (fun x hx => hall x (List.mem_cons_of_mem e hx))

private theorem verifyRollupHeaderChainFrom_sound (H : Crypto.HashFn) (net : Chain.NetParams) :
    ∀ (h : Nat) (prevH : Hash) (prevT : Nat) (chain : List RollupBlock),
      verifyRollupHeaderChainFrom H net h prevH prevT chain = true →
      validRollupChainFrom H net h prevH prevT (chain.map (RollupBlock.toHead H)) = true ∧
      ∀ b ∈ chain,
        b.envelopePermanentSize ≤ rollupBlockSizeMax ∧
        b.permanentSize ≤ rollupPackMax ∧
        ∀ env ∈ b.envelopes,
          (xmssOpenRoot? H env.tx.auth (rollupTxSighash H net.start net.level env.tx)).isSome = true ∧
          (∀ fb, env = .sponsored fb →
            fb.sponsorAddr ≠ fb.tx.fromAddr ∧
            fb.tx.fees.toNat + fb.extraFee.toNat < UInt64.size ∧
            (xmssOpenRoot? H fb.sponsorAuth
              (H (rollupSponsorPreimage H net.start net.level fb))).isSome = true)
  | _, _, _, [], _ => ⟨rfl, fun _ hm => nomatch hm⟩
  | h, prevH, prevT, b :: rest, hv => by
    simp only [verifyRollupHeaderChainFrom, Bool.and_eq_true] at hv
    obtain ⟨hb, hrest⟩ := hv
    obtain ⟨hvalidRest, hallRest⟩ :=
      verifyRollupHeaderChainFrom_sound H net (h + 1)
        ((b.toHead H).headHash H) (b.toHead H).time.toNat rest hrest
    unfold verifyRollupBlockStep at hb
    simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.all_eq_true] at hb
    obtain ⟨hhdr, _, _, hbudSum, _, henvs⟩ := hb
    have hvalid :
        validRollupChainFrom H net h prevH prevT
          ((b :: rest).map (RollupBlock.toHead H)) = true := by
      simp only [List.map_cons, validRollupChainFrom, Bool.and_eq_true]
      exact ⟨hhdr, hvalidRest⟩
    have henvPerm : b.envelopePermanentSize ≤ rollupBlockSizeMax := by
      unfold RollupBlock.envelopePermanentSize
      exact Nat.le_trans
        (foldl_permanentSize_le_budgetSize b.envelopes 0 0 (Nat.le_refl 0)
          (fun e he => envelope_permanentSize_le_budgetSize (henvs e he)))
        hbudSum
    refine ⟨hvalid, fun blk hmem => ?_⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmRest
    · refine ⟨henvPerm, Nat.add_le_add_left henvPerm 8, fun env henv => ?_⟩
      have heok := henvs env henv
      cases env with
      | direct tx =>
        unfold verifyRollupEnvelope at heok
        simp only [Bool.and_eq_true, and_assoc] at heok
        obtain ⟨_, _, _, _, _, _, htxAuth, _⟩ := heok
        exact ⟨htxAuth, fun _ hfb => nomatch hfb⟩
      | sponsored fb' =>
        unfold verifyRollupEnvelope at heok
        simp only [Bool.and_eq_true, and_assoc, bne_iff_ne, decide_eq_true_eq] at heok
        obtain ⟨_, _, _, _, _, _, htxAuth, hsp⟩ := heok
        refine ⟨htxAuth, fun fb hfb => ?_⟩
        cases hfb
        exact hsp
    · exact hallRest blk hmRest

/-- **Soundness of `verifyRollupHeaderChain` (`verifyRollupHeaderChain_sound`)**:
Any `RollupBlock` chain accepted by `verifyRollupHeaderChain H net` projects to a valid ASERT PoW
header chain (`validRollupChain`), obeys permanent envelope & pack size bounds (`≤ 16,384` B
envelopes, `≤ 16,392` B permanent section), opens valid `XMSS-micro` sender signatures on every
envelope, and enforces `fb.sponsorAddr ≠ fb.tx.fromAddr` (`P2-2.3`), non-overflowing combined fees,
and valid sponsor `XMSS-micro` signatures on every `.sponsored fb` envelope! -/
theorem verifyRollupHeaderChain_sound (H : Crypto.HashFn) (net : Chain.NetParams)
    (chain : List RollupBlock)
    (hv : verifyRollupHeaderChain H net chain = true) :
    validRollupChain H net (chain.map (RollupBlock.toHead H)) = true ∧
    ∀ b ∈ chain,
      b.envelopePermanentSize ≤ rollupBlockSizeMax ∧
      b.permanentSize ≤ rollupPackMax ∧
      ∀ env ∈ b.envelopes,
        (xmssOpenRoot? H env.tx.auth (rollupTxSighash H net.start net.level env.tx)).isSome = true ∧
        (∀ fb, env = .sponsored fb →
          fb.sponsorAddr ≠ fb.tx.fromAddr ∧
          fb.tx.fees.toNat + fb.extraFee.toNat < UInt64.size ∧
          (xmssOpenRoot? H fb.sponsorAuth
            (H (rollupSponsorPreimage H net.start net.level fb))).isSome = true) :=
  verifyRollupHeaderChainFrom_sound H net 0 Hash.zero net.start.toNat chain hv

private theorem pruneChainFrom_length (K tip : Nat) :
    ∀ (h : Nat) (chain : List RollupBlock),
      (pruneChainFrom K tip h chain).length = chain.length
  | _, [] => rfl
  | h, _ :: rest => by
    simp only [pruneChainFrom, List.length_cons, pruneChainFrom_length K tip (h + 1) rest]

private theorem pruneChainFrom_map_toHead (H : Crypto.HashFn) (K tip : Nat) :
    ∀ (h : Nat) (chain : List RollupBlock),
      (pruneChainFrom K tip h chain).map (RollupBlock.toHead H) =
      chain.map (RollupBlock.toHead H)
  | _, [] => rfl
  | h, b :: rest => by
    simp only [pruneChainFrom, List.map_cons]
    rw [pruneChainFrom_map_toHead H K tip (h + 1) rest]
    congr 1
    by_cases hlt : h + K < tip
    · simp only [hlt, ↓reduceIte]
      exact (pruneWitness_preserves_consensus H 0 0 b).1
    · simp [hlt]

private theorem pruneChainFrom_getElem (K tip : Nat) :
    ∀ (h : Nat) (chain : List RollupBlock) (i : Nat) (hi : i < chain.length),
      (pruneChainFrom K tip h chain)[i]'(by rw [pruneChainFrom_length]; exact hi) =
      if h + i + K < tip then (chain[i]'hi).pruneWitness else chain[i]'hi
  | _, [], _, hi => nomatch hi
  | h, _ :: _, 0, _ => by
    simp [pruneChainFrom]
  | h, _ :: rest, i + 1, hi => by
    simp only [pruneChainFrom, List.getElem_cons_succ]
    have hi' : i < rest.length := by simp at hi; omega
    have hrec := pruneChainFrom_getElem K tip (h + 1) rest i hi'
    have hadd : h + 1 + i + K = h + (i + 1) + K := by omega
    rw [hadd] at hrec
    exact hrec

/-- Total stored bytes across a list of `RollupBlock`s. -/
def chainStoredBytes (chain : List RollupBlock) : Nat :=
  chain.foldl (fun acc b => acc + b.storedBytes) 0

private theorem chainStoredBytes_cons (b : RollupBlock) (rest : List RollupBlock) :
    chainStoredBytes (b :: rest) = b.storedBytes + chainStoredBytes rest := by
  have hshift : ∀ (xs : List RollupBlock) (init : Nat),
      xs.foldl (fun acc x => acc + x.storedBytes) init =
      init + xs.foldl (fun acc x => acc + x.storedBytes) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x tl ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.storedBytes), ih x.storedBytes]
      omega
  unfold chainStoredBytes
  simp only [List.foldl_cons, Nat.zero_add]
  exact hshift rest b.storedBytes

private theorem pruneChainFrom_storedBytes_bound (K tip : Nat) :
    ∀ (h : Nat) (chain : List RollupBlock),
      h + chain.length = tip →
      (∀ b ∈ chain, b.BudgetsOk) →
      chainStoredBytes (pruneChainFrom K tip h chain) ≤
        chain.length * rollupPackMax + min K chain.length * rollupWitnessMax
  | _, [], _, _ => by simp [pruneChainFrom, chainStoredBytes]
  | h, b :: rest, hlen, hbud => by
    simp only [List.length_cons] at hlen ⊢
    simp only [pruneChainFrom, chainStoredBytes_cons]
    have hb := hbud b List.mem_cons_self
    have hperm : b.permanentSize ≤ rollupPackMax := hb.permanentSize_le
    have hrest := pruneChainFrom_storedBytes_bound K tip (h + 1) rest (by omega)
      (fun x hx => hbud x (List.mem_cons_of_mem b hx))
    by_cases hfin : h + K < tip
    · simp only [hfin, ↓reduceIte]
      have hst : b.pruneWitness.storedBytes = b.permanentSize :=
        (pruneWitness_preserves_consensus Crypto.sha3_256 0 0 b).2.2.2.2.2.2.2.2
      have hmin : min K rest.length = min K (rest.length + 1) := by omega
      rw [hst, ← hmin]
      have hmul : (rest.length + 1) * rollupPackMax =
          rollupPackMax + rest.length * rollupPackMax := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega
    · simp only [hfin, ↓reduceIte]
      have hst : b.storedBytes ≤ rollupPackMax + rollupWitnessMax := by
        unfold RollupBlock.storedBytes; exact Nat.add_le_add hperm hb.2
      have hmin : min K (rest.length + 1) = min K rest.length + 1 := by omega
      rw [hmin]
      have hmul1 : (rest.length + 1) * rollupPackMax =
          rollupPackMax + rest.length * rollupPackMax := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hmul2 : (min K rest.length + 1) * rollupWitnessMax =
          rollupWitnessMax + min K rest.length * rollupWitnessMax := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

/-- Exact annual archival ceiling arithmetic:
`31,536,000` 1-second blocks/year × `16,392` B/block (`8`B count + `16,384`B envelopes)
= `516,938,112,000` B/yr `≤ 517 GB/yr`, while `512 KiB/block` active witness throughput reaches
`16,535,781,376,000` B/yr (`32×` `rollupBlockSizeMax`). -/
theorem rollup_annual_archival_cap_le_517gb :
    Extensions.blocksPerYear * rollupBlockSizeMax = 516685824000 ∧
    Extensions.blocksPerYear * rollupPackMax = 516938112000 ∧
    Extensions.blocksPerYear * rollupPackMax ≤ 517000000000 ∧
    rollupWitnessMax = 32 * rollupBlockSizeMax := by
  decide

theorem pruneChainBeforeFinality_length (K : Nat) (chain : List RollupBlock) :
    (pruneChainBeforeFinality K chain).length = chain.length :=
  pruneChainFrom_length K chain.length 0 chain

/-- **Chain-Level Archival Pruning Soundness (`pruneWitness_preserves_headerChain_and_permanentBytes`)**:
Replacing `witness := none` on all finalized blocks `h + K < chain.length` (`h < tip - K`) in ANY
`RollupBlock` chain obeying per-block budgets (`envelopePermanentSize ≤ 16,384` B,
`activeWitnessSize ≤ 512 KiB`):
1. Leaves the entire projected header chain `map (RollupBlock.toHead H)` **100% identical**;
2. Leaves every header hash, `validRollupChain H net`, `verifyRollupHeaderChain H net`, cumulative
   ASERT work `rollupCumWork net`, lagged `parentStateRoot`, `effectsRoot`, and `witnessRoot`
   **100% invariant**;
3. Reduces every finalized block `h + K < chain.length` to `activeWitnessSize = 0` and
   `storedBytes ≤ rollupPackMax = 16,392` B/block (`8`B count + `16,384`B envelopes);
4. Bounds total pruned chain storage by `chain.length * 16392 + min K chain.length * 524288`
   (`≤ 517 GB/yr` permanent archival even while verifying `512 KiB/block` of rollup proofs)! -/
theorem pruneWitness_preserves_headerChain_and_permanentBytes
    (H : Crypto.HashFn) (net : Chain.NetParams) (K : Nat) (chain : List RollupBlock)
    (hbudgets : ∀ b ∈ chain, b.BudgetsOk) :
    let pruned := pruneChainBeforeFinality K chain
    pruned.map (RollupBlock.toHead H) = chain.map (RollupBlock.toHead H) ∧
    pruned.map (fun b => (b.toHead H).headHash H) =
      chain.map (fun b => (b.toHead H).headHash H) ∧
    validRollupChain H net (pruned.map (RollupBlock.toHead H)) =
      validRollupChain H net (chain.map (RollupBlock.toHead H)) ∧
    verifyRollupHeaderChain H net pruned =
      verifyRollupHeaderChain H net chain ∧
    rollupCumWork net (pruned.map (RollupBlock.toHead H)) =
      rollupCumWork net (chain.map (RollupBlock.toHead H)) ∧
    (∀ (h : Nat) (hh : h < chain.length),
      let hp : h < pruned.length := by rw [pruneChainBeforeFinality_length]; exact hh
      (pruned[h]'hp).parentStateRoot = (chain[h]'hh).parentStateRoot ∧
      (pruned[h]'hp).effectsRoot = (chain[h]'hh).effectsRoot ∧
      ((pruned[h]'hp).toHead H).witnessRoot = ((chain[h]'hh).toHead H).witnessRoot ∧
      (h + K < chain.length →
        (pruned[h]'hp).activeWitnessSize = 0 ∧
        (pruned[h]'hp).storedBytes ≤ rollupPackMax)) ∧
    chainStoredBytes pruned ≤
      chain.length * rollupPackMax + min K chain.length * rollupWitnessMax ∧
    Extensions.blocksPerYear * rollupPackMax ≤ 517000000000 := by
  have hhdrs : (pruneChainBeforeFinality K chain).map (RollupBlock.toHead H) =
      chain.map (RollupBlock.toHead H) :=
    pruneChainFrom_map_toHead H K chain.length 0 chain
  have hhashes :
      (pruneChainBeforeFinality K chain).map (fun b => (b.toHead H).headHash H) =
      chain.map (fun b => (b.toHead H).headHash H) := by
    have h1 : ∀ xs : List RollupBlock,
        xs.map (fun b => (b.toHead H).headHash H) =
        (xs.map (RollupBlock.toHead H)).map (RollupBlockHead.headHash H) := by
      intro xs; rw [List.map_map]; rfl
    rw [h1, h1, hhdrs]
  refine ⟨hhdrs, hhashes, by rw [hhdrs],
    verifyRollupHeaderChain_pruneChainBeforeFinality H net K chain,
    by rw [hhdrs], ?_,
    pruneChainFrom_storedBytes_bound K chain.length 0 chain (Nat.zero_add _) hbudgets,
    rollup_annual_archival_cap_le_517gb.2.2.1⟩
  intro h hh
  have hget := pruneChainFrom_getElem K chain.length 0 chain h hh
  simp only [Nat.zero_add] at hget
  have hmem : chain[h]'hh ∈ chain := List.getElem_mem hh
  have hbud := hbudgets (chain[h]'hh) hmem
  by_cases hfin : h + K < chain.length
  · have heq : (pruneChainBeforeFinality K chain)[h]'(by rw [pruneChainBeforeFinality_length]; exact hh) =
        (chain[h]'hh).pruneWitness := by
      simpa [pruneChainBeforeFinality, hfin] using hget
    have hcons := pruneWitness_preserves_consensus H 0 0 (chain[h]'hh)
    refine ⟨by rw [heq]; exact hcons.2.2.1, by rw [heq]; exact hcons.2.2.2.1,
      by rw [heq]; exact hcons.2.2.2.2.1, fun _ => ?_⟩
    rw [heq, hcons.2.2.2.2.2.2.2.1, hcons.2.2.2.2.2.2.2.2]
    exact ⟨rfl, hbud.permanentSize_le⟩
  · have heq : (pruneChainBeforeFinality K chain)[h]'(by rw [pruneChainBeforeFinality_length]; exact hh) =
        chain[h]'hh := by
      simpa [pruneChainBeforeFinality, hfin] using hget
    refine ⟨by rw [heq], by rw [heq], by rw [heq], fun hcontra => False.elim (hfin hcontra)⟩

/-! ## §5. Cross-Language Rust (`wire.rs`) ↔ Lean (`Protocol.lean`) SHA3-256 Wire KATs

Deterministic known-answer vectors matching
`rust/crates/kindliad-node/src/tests.rs::rollup_wallet_compaction_pruned_restart_p2p_rpc_and_wire_kats`
bit-for-bit across `RollupTx.permanentBytes`, `rollupTxSighash`, `rollupSponsorPreimage`,
`witnessRoot`, `rollupPackPreimage`, `RollupBlockHead.coreHash`, and `RollupBlockHead.headHash`
for `(A)` single-tx `Direct`, `(B)` single-tx `Sponsored`, and `(C)` 2-tx mixed `[Direct, Sponsored]`
blocks (verified purely with `Crypto.sha3_256` and kernel reduction). -/

section WireKATs

private def katHashFill (b : UInt8) : Hash :=
  ⟨⟨Array.replicate 32 b⟩, by simp [ByteArray.size]⟩

private def katSigFill (b : UInt8) : Crypto.Signature :=
  Crypto.Signature.ofFn (fun _ => katHashFill b)

private def katHexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def katHashHex (h : Hash) : String :=
  String.ofList <|
    h.bytes.data.toList.flatMap fun b =>
      [katHexDigit (b.toNat / 16), katHexDigit (b.toNat % 16)]

/-- Canonical KAT inner `RollupTx` (`DirectCall 8`, 4B `calldata`, 8B `witness`). -/
def katTxDirect : RollupTx where
  fromAddr    := katHashFill 0x11
  nextKey     := katHashFill 0x22
  fees        := 500
  work        := 10000
  size        := 2000
  salt        := 7
  target      := .directCall 8
  calldata    := ⟨#[0xCA, 0xFE, 0xBA, 0xBE]⟩
  witnessHash := Crypto.sha3_256 ⟨#[0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04]⟩
  witnessLen  := 8
  auth        := {
    leafIdx  := ⟨3, by decide⟩
    wotsSig  := katSigFill 0xAA
    authPath := #v[katHashFill 0xBB, katHashFill 0xCC, katHashFill 0xDD]
  }
  witness     := some ⟨#[0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04]⟩

/-- Canonical KAT `RollupFeeBump` wrapping `katTxDirect`. -/
def katFeeBump : RollupFeeBump where
  tx             := katTxDirect
  sponsorAddr    := katHashFill 0x33
  sponsorNextKey := katHashFill 0x44
  extraFee       := 1500
  sponsorSalt    := 99
  sponsorAuth    := {
    leafIdx  := ⟨5, by decide⟩
    wotsSig  := katSigFill 0x55
    authPath := #v[katHashFill 0x66, katHashFill 0x77, katHashFill 0x88]
  }

/-- `(A)` Single-tx `Direct` `RollupBlock`. -/
def katBlkDirect : RollupBlock where
  prev            := katHashFill 0x01
  time            := 1700000001
  nonc            := 42
  mine            := katHashFill 0x02
  parentStateRoot := katHashFill 0x03
  effectsRoot     := katHashFill 0x04
  envelopes       := [.direct katTxDirect]

/-- `(B)` Single-tx `Sponsored` `RollupBlock`. -/
def katBlkSponsored : RollupBlock where
  prev            := katHashFill 0x01
  time            := 1700000001
  nonc            := 42
  mine            := katHashFill 0x02
  parentStateRoot := katHashFill 0x03
  effectsRoot     := katHashFill 0x04
  envelopes       := [.sponsored katFeeBump]

/-- `(C)` Two-tx mixed `[Direct, Sponsored]` `RollupBlock`. -/
def katBlkMixed : RollupBlock where
  prev            := katHashFill 0x01
  time            := 1700000002
  nonc            := 1337
  mine            := katHashFill 0x02
  parentStateRoot := katHashFill 0x03
  effectsRoot     := katHashFill 0x04
  envelopes       := [.direct katTxDirect, .sponsored katFeeBump]

/-- Kernel-verified wire byte lengths matching `wire.rs` (`1274`, `1283`, `2484`, `3759`). -/
theorem rollup_wire_kat_lengths :
    katTxDirect.permanentBytes.size = 1274 ∧
    (rollupPackPreimage katBlkDirect.envelopes).size = 1283 ∧
    katBlkDirect.permanentSize = 1283 ∧
    (rollupPackPreimage katBlkSponsored.envelopes).size = 2484 ∧
    katBlkSponsored.permanentSize = 2484 ∧
    (rollupPackPreimage katBlkMixed.envelopes).size = 3759 ∧
    katBlkMixed.permanentSize = 3759 := by
  decide +kernel

/-- Kernel-verified SHA3-256 digests on the compact preimages (`witnessHash`, 82B `txSighash`,
64B `sponsorPreimage`, 1-leaf & 2-leaf `witnessRoot`s). -/
theorem rollup_wire_kat_short_digests :
    katTxDirect.witnessHash.bytes.data =
      #[0x70, 0x7f, 0xcf, 0xcb, 0x90, 0x51, 0xfc, 0xd5,
        0x90, 0x89, 0x0b, 0x10, 0x41, 0xb2, 0x14, 0xc9,
        0xa0, 0x98, 0x20, 0x91, 0x7b, 0x46, 0xca, 0x88,
        0xc1, 0xb9, 0x1b, 0x87, 0x17, 0xbf, 0x6e, 0x9e] ∧
    (rollupTxSighash Crypto.sha3_256 1700000000 1 katTxDirect).bytes.data =
      #[0x6b, 0xda, 0xe3, 0xdf, 0xe0, 0x7c, 0x9a, 0x8a,
        0x71, 0x66, 0xce, 0x9f, 0x83, 0x82, 0x59, 0x42,
        0x37, 0x8a, 0xbc, 0x7a, 0xea, 0x72, 0x12, 0x46,
        0xe7, 0x71, 0x95, 0xff, 0x28, 0xd0, 0x80, 0x9d] ∧
    (Crypto.sha3_256 (rollupSponsorPreimage Crypto.sha3_256 1700000000 1 katFeeBump)).bytes.data =
      #[0x88, 0x11, 0x8f, 0xd0, 0xe3, 0x00, 0xcd, 0x7a,
        0x65, 0x28, 0x6c, 0xf4, 0xd9, 0xe7, 0x56, 0x48,
        0xf5, 0xd6, 0x16, 0xa5, 0x0b, 0x8b, 0xe7, 0xb6,
        0x5c, 0x6c, 0x38, 0xc1, 0x03, 0x17, 0x38, 0xaf] ∧
    (katBlkDirect.computedWitnessRoot Crypto.sha3_256).bytes.data =
      #[0x15, 0x82, 0xa7, 0xad, 0x3c, 0x43, 0xa5, 0xe5,
        0x53, 0x1b, 0xcb, 0x04, 0x18, 0x24, 0xf0, 0xe8,
        0xee, 0x81, 0xfe, 0x59, 0xca, 0xaf, 0xd6, 0xdb,
        0x31, 0x53, 0x3a, 0x22, 0x58, 0x7b, 0xa1, 0xba] ∧
    (katBlkMixed.computedWitnessRoot Crypto.sha3_256).bytes.data =
      #[0x11, 0xd1, 0xb8, 0x53, 0x1b, 0xc8, 0x16, 0xcb,
        0x21, 0xe1, 0x41, 0x7d, 0xdd, 0xaf, 0xff, 0x84,
        0x73, 0xbd, 0xcf, 0xfe, 0x41, 0xfc, 0x53, 0x7d,
        0x9d, 0xbf, 0x84, 0x4f, 0x21, 0xdf, 0x9c, 0x64] := by
  decide +kernel

/-- Format all 17 cross-language SHA3-256 wire KAT outputs identically to `wire.rs` / `tests.rs`. -/
def rollupWireKatSummary : String :=
  let H := Crypto.sha3_256
  let hd := katBlkDirect.toHead H
  let hs := katBlkSponsored.toHead H
  let hm := katBlkMixed.toHead H
  let spDig := H (rollupSponsorPreimage H 1700000000 1 katFeeBump)
  String.intercalate "\n" [
    s!"tx_permanent_len={katTxDirect.permanentBytes.size}",
    s!"tx_witness_hash={katHashHex katTxDirect.witnessHash}",
    s!"tx_permanent_sha3={katHashHex (H katTxDirect.permanentBytes)}",
    s!"tx_sighash_1700000000_1={katHashHex (rollupTxSighash H 1700000000 1 katTxDirect)}",
    s!"direct_perm_section_len={(rollupPackPreimage katBlkDirect.envelopes).size}",
    s!"direct_witness_root={katHashHex hd.witnessRoot}",
    s!"direct_head_pack={katHashHex hd.pack}",
    s!"direct_head_core_hash={katHashHex (hd.coreHash H)}",
    s!"direct_head_hash={katHashHex (hd.headHash H)}",
    s!"sponsored_perm_section_len={(rollupPackPreimage katBlkSponsored.envelopes).size}",
    s!"sponsored_sponsor_digest_1700000000_1={katHashHex spDig}",
    s!"sponsored_head_pack={katHashHex hs.pack}",
    s!"sponsored_head_core_hash={katHashHex (hs.coreHash H)}",
    s!"sponsored_head_hash={katHashHex (hs.headHash H)}",
    s!"mixed_perm_section_len={(rollupPackPreimage katBlkMixed.envelopes).size}",
    s!"mixed_witness_root={katHashHex hm.witnessRoot}",
    s!"mixed_head_pack={katHashHex hm.pack}",
    s!"mixed_head_core_hash={katHashHex (hm.coreHash H)}",
    s!"mixed_head_hash={katHashHex (hm.headHash H)}"
  ]

/--
info: tx_permanent_len=1274
tx_witness_hash=707fcfcb9051fcd590890b1041b214c9a09820917b46ca88c1b91b8717bf6e9e
tx_permanent_sha3=54ca42c4898bc731bab482549691719609c37d106a59d88b696b4bbb0c6af424
tx_sighash_1700000000_1=6bdae3dfe07c9a8a7166ce9f83825942378abc7aea721246e77195ff28d0809d
direct_perm_section_len=1283
direct_witness_root=1582a7ad3c43a5e5531bcb041824f0e8ee81fe59caafd6db31533a22587ba1ba
direct_head_pack=3c059d9c22e242543f911065c00885dfad65b5a537e7c6905a91a8cee1296a22
direct_head_core_hash=07a2686749e3ad4cd2cbfaf7b254112e5519502e91e21170abb9924fa6304ccc
direct_head_hash=401687b52da8bc237b6ad41a6cd1041e8247fec0764de33ede4969d29a47a686
sponsored_perm_section_len=2484
sponsored_sponsor_digest_1700000000_1=88118fd0e300cd7a65286cf4d9e75648f5d616a50b8be7b65c6c38c1031738af
sponsored_head_pack=2f47c39d24befb35b6922d70d864dec263ebe9569fdd28807618b64678ca3c76
sponsored_head_core_hash=6d9f42f56d2e2f3276984c9d8a82b81f55a81748107e679b2d67a11dca2b13d1
sponsored_head_hash=d2128120212a32495de02f2c04e50f3deff32eadff21b46ef00ceccaacd85ee3
mixed_perm_section_len=3759
mixed_witness_root=11d1b8531bc816cb21e1417dddafff8473bdcffe41fc537d9dbf844f21df9c64
mixed_head_pack=8de72f8eddb8e34f6bc78ebbc7432f8d6a64fb07a8d687328a37ad76bd0f60d1
mixed_head_core_hash=cf8e555bdd265f0e57bf9ecc371b4faa1c3a76fc14b383152cbd0fb20ad4190a
mixed_head_hash=b19eccc76f6927635b26b5b641ccd4d75a024d0848c437f90cd42df7515356ae
-/
#guard_msgs in
#eval IO.println rollupWireKatSummary

end WireKATs

end Kindliad.Rollup
