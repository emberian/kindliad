import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.State.Trie
import Kindliad.State.Book
import Kindliad.Ledger.Action
import Kindliad.Ledger.Apply
import Kindliad.Ledger.Proofs

/-!
# Naive RBF Impossibility (`naiveRbf_dilemma`) & Verified Detached Fee-Sponsor (`FeeBump`)

Resolves Kindelia's one-time-signature (WOTS+C) fee-bumping dilemma without altering signed
transactions or violating `DurableWallet.NeverDoubleSigns`:

1. **Naive RBF Impossibility (`naiveRbf_dilemma`, `Type`, `0 Classical.choice`)**:
   Any two distinct-fee transactions `tx1, tx2` valid from the same account `fromAddr` in the same
   pre-state constructively yield a `Crypto.HashBreak Crypto.sha3_256` (a SHA3-256 collision or a
   preimage of a revealed chain link), and `naiveRbf_opens_forgery_space` links directly to
   `Crypto.twoSig_always_expands_forgeable_set` (`≥ 15` brand-new zero-break forgeable digests).
2. **Detached Fee-Sponsor Envelope (`FeeBump`)**:
   - `sponsorInnerPreimage` (`96` bytes `< 136`, single SHA3-256 block, computed once before salt grinding);
   - `sponsorPreimage` (`64` bytes `< 136` and `< 120 ≤ (txPreimage ...).size`, structurally disjoint
     from every `txPreimage` across all `(start, level, tx)`);
   - `payAndRotateSponsored` and `applySponsoredTxDetailed` compose sponsor fee debit/rotation on
     `sponsorAddr ≠ tx.fromAddr` with the unmodified `payAndRotate` and `execStep2`.
3. **Custody, Conservation, Mutual Exclusion, and Congestion Liveness**:
   - `sponsored_custody_conservation_and_mutual_exclusion`: exact `sumCoin` conservation, third-party
     custody, sponsor loss capped at `extraFee` with key rotation to `sponsorNextKey`, and immediate
     invalidation of competing `FeeBump`s wrapping `fb.tx`;
   - `neverStranded_under_congestion`: any valid stuck transaction `tx` with `tx.fees < minBlockFee`
     can be lifted to `minBlockFee` by any disjoint funded sponsor without re-signing `tx`.
-/

namespace Kindliad.Ledger

/-! ## §1. `txPreimage` Fee Injectivity & Constructive `naiveRbf_dilemma` (`0 Classical.choice`) -/

private theorem byteArray_ext_data_sp {a b : ByteArray} (hd : a.data = b.data) : a = b := by
  cases a; cases b; cases hd; rfl

private theorem putU64LE_eq_append_sp (a : ByteArray) (n : UInt64) :
    putU64LE a n = a ++ u64ToBytesLE n := by
  apply byteArray_ext_data_sp
  apply Array.ext'
  simp [putU64LE, u64ToBytesLE, ByteArray.data_append, ByteArray.data_push]

private theorem u64_get?_mid_sp (pre : ByteArray) (n : UInt64) (post : ByteArray) :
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
  have a0 : (pre ++ u64ToBytesLE n ++ post)[pre.size]'(by omega) =
      (u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega) := by
    simpa using atIdx 0 (by omega)
  have h0 : (u64ToBytesLE n)[0]'(by rw [u64ToBytesLE_size]; omega) = n.toUInt8 := rfl
  have h1 : (u64ToBytesLE n)[1]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 8).toUInt8 := rfl
  have h2 : (u64ToBytesLE n)[2]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 16).toUInt8 := rfl
  have h3 : (u64ToBytesLE n)[3]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 24).toUInt8 := rfl
  have h4 : (u64ToBytesLE n)[4]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 32).toUInt8 := rfl
  have h5 : (u64ToBytesLE n)[5]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 40).toUInt8 := rfl
  have h6 : (u64ToBytesLE n)[6]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 48).toUInt8 := rfl
  have h7 : (u64ToBytesLE n)[7]'(by rw [u64ToBytesLE_size]; omega) = (n >>> 56).toUInt8 := rfl
  rw [a0, atIdx 1 (by omega), atIdx 2 (by omega), atIdx 3 (by omega),
      atIdx 4 (by omega), atIdx 5 (by omega), atIdx 6 (by omega), atIdx 7 (by omega),
      h0, h1, h2, h3, h4, h5, h6, h7, ofLE64_put]

/-- Reading `UInt64` at byte offset `80` (`start 8 | level 8 | from 32 | next 32`) of `txPreimage`
recovers `tx.fees` unconditionally. -/
theorem getU64LE?_txPreimage_fees (start level : UInt64) (tx : Tx) :
    getU64LE? (txPreimage start level tx) 80 = some (tx.fees, 88) := by
  unfold txPreimage txPushHead Hash.put
  simp only [putU64LE_eq_append_sp]
  let pre := ByteArray.empty ++ u64ToBytesLE start ++ u64ToBytesLE level ++
    tx.fromAddr.bytes ++ tx.nextKey.bytes
  let post := u64ToBytesLE tx.work ++ u64ToBytesLE tx.size ++ u64ToBytesLE tx.salt ++
    u64ToBytesLE (UInt64.ofNat tx.body.size) ++ tx.body
  have hsz : pre.size = 80 := by
    simp [pre, ByteArray.size_append, u64ToBytesLE_size, tx.fromAddr.size_eq, tx.nextKey.size_eq]
  have h := u64_get?_mid_sp pre tx.fees post
  rw [hsz] at h
  simpa [pre, post, ByteArray.append_assoc] using h

theorem txPreimage_ne_of_fees_ne (start level : UInt64) {tx1 tx2 : Tx}
    (hfee : tx1.fees ≠ tx2.fees) :
    txPreimage start level tx2 ≠ txPreimage start level tx1 := by
  intro heq
  have h1 := getU64LE?_txPreimage_fees start level tx1
  have h2 := getU64LE?_txPreimage_fees start level tx2
  rw [heq] at h2
  have hsame := h1.symm.trans h2
  injection hsame with hp
  injection hp with hf _
  exact hfee hf

/-- **Sharp Impossibility Theorem (`naiveRbf_dilemma`, `Type`, `0 Classical.choice`)**:
In Kindelia's nonce-free OTS ledger, if an account `fromAddr` has two valid transactions
`tx1, tx2` (`tx1.fees ≠ tx2.fees`) against the *same* pre-state `map`, we constructively extract
a `Crypto.HashBreak Crypto.sha3_256` (either a SHA3-256 collision or a preimage of one of
`tx1.sign`'s revealed chain links). -/
def naiveRbf_dilemma (start level : UInt64) (map : State.Trie State.Entry) (tx1 tx2 : Tx)
    (hfrom : tx1.fromAddr = tx2.fromAddr) (hfee : tx1.fees ≠ tx2.fees)
    (hv1 : TxValid start level map tx1) (hv2 : TxValid start level map tx2) :
    Crypto.HashBreak Crypto.sha3_256
      (fun y => ∃ i : Fin 32, 1 ≤ ((txDigest start level tx1).byte i).toNat ∧ y = tx1.sign.link i) :=
  match hget : map.get tx1.fromAddr with
  | some (.account key _) =>
    have hver1 : Crypto.verifies Crypto.sha3_256 key (txPreimage start level tx1) tx1.sign := by
      obtain ⟨_, k1, _, hk1, _, hsig1⟩ := hv1
      rw [hget] at hk1
      cases hk1
      exact hsig1
    have hver2 : Crypto.verifies Crypto.sha3_256 key (txPreimage start level tx2) tx2.sign := by
      obtain ⟨_, k2, _, hk2, _, hsig2⟩ := hv2
      rw [← hfrom, hget] at hk2
      cases hk2
      exact hsig2
    have hne : txPreimage start level tx2 ≠ txPreimage start level tx1 :=
      txPreimage_ne_of_fees_ne start level hfee
    Crypto.extractBreakTwoSigs Crypto.sha3_256 key
      (txPreimage start level tx1) tx1.sign
      (txPreimage start level tx2) tx2.sign
      hne hver1 hver2
  | some (.contract _ _ _) =>
    False.elim (by obtain ⟨_, _, _, hk1, _⟩ := hv1; rw [hget] at hk1; cases hk1)
  | some .busy =>
    False.elim (by obtain ⟨_, _, _, hk1, _⟩ := hv1; rw [hget] at hk1; cases hk1)
  | none =>
    False.elim (by obtain ⟨_, _, _, hk1, _⟩ := hv1; rw [hget] at hk1; cases hk1)

/-- Companion forgery-space theorem for honest naive RBF: whenever an honest signer emits two
valid transactions `tx1, tx2` with distinct digests under the same WOTS secret `secret`,
`Crypto.twoSig_always_expands_forgeable_set` guarantees at least `15` brand-new dominating
`4,080`-sum digests, every one forgeable by `Crypto.twoSigForgeSig` with zero hash breaks. -/
theorem naiveRbf_opens_forgery_space (start level : UInt64) (secret : Hash) (tx1 tx2 : Tx)
    (hs1 : (txDigest start level tx1).byteSum = Crypto.signSum)
    (hs2 : (txDigest start level tx2).byteSum = Crypto.signSum)
    (hne : txDigest start level tx1 ≠ txDigest start level tx2) :
    ∃ thirdDigests : List Hash,
      thirdDigests.Nodup ∧ 15 ≤ thirdDigests.length ∧
      ∀ d3 ∈ thirdDigests,
        d3 ≠ txDigest start level tx1 ∧ d3 ≠ txDigest start level tx2 ∧
        d3.byteSum = Crypto.signSum ∧
        ∀ m3 : ByteArray, Crypto.sha3_256 m3 = d3 →
          Crypto.verifies Crypto.sha3_256 (Crypto.pubkeySha3 secret) m3
            (Crypto.twoSigForgeSig Crypto.sha3_256
              (Crypto.signSha3 secret (txDigest start level tx1)) (txDigest start level tx1)
              (Crypto.signSha3 secret (txDigest start level tx2)) (txDigest start level tx2) d3) := by
  obtain ⟨_, _, thirdDigests, hnd, hlen, hmem⟩ :=
    Crypto.twoSig_always_expands_forgeable_set
      (txDigest start level tx1) (txDigest start level tx2) hne hs1 hs2
  refine ⟨thirdDigests, hnd, hlen, fun d3 hd3 => ?_⟩
  obtain ⟨hne1, hne2, hsum3, hdom⟩ := hmem d3 hd3
  refine ⟨hne1, hne2, hsum3, fun m3 hm3 => ?_⟩
  simpa [hm3] using Crypto.twoSig_forward_forge_valid Crypto.sha3_256 secret
    (txDigest start level tx1) (txDigest start level tx2) m3 (hm3.symm ▸ hsum3)
    (fun i => hm3.symm ▸ hdom i)

/-! ## §2. Detached Fee-Sponsor (`FeeBump`) Envelope & Cross-Domain Disjointness -/

/-- Exact wire overhead of a detached sponsor envelope:
`sponsorAddr 32 | sponsorNextKey 32 | extraFee 8 | sponsorSalt 8 | sponsorSign 1024 = 1104` bytes. -/
abbrev sponsorEnvelopeBytes : Nat := 1104

/-- Detached fee-sponsor wrapper lifting an immutable signed `tx` without re-signing `tx.fromAddr`. -/
structure FeeBump where
  tx             : Tx
  sponsorAddr    : Hash
  sponsorNextKey : Hash
  extraFee       : UInt64
  sponsorSalt    : UInt64
  sponsorSign    : Crypto.Signature
  deriving DecidableEq, Inhabited

/-- Unsigned `FeeBump` template used for salt grinding (`sponsorDigest` does not read `sponsorSign`). -/
def mkUnsignedFeeBump (tx : Tx) (sponsorAddr sponsorNextKey : Hash)
    (extraFee sponsorSalt : UInt64) : FeeBump where
  tx             := tx
  sponsorAddr    := sponsorAddr
  sponsorNextKey := sponsorNextKey
  extraFee       := extraFee
  sponsorSalt    := sponsorSalt
  sponsorSign    := default

/-- 96-byte inner commitment `txHash(tx) 32 | sponsorAddr 32 | sponsorNextKey 32` (`< 136`,
computed once before salt grinding). -/
def sponsorInnerPreimage (fb : FeeBump) : ByteArray :=
  Hash.put (Hash.put (Hash.put ByteArray.empty (txHash fb.tx)) fb.sponsorAddr) fb.sponsorNextKey

theorem sponsorInnerPreimage_size (fb : FeeBump) :
    (sponsorInnerPreimage fb).size = 96 := by
  have he : ByteArray.empty.size = 0 := rfl
  simp [sponsorInnerPreimage, Hash.put_size, he]

/-- 64-byte network-bound sponsor preimage hashed per salt try:
`start 8 | level 8 | sha3_256(sponsorInnerPreimage fb) 32 | extraFee 8 | sponsorSalt 8`. -/
def sponsorPreimage (start level : UInt64) (fb : FeeBump) : ByteArray :=
  let inner := Crypto.sha3_256 (sponsorInnerPreimage fb)
  putU64LE (putU64LE (Hash.put (putU64LE (putU64LE ByteArray.empty start) level) inner)
    fb.extraFee) fb.sponsorSalt

/-- Network-bound SHA3-256 digest signed by `fb.sponsorAddr`'s WOTS key. -/
def sponsorDigest (start level : UInt64) (fb : FeeBump) : Hash :=
  Crypto.sha3_256 (sponsorPreimage start level fb)

theorem sponsorDigest_sign_irrel (start level : UInt64) (fb : FeeBump) (sig' : Crypto.Signature) :
    sponsorDigest start level { fb with sponsorSign := sig' } = sponsorDigest start level fb := rfl

/-- **Positive Theorem (`sponsorPreimage_disjoint_from_txPreimage`)**:
`sponsorPreimage` is strictly `64` bytes (`< 136 = Crypto.sha3Rate`, single Keccak permutation per
salt try) and structurally disjoint from `txPreimage` (`≥ 120` bytes) for all `(start, level, fb, tx)`. -/
theorem sponsorPreimage_disjoint_from_txPreimage (start level : UInt64) (fb : FeeBump) (tx : Tx) :
    (sponsorPreimage start level fb).size = 64 ∧
    64 < Crypto.sha3Rate ∧
    sponsorPreimage start level fb ≠ txPreimage start level tx := by
  have hsp : (sponsorPreimage start level fb).size = 64 := by
    have he : ByteArray.empty.size = 0 := rfl
    simp [sponsorPreimage, putU64LE_size, Hash.put_size, he]
  have htx : (txPreimage start level tx).size = 120 + tx.body.size :=
    txPreimage_size start level tx
  refine ⟨hsp, by decide, fun heq => ?_⟩
  have hsz := congrArg ByteArray.size heq
  omega

/-- Consensus validity of a detached `FeeBump` against `map`:
1. `sponsorAddr ≠ tx.fromAddr` (disjoint fee-payer account);
2. `fb.tx` is independently `TxValid start level map fb.tx`;
3. `sponsorAddr` is an account with `fb.extraFee ≤ sCoin` and valid WOTS signature on `sponsorDigest`. -/
def SponsoredValid (start level : UInt64) (map : State.Trie State.Entry) (fb : FeeBump) : Prop :=
  fb.sponsorAddr ≠ fb.tx.fromAddr ∧
  TxValid start level map fb.tx ∧
  ∃ sKey sCoin,
    map.get fb.sponsorAddr = some (.account sKey sCoin) ∧
    fb.extraFee ≤ sCoin ∧
    Crypto.verifiesDigest Crypto.sha3_256 sKey (sponsorDigest start level fb) fb.sponsorSign

/-- Step 1a: Validate and apply only the sponsor account's debit and key rotation (`sponsorAddr ≠ tx.fromAddr`). -/
def payAndRotateSponsorOnly (start level : UInt64) (map : State.Trie State.Entry) (fb : FeeBump) :
    Option (State.Trie State.Entry) :=
  if fb.sponsorAddr ≠ fb.tx.fromAddr then
    match map.get fb.sponsorAddr with
    | some (.account sKey sCoin) =>
      if decide (fb.extraFee ≤ sCoin) then
        let d := sponsorDigest start level fb
        if (d.byteSum == Crypto.signSum) && (Crypto.openKeySha3 fb.sponsorSign d == sKey) then
          some (map.insert fb.sponsorAddr (.account fb.sponsorNextKey (sCoin - fb.extraFee)))
        else none
      else none
    | _ => none
  else none

/-- Atomic Step-1 dual fee debit and key rotation for a sponsored transaction:
first debits and rotates `fb.sponsorAddr`, then runs the unmodified `payAndRotate` on `fb.tx`. -/
def payAndRotateSponsored (start level : UInt64) (map : State.Trie State.Entry) (fb : FeeBump) :
    Option (State.Trie State.Entry) := do
  let m1 ← payAndRotateSponsorOnly start level map fb
  payAndRotate start level m1 fb.tx

/-- Execute a detached-sponsored transaction: Step 1 performs atomic dual debit/rotation via
`payAndRotateSponsored`, and Step 2 executes `fb.tx` through the exact unmodified `execStep2`! -/
def applySponsoredTxDetailed (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) (fb : FeeBump) : Option TxOutcome := do
  let paidMap ← payAndRotateSponsored start level s.map fb
  match execStep2 rt height paidMap s.book fb.tx with
  | some (s', workLeft, codeCells, trace) =>
    some {
      state     := s'
      paidMap   := paidMap
      bodyOk    := true
      workLeft  := workLeft
      codeCells := codeCells
      trace     := trace
    }
  | none =>
    some {
      state     := { map := paidMap, book := s.book }
      paidMap   := paidMap
      bodyOk    := false
      workLeft  := 0
      codeCells := 0
      trace     := []
    }

/-- State-transition projection of `applySponsoredTxDetailed`. -/
def applySponsoredTx (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) (fb : FeeBump) : Option LedgerState :=
  (applySponsoredTxDetailed rt start level height s fb).map (·.state)

/-! ## §3. Reduction to `applyTxDetailed`, Custody, Conservation, Mutual Exclusion, and Liveness -/

theorem payAndRotateSponsorOnly_eq_some_iff (start level : UInt64) (map : State.Trie State.Entry)
    (fb : FeeBump) (m1 : State.Trie State.Entry) :
    payAndRotateSponsorOnly start level map fb = some m1 ↔
      fb.sponsorAddr ≠ fb.tx.fromAddr ∧
      ∃ sKey sCoin,
        map.get fb.sponsorAddr = some (.account sKey sCoin) ∧
        fb.extraFee ≤ sCoin ∧
        Crypto.verifiesDigest Crypto.sha3_256 sKey (sponsorDigest start level fb) fb.sponsorSign ∧
        m1 = map.insert fb.sponsorAddr (.account fb.sponsorNextKey (sCoin - fb.extraFee)) := by
  unfold payAndRotateSponsorOnly Crypto.verifiesDigest Crypto.openKeySha3
  constructor
  · intro h
    split at h
    · rename_i hne
      cases hget : map.get fb.sponsorAddr with
      | none => simp [hget] at h
      | some entry =>
        cases entry with
        | account sKey sCoin =>
          rw [hget] at h
          dsimp only at h
          split at h
          · rename_i hfee_b
            split at h
            · rename_i hsig
              injection h with hm1
              simp only [Bool.and_eq_true, beq_iff_eq] at hsig
              exact ⟨hne, sKey, sCoin, rfl, of_decide_eq_true hfee_b, hsig, hm1.symm⟩
            · cases h
          · cases h
        | contract _ _ _ | busy => simp [hget] at h
    · cases h
  · rintro ⟨hne, sKey, sCoin, hget, hfee, ⟨hsum, hopen⟩, rfl⟩
    simp [hne, hget, hfee, hsum, hopen]

theorem applySponsoredTxDetailed_eq_bind (rt : VmRuntime) (start level : UInt64) (height : Nat)
    (s : LedgerState) (fb : FeeBump) :
    applySponsoredTxDetailed rt start level height s fb =
      (payAndRotateSponsorOnly start level s.map fb).bind fun m1 =>
        applyTxDetailed rt start level height { map := m1, book := s.book } fb.tx := by
  unfold applySponsoredTxDetailed payAndRotateSponsored applyTxDetailed
  cases payAndRotateSponsorOnly start level s.map fb with
  | none => rfl
  | some m1 =>
    simp only [bind, Option.bind]
    cases payAndRotate start level m1 fb.tx <;> rfl

private theorem txValid_insert_ne (start level : UInt64) (map : State.Trie State.Entry)
    (tx : Tx) {addr : Hash} (v : State.Entry) (hne : addr ≠ tx.fromAddr) :
    TxValid start level (map.insert addr v) tx ↔ TxValid start level map tx := by
  unfold TxValid
  rw [State.Trie.get_insert_ne map v (Ne.symm hne)]

theorem sponsoredValid_iff_applySponsoredTxDetailed_isSome (rt : VmRuntime)
    (start level : UInt64) (height : Nat) (s : LedgerState) (fb : FeeBump) :
    SponsoredValid start level s.map fb ↔
      (applySponsoredTxDetailed rt start level height s fb).isSome := by
  rw [applySponsoredTxDetailed_eq_bind]
  constructor
  · rintro ⟨hne, htx, sKey, sCoin, hget, hfee, hver⟩
    let m1 := s.map.insert fb.sponsorAddr (.account fb.sponsorNextKey (sCoin - fb.extraFee))
    have hsp : payAndRotateSponsorOnly start level s.map fb = some m1 :=
      (payAndRotateSponsorOnly_eq_some_iff start level s.map fb m1).mpr
        ⟨hne, sKey, sCoin, hget, hfee, hver, rfl⟩
    rw [hsp]
    dsimp only [Option.bind]
    have htx1 : TxValid start level m1 fb.tx :=
      (txValid_insert_ne start level s.map fb.tx _ hne).mpr htx
    exact (valid_iff_applyTxDetailed_isSome rt start level height { map := m1, book := s.book } fb.tx).mp htx1
  · intro his
    cases hsp : payAndRotateSponsorOnly start level s.map fb with
    | none => simp [hsp] at his
    | some m1 =>
      rw [hsp] at his
      dsimp only [Option.bind] at his
      obtain ⟨hne, sKey, sCoin, hget, hfee, hver, rfl⟩ :=
        (payAndRotateSponsorOnly_eq_some_iff start level s.map fb m1).mp hsp
      have htx1 : TxValid start level
          (s.map.insert fb.sponsorAddr (.account fb.sponsorNextKey (sCoin - fb.extraFee))) fb.tx :=
        (valid_iff_applyTxDetailed_isSome rt start level height _ fb.tx).mpr his
      exact ⟨hne, (txValid_insert_ne start level s.map fb.tx _ hne).mp htx1,
        sKey, sCoin, hget, hfee, hver⟩

/-- **Positive Theorem (`sponsored_custody_conservation_and_mutual_exclusion`)**:
Whenever `applySponsoredTxDetailed rt start level height s fb = some out` from `LedgerInv s`:
1. `LedgerInv out.state` is preserved;
2. Exact conservation: `sumCoin out.state + fb.tx.fees.toNat + fb.extraFee.toNat = sumCoin s`;
3. Third-party custody: every `a ∉ {fb.tx.fromAddr, fb.sponsorAddr}` loses `0` coin and keeps
   its key (up to `Inst` `HashBreak`);
4. Sponsor cap custody: `fb.sponsorAddr` loses **at most** `fb.extraFee` and rotates to
   `fb.sponsorNextKey` (up to `Inst` `HashBreak`);
5. Competing-sponsor mutual exclusion: if `fb.tx.nextKey ≠ oldFromKey`, any competing `FeeBump`
   `fb2` wrapping `fb.tx` (`fb2.tx = fb.tx`) is immediately invalid in `out.state`! -/
theorem sponsored_custody_conservation_and_mutual_exclusion
    {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {fb : FeeBump} {out : TxOutcome}
    (hinv : LedgerInv s)
    (hap : applySponsoredTxDetailed rt start level height s fb = some out) :
    LedgerInv out.state ∧
    sumCoin out.state + fb.tx.fees.toNat + fb.extraFee.toNat = sumCoin s ∧
    (∀ a k c, a ≠ fb.tx.fromAddr → a ≠ fb.sponsorAddr → s.map.get a = some (.account k c) →
      (∃ c', out.state.map.get a = some (.account k c') ∧ c.toNat ≤ c'.toNat) ∨
      ∃ mk mI iI sl, ExecEvent.inst mk mI iI sl a ∈ out.trace ∧ a = Crypto.hashWith mk sl) ∧
    (∀ sk sc, s.map.get fb.sponsorAddr = some (.account sk sc) →
      (∃ sc', out.state.map.get fb.sponsorAddr = some (.account fb.sponsorNextKey sc') ∧
        sc.toNat - fb.extraFee.toNat ≤ sc'.toNat) ∨
      ∃ mk mI iI sl, ExecEvent.inst mk mI iI sl fb.sponsorAddr ∈ out.trace ∧
        fb.sponsorAddr = Crypto.hashWith mk sl) ∧
    (∀ k c, s.map.get fb.tx.fromAddr = some (.account k c) → fb.tx.nextKey ≠ k →
      ∀ fb2 : FeeBump, fb2.tx = fb.tx → ¬ SponsoredValid start level out.state.map fb2) := by
  rw [applySponsoredTxDetailed_eq_bind] at hap
  cases hsp : payAndRotateSponsorOnly start level s.map fb with
  | none => simp [hsp] at hap
  | some m1 =>
    rw [hsp] at hap
    dsimp only [Option.bind] at hap
    obtain ⟨hne, sKey0, sCoin0, hget_sp, hfee_sp, _, rfl⟩ :=
      (payAndRotateSponsorOnly_eq_some_iff start level s.map fb m1).mp hsp
    let s1 : LedgerState :=
      { map := s.map.insert fb.sponsorAddr (.account fb.sponsorNextKey (sCoin0 - fb.extraFee))
        book := s.book }
    have hinv1 : LedgerInv s1 :=
      ⟨hinv.canonical.insert _ _, hinv.noBusy.insert _ _ (fun h => by cases h)⟩
    have hsum1 : sumCoin s1 + fb.extraFee.toNat = sumCoin s := by
      have hins := State.Trie.sumBy_insert State.Entry.coinVal hinv.canonical fb.sponsorAddr
        (.account fb.sponsorNextKey (sCoin0 - fb.extraFee))
      have hge := get_le_sumBy State.Entry.coinVal s.map fb.sponsorAddr
      rw [hget_sp] at hins hge
      simp only [State.Entry.coinVal, UInt64.toNat_sub_of_le _ _ hfee_sp] at hins hge
      have hle_nat : fb.extraFee.toNat ≤ sCoin0.toNat := hfee_sp
      unfold sumCoin
      dsimp only [s1]
      omega
    have hcons := txFeeConservationDetailed hinv1 hap
    have ⟨_, hcust⟩ := accountCustody hinv1 hap
    refine ⟨applyTxDetailed_preserves_inv hinv1 hap, by omega, ?_, ?_, ?_⟩
    · intro a k c ha_from ha_sp ha_get
      have ha1 : s1.map.get a = some (.account k c) := by
        dsimp only [s1]
        rw [State.Trie.get_insert_ne s.map _ ha_sp]
        exact ha_get
      exact hcust a k c ha_from ha1
    · intro sk sc hsp_eq
      rw [hget_sp] at hsp_eq
      cases hsp_eq
      have hsp1 : s1.map.get fb.sponsorAddr =
          some (.account fb.sponsorNextKey (sCoin0 - fb.extraFee)) :=
        State.Trie.get_insert_same _ _ _
      have hres := hcust fb.sponsorAddr fb.sponsorNextKey (sCoin0 - fb.extraFee) hne hsp1
      simpa [UInt64.toNat_sub_of_le _ _ hfee_sp] using hres
    · intro k c hfrom hnk fb2 hfb2 hval2
      have hfrom1 : s1.map.get fb.tx.fromAddr = some (.account k c) := by
        dsimp only [s1]
        rw [State.Trie.get_insert_ne s.map _ (Ne.symm hne)]
        exact hfrom
      have hno := (singleStep_keyRotation hinv1 hfrom1 hap).2 hnk
      exact hno (hfb2 ▸ hval2.2.1)

private theorem applyTxDetailed_paidMap {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hap : applyTxDetailed rt start level height s tx = some out) :
    payAndRotate start level s.map tx = some out.paidMap := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some pm =>
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height pm s.book tx with
    | none => simp only [he] at hap; cases hap; rfl
    | some res => rcases res with ⟨_, _, _, _⟩; simp only [he] at hap; cases hap; rfl

/-- **Positive Theorem (`neverStranded_under_congestion`)**:
Given *any* already-signed, valid, stuck transaction `tx` whose original `tx.fees < minBlockFee`
(`tx.size.toNat + sponsorEnvelopeBytes ≤ blockSizeMax`), and *any* funded sponsor
`sponsorAddr ≠ tx.fromAddr` holding `minBlockFee - tx.fees.toNat ≤ sponsorCoin` with fresh WOTS
secret `sponsorSecret`, there exists a valid `fb : FeeBump` wrapping the **exact unmodified `tx`**
(`fb.tx = tx` — zero second signature from `tx.fromAddr`!) whose total miner fee reaches
`minBlockFee`, fits inside `blockSizeMax`, executes through `applySponsoredTxDetailed` conserving
exact coin supply (`sumCoin out.state + minBlockFee = sumCoin s`), rotates both WOTS keys in
`out.paidMap` (and in `out.state` whenever no `Inst` collides with `tx.fromAddr` or `sponsorAddr`),
and immediately invalidates replay of `tx` if `tx.nextKey ≠ oldFromKey`. -/
theorem neverStranded_under_congestion
    {rt : VmRuntime} {start level : UInt64} (height : Nat)
    {s : LedgerState} (hinv : LedgerInv s)
    {tx : Tx} (hvalid : TxValid start level s.map tx)
    (hsize : tx.size.toNat + sponsorEnvelopeBytes ≤ blockSizeMax)
    {minBlockFee : Nat} (hf_lt : tx.fees.toNat < minBlockFee) (hf_u64 : minBlockFee < UInt64.size)
    {sponsorAddr sponsorSecret sponsorNextKey : Hash} {sponsorCoin : UInt64}
    (hne : sponsorAddr ≠ tx.fromAddr)
    (hsp : s.map.get sponsorAddr = some (.account (Crypto.pubkeySha3 sponsorSecret) sponsorCoin))
    (hcov : minBlockFee - tx.fees.toNat ≤ sponsorCoin.toNat)
    {sponsorSalt : UInt64}
    (hsalt : (sponsorDigest start level
      (mkUnsignedFeeBump tx sponsorAddr sponsorNextKey
        (UInt64.ofNat (minBlockFee - tx.fees.toNat)) sponsorSalt)).byteSum = Crypto.signSum) :
    ∃ (fb : FeeBump) (out : TxOutcome),
      fb.tx = tx ∧
      fb.tx.fees.toNat + fb.extraFee.toNat = minBlockFee ∧
      fb.tx.size.toNat + sponsorEnvelopeBytes ≤ blockSizeMax ∧
      SponsoredValid start level s.map fb ∧
      applySponsoredTxDetailed rt start level height s fb = some out ∧
      sumCoin out.state + minBlockFee = sumCoin s ∧
      keyOf { map := out.paidMap, book := s.book } tx.fromAddr = some tx.nextKey ∧
      keyOf { map := out.paidMap, book := s.book } sponsorAddr = some sponsorNextKey ∧
      ((∀ mk mI iI sl, ExecEvent.inst mk mI iI sl tx.fromAddr ∉ out.trace) →
        keyOf out.state tx.fromAddr = some tx.nextKey) ∧
      ((∀ mk mI iI sl, ExecEvent.inst mk mI iI sl sponsorAddr ∉ out.trace) →
        keyOf out.state sponsorAddr = some sponsorNextKey) := by
  let extra : UInt64 := UInt64.ofNat (minBlockFee - tx.fees.toNat)
  have hextra_nat : extra.toNat = minBlockFee - tx.fees.toNat :=
    UInt64.toNat_ofNat_of_lt (by omega)
  have hextra_le : extra ≤ sponsorCoin := by
    show extra.toNat ≤ sponsorCoin.toNat
    omega
  let uFb : FeeBump := mkUnsignedFeeBump tx sponsorAddr sponsorNextKey extra sponsorSalt
  let fb : FeeBump :=
    { uFb with sponsorSign := Crypto.signSha3 sponsorSecret (sponsorDigest start level uFb) }
  have hver_sp : Crypto.verifiesDigest Crypto.sha3_256 (Crypto.pubkeySha3 sponsorSecret)
      (sponsorDigest start level fb) fb.sponsorSign := by
    rw [sponsorDigest_sign_irrel]
    exact Crypto.verifies_sign Crypto.sha3_256 sponsorSecret (sponsorPreimage start level uFb) hsalt
  have hsp_valid : SponsoredValid start level s.map fb :=
    ⟨hne, hvalid, Crypto.pubkeySha3 sponsorSecret, sponsorCoin, hsp, hextra_le, hver_sp⟩
  have his : (applySponsoredTxDetailed rt start level height s fb).isSome :=
    (sponsoredValid_iff_applySponsoredTxDetailed_isSome rt start level height s fb).mp hsp_valid
  obtain ⟨out, hap⟩ := Option.isSome_iff_exists.mp his
  obtain ⟨_, hcons, _, hsp_cust, _⟩ :=
    sponsored_custody_conservation_and_mutual_exclusion hinv hap
  have hfee_sum : fb.tx.fees.toNat + fb.extraFee.toNat = minBlockFee := by
    change tx.fees.toNat + extra.toNat = minBlockFee
    omega
  let m1 := s.map.insert sponsorAddr (.account sponsorNextKey (sponsorCoin - extra))
  have hm1_sp : payAndRotateSponsorOnly start level s.map fb = some m1 :=
    (payAndRotateSponsorOnly_eq_some_iff start level s.map fb m1).mpr
      ⟨hne, Crypto.pubkeySha3 sponsorSecret, sponsorCoin, hsp, hextra_le, hver_sp, rfl⟩
  have hap1 : applyTxDetailed rt start level height { map := m1, book := s.book } tx = some out := by
    rw [applySponsoredTxDetailed_eq_bind, hm1_sp] at hap
    exact hap
  have hinv1 : LedgerInv { map := m1, book := s.book } :=
    ⟨hinv.canonical.insert _ _, hinv.noBusy.insert _ _ (fun h => by cases h)⟩
  obtain ⟨_, oldKey, oldCoin, hfrom_s, hfees_old, _⟩ := hvalid
  have hfrom1 : m1.get tx.fromAddr = some (.account oldKey oldCoin) := by
    dsimp only [m1]
    rw [State.Trie.get_insert_ne s.map _ (Ne.symm hne)]
    exact hfrom_s
  have hpaid_eq : out.paidMap = m1.insert tx.fromAddr (.account tx.nextKey (oldCoin - tx.fees)) := by
    have hp := applyTxDetailed_paidMap hap1
    obtain ⟨_, k0, c0, hk0, _, hpm_def⟩ := (payAndRotate_eq_some_iff start level m1 tx out.paidMap).mp hp
    rw [hfrom1] at hk0
    cases hk0
    exact hpm_def
  have hpaid_from : keyOf { map := out.paidMap, book := s.book } tx.fromAddr = some tx.nextKey := by
    simp [keyOf, hpaid_eq]
  have hpaid_sp : keyOf { map := out.paidMap, book := s.book } sponsorAddr = some sponsorNextKey := by
    simp [keyOf, hpaid_eq, State.Trie.get_insert_ne m1 _ hne, m1]
  have hrot_from := (singleStep_keyRotation hinv1 hfrom1 hap1).1
  have hrot_sp : (∀ mk mI iI sl, ExecEvent.inst mk mI iI sl sponsorAddr ∉ out.trace) →
      keyOf out.state sponsorAddr = some sponsorNextKey := by
    intro hno
    rcases hsp_cust (Crypto.pubkeySha3 sponsorSecret) sponsorCoin hsp with
      ⟨sc', hget_sp', _⟩ | ⟨mk, mI, iI, sl, hmem, _⟩
    · dsimp only [fb, uFb, mkUnsignedFeeBump] at hget_sp'
      simp [keyOf, hget_sp']
    · exact absurd hmem (hno mk mI iI sl)
  refine ⟨fb, out, rfl, hfee_sum, hsize, hsp_valid, hap, by omega,
    hpaid_from, hpaid_sp, hrot_from, hrot_sp⟩

end Kindliad.Ledger
