import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.Eval
import Kindliad.State.Value
import Kindliad.State.Trie
import Kindliad.State.Book
import Kindliad.Ledger.Action
import Kindliad.Ledger.Apply

/-!
# Ledger Metatheory: Invariants, Custody, Conservation, Issuance, Replay Freedom, and Liveness

Machine-checked invariants and safety theorems for the Kindelia Ledger layer over arbitrary
`VmRuntime` implementations:

1. **Rest Invariant Preservation (`applyTx_preserves_inv`, `applyBlock_preserves_inv`)**:
   `Canonical map` and `NoBusyAtRest` hold across every transaction and block.
2. **Validity Domain & Atomic Step-2 Rollback (`valid_iff_applyTx_isSome`, `failedBodyAtomicity`)**:
   `applyTx` succeeds iff `TxValid` holds; any Step-2 failure restores `(paidMap, oldBook)`.
3. **Account Custody & Constructive WOTS/Inst Collision (`accountCustody`, `inst_account_takeover_collision`)**:
   For `a ≠ tx.fromAddr`, both coin (`coin ≤ coin'`) and signing `key` are protected unless `Inst`
   deployed at `a = hashWith maker salt` — which on a WOTS-derived wallet address constructively
   yields a 40-byte vs. 1,024-byte SHA3-256 `HashBreak`.
4. **Contract Custody & Non-Reentrancy (`contractCustody`, `busy_send_reentrancy_fails`)**:
   Pre-existing contracts remain contracts with identical `main` Book index, never suffer
   reentrant `Send` while `.busy`, preserve `stat` and `coin` when unentered or rolled back, and
   satisfy exact `incomingContractSends` / `outgoingContractSends` coin flow.
5. **Exact Fee Conservation & Chain Issuance (`txFeeConservation`, `blockExactIssuance`, `chainIssuanceBound`)**:
   Transactions conserve `sumCoin s' + fees = sumCoin s`, blocks mint `blockReward height`, and
   every reachable chain state at height `h` has `sumCoin s = cumulativeReward h < 2^64`.
6. **Nonce-Free Replay Freedom & Never-Stranded Liveness (`nonceFree_replayFreedom`, `neverStranded`)**:
   Single-step and multi-step `List.Nodup` replay freedom without nonces, plus existential
   bounded-`size` (`≤ 2^14`), bounded-`work` (`≤ 2^28`) transfer liveness regardless of global
   contract state elsewhere on chain.
-/

namespace Kindliad.Ledger

private theorem u64_toNat_ofNat_of_lt {n : Nat} (h : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt h

/-! ## §1. Trie Sum, Entry Count, Walk Depth, and `NoBusyAtRest` Lemmas -/

theorem NoBusyAtRest.insert {m : State.Trie State.Entry} (h : NoBusyAtRest m)
    (k : Hash) (v : State.Entry) (hv : v ≠ .busy) :
    NoBusyAtRest (m.insert k v) := by
  intro a
  rw [State.Trie.get_insert]
  split
  · simp [hv]
  · exact h a

private theorem getAt_le_sumBy {V : Type} (f : V → Nat) (k : Hash) :
    ∀ (d : Nat) (t : State.Trie V),
      (match State.Trie.getAt k d t with | some v => f v | none => 0) ≤ t.sumBy f
  | _, .empty => Nat.le_refl 0
  | _, .leaf _ addr val => by
    simp only [State.Trie.getAt, State.Trie.sumBy]
    by_cases hk : k = addr
    · simp [hk]
    · simp [hk]
  | d, .node _ b rep l r => by
    simp only [State.Trie.getAt, State.Trie.sumBy]
    cases hdiv : State.Trie.diverge k rep d b with
    | some _ => simp
    | none =>
      cases hkb : k.bit b
      · have ih := getAt_le_sumBy f k (b + 1) l
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have ih := getAt_le_sumBy f k (b + 1) r
        simp only [↓reduceIte]; omega

theorem get_le_sumBy {V : Type} (f : V → Nat) (t : State.Trie V) (k : Hash) :
    (match t.get k with | some v => f v | none => 0) ≤ t.sumBy f :=
  getAt_le_sumBy f k 0 t

private theorem two_getAt_le_sumBy {V : Type} (f : V → Nat) {k1 k2 : Hash} (hne : k1 ≠ k2) :
    ∀ (d : Nat) (t : State.Trie V),
      (match State.Trie.getAt k1 d t with | some v1 => f v1 | none => 0) +
      (match State.Trie.getAt k2 d t with | some v2 => f v2 | none => 0) ≤ t.sumBy f
  | _, .empty => Nat.le_refl 0
  | _, .leaf _ addr val => by
    simp only [State.Trie.getAt, State.Trie.sumBy]
    by_cases h1 : k1 = addr
    · have h2 : k2 ≠ addr := by intro hc; exact hne (h1.trans hc.symm)
      simp [h1, h2]
    · by_cases h2 : k2 = addr
      · simp [h1, h2]
      · simp [h1, h2]
  | d, .node _ b rep l r => by
    simp only [State.Trie.getAt, State.Trie.sumBy]
    cases hd1 : State.Trie.diverge k1 rep d b with
    | some _ =>
      cases hd2 : State.Trie.diverge k2 rep d b with
      | some _ => simp
      | none =>
        cases hb2 : k2.bit b
        · have ih := getAt_le_sumBy f k2 (b + 1) l
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
        · have ih := getAt_le_sumBy f k2 (b + 1) r
          simp only [↓reduceIte, Nat.zero_add]; omega
    | none =>
      cases hd2 : State.Trie.diverge k2 rep d b with
      | some _ =>
        cases hb1 : k1.bit b
        · have ih := getAt_le_sumBy f k1 (b + 1) l
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · have ih := getAt_le_sumBy f k1 (b + 1) r
          simp only [↓reduceIte, Nat.add_zero]; omega
      | none =>
        cases hb1 : k1.bit b <;> cases hb2 : k2.bit b
        · have ih := two_getAt_le_sumBy f hne (b + 1) l
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have ih1 := getAt_le_sumBy f k1 (b + 1) l
          have ih2 := getAt_le_sumBy f k2 (b + 1) r
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have ih1 := getAt_le_sumBy f k1 (b + 1) r
          have ih2 := getAt_le_sumBy f k2 (b + 1) l
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have ih := two_getAt_le_sumBy f hne (b + 1) r
          simp only [↓reduceIte]; omega

theorem two_get_le_sumBy {V : Type} (f : V → Nat) (t : State.Trie V) {k1 k2 : Hash}
    (hne : k1 ≠ k2) :
    (match t.get k1 with | some v1 => f v1 | none => 0) +
    (match t.get k2 with | some v2 => f v2 | none => 0) ≤ t.sumBy f :=
  two_getAt_le_sumBy f hne 0 t

theorem entries_eq_sumBy_one {V : Type} (t : State.Trie V) :
    t.entries = t.sumBy (fun _ => 1) := by
  induction t with
  | empty => rfl
  | leaf _ _ _ => rfl
  | node _ _ _ _ _ ihl ihr => simp [State.Trie.entries, State.Trie.sumBy, ihl, ihr]

theorem entries_insert {V : Type} [State.ValHash V] {t : State.Trie V}
    (hc : State.Trie.Canonical t) (k : Hash) (v : V) :
    (t.insert k v).entries + (match t.get k with | some _ => 1 | none => 0) = t.entries + 1 := by
  rw [entries_eq_sumBy_one (t.insert k v), entries_eq_sumBy_one t]
  exact State.Trie.sumBy_insert (fun _ => 1) hc k v

/-! ## §2. Step 1 (`payAndRotate`) Characterization, Domain, and Rollback Atomicity -/

theorem payAndRotate_eq_some_iff (start level : UInt64) (map : State.Trie State.Entry)
    (tx : Tx) (paidMap : State.Trie State.Entry) :
    payAndRotate start level map tx = some paidMap ↔
      TxValid start level map tx ∧
      ∃ key coin,
        map.get tx.fromAddr = some (.account key coin) ∧
        tx.fees ≤ coin ∧
        paidMap = map.insert tx.fromAddr (.account tx.nextKey (coin - tx.fees)) := by
  unfold payAndRotate TxValid
  generalize txDigest start level tx = d
  by_cases hsz : tx.byteSize ≤ tx.size.toNat
  · simp only [hsz, decide_true, ↓reduceIte, true_and]
    cases hget : map.get tx.fromAddr with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨⟨_, _, hk, _⟩, _⟩; cases hk
    | some entry =>
      cases entry with
      | account key coin =>
        by_cases hf : tx.fees ≤ coin
        · simp only [hf, decide_true, ↓reduceIte]
          by_cases hsig : ((d.byteSum == Crypto.signSum) && (Crypto.openKeySha3 tx.sign d == key)) = true
          · simp only [hsig, ↓reduceIte, Option.some.injEq]
            have hver : Crypto.verifiesDigest Crypto.sha3_256 key d tx.sign := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hsig
              exact hsig
            constructor
            · rintro rfl
              exact ⟨⟨key, coin, rfl, hf, hver⟩, key, coin, rfl, hf, rfl⟩
            · rintro ⟨_, key', coin', hkc, _, hpm⟩
              cases hkc
              exact hpm.symm
          · simp only [hsig, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro h; cases h
            · rintro ⟨⟨key', coin', hkc, _, hsum, hopen⟩, _⟩
              cases hkc
              have htrue : ((d.byteSum == Crypto.signSum) && (Crypto.openKeySha3 tx.sign d == key)) = true :=
                Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hsum, beq_iff_eq.mpr hopen⟩
              exact absurd htrue hsig
        · simp only [hf, decide_false, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; cases h
          · rintro ⟨_, key', coin', hkc, hf', _⟩
            cases hkc
            exact absurd hf' hf
      | contract _ _ _ =>
        constructor
        · intro h; cases h
        · rintro ⟨⟨_, _, hk, _⟩, _⟩; cases hk
      | busy =>
        constructor
        · intro h; cases h
        · rintro ⟨⟨_, _, hk, _⟩, _⟩; cases hk
  · simp only [hsz, decide_false, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨⟨hsz', _⟩, _⟩
      exact False.elim hsz'

theorem payAndRotate_isSome_iff_valid (start level : UInt64)
    (map : State.Trie State.Entry) (tx : Tx) :
    (payAndRotate start level map tx).isSome ↔ TxValid start level map tx := by
  constructor
  · intro his
    obtain ⟨paidMap, hp⟩ := Option.isSome_iff_exists.mp his
    exact ((payAndRotate_eq_some_iff start level map tx paidMap).mp hp).1
  · rintro ⟨hsz, key, coin, hget, hfee, hver⟩
    refine Option.isSome_iff_exists.mpr ⟨map.insert tx.fromAddr (.account tx.nextKey (coin - tx.fees)), ?_⟩
    exact (payAndRotate_eq_some_iff start level map tx _).mpr
      ⟨⟨hsz, key, coin, hget, hfee, hver⟩, key, coin, hget, hfee, rfl⟩

/-- **Validity Domain (`valid_iff_applyTxDetailed_isSome`)**: `applyTxDetailed` returns `some` iff
`TxValid` holds (independent of `height` and `VmRuntime`). -/
theorem valid_iff_applyTxDetailed_isSome (rt : VmRuntime) (start level : UInt64)
    (height : Nat) (s : LedgerState) (tx : Tx) :
    TxValid start level s.map tx ↔ (applyTxDetailed rt start level height s tx).isSome := by
  rw [← payAndRotate_isSome_iff_valid start level s.map tx]
  unfold applyTxDetailed
  cases payAndRotate start level s.map tx with
  | none => simp [bind, Option.bind]
  | some paidMap =>
    simp only [bind, Option.bind]
    cases execStep2 rt height paidMap s.book tx <;> simp

/-- **Validity Domain (`valid_iff_applyTx_isSome`)**: `applyTx` returns `some s'` iff `TxValid` holds. -/
theorem valid_iff_applyTx_isSome (rt : VmRuntime) (start level : UInt64)
    (height : Nat) (s : LedgerState) (tx : Tx) :
    TxValid start level s.map tx ↔ (applyTx rt start level height s tx).isSome := by
  unfold applyTx
  rw [Option.isSome_map]
  exact valid_iff_applyTxDetailed_isSome rt start level height s tx

/-- **Failed-Body Atomicity (`failedBodyAtomicity`)**: When Step 2 fails (`out.bodyOk = false`),
all body state and Book mutations are rolled back atomically to `(paidMap, s.book)`:
`fromAddr` pays `tx.fees` and rotates to `tx.nextKey`, and every `a ≠ tx.fromAddr` is untouched. -/
theorem failedBodyAtomicity {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hap : applyTxDetailed rt start level height s tx = some out)
    (hfail : out.bodyOk = false) :
    out.state.book = s.book ∧
    out.state.map = out.paidMap ∧
    out.trace = [] ∧
    (∀ key coin, s.map.get tx.fromAddr = some (.account key coin) →
      out.state.map.get tx.fromAddr = some (.account tx.nextKey (coin - tx.fees))) ∧
    (∀ a, a ≠ tx.fromAddr → out.state.map.get a = s.map.get a) := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height paidMap s.book tx with
    | some res =>
      rcases res with ⟨s', wL, cC, tr⟩
      simp only [he, Option.some.injEq] at hap
      subst hap
      cases hfail
    | none =>
      simp only [he, Option.some.injEq] at hap
      subst hap
      obtain ⟨_, key0, coin0, hget0, _, rfl⟩ :=
        (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · intro key coin hget
        rw [hget0] at hget
        injection hget with heq
        injection heq with hk hc
        subst hk hc
        simp
      · intro a hne
        exact State.Trie.get_insert_ne s.map _ hne

theorem payAndRotate_inv_and_coin {start level : UInt64} {s : LedgerState} {tx : Tx}
    {paidMap : State.Trie State.Entry} (hinv : LedgerInv s)
    (hp : payAndRotate start level s.map tx = some paidMap) :
    State.Trie.Canonical paidMap ∧
    NoBusyAtRest paidMap ∧
    paidMap.sumBy State.Entry.coinVal + tx.fees.toNat = sumCoin s := by
  obtain ⟨_, key, coin, hget, hfee, rfl⟩ :=
    (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
  refine ⟨hinv.canonical.insert _ _, hinv.noBusy.insert _ _ (fun h => by cases h), ?_⟩
  have hsum := State.Trie.sumBy_insert State.Entry.coinVal hinv.canonical tx.fromAddr
    (.account tx.nextKey (coin - tx.fees))
  rw [hget] at hsum
  simp only [State.Entry.coinVal] at hsum
  have hsub : (coin - tx.fees).toNat = coin.toNat - tx.fees.toNat := UInt64.toNat_sub_of_le _ _ hfee
  have hle : tx.fees.toNat ≤ coin.toNat := hfee
  have hge := get_le_sumBy State.Entry.coinVal s.map tx.fromAddr
  rw [hget] at hge
  simp only [State.Entry.coinVal] at hge
  unfold sumCoin
  omega

/-! ## §3. Non-Reentrancy & Contract Flow Definitions -/

/-- **Non-Reentrancy (`busy_send_reentrancy_fails`)**: Whenever contract `c` is currently active on
the call stack (`st.map.get c = some .busy`), *any* `Send` targeting `c` fails immediately (`none`). -/
theorem busy_send_reentrancy_fails (tx : Tx) (st : Step2State) (c : Hash)
    (coin : UInt64) (argmP : State.PVal) (hbusy : st.map.get c = some .busy) :
    stepSend tx st c coin argmP = none := by
  unfold stepSend
  dsimp only
  split
  · cases st.stack with
    | nil =>
      by_cases hcf : c = tx.fromAddr
      · subst hcf
        simp only [hbusy]
      · cases hfrom : st.map.get tx.fromAddr with
        | none => rfl
        | some e =>
          cases e with
          | account key selfCoin =>
            by_cases hle : coin ≤ selfCoin <;>
              simp only [hle, ↓reduceIte,
                State.Trie.get_insert_ne st.map _ hcf, hbusy]
          | contract selfCoin m sVal =>
            by_cases hle : coin ≤ selfCoin <;>
              simp only [hle, ↓reduceIte,
                State.Trie.get_insert_ne st.map _ hcf, hbusy]
          | busy => rfl
    | cons f rest =>
      by_cases hle : coin ≤ f.coin <;>
        simp only [hle, ↓reduceIte, hbusy]
  · rfl

/-- Total coins sent *out* by contract `c`'s own `main` (`fromRootBody = false`) along `trace`. -/
def outgoingContractSends : List ExecEvent → Hash → Nat
  | [], _ => 0
  | .send sender false _ amt _ :: rest, c =>
    (if sender = c then amt.toNat else 0) + outgoingContractSends rest c
  | _ :: rest, c => outgoingContractSends rest c

/-- Total coins sent *in* to address `c` along `trace`. -/
def incomingContractSends : List ExecEvent → Hash → Nat
  | [], _ => 0
  | .send _ _ dst amt _ :: rest, c =>
    (if dst = c then amt.toNat else 0) + incomingContractSends rest c
  | _ :: rest, c => incomingContractSends rest c

/-- Coins currently held in active stack frames belonging to `c`. -/
def stackCoinAt : List ContractFrame → Hash → Nat
  | [], _ => 0
  | f :: rest, c =>
    (if f.self = c then f.coin.toNat else 0) + stackCoinAt rest c

private theorem outgoing_append (t1 t2 : List ExecEvent) (c : Hash) :
    outgoingContractSends (t1 ++ t2) c = outgoingContractSends t1 c + outgoingContractSends t2 c := by
  induction t1 with
  | nil => simp [outgoingContractSends]
  | cons ev rest ih =>
    cases ev with
    | defn _ _ => exact ih
    | inst _ _ _ _ _ => exact ih
    | hash _ _ => exact ih
    | send sender isRoot dst amt ent =>
      cases isRoot
      · simp only [List.cons_append, outgoingContractSends, ih, Nat.add_assoc]
      · exact ih

private theorem incoming_append (t1 t2 : List ExecEvent) (c : Hash) :
    incomingContractSends (t1 ++ t2) c = incomingContractSends t1 c + incomingContractSends t2 c := by
  induction t1 with
  | nil => simp [incomingContractSends]
  | cons ev rest ih =>
    cases ev with
    | defn _ _ => exact ih
    | inst _ _ _ _ _ => exact ih
    | hash _ _ => exact ih
    | send sender isRoot dst amt ent =>
      simp only [List.cons_append, incomingContractSends, ih, Nat.add_assoc]

private theorem stackCoinAt_eq_zero_of_not_mem {stack : List ContractFrame} {c : Hash}
    (h : c ∉ stack.map (·.self)) : stackCoinAt stack c = 0 := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : f.self ≠ c := Ne.symm h.1
    simp only [stackCoinAt, hne, ↓reduceIte, Nat.zero_add]
    exact ih h.2

/-! ## §4. Master Step-2 Inductive Invariant (`Step2LoopInv`) -/

/-- Unified Step-2 invariant maintained across every micro-step of `execLoop`:
simultaneously tracks canonical trie structure, `.busy` call-stack bijection, exact total coin
conservation across `st.map` + `st.stack`, non-sender account custody, sender key tracking, and
contract immutability + coin flow. -/
structure Step2LoopInv (paidMap : State.Trie State.Entry) (fromAddr : Hash)
    (st : Step2State) : Prop where
  canonical  : State.Trie.Canonical st.map
  stackNodup : (st.stack.map (·.self)).Nodup
  busyIff    : ∀ a, st.map.get a = some .busy ↔ a ∈ st.stack.map (·.self)
  coinEq     : st.map.sumBy State.Entry.coinVal + stackCoinSum st.stack =
                 paidMap.sumBy State.Entry.coinVal
  acctSafe   : ∀ a key coin0, a ≠ fromAddr →
                 paidMap.get a = some (.account key coin0) →
                 (∃ coin', st.map.get a = some (.account key coin') ∧ coin0.toNat ≤ coin'.toNat) ∨
                 ((∃ maker mainIdx initIdx salt,
                    ExecEvent.inst maker mainIdx initIdx salt a ∈ st.trace ∧
                    a = Crypto.hashWith maker salt) ∧
                  ((∃ c' m' s', st.map.get a = some (.contract c' m' s')) ∨
                    a ∈ st.stack.map (·.self)))
  fromSafe   : ∀ key coin0,
                 paidMap.get fromAddr = some (.account key coin0) →
                 (∃ coin', st.map.get fromAddr = some (.account key coin')) ∨
                 ((∃ maker mainIdx initIdx salt,
                    ExecEvent.inst maker mainIdx initIdx salt fromAddr ∈ st.trace ∧
                    fromAddr = Crypto.hashWith maker salt) ∧
                  ((∃ c' m' s', st.map.get fromAddr = some (.contract c' m' s')) ∨
                    fromAddr ∈ st.stack.map (·.self)))
  contSafe   : ∀ c coin0 main stat0,
                 paidMap.get c = some (.contract coin0 main stat0) →
                 c ≠ fromAddr →
                 ((∃ coin' stat', st.map.get c = some (.contract coin' main stat')) ∨
                  (∃ f ∈ st.stack, f.self = c ∧ f.main = main)) ∧
                 ((∀ sender isRoot amt, ExecEvent.send sender isRoot c amt true ∉ st.trace) →
                   st.map.get c = some (.contract coin0 main stat0)) ∧
                 ((match st.map.get c with | some e => e.coinVal | none => 0) +
                   stackCoinAt st.stack c + outgoingContractSends st.trace c =
                   coin0.toNat + incomingContractSends st.trace c)

private theorem setTopStat_preserves_inv {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st : Step2State} (hinv : Step2LoopInv paidMap fromAddr st) (nextStat : State.PVal) :
    Step2LoopInv paidMap fromAddr (setTopStat st nextStat) := by
  unfold setTopStat
  cases hstk : st.stack with
  | nil =>
    exact {
      canonical := hinv.canonical
      stackNodup := List.nodup_nil
      busyIff := fun a => by simpa [hstk] using hinv.busyIff a
      coinEq := by simpa [hstk, stackCoinSum] using hinv.coinEq
      acctSafe := fun a key coin0 hne ha => by
        simpa [hstk] using hinv.acctSafe a key coin0 hne ha
      fromSafe := fun key coin0 ha => by
        simpa [hstk] using hinv.fromSafe key coin0 ha
      contSafe := fun c coin0 main stat0 hc hne => by
        simpa [hstk, stackCoinAt] using hinv.contSafe c coin0 main stat0 hc hne
    }
  | cons f rest =>
    refine {
      canonical := hinv.canonical
      stackNodup := by simpa [hstk] using hinv.stackNodup
      busyIff := fun a => by simpa [hstk] using hinv.busyIff a
      coinEq := by simpa [hstk, stackCoinSum] using hinv.coinEq
      acctSafe := fun a key coin0 hne ha => by
        simpa [hstk] using hinv.acctSafe a key coin0 hne ha
      fromSafe := fun key coin0 ha => by
        simpa [hstk] using hinv.fromSafe key coin0 ha
      contSafe := fun c coin0 main stat0 hc hne => by
        obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
        refine ⟨?_, h2, ?_⟩
        · rcases h1 with hmap | ⟨g, hg, hgs, hgm⟩
          · exact .inl hmap
          · rw [hstk] at hg
            rcases List.mem_cons.mp hg with rfl | hrest
            · exact .inr ⟨{ g with stat := nextStat }, List.mem_cons_self, hgs, hgm⟩
            · exact .inr ⟨g, List.mem_cons_of_mem _ hrest, hgs, hgm⟩
        · simpa [hstk, stackCoinAt] using h3
    }

private theorem callTopMain_preserves_inv {rt : VmRuntime} {oldBook : State.Book} {tx : Tx}
    {height : UInt64} {paidMap : State.Trie State.Entry} {st st' : Step2State}
    {stat : State.PVal} {coin : UInt64} {argmP : State.PVal} {io : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hcall : callTopMain rt oldBook tx height st stat coin argmP = some (io, st')) :
    Step2LoopInv paidMap tx.fromAddr st' := by
  unfold callTopMain at hcall
  dsimp only at hcall
  split at hcall
  · cases hstk : st.stack with
    | nil =>
      simp only [hstk] at hcall
      rcases hal : allocMainCallArg stat tx.fromAddr coin height argmP st.far with ⟨arg, far1⟩
      simp only [hal] at hcall
      cases hrun : rt.runTxBody oldBook tx.body arg
          (st.work - (workCall + st.metNodes * workNode)) far1 with
      | none => simp [hrun] at hcall
      | some res =>
        rcases res with ⟨io0, w2, far2⟩
        simp only [hrun, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨_, rfl⟩ := hcall
        exact {
          canonical := hinv.canonical
          stackNodup := List.nodup_nil
          busyIff := fun a => by simpa [hstk] using hinv.busyIff a
          coinEq := by simpa [hstk, stackCoinSum] using hinv.coinEq
          acctSafe := fun a key coin0 hne ha => by
            simpa [hstk] using hinv.acctSafe a key coin0 hne ha
          fromSafe := fun key coin0 ha => by
            simpa [hstk] using hinv.fromSafe key coin0 ha
          contSafe := fun c coin0 main stat0 hc hne => by
            simpa [hstk, stackCoinAt] using hinv.contSafe c coin0 main stat0 hc hne
        }
    | cons f rest =>
      simp only [hstk] at hcall
      split at hcall
      · rcases hal : allocMainCallArg stat f.fromAddr coin height argmP st.far with ⟨arg, far1⟩
        simp only [hal] at hcall
        cases hrun : rt.runContract st.book f.main arg
            (st.work - (workCall + st.metNodes * workNode) - (st.book.reachEntries st.reached [f.main]).1)
            far1 with
        | none => simp [hrun] at hcall
        | some res =>
          rcases res with ⟨io0, w2, far2⟩
          simp only [hrun, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨_, rfl⟩ := hcall
          exact {
            canonical := hinv.canonical
            stackNodup := by simpa [hstk] using hinv.stackNodup
            busyIff := fun a => by simpa [hstk] using hinv.busyIff a
            coinEq := by simpa [hstk, stackCoinSum] using hinv.coinEq
            acctSafe := fun a key coin0 hne ha => by
              simpa [hstk] using hinv.acctSafe a key coin0 hne ha
            fromSafe := fun key coin0 ha => by
              simpa [hstk] using hinv.fromSafe key coin0 ha
            contSafe := fun c coin0 main stat0 hc hne => by
              simpa [hstk] using hinv.contSafe c coin0 main stat0 hc hne
          }
      · cases hcall
  · cases hcall

private theorem stepDefn_preserves_inv {rt : VmRuntime} {tx : Tx}
    {paidMap : State.Trie State.Entry} {st st' : Step2State}
    {code : List UInt64} {ansP : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hstep : stepDefn rt tx st code = some (ansP, st')) :
    Step2LoopInv paidMap tx.fromAddr st' := by
  unfold stepDefn at hstep
  dsimp only at hstep
  split at hstep
  · split at hstep
    · split at hstep
      · cases hload : rt.loadDefn st.book (State.bytesUpToZero (State.dataToBytesLE code)) with
        | none => simp [hload] at hstep
        | some res =>
          rcases res with ⟨book', nU, entA, tyM⟩
          simp only [hload, Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨_, rfl⟩ := hstep
          refine {
            canonical := hinv.canonical
            stackNodup := hinv.stackNodup
            busyIff := hinv.busyIff
            coinEq := hinv.coinEq
            acctSafe := fun a key coin0 hne ha => by
              rcases hinv.acctSafe a key coin0 hne ha with h1 | ⟨⟨mk, mI, iI, sl, hmem, heq⟩, hcs⟩
              · exact .inl h1
              · exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hmem, heq⟩, hcs⟩
            fromSafe := fun key coin0 ha => by
              rcases hinv.fromSafe key coin0 ha with h1 | ⟨⟨mk, mI, iI, sl, hmem, heq⟩, hcs⟩
              · exact .inl h1
              · exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hmem, heq⟩, hcs⟩
            contSafe := fun c coin0 main stat0 hc hne => by
              obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
              refine ⟨h1, ?_, ?_⟩
              · intro hno
                apply h2
                intro sdr isR amt hm
                exact hno sdr isR amt (List.mem_append_left _ hm)
              · rw [outgoing_append, incoming_append]
                have ho0 : outgoingContractSends [.defn (currentSelf tx st.stack) code.length] c = 0 := rfl
                have hi0 : incomingContractSends [.defn (currentSelf tx st.stack) code.length] c = 0 := rfl
                rw [ho0, hi0, Nat.add_zero, Nat.add_zero]
                exact h3
          }
      · cases hstep
    · cases hstep
  · cases hstep

private theorem stepHash_preserves_inv {tx : Tx} {paidMap : State.Trie State.Entry}
    {st st' : Step2State} {data : List UInt64} {ansP : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hstep : stepHash tx st data = some (ansP, st')) :
    Step2LoopInv paidMap tx.fromAddr st' := by
  unfold stepHash at hstep
  dsimp only at hstep
  split at hstep
  · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
    obtain ⟨_, rfl⟩ := hstep
    refine {
      canonical := hinv.canonical
      stackNodup := hinv.stackNodup
      busyIff := hinv.busyIff
      coinEq := hinv.coinEq
      acctSafe := fun a key coin0 hne ha => by
        rcases hinv.acctSafe a key coin0 hne ha with h1 | ⟨⟨mk, mI, iI, sl, hmem, heq⟩, hcs⟩
        · exact .inl h1
        · exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hmem, heq⟩, hcs⟩
      fromSafe := fun key coin0 ha => by
        rcases hinv.fromSafe key coin0 ha with h1 | ⟨⟨mk, mI, iI, sl, hmem, heq⟩, hcs⟩
        · exact .inl h1
        · exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hmem, heq⟩, hcs⟩
      contSafe := fun c coin0 main stat0 hc hne => by
        obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
        refine ⟨h1, ?_, ?_⟩
        · intro hno
          apply h2
          intro sdr isR amt hm
          exact hno sdr isR amt (List.mem_append_left _ hm)
        · rw [outgoing_append, incoming_append]
          have ho0 : outgoingContractSends [.hash (currentSelf tx st.stack) data.length] c = 0 := rfl
          have hi0 : incomingContractSends [.hash (currentSelf tx st.stack) data.length] c = 0 := rfl
          rw [ho0, hi0, Nat.add_zero, Nat.add_zero]
          exact h3
    }
  · cases hstep

private theorem stepInst_preserves_inv {rt : VmRuntime} {tx : Tx}
    {paidMap : State.Trie State.Entry} {st st' : Step2State}
    {mainU initU salt : UInt64} {argmP ansP : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hstep : stepInst rt tx st mainU initU salt argmP = some (ansP, st')) :
    Step2LoopInv paidMap tx.fromAddr st' := by
  unfold stepInst at hstep
  dsimp only at hstep
  split at hstep
  · split at hstep
    · have hinst_core :
          ∀ (maker addr : Hash) (inhCoin : UInt64) (firstP : State.PVal) (w3 : Nat)
            (far3 : NanoBend.FarState) (reached' : List Nat)
            (haddr_def : addr = Crypto.hashWith maker salt)
            (hcoin_match : (match st.map.get addr with | some old => old.coinVal | none => 0) = inhCoin.toNat)
            (hnot_cont : ∀ c0 m0 s0, st.map.get addr ≠ some (.contract c0 m0 s0))
            (hnot_busy : st.map.get addr ≠ some .busy),
          Step2LoopInv paidMap tx.fromAddr { st with
            map := st.map.insert addr (.contract inhCoin mainU.toNat firstP.toVal)
            work := w3
            far := far3
            metNodes := st.metNodes + st.map.walkNodes addr + st.map.writeWalkNodes addr
            reached := reached'
            dirtyAddrs := addr :: st.dirtyAddrs
            freshStats := (addr, firstP) :: st.freshStats
            trace := st.trace ++ [.inst maker mainU.toNat initU.toNat salt addr]
          } := by
        intro maker addr inhCoin firstP w3 far3 reached' haddr_def hcoin_match hnot_cont hnot_busy
        have haddr_not_stk : addr ∉ st.stack.map (·.self) :=
          fun hm => hnot_busy ((hinv.busyIff addr).mpr hm)
        refine {
          canonical := hinv.canonical.insert _ _
          stackNodup := hinv.stackNodup
          busyIff := fun a => by
            dsimp only
            rw [State.Trie.get_insert]
            by_cases ha : a = addr
            · subst ha
              simp [haddr_not_stk]
            · simp [ha, hinv.busyIff a]
          coinEq := by
            dsimp only
            have hsum := State.Trie.sumBy_insert State.Entry.coinVal hinv.canonical addr
              (.contract inhCoin mainU.toNat firstP.toVal)
            have hce := hinv.coinEq
            cases hget : st.map.get addr with
            | none =>
              simp only [hget, State.Entry.coinVal] at hcoin_match hsum
              omega
            | some old =>
              simp only [hget, State.Entry.coinVal] at hcoin_match hsum
              omega
          acctSafe := fun a key coin0 hne ha => by
            dsimp only
            by_cases ha_eq : a = addr
            · subst ha_eq
              exact .inr ⟨⟨maker, mainU.toNat, initU.toNat, salt,
                List.mem_append_right _ (List.mem_singleton.mpr rfl), haddr_def⟩,
                .inl ⟨inhCoin, mainU.toNat, firstP.toVal, State.Trie.get_insert_same _ _ _⟩⟩
            · rw [State.Trie.get_insert_ne st.map _ ha_eq]
              rcases hinv.acctSafe a key coin0 hne ha with h1 | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
              · exact .inl h1
              · exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩
          fromSafe := fun key coin0 ha => by
            dsimp only
            by_cases hf_eq : tx.fromAddr = addr
            · exact .inr ⟨⟨maker, mainU.toNat, initU.toNat, salt,
                hf_eq ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl), hf_eq.trans haddr_def⟩,
                .inl ⟨inhCoin, mainU.toNat, firstP.toVal,
                  hf_eq ▸ State.Trie.get_insert_same _ _ _⟩⟩
            · rw [State.Trie.get_insert_ne st.map _ hf_eq]
              rcases hinv.fromSafe key coin0 ha with h1 | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
              · exact .inl h1
              · exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩
          contSafe := fun c coin0 main stat0 hc hne => by
            obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
            have hc_ne_addr : c ≠ addr := by
              rintro rfl
              rcases h1 with ⟨c', s', hcm⟩ | ⟨f, hf, hfs, _⟩
              · exact hnot_cont c' main s' hcm
              · have hmem : c ∈ st.stack.map (·.self) := by
                  rw [← hfs]; exact List.mem_map_of_mem hf
                exact haddr_not_stk hmem
            dsimp only
            rw [State.Trie.get_insert_ne st.map _ hc_ne_addr]
            refine ⟨h1, ?_, ?_⟩
            · intro hno
              apply h2
              intro sdr isR amt hm
              exact hno sdr isR amt (List.mem_append_left _ hm)
            · rw [outgoing_append, incoming_append]
              have ho0 : outgoingContractSends [.inst maker mainU.toNat initU.toNat salt addr] c = 0 := rfl
              have hi0 : incomingContractSends [.inst maker mainU.toNat initU.toNat salt addr] c = 0 := rfl
              rw [ho0, hi0, Nat.add_zero, Nat.add_zero]
              exact h3
        }
      cases hget : st.map.get (Crypto.hashWith (currentSelf tx st.stack) salt) with
      | none =>
        simp only [hget] at hstep
        split at hstep
        · cases hrun : rt.runContract st.book initU.toNat argmP
              (st.work - workInst - (st.book.reachEntries st.reached [initU.toNat]).1) st.far with
          | none => simp [hrun] at hstep
          | some res =>
            rcases res with ⟨firstP, w3, far1⟩
            simp only [hrun, Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨_, rfl⟩ := hstep
            exact hinst_core (currentSelf tx st.stack) (Crypto.hashWith (currentSelf tx st.stack) salt)
              0 firstP w3 _ _ rfl (by simp [hget]) (by simp [hget]) (by simp [hget])
        · cases hstep
      | some entry =>
        cases entry with
        | account k c =>
          simp only [hget] at hstep
          split at hstep
          · cases hrun : rt.runContract st.book initU.toNat argmP
                (st.work - workInst - (st.book.reachEntries st.reached [initU.toNat]).1) st.far with
            | none => simp [hrun] at hstep
            | some res =>
              rcases res with ⟨firstP, w3, far1⟩
              simp only [hrun, Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨_, rfl⟩ := hstep
              exact hinst_core (currentSelf tx st.stack) (Crypto.hashWith (currentSelf tx st.stack) salt)
                c firstP w3 _ _ rfl (by simp [hget, State.Entry.coinVal])
                (by simp [hget]) (by simp [hget])
          · cases hstep
        | contract _ _ _ => simp [hget] at hstep
        | busy => simp [hget] at hstep
    · cases hstep
  · cases hstep

private theorem donePop_preserves_inv {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st : Step2State} {f : ContractFrame} {rest : List ContractFrame}
    (hinv : Step2LoopInv paidMap fromAddr st) (hstk : st.stack = f :: rest)
    (finalStatP : State.PVal) :
    Step2LoopInv paidMap fromAddr { st with
      map := st.map.insert f.self (.contract f.coin f.main finalStatP.toVal)
      far := st.far.bump (State.statePutCells st.map f.self (.contract f.coin f.main finalStatP.toVal))
      metNodes := st.metNodes + st.map.writeWalkNodes f.self
      dirtyAddrs := f.self :: st.dirtyAddrs
      freshStats := (f.self, finalStatP) :: st.freshStats
      stack := rest
    } := by
  have hnodup_all : ((f :: rest).map (·.self)).Nodup := hstk ▸ hinv.stackNodup
  obtain ⟨hf_not_rest, hrest_nodup⟩ := List.nodup_cons.mp hnodup_all
  have hf_busy : st.map.get f.self = some .busy :=
    (hinv.busyIff f.self).mpr (by simp [hstk])
  refine {
    canonical := hinv.canonical.insert _ _
    stackNodup := hrest_nodup
    busyIff := fun a => by
      dsimp only
      rw [State.Trie.get_insert]
      by_cases ha : a = f.self
      · subst ha
        simp [hf_not_rest]
      · simp only [ha, ↓reduceIte]
        have hb := hinv.busyIff a
        rw [hstk, List.map_cons, List.mem_cons] at hb
        simpa [ha] using hb
    coinEq := by
      dsimp only
      have hsum := State.Trie.sumBy_insert State.Entry.coinVal hinv.canonical f.self
        (.contract f.coin f.main finalStatP.toVal)
      rw [hf_busy] at hsum
      simp only [State.Entry.coinVal] at hsum
      have hce := hinv.coinEq
      rw [hstk, stackCoinSum, List.foldr_cons] at hce
      unfold stackCoinSum
      omega
    acctSafe := fun a key coin0 hne ha => by
      dsimp only
      rcases hinv.acctSafe a key coin0 hne ha with ⟨coin', hma, hle⟩ | ⟨hinst, hcs⟩
      · have ha_ne_f : a ≠ f.self := by
          rintro rfl; rw [hf_busy] at hma; cases hma
        rw [State.Trie.get_insert_ne st.map _ ha_ne_f]
        exact .inl ⟨coin', hma, hle⟩
      · refine .inr ⟨hinst, ?_⟩
        by_cases ha_eq : a = f.self
        · subst ha_eq
          exact .inl ⟨f.coin, f.main, finalStatP.toVal, State.Trie.get_insert_same _ _ _⟩
        · rw [State.Trie.get_insert_ne st.map _ ha_eq]
          rcases hcs with hc0 | hstk0
          · exact .inl hc0
          · rw [hstk, List.map_cons, List.mem_cons] at hstk0
            exact .inr (hstk0.resolve_left ha_eq)
    fromSafe := fun key coin0 ha => by
      dsimp only
      rcases hinv.fromSafe key coin0 ha with ⟨coin', hmf⟩ | ⟨hinst, hcs⟩
      · have hf_ne : fromAddr ≠ f.self := by
          rintro rfl; rw [hf_busy] at hmf; cases hmf
        rw [State.Trie.get_insert_ne st.map _ hf_ne]
        exact .inl ⟨coin', hmf⟩
      · refine .inr ⟨hinst, ?_⟩
        by_cases hf_eq : fromAddr = f.self
        · exact .inl ⟨f.coin, f.main, finalStatP.toVal,
            hf_eq ▸ State.Trie.get_insert_same _ _ _⟩
        · rw [State.Trie.get_insert_ne st.map _ hf_eq]
          rcases hcs with hc0 | hstk0
          · exact .inl hc0
          · rw [hstk, List.map_cons, List.mem_cons] at hstk0
            exact .inr (hstk0.resolve_left hf_eq)
    contSafe := fun c coin0 main stat0 hc hne => by
      obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
      dsimp only
      by_cases hcf : c = f.self
      · subst hcf
        have hm_eq : f.main = main := by
          rcases h1 with ⟨c', s', hcm⟩ | ⟨g, hg, hgs, hgm⟩
          · rw [hf_busy] at hcm; cases hcm
          · rw [hstk] at hg
            rcases List.mem_cons.mp hg with rfl | hgr
            · exact hgm
            · have hmem : f.self ∈ rest.map (·.self) := by
                rw [← hgs]; exact List.mem_map_of_mem hgr
              exact absurd hmem hf_not_rest
        subst hm_eq
        refine ⟨.inl ⟨f.coin, finalStatP.toVal, State.Trie.get_insert_same _ _ _⟩, ?_, ?_⟩
        · intro hno
          have hcm := h2 hno
          rw [hf_busy] at hcm; cases hcm
        · rw [State.Trie.get_insert_same, stackCoinAt_eq_zero_of_not_mem hf_not_rest]
          rw [hf_busy, hstk, stackCoinAt] at h3
          simp only [↓reduceIte, stackCoinAt_eq_zero_of_not_mem hf_not_rest, State.Entry.coinVal] at h3 ⊢
          omega
      · rw [State.Trie.get_insert_ne st.map _ hcf]
        refine ⟨?_, h2, ?_⟩
        · rcases h1 with hmap | ⟨g, hg, hgs, hgm⟩
          · exact .inl hmap
          · rw [hstk] at hg
            rcases List.mem_cons.mp hg with rfl | hgr
            · exact absurd hgs.symm hcf
            · exact .inr ⟨g, hgr, hgs, hgm⟩
        · have hne_sym : f.self ≠ c := Ne.symm hcf
          rw [hstk, stackCoinAt] at h3
          simp only [hne_sym, ↓reduceIte, Nat.zero_add] at h3
          exact h3
  }

/-- Intermediate invariant holding right after `stepSend`'s sender debit phase (`debitOpt`). -/
private structure PostDebit (paidMap : State.Trie State.Entry) (fromAddr : Hash)
    (st : Step2State) (coin : UInt64) (sender : Hash) (isRoot : Bool)
    (map1 : State.Trie State.Entry) (stack1 : List ContractFrame) : Prop where
  canonical  : State.Trie.Canonical map1
  stackNodup : (stack1.map (·.self)).Nodup
  busyIff    : ∀ a, map1.get a = some .busy ↔ a ∈ stack1.map (·.self)
  coinDebit  : map1.sumBy State.Entry.coinVal + stackCoinSum stack1 + coin.toNat =
                 paidMap.sumBy State.Entry.coinVal
  acctSafe   : ∀ a key coin0, a ≠ fromAddr →
                 paidMap.get a = some (.account key coin0) →
                 (∃ coin', map1.get a = some (.account key coin') ∧ coin0.toNat ≤ coin'.toNat) ∨
                 ((∃ maker mainIdx initIdx salt,
                    ExecEvent.inst maker mainIdx initIdx salt a ∈ st.trace ∧
                    a = Crypto.hashWith maker salt) ∧
                  ((∃ c' m' s', map1.get a = some (.contract c' m' s')) ∨
                    a ∈ stack1.map (·.self)))
  fromSafe   : ∀ key coin0,
                 paidMap.get fromAddr = some (.account key coin0) →
                 (∃ coin', map1.get fromAddr = some (.account key coin')) ∨
                 ((∃ maker mainIdx initIdx salt,
                    ExecEvent.inst maker mainIdx initIdx salt fromAddr ∈ st.trace ∧
                    fromAddr = Crypto.hashWith maker salt) ∧
                  ((∃ c' m' s', map1.get fromAddr = some (.contract c' m' s')) ∨
                    fromAddr ∈ stack1.map (·.self)))
  contSafe   : ∀ c coin0 main stat0,
                 paidMap.get c = some (.contract coin0 main stat0) →
                 c ≠ fromAddr →
                 ((∃ coin' stat', map1.get c = some (.contract coin' main stat')) ∨
                  (∃ f ∈ stack1, f.self = c ∧ f.main = main)) ∧
                 ((∀ sdr isR amt, ExecEvent.send sdr isR c amt true ∉ st.trace) →
                   map1.get c = some (.contract coin0 main stat0)) ∧
                 ((match map1.get c with | some e => e.coinVal | none => 0) +
                   stackCoinAt stack1 c +
                   (if isRoot = false ∧ sender = c then coin.toNat else 0) +
                   outgoingContractSends st.trace c =
                   coin0.toNat + incomingContractSends st.trace c)
  senderBusy : isRoot = false → map1.get sender = some .busy

private theorem stepSend_debit_inv {tx : Tx} {paidMap : State.Trie State.Entry} {st : Step2State}
    {coin : UInt64} (hinv : Step2LoopInv paidMap tx.fromAddr st) :
    match st.stack with
    | [] =>
      match st.map.get tx.fromAddr with
      | some (.account key selfCoin) =>
        coin ≤ selfCoin →
        PostDebit paidMap tx.fromAddr st coin tx.fromAddr true
          (st.map.insert tx.fromAddr (.account key (selfCoin - coin))) []
      | some (.contract selfCoin m sVal) =>
        coin ≤ selfCoin →
        PostDebit paidMap tx.fromAddr st coin tx.fromAddr true
          (st.map.insert tx.fromAddr (.contract (selfCoin - coin) m sVal)) []
      | _ => True
    | f :: rest =>
      coin ≤ f.coin →
      PostDebit paidMap tx.fromAddr st coin f.self false
        st.map ({ f with coin := f.coin - coin } :: rest) := by
  cases hstk : st.stack with
  | nil =>
    cases hget : st.map.get tx.fromAddr with
    | none => trivial
    | some entry =>
      cases entry with
      | account key selfCoin =>
        intro hle
        have hnot_busy_all : ∀ a, st.map.get a ≠ some .busy := by
          intro a hb
          have hm := (hinv.busyIff a).mp hb
          simp [hstk] at hm
        refine {
          canonical := hinv.canonical.insert _ _
          stackNodup := List.nodup_nil
          busyIff := fun a => by
            rw [State.Trie.get_insert]
            split
            · simp
            · simp [hnot_busy_all a]
          coinDebit := by
            have hsum := State.Trie.sumBy_insert State.Entry.coinVal hinv.canonical tx.fromAddr
              (.account key (selfCoin - coin))
            rw [hget] at hsum
            simp only [State.Entry.coinVal] at hsum
            have hsub : (selfCoin - coin).toNat = selfCoin.toNat - coin.toNat :=
              UInt64.toNat_sub_of_le _ _ hle
            have hle_nat : coin.toNat ≤ selfCoin.toNat := hle
            have hce := hinv.coinEq
            simp only [hstk, stackCoinSum, List.foldr_nil, Nat.add_zero] at hce
            simp only [stackCoinSum, List.foldr_nil]
            omega
          acctSafe := fun a k0 c0 hne ha => by
            rw [State.Trie.get_insert_ne st.map _ hne]
            simpa [hstk] using hinv.acctSafe a k0 c0 hne ha
          fromSafe := fun k0 c0 ha => by
            rcases hinv.fromSafe k0 c0 ha with ⟨c', hmf⟩ | ⟨hinst, hcs⟩
            · rw [hget] at hmf
              injection hmf with hmf'
              injection hmf' with hk _
              subst hk
              exact .inl ⟨selfCoin - coin, State.Trie.get_insert_same _ _ _⟩
            · rcases hcs with ⟨cc, mm, ss, hcm⟩ | hmem
              · rw [hget] at hcm; cases hcm
              · simp [hstk] at hmem
          contSafe := fun c c0 main s0 hc hne => by
            obtain ⟨h1, h2, h3⟩ := hinv.contSafe c c0 main s0 hc hne
            rw [State.Trie.get_insert_ne st.map _ hne]
            refine ⟨?_, h2, ?_⟩
            · rcases h1 with hmap | ⟨g, hg, _⟩
              · exact .inl hmap
              · simp [hstk] at hg
            · simpa [hstk, stackCoinAt] using h3
          senderBusy := fun h => by cases h
        }
      | contract selfCoin m sVal =>
        intro hle
        have hnot_busy_all : ∀ a, st.map.get a ≠ some .busy := by
          intro a hb
          have hm := (hinv.busyIff a).mp hb
          simp [hstk] at hm
        refine {
          canonical := hinv.canonical.insert _ _
          stackNodup := List.nodup_nil
          busyIff := fun a => by
            rw [State.Trie.get_insert]
            split
            · simp
            · simp [hnot_busy_all a]
          coinDebit := by
            have hsum := State.Trie.sumBy_insert State.Entry.coinVal hinv.canonical tx.fromAddr
              (.contract (selfCoin - coin) m sVal)
            rw [hget] at hsum
            simp only [State.Entry.coinVal] at hsum
            have hsub : (selfCoin - coin).toNat = selfCoin.toNat - coin.toNat :=
              UInt64.toNat_sub_of_le _ _ hle
            have hle_nat : coin.toNat ≤ selfCoin.toNat := hle
            have hce := hinv.coinEq
            simp only [hstk, stackCoinSum, List.foldr_nil, Nat.add_zero] at hce
            simp only [stackCoinSum, List.foldr_nil]
            omega
          acctSafe := fun a k0 c0 hne ha => by
            rw [State.Trie.get_insert_ne st.map _ hne]
            simpa [hstk] using hinv.acctSafe a k0 c0 hne ha
          fromSafe := fun k0 c0 ha => by
            rcases hinv.fromSafe k0 c0 ha with ⟨c', hmf⟩ | ⟨hinst, _⟩
            · rw [hget] at hmf; cases hmf
            · exact .inr ⟨hinst, .inl ⟨selfCoin - coin, m, sVal, State.Trie.get_insert_same _ _ _⟩⟩
          contSafe := fun c c0 main s0 hc hne => by
            obtain ⟨h1, h2, h3⟩ := hinv.contSafe c c0 main s0 hc hne
            rw [State.Trie.get_insert_ne st.map _ hne]
            refine ⟨?_, h2, ?_⟩
            · rcases h1 with hmap | ⟨g, hg, _⟩
              · exact .inl hmap
              · simp [hstk] at hg
            · simpa [hstk, stackCoinAt] using h3
          senderBusy := fun h => by cases h
        }
      | busy => trivial
  | cons f rest =>
    intro hle
    have hnodup_all : ((f :: rest).map (·.self)).Nodup := hstk ▸ hinv.stackNodup
    obtain ⟨hf_not_rest, _⟩ := List.nodup_cons.mp hnodup_all
    have hsub : (f.coin - coin).toNat = f.coin.toNat - coin.toNat :=
      UInt64.toNat_sub_of_le _ _ hle
    have hle_nat : coin.toNat ≤ f.coin.toNat := hle
    refine {
      canonical := hinv.canonical
      stackNodup := by simpa [hstk] using hinv.stackNodup
      busyIff := fun a => by simpa [hstk] using hinv.busyIff a
      coinDebit := by
        have hce := hinv.coinEq
        rw [hstk, stackCoinSum, List.foldr_cons] at hce
        simp only [stackCoinSum, List.foldr_cons, hsub]
        omega
      acctSafe := fun a key coin0 hne ha => by
        simpa [hstk] using hinv.acctSafe a key coin0 hne ha
      fromSafe := fun key coin0 ha => by
        simpa [hstk] using hinv.fromSafe key coin0 ha
      contSafe := fun c c0 main s0 hc hne => by
        obtain ⟨h1, h2, h3⟩ := hinv.contSafe c c0 main s0 hc hne
        refine ⟨?_, h2, ?_⟩
        · rcases h1 with hmap | ⟨g, hg, hgs, hgm⟩
          · exact .inl hmap
          · rw [hstk] at hg
            rcases List.mem_cons.mp hg with rfl | hgr
            · exact .inr ⟨{ g with coin := g.coin - coin }, List.mem_cons_self, hgs, hgm⟩
            · exact .inr ⟨g, List.mem_cons_of_mem _ hgr, hgs, hgm⟩
        · rw [hstk, stackCoinAt] at h3
          simp only [stackCoinAt, true_and]
          by_cases hfc : f.self = c
          · simp only [hfc, ↓reduceIte, hsub] at h3 ⊢
            omega
          · simp only [hfc, ↓reduceIte] at h3 ⊢
            omega
      senderBusy := fun _ => (hinv.busyIff f.self).mpr (by simp [hstk])
    }

private theorem stepSend_credit_inv {tx : Tx} {paidMap : State.Trie State.Entry} {st : Step2State}
    {addr : Hash} {coin : UInt64} {sender : Hash} {isRoot : Bool}
    {map1 : State.Trie State.Entry} {stack1 : List ContractFrame}
    {w1 metNodes' : Nat} {dirty1 : List Hash}
    (hd : PostDebit paidMap tx.fromAddr st coin sender isRoot map1 stack1) :
    (∀ far2 : NanoBend.FarState, map1.get addr = none →
      Step2LoopInv paidMap tx.fromAddr { st with
        map := map1.insert addr (.account addr coin)
        work := w1
        far := far2
        metNodes := metNodes'
        dirtyAddrs := addr :: dirty1
        stack := stack1
        trace := st.trace ++ [.send sender isRoot addr coin false]
      }) ∧
    (∀ rKey rCoin (far2 : NanoBend.FarState), map1.get addr = some (.account rKey rCoin) →
      rCoin.toNat + coin.toNat < UInt64.size →
      Step2LoopInv paidMap tx.fromAddr { st with
        map := map1.insert addr (.account rKey (UInt64.ofNat (rCoin.toNat + coin.toNat)))
        work := w1
        far := far2
        metNodes := metNodes'
        dirtyAddrs := addr :: dirty1
        stack := stack1
        trace := st.trace ++ [.send sender isRoot addr coin false]
      }) ∧
    (∀ rCoin rMain rStat (far2 : NanoBend.FarState), map1.get addr = some (.contract rCoin rMain rStat) →
      rCoin.toNat + coin.toNat < UInt64.size →
      Step2LoopInv paidMap tx.fromAddr { st with
        map := map1.insert addr .busy
        work := w1
        far := far2
        metNodes := metNodes'
        dirtyAddrs := dirty1
        stack := {
          self := addr
          fromAddr := sender
          main := rMain
          coin := UInt64.ofNat (rCoin.toNat + coin.toNat)
          stat := (lookupFreshStat? st.freshStats addr).getD (State.PVal.ofKept rStat)
        } :: stack1
        trace := st.trace ++ [.send sender isRoot addr coin true]
      }) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: `map1.get addr = none`
    intro far2 hnone
    have hnot_stk : addr ∉ stack1.map (·.self) := by
      intro hm; have hb := (hd.busyIff addr).mpr hm; rw [hnone] at hb; cases hb
    refine {
      canonical := hd.canonical.insert _ _
      stackNodup := hd.stackNodup
      busyIff := fun a => by
        dsimp only
        rw [State.Trie.get_insert]
        by_cases ha : a = addr
        · subst ha; simp [hnot_stk]
        · simp [ha, hd.busyIff a]
      coinEq := by
        dsimp only
        have hsum := State.Trie.sumBy_insert State.Entry.coinVal hd.canonical addr (.account addr coin)
        rw [hnone] at hsum
        simp only [State.Entry.coinVal] at hsum
        have hcd := hd.coinDebit
        omega
      acctSafe := fun a key coin0 hne ha => by
        dsimp only
        rcases hd.acctSafe a key coin0 hne ha with ⟨c', hma, hle⟩ | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
        · have ha_ne : a ≠ addr := by rintro rfl; rw [hnone] at hma; cases hma
          rw [State.Trie.get_insert_ne map1 _ ha_ne]
          exact .inl ⟨c', hma, hle⟩
        · have ha_ne : a ≠ addr := by
            rintro rfl
            rcases hcs with ⟨cc, mm, ss, hcm⟩ | hst
            · rw [hnone] at hcm; cases hcm
            · exact hnot_stk hst
          rw [State.Trie.get_insert_ne map1 _ ha_ne]
          exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩
      fromSafe := fun key coin0 ha => by
        dsimp only
        rcases hd.fromSafe key coin0 ha with ⟨c', hmf⟩ | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
        · have hf_ne : tx.fromAddr ≠ addr := by rintro rfl; rw [hnone] at hmf; cases hmf
          rw [State.Trie.get_insert_ne map1 _ hf_ne]
          exact .inl ⟨c', hmf⟩
        · have hf_ne : tx.fromAddr ≠ addr := by
            rintro rfl
            rcases hcs with ⟨cc, mm, ss, hcm⟩ | hst
            · rw [hnone] at hcm; cases hcm
            · exact hnot_stk hst
          rw [State.Trie.get_insert_ne map1 _ hf_ne]
          exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩
      contSafe := fun c coin0 main stat0 hc hne => by
        obtain ⟨h1, h2, h3⟩ := hd.contSafe c coin0 main stat0 hc hne
        have hc_ne : c ≠ addr := by
          rintro rfl
          rcases h1 with ⟨c', s', hcm⟩ | ⟨g, hg, hgs, _⟩
          · rw [hnone] at hcm; cases hcm
          · subst hgs; exact hnot_stk (List.mem_map_of_mem hg)
        dsimp only
        rw [State.Trie.get_insert_ne map1 _ hc_ne]
        refine ⟨h1, ?_, ?_⟩
        · intro hno
          apply h2
          intro sdr isR amt hm
          exact hno sdr isR amt (List.mem_append_left _ hm)
        · rw [outgoing_append, incoming_append]
          have hne_sym : addr ≠ c := Ne.symm hc_ne
          have hi0 : incomingContractSends [.send sender isRoot addr coin false] c = 0 := by
            simp [incomingContractSends, hne_sym]
          rw [hi0, Nat.add_zero]
          cases isRoot
          · have ho0 : outgoingContractSends [.send sender false addr coin false] c =
                if sender = c then coin.toNat else 0 := by
              simp [outgoingContractSends]
            rw [ho0]
            simp only [true_and] at h3
            omega
          · have ho0 : outgoingContractSends [.send sender true addr coin false] c = 0 := rfl
            rw [ho0, Nat.add_zero]
            simp only [Bool.true_eq_false, false_and, ↓reduceIte, Nat.add_zero] at h3
            exact h3
    }
  · -- Branch 2: `map1.get addr = some (.account rKey rCoin)`
    intro rKey rCoin far2 hacct hfit
    have hnot_stk : addr ∉ stack1.map (·.self) := by
      intro hm; have hb := (hd.busyIff addr).mpr hm; rw [hacct] at hb; cases hb
    let newCoin : UInt64 := UInt64.ofNat (rCoin.toNat + coin.toNat)
    have hnew_nat : newCoin.toNat = rCoin.toNat + coin.toNat := UInt64.toNat_ofNat_of_lt hfit
    refine {
      canonical := hd.canonical.insert _ _
      stackNodup := hd.stackNodup
      busyIff := fun a => by
        dsimp only
        rw [State.Trie.get_insert]
        by_cases ha : a = addr
        · subst ha; simp [hnot_stk]
        · simp [ha, hd.busyIff a]
      coinEq := by
        dsimp only [newCoin]
        have hsum := State.Trie.sumBy_insert State.Entry.coinVal hd.canonical addr
          (.account rKey (UInt64.ofNat (rCoin.toNat + coin.toNat)))
        rw [hacct] at hsum
        simp only [State.Entry.coinVal] at hsum
        rw [u64_toNat_ofNat_of_lt hfit] at hsum
        have hcd := hd.coinDebit
        omega
      acctSafe := fun a key coin0 hne ha => by
        dsimp only
        rcases hd.acctSafe a key coin0 hne ha with ⟨c', hma, hle⟩ | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
        · by_cases ha_eq : a = addr
          · subst ha_eq
            rw [hacct] at hma
            injection hma with hma'
            injection hma' with hk hc
            subst hk hc
            exact .inl ⟨newCoin, State.Trie.get_insert_same _ _ _, by omega⟩
          · rw [State.Trie.get_insert_ne map1 _ ha_eq]
            exact .inl ⟨c', hma, hle⟩
        · have ha_ne : a ≠ addr := by
            rintro rfl
            rcases hcs with ⟨cc, mm, ss, hcm⟩ | hst
            · rw [hacct] at hcm; cases hcm
            · exact hnot_stk hst
          rw [State.Trie.get_insert_ne map1 _ ha_ne]
          exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩
      fromSafe := fun key coin0 ha => by
        dsimp only
        rcases hd.fromSafe key coin0 ha with ⟨c', hmf⟩ | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
        · by_cases hf_eq : tx.fromAddr = addr
          · subst hf_eq
            rw [hacct] at hmf
            injection hmf with hmf'
            injection hmf' with hk _
            subst hk
            exact .inl ⟨newCoin, State.Trie.get_insert_same _ _ _⟩
          · rw [State.Trie.get_insert_ne map1 _ hf_eq]
            exact .inl ⟨c', hmf⟩
        · have hf_ne : tx.fromAddr ≠ addr := by
            rintro rfl
            rcases hcs with ⟨cc, mm, ss, hcm⟩ | hst
            · rw [hacct] at hcm; cases hcm
            · exact hnot_stk hst
          rw [State.Trie.get_insert_ne map1 _ hf_ne]
          exact .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩
      contSafe := fun c coin0 main stat0 hc hne => by
        obtain ⟨h1, h2, h3⟩ := hd.contSafe c coin0 main stat0 hc hne
        have hc_ne : c ≠ addr := by
          rintro rfl
          rcases h1 with ⟨c', s', hcm⟩ | ⟨g, hg, hgs, _⟩
          · rw [hacct] at hcm; cases hcm
          · subst hgs; exact hnot_stk (List.mem_map_of_mem hg)
        dsimp only
        rw [State.Trie.get_insert_ne map1 _ hc_ne]
        refine ⟨h1, ?_, ?_⟩
        · intro hno
          apply h2
          intro sdr isR amt hm
          exact hno sdr isR amt (List.mem_append_left _ hm)
        · rw [outgoing_append, incoming_append]
          have hne_sym : addr ≠ c := Ne.symm hc_ne
          have hi0 : incomingContractSends [.send sender isRoot addr coin false] c = 0 := by
            simp [incomingContractSends, hne_sym]
          rw [hi0, Nat.add_zero]
          cases isRoot
          · have ho0 : outgoingContractSends [.send sender false addr coin false] c =
                if sender = c then coin.toNat else 0 := by
              simp [outgoingContractSends]
            rw [ho0]
            simp only [true_and] at h3
            omega
          · have ho0 : outgoingContractSends [.send sender true addr coin false] c = 0 := rfl
            rw [ho0, Nat.add_zero]
            simp only [Bool.true_eq_false, false_and, ↓reduceIte, Nat.add_zero] at h3
            exact h3
    }
  · -- Branch 3: `map1.get addr = some (.contract rCoin rMain rStat)`
    intro rCoin rMain rStat far2 hcont hfit
    have hnot_stk : addr ∉ stack1.map (·.self) := by
      intro hm; have hb := (hd.busyIff addr).mpr hm; rw [hcont] at hb; cases hb
    let newCoin : UInt64 := UInt64.ofNat (rCoin.toNat + coin.toNat)
    have hnew_nat : newCoin.toNat = rCoin.toNat + coin.toNat := UInt64.toNat_ofNat_of_lt hfit
    refine {
      canonical := hd.canonical.insert _ _
      stackNodup := List.nodup_cons.mpr ⟨hnot_stk, hd.stackNodup⟩
      busyIff := fun a => by
        dsimp only
        rw [State.Trie.get_insert, List.map_cons, List.mem_cons]
        by_cases ha : a = addr
        · subst ha; simp
        · simp [ha, hd.busyIff a]
      coinEq := by
        dsimp only
        have hsum := State.Trie.sumBy_insert State.Entry.coinVal hd.canonical addr .busy
        rw [hcont] at hsum
        simp only [State.Entry.coinVal] at hsum
        have hcd := hd.coinDebit
        simp only [stackCoinSum, List.foldr_cons] at hcd ⊢
        rw [u64_toNat_ofNat_of_lt hfit]
        omega
      acctSafe := fun a key coin0 hne ha => by
        dsimp only
        rcases hd.acctSafe a key coin0 hne ha with ⟨c', hma, hle⟩ | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
        · have ha_ne : a ≠ addr := by rintro rfl; rw [hcont] at hma; cases hma
          rw [State.Trie.get_insert_ne map1 _ ha_ne]
          exact .inl ⟨c', hma, hle⟩
        · refine .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, ?_⟩
          by_cases ha_eq : a = addr
          · subst ha_eq
            exact .inr (by simp)
          · rw [State.Trie.get_insert_ne map1 _ ha_eq]
            rcases hcs with hc0 | hst
            · exact .inl hc0
            · exact .inr (by simp [hst])
      fromSafe := fun key coin0 ha => by
        dsimp only
        rcases hd.fromSafe key coin0 ha with ⟨c', hmf⟩ | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩
        · have hf_ne : tx.fromAddr ≠ addr := by rintro rfl; rw [hcont] at hmf; cases hmf
          rw [State.Trie.get_insert_ne map1 _ hf_ne]
          exact .inl ⟨c', hmf⟩
        · refine .inr ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, ?_⟩
          by_cases hf_eq : tx.fromAddr = addr
          · exact .inr (by simp [hf_eq])
          · rw [State.Trie.get_insert_ne map1 _ hf_eq]
            rcases hcs with hc0 | hst
            · exact .inl hc0
            · exact .inr (by simp [hst])
      contSafe := fun c coin0 main stat0 hc hne => by
        obtain ⟨h1, h2, h3⟩ := hd.contSafe c coin0 main stat0 hc hne
        dsimp only
        by_cases hc_eq : c = addr
        · subst hc_eq
          have hm_eq : rMain = main := by
            rcases h1 with ⟨c', s', hcm⟩ | ⟨g, hg, hgs, _⟩
            · rw [hcont] at hcm; cases hcm; rfl
            · subst hgs; exact absurd (List.mem_map_of_mem hg) hnot_stk
          subst hm_eq
          have hnot_sender : ¬ (isRoot = false ∧ sender = c) := by
            rintro ⟨hr, rfl⟩
            have hb := hd.senderBusy hr
            rw [hcont] at hb; cases hb
          refine ⟨.inr ⟨_, List.mem_cons_self, rfl, rfl⟩, ?_, ?_⟩
          · intro hno
            exfalso
            exact hno sender isRoot coin (List.mem_append_right _ (List.mem_singleton.mpr rfl))
          · rw [State.Trie.get_insert_same, stackCoinAt]
            simp only [↓reduceIte, stackCoinAt_eq_zero_of_not_mem hnot_stk, Nat.add_zero]
            rw [outgoing_append, incoming_append]
            rw [hcont, stackCoinAt_eq_zero_of_not_mem hnot_stk] at h3
            have hi1 : incomingContractSends [.send sender isRoot c coin true] c = coin.toNat := by
              simp [incomingContractSends]
            rw [hi1, u64_toNat_ofNat_of_lt hfit]
            simp only [State.Entry.coinVal] at h3 ⊢
            cases isRoot
            · have hsc : sender ≠ c := fun hs => hnot_sender ⟨rfl, hs⟩
              have ho1 : outgoingContractSends [.send sender false c coin true] c = 0 := by
                simp [outgoingContractSends, hsc]
              rw [ho1, Nat.add_zero]
              simp only [true_and, hsc, ↓reduceIte, Nat.add_zero] at h3
              omega
            · have ho1 : outgoingContractSends [.send sender true c coin true] c = 0 := rfl
              rw [ho1, Nat.add_zero]
              simp only [Bool.true_eq_false, false_and, ↓reduceIte, Nat.add_zero] at h3
              omega
        · rw [State.Trie.get_insert_ne map1 _ hc_eq]
          refine ⟨?_, ?_, ?_⟩
          · rcases h1 with hmap | ⟨g, hg, hgs, hgm⟩
            · exact .inl hmap
            · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hgs, hgm⟩
          · intro hno
            apply h2
            intro sdr isR amt hm
            exact hno sdr isR amt (List.mem_append_left _ hm)
          · have hne_sym : addr ≠ c := Ne.symm hc_eq
            rw [stackCoinAt]
            simp only [hne_sym, ↓reduceIte, Nat.zero_add]
            rw [outgoing_append, incoming_append]
            have hi0 : incomingContractSends [.send sender isRoot addr coin true] c = 0 := by
              simp [incomingContractSends, hne_sym]
            rw [hi0, Nat.add_zero]
            cases isRoot
            · have ho0 : outgoingContractSends [.send sender false addr coin true] c =
                  if sender = c then coin.toNat else 0 := by
                simp [outgoingContractSends]
              rw [ho0]
              simp only [true_and] at h3
              omega
            · have ho0 : outgoingContractSends [.send sender true addr coin true] c = 0 := rfl
              rw [ho0, Nat.add_zero]
              simp only [Bool.true_eq_false, false_and, ↓reduceIte, Nat.add_zero] at h3
              exact h3
    }

def SendOutcome.state : SendOutcome → Step2State
  | .answer st => st
  | .enteredContract _ _ st => st

private theorem stepSend_preserves_inv {tx : Tx} {paidMap : State.Trie State.Entry}
    {st : Step2State} {addr : Hash} {coin : UInt64} {argmP : State.PVal} {out : SendOutcome}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hstep : stepSend tx st addr coin argmP = some out) :
    Step2LoopInv paidMap tx.fromAddr out.state := by
  have hdeb_gen := stepSend_debit_inv (coin := coin) hinv
  unfold stepSend at hstep
  split at hstep
  · dsimp only at hstep
    split at hstep
    · cases hstep
    · rename_i map1 stack1 metSelf dirty1 isRoot far1 hdeb_opt
      have hpost : PostDebit paidMap tx.fromAddr st coin (currentSelf tx st.stack) isRoot map1 stack1 := by
        clear hstep
        cases hstk : st.stack with
        | nil =>
          rw [hstk] at hdeb_gen hdeb_opt
          dsimp only [currentSelf]
          cases hfrom : st.map.get tx.fromAddr with
          | none => simp [hfrom] at hdeb_opt
          | some e =>
            cases e with
            | account k sc =>
              rw [hfrom] at hdeb_gen hdeb_opt
              dsimp only at hdeb_gen hdeb_opt
              by_cases hle : coin ≤ sc
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdeb_opt
                obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hdeb_opt
                exact hdeb_gen hle
              · simp [hle] at hdeb_opt
            | contract sc m sv =>
              rw [hfrom] at hdeb_gen hdeb_opt
              dsimp only at hdeb_gen hdeb_opt
              by_cases hle : coin ≤ sc
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdeb_opt
                obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hdeb_opt
                exact hdeb_gen hle
              · simp [hle] at hdeb_opt
            | busy => simp [hfrom] at hdeb_opt
        | cons f rest =>
          rw [hstk] at hdeb_gen hdeb_opt
          dsimp only [currentSelf] at hdeb_gen hdeb_opt ⊢
          by_cases hle : coin ≤ f.coin
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdeb_opt
            obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hdeb_opt
            exact hdeb_gen hle
          · simp [hle] at hdeb_opt
      obtain ⟨hc_none, hc_acct, hc_cont⟩ := stepSend_credit_inv
        (addr := addr) (w1 := st.work - workSend)
        (metNodes' := st.metNodes + metSelf + map1.walkNodes addr + map1.writeWalkNodes addr)
        (dirty1 := dirty1) hpost
      cases hrecv : map1.get addr with
      | none =>
        simp only [hrecv, Option.some.injEq] at hstep
        subst hstep
        exact hc_none _ hrecv
      | some e =>
        cases e with
        | account rKey rCoin =>
          simp only [hrecv] at hstep
          split at hstep
          · rename_i hfit
            simp only [Option.some.injEq] at hstep
            subst hstep
            exact hc_acct rKey rCoin _ hrecv hfit
          · cases hstep
        | contract rCoin rMain rStat =>
          simp only [hrecv] at hstep
          split at hstep
          · rename_i hfit
            simp only [Option.some.injEq] at hstep
            subst hstep
            exact hc_cont rCoin rMain rStat _ hrecv hfit
          · cases hstep
        | busy =>
          simp [hrecv] at hstep
  · cases hstep

/-- Master strong-induction theorem on remaining `st.work` proving `execLoop` preserves
`Step2LoopInv` and terminates only when `stDone.stack = []`. -/
private theorem execLoop_preserves_aux (rt : VmRuntime) (oldBook : State.Book)
    (tx : Tx) (height : UInt64) (paidMap : State.Trie State.Entry) :
    ∀ (n : Nat) (io : State.PVal) (st stDone : Step2State),
      st.work ≤ n →
      Step2LoopInv paidMap tx.fromAddr st →
      execLoop rt oldBook tx height io st = some stDone →
      Step2LoopInv paidMap tx.fromAddr stDone ∧ stDone.stack = [] := by
  intro n
  induction n with
  | zero =>
    intro io st stDone hw0 hinv hloop
    rw [execLoop] at hloop
    cases hdec : decodeIoStep? io with
    | none => simp [hdec] at hloop
    | some ioAct =>
      simp only [hdec] at hloop
      cases ioAct with
      | done finalStatP retr retrP =>
        cases hstk : st.stack with
        | nil =>
          simp only [hstk, Option.some.injEq] at hloop
          subst hloop
          exact ⟨setTopStat_preserves_inv hinv finalStatP, by simp [setTopStat, hstk]⟩
        | cons f rest =>
          simp only [hstk] at hloop
          split at hloop
          · cases hloop
          · rename_i ioNext stNext hcall
            have hlt := callTopMain_work_lt hcall
            dsimp only at hlt
            omega
      | exec actn nextStatP =>
        dsimp only at hloop
        have hsaved_w : (setTopStat st nextStatP).work = st.work := by
          unfold setTopStat; cases st.stack <;> rfl
        cases actn with
        | defn code =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i ans st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 := stepDefn_work_le hact
              have h2 := callTopMain_work_lt hcall
              omega
        | inst mainU initU salt argm argmP =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i ans st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 := stepInst_work_le hact
              have h2 := callTopMain_work_lt hcall
              omega
        | send addr coin argm argmP =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 : st1.work ≤ (setTopStat st nextStatP).work := by
                simpa using stepSend_work_le hact
              have h2 := callTopMain_work_lt hcall
              omega
          · rename_i cAmt cArgm st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 : st1.work ≤ (setTopStat st nextStatP).work := by
                simpa using stepSend_work_le hact
              have h2 := callTopMain_work_lt hcall
              omega
        | hash data =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i ans st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 := stepHash_work_le hact
              have h2 := callTopMain_work_lt hcall
              omega
  | succ m ih =>
    intro io st stDone hwm hinv hloop
    rw [execLoop] at hloop
    cases hdec : decodeIoStep? io with
    | none => simp [hdec] at hloop
    | some ioAct =>
      simp only [hdec] at hloop
      cases ioAct with
      | done finalStatP retr retrP =>
        cases hstk : st.stack with
        | nil =>
          simp only [hstk, Option.some.injEq] at hloop
          subst hloop
          exact ⟨setTopStat_preserves_inv hinv finalStatP, by simp [setTopStat, hstk]⟩
        | cons f rest =>
          simp only [hstk] at hloop
          split at hloop
          · cases hloop
          · rename_i ioNext stNext hcall
            have hlt := callTopMain_work_lt hcall
            dsimp only at hlt
            have hpop := donePop_preserves_inv hinv hstk finalStatP
            have hnext := callTopMain_preserves_inv hpop hcall
            exact ih ioNext stNext stDone (by omega) hnext hloop
      | exec actn nextStatP =>
        dsimp only at hloop
        have hsaved_inv := setTopStat_preserves_inv hinv nextStatP
        have hsaved_w : (setTopStat st nextStatP).work = st.work := by
          unfold setTopStat; cases st.stack <;> rfl
        cases actn with
        | defn code =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i ans st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 := stepDefn_work_le hact
              have h2 := callTopMain_work_lt hcall
              have hi1 := stepDefn_preserves_inv hsaved_inv hact
              have hi2 := callTopMain_preserves_inv hi1 hcall
              exact ih ioNext stNext stDone (by omega) hi2 hloop
        | inst mainU initU salt argm argmP =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i ans st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 := stepInst_work_le hact
              have h2 := callTopMain_work_lt hcall
              have hi1 := stepInst_preserves_inv hsaved_inv hact
              have hi2 := callTopMain_preserves_inv hi1 hcall
              exact ih ioNext stNext stDone (by omega) hi2 hloop
        | send addr coin argm argmP =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 : st1.work ≤ (setTopStat st nextStatP).work := by
                simpa using stepSend_work_le hact
              have h2 := callTopMain_work_lt hcall
              have hi1 : Step2LoopInv paidMap tx.fromAddr st1 :=
                stepSend_preserves_inv hsaved_inv hact
              have hi2 := callTopMain_preserves_inv hi1 hcall
              exact ih ioNext stNext stDone (by omega) hi2 hloop
          · rename_i cAmt cArgm st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 : st1.work ≤ (setTopStat st nextStatP).work := by
                simpa using stepSend_work_le hact
              have h2 := callTopMain_work_lt hcall
              have hi1 : Step2LoopInv paidMap tx.fromAddr st1 :=
                stepSend_preserves_inv hsaved_inv hact
              have hi2 := callTopMain_preserves_inv hi1 hcall
              exact ih ioNext stNext stDone (by omega) hi2 hloop
        | hash data =>
          dsimp only at hloop
          split at hloop
          · cases hloop
          · rename_i ans st1 hact
            split at hloop
            · cases hloop
            · rename_i ioNext stNext hcall
              have h1 := stepHash_work_le hact
              have h2 := callTopMain_work_lt hcall
              have hi1 := stepHash_preserves_inv hsaved_inv hact
              have hi2 := callTopMain_preserves_inv hi1 hcall
              exact ih ioNext stNext stDone (by omega) hi2 hloop

private theorem execStep2_inv {rt : VmRuntime} {height : Nat}
    {paidMap : State.Trie State.Entry} {oldBook : State.Book} {tx : Tx}
    {s' : LedgerState} {workLeft codeCells : Nat} {trace : List ExecEvent}
    (hcan : State.Trie.Canonical paidMap)
    (hnb : NoBusyAtRest paidMap)
    (hstep2 : execStep2 rt height paidMap oldBook tx = some (s', workLeft, codeCells, trace)) :
    ∃ stDone : Step2State,
      s'.map = stDone.map ∧
      s'.book = stDone.book ∧
      trace = stDone.trace ∧
      stDone.stack = [] ∧
      Step2LoopInv paidMap tx.fromAddr stDone := by
  unfold execStep2 at hstep2
  dsimp only at hstep2
  split at hstep2
  · cases hchk : rt.checkTxBody oldBook (State.bytesUpToZero tx.body) with
    | none => simp [hchk] at hstep2
    | some bodyDeps =>
      simp only [hchk] at hstep2
      split at hstep2
      · split at hstep2
        · cases hstep2
        · rename_i io0 st0 hcall0
          split at hstep2
          · cases hstep2
          · rename_i stDone hloop
            split at hstep2
            · split at hstep2
              · simp only [Option.some.injEq, Prod.mk.injEq] at hstep2
                obtain ⟨hs', _, _, rfl⟩ := hstep2
                have hinit : Step2LoopInv paidMap tx.fromAddr {
                    map        := paidMap
                    book       := oldBook
                    work       := tx.work.toNat - (oldBook.reachEntries [] bodyDeps).1
                    far        := NanoBend.FarState.init tx.work.toNat
                    metNodes   := 0
                    codeCells  := 0
                    reached    := (oldBook.reachEntries [] bodyDeps).2
                    dirtyAddrs := []
                    freshStats := []
                    rootStat   := bodyInitStatePVal
                    stack      := []
                    trace      := []
                  } := {
                  canonical := hcan
                  stackNodup := List.nodup_nil
                  busyIff := fun a => ⟨fun hb => absurd hb (hnb a), fun hm => by simp at hm⟩
                  coinEq := by simp [stackCoinSum]
                  acctSafe := fun a key coin0 _ ha => .inl ⟨coin0, ha, Nat.le_refl _⟩
                  fromSafe := fun key coin0 ha => .inl ⟨coin0, ha⟩
                  contSafe := fun c coin0 main stat0 hc _ => by
                    refine ⟨.inl ⟨coin0, stat0, hc⟩, fun _ => hc, ?_⟩
                    simp [hc, State.Entry.coinVal, stackCoinAt,
                      outgoingContractSends, incomingContractSends]
                }
                have hst0 := callTopMain_preserves_inv hinit hcall0
                obtain ⟨hd_inv, hd_stk⟩ := execLoop_preserves_aux rt oldBook tx
                  (UInt64.ofNat height) paidMap st0.work io0 st0 stDone (Nat.le_refl _) hst0 hloop
                exact ⟨stDone, by rw [← hs'], by rw [← hs'], rfl, hd_stk, hd_inv⟩
              · cases hstep2
            · cases hstep2
      · cases hstep2
  · cases hstep2

/-! ## §5. Exported Theorems 1–5: Invariants, Custody, Collision Extractor, Conservation, Issuance -/

/-- **Theorem 1a (`applyTxDetailed_preserves_inv`)**: Every `applyTxDetailed` preserves `LedgerInv`. -/
theorem applyTxDetailed_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s)
    (hap : applyTxDetailed rt start level height s tx = some out) :
    LedgerInv out.state := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    obtain ⟨hcan_p, hnb_p, _⟩ := payAndRotate_inv_and_coin hinv hp
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height paidMap s.book tx with
    | none =>
      simp only [he, Option.some.injEq] at hap
      subst hap
      exact ⟨hcan_p, hnb_p⟩
    | some res =>
      rcases res with ⟨s', wL, cC, tr⟩
      simp only [he, Option.some.injEq] at hap
      subst hap
      obtain ⟨stDone, hmap, _, _, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
      refine ⟨hmap ▸ hd_inv.canonical, fun a hb => ?_⟩
      rw [hmap] at hb
      have hm := (hd_inv.busyIff a).mp hb
      simp [hstk] at hm

/-- **Theorem 1b (`applyTx_preserves_inv`)**: Every `applyTx` preserves `LedgerInv`. -/
theorem applyTx_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {tx : Tx}
    (hinv : LedgerInv s)
    (hap : applyTx rt start level height s tx = some s') :
    LedgerInv s' := by
  unfold applyTx at hap
  obtain ⟨out, hd, rfl⟩ := Option.map_eq_some_iff.mp hap
  exact applyTxDetailed_preserves_inv hinv hd

theorem applyTxList_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {txns : List Tx} {fees : Nat}
    (hinv : LedgerInv s)
    (hap : applyTxList rt start level height s txns = some (s', fees)) :
    LedgerInv s' := by
  induction txns generalizing s fees with
  | nil =>
    simp only [applyTxList, Option.some.injEq, Prod.mk.injEq] at hap
    obtain ⟨rfl, _⟩ := hap
    exact hinv
  | cons tx rest ih =>
    simp only [applyTxList, bind, Option.bind] at hap
    cases h1 : applyTx rt start level height s tx with
    | none => simp [h1] at hap
    | some s1 =>
      simp only [h1] at hap
      cases h2 : applyTxList rt start level height s1 rest with
      | none => simp [h2] at hap
      | some res =>
        rcases res with ⟨sFinal, rFees⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hap
        obtain ⟨rfl, _⟩ := hap
        exact ih (applyTx_preserves_inv hinv h1) h2

theorem creditMiner_preserves_inv_and_coin {map map' : State.Trie State.Entry}
    {mine : Hash} {credit : Nat}
    (hcan : State.Trie.Canonical map) (hnb : NoBusyAtRest map)
    (hcm : creditMiner map mine credit = some map') :
    State.Trie.Canonical map' ∧
    NoBusyAtRest map' ∧
    map'.sumBy State.Entry.coinVal = map.sumBy State.Entry.coinVal + credit ∧
    (∀ coin main stat, map.get mine = some (.contract coin main stat) →
      ∃ coin', map'.get mine = some (.contract coin' main stat)) := by
  unfold creditMiner at hcm
  cases hget : map.get mine with
  | none =>
    simp only [hget] at hcm
    split at hcm
    · rename_i hlt
      simp only [Option.some.injEq] at hcm
      subst hcm
      have hsum := State.Trie.sumBy_insert State.Entry.coinVal hcan mine
        (.account mine (UInt64.ofNat credit))
      rw [hget] at hsum
      simp only [State.Entry.coinVal] at hsum
      rw [u64_toNat_ofNat_of_lt hlt] at hsum
      exact ⟨hcan.insert _ _, hnb.insert _ _ (fun h => by cases h), by omega,
        fun _ _ _ hc => by cases hc⟩
    · cases hcm
  | some e =>
    cases e with
    | account key coin =>
      simp only [hget] at hcm
      split at hcm
      · rename_i hlt
        simp only [Option.some.injEq] at hcm
        subst hcm
        have hsum := State.Trie.sumBy_insert State.Entry.coinVal hcan mine
          (.account key (UInt64.ofNat (coin.toNat + credit)))
        rw [hget] at hsum
        simp only [State.Entry.coinVal] at hsum
        rw [u64_toNat_ofNat_of_lt hlt] at hsum
        exact ⟨hcan.insert _ _, hnb.insert _ _ (fun h => by cases h), by omega,
          fun _ _ _ hc => by cases hc⟩
      · cases hcm
    | contract coin main stat =>
      simp only [hget] at hcm
      split at hcm
      · rename_i hlt
        simp only [Option.some.injEq] at hcm
        subst hcm
        have hsum := State.Trie.sumBy_insert State.Entry.coinVal hcan mine
          (.contract (UInt64.ofNat (coin.toNat + credit)) main stat)
        rw [hget] at hsum
        simp only [State.Entry.coinVal] at hsum
        rw [u64_toNat_ofNat_of_lt hlt] at hsum
        refine ⟨hcan.insert _ _, hnb.insert _ _ (fun h => by cases h), by omega, ?_⟩
        intro c0 m0 s0 hc
        cases hc
        exact ⟨UInt64.ofNat (coin.toNat + credit), State.Trie.get_insert_same _ _ _⟩
      · cases hcm
    | busy =>
      simp [hget] at hcm

/-- **Theorem 1c (`applyBlock_preserves_inv`)**: Every `applyBlock` preserves `LedgerInv`. -/
theorem applyBlock_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {mine : Hash} {txns : List Tx}
    (hinv : LedgerInv s)
    (hap : applyBlock rt start level height s mine txns = some s') :
    LedgerInv s' := by
  unfold applyBlock at hap
  split at hap
  · simp only [bind, Option.bind] at hap
    cases hlist : applyTxList rt start level height s txns with
    | none => simp [hlist] at hap
    | some res =>
      rcases res with ⟨sAfter, fees⟩
      simp only [hlist] at hap
      cases hcm : creditMiner sAfter.map mine (blockReward height + fees) with
      | none => simp [hcm] at hap
      | some mapFinal =>
        simp only [hcm, Option.some.injEq] at hap
        subst hap
        have hinv_after := applyTxList_preserves_inv hinv hlist
        obtain ⟨hcan_f, hnb_f, _, _⟩ :=
          creditMiner_preserves_inv_and_coin hinv_after.canonical hinv_after.noBusy hcm
        exact ⟨hcan_f, hnb_f⟩
  · cases hap

/-- **Theorem 3a (`accountCustody` — Coin AND Key!)**:
Across `applyTxDetailed`:
1. `tx.fromAddr` was an account whose key verified `tx.sign` on `txDigest start level tx`;
2. For any address `a ≠ tx.fromAddr` with `s.map.get a = some (.account key coin)`:
   either (i) `out.state.map.get a = some (.account key coin')` with **identical `key`** and
   `coin.toNat ≤ coin'.toNat`,
   OR (ii) `a` was overwritten by `Inst` at `a = Crypto.hashWith maker salt`! -/
theorem accountCustody {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s)
    (hap : applyTxDetailed rt start level height s tx = some out) :
    (∃ senderKey senderCoin,
      s.map.get tx.fromAddr = some (.account senderKey senderCoin) ∧
      tx.fees ≤ senderCoin ∧
      Crypto.verifiesDigest Crypto.sha3_256 senderKey (txDigest start level tx) tx.sign) ∧
    (∀ a key coin, a ≠ tx.fromAddr → s.map.get a = some (.account key coin) →
      (∃ coin', out.state.map.get a = some (.account key coin') ∧ coin.toNat ≤ coin'.toNat) ∨
      (∃ maker mainIdx initIdx salt,
        ExecEvent.inst maker mainIdx initIdx salt a ∈ out.trace ∧
        a = Crypto.hashWith maker salt)) := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    obtain ⟨⟨_, sk, sc, hsk, hsf, hsig⟩, key0, coin0, _, _, hpm_eq⟩ :=
      (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
    obtain ⟨hcan_p, hnb_p, _⟩ := payAndRotate_inv_and_coin hinv hp
    refine ⟨⟨sk, sc, hsk, hsf, hsig⟩, ?_⟩
    intro a key coin hne ha
    have ha_paid : paidMap.get a = some (.account key coin) := by
      rw [hpm_eq, State.Trie.get_insert_ne s.map _ hne]
      exact ha
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height paidMap s.book tx with
    | none =>
      simp only [he, Option.some.injEq] at hap
      subst hap
      exact .inl ⟨coin, ha_paid, Nat.le_refl _⟩
    | some res =>
      rcases res with ⟨s', wL, cC, tr⟩
      simp only [he, Option.some.injEq] at hap
      subst hap
      obtain ⟨stDone, hmap, _, htr, _, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
      dsimp only
      rw [hmap, htr]
      rcases hd_inv.acctSafe a key coin hne ha_paid with h1 | ⟨hinst, _⟩
      · exact .inl h1
      · exact .inr hinst

/-- **Theorem 3b (`inst_account_takeover_collision`, `Type`-valued, `0 Classical.choice`)**:
If `Inst` deploys at `a = Crypto.hashWith maker salt` and `a = Crypto.pubkeySha3 secret` is a
WOTS-derived wallet address, then `putU64LE maker.bytes salt` (40 bytes) and
`Crypto.concat32 (Crypto.topSha3 secret)` (1,024 bytes) are constructively distinct byte strings
(`40 ≠ 1024`) with identical `Crypto.sha3_256` digest! -/
def inst_account_takeover_collision (maker : Hash) (salt : UInt64) (secret : Hash)
    (heq : Crypto.hashWith maker salt = Crypto.pubkeySha3 secret) :
    Crypto.HashBreak Crypto.sha3_256 (fun _ => False) :=
  let bInst := putU64LE maker.bytes salt
  let bWots := Crypto.concat32 (Crypto.topSha3 secret)
  have hsz_inst : bInst.size = 40 := by
    simp [bInst, putU64LE_size, maker.size_eq]
  have hsz_wots : bWots.size = 1024 :=
    Crypto.concat32_size (Crypto.topSha3 secret)
  have hne : bInst ≠ bWots := by
    intro hsame
    have := congrArg ByteArray.size hsame
    omega
  .collision bInst bWots hne heq

/-- **Theorem 4 (`contractCustody`)**:
For any pre-existing contract `s.map.get c = some (.contract coin main stat)`:
1. `out.state.map.get c` is **always** `some (.contract coin' main stat')` (never `.account`,
   never `.busy`, **identical `main` Book index**);
2. If Step 2 fails (`out.bodyOk = false`), `coin' = coin ∧ stat' = stat`;
3. If `c` is never entered via `Send` in Step 2, `stat' = stat ∧ coin.toNat ≤ coin'.toNat`
   (indeed `coin' = coin`);
4. Exact contract balance conservation:
   `coin'.toNat + outgoingContractSends out.trace c = coin.toNat + incomingContractSends out.trace c`. -/
theorem contractCustody {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s)
    (hap : applyTxDetailed rt start level height s tx = some out)
    {c : Hash} {coin : UInt64} {main : Nat} {stat : NanoBend.Val}
    (hc : s.map.get c = some (.contract coin main stat)) :
    ∃ coin' stat',
      out.state.map.get c = some (.contract coin' main stat') ∧
      (out.bodyOk = false → coin' = coin ∧ stat' = stat) ∧
      ((∀ sender isRoot amt, ExecEvent.send sender isRoot c amt true ∉ out.trace) →
        stat' = stat ∧ coin.toNat ≤ coin'.toNat) ∧
      (coin'.toNat + outgoingContractSends out.trace c =
        coin.toNat + incomingContractSends out.trace c) := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    obtain ⟨_, key0, coin0, hfrom, _, hpm_eq⟩ :=
      (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
    obtain ⟨hcan_p, hnb_p, _⟩ := payAndRotate_inv_and_coin hinv hp
    have hc_ne_from : c ≠ tx.fromAddr := by
      rintro rfl
      rw [hfrom] at hc
      cases hc
    have hc_paid : paidMap.get c = some (.contract coin main stat) := by
      rw [hpm_eq, State.Trie.get_insert_ne s.map _ hc_ne_from]
      exact hc
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height paidMap s.book tx with
    | none =>
      simp only [he, Option.some.injEq] at hap
      subst hap
      refine ⟨coin, stat, hc_paid, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, Nat.le_refl _⟩, ?_⟩
      simp [outgoingContractSends, incomingContractSends]
    | some res =>
      rcases res with ⟨s', wL, cC, tr⟩
      simp only [he, Option.some.injEq] at hap
      subst hap
      obtain ⟨stDone, hmap, _, htr, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
      obtain ⟨h1, h2, h3⟩ := hd_inv.contSafe c coin main stat hc_paid hc_ne_from
      have h1_map : ∃ coin' stat', stDone.map.get c = some (.contract coin' main stat') := by
        rcases h1 with hmap' | ⟨f, hf, _⟩
        · exact hmap'
        · simp [hstk] at hf
      obtain ⟨coin', stat', hcm⟩ := h1_map
      dsimp only
      refine ⟨coin', stat', ?_, (fun hf => nomatch hf), ?_, ?_⟩
      · rw [hmap]; exact hcm
      · intro hno
        have hun := h2 (by simpa [htr] using hno)
        rw [hcm] at hun
        cases hun
        exact ⟨rfl, Nat.le_refl _⟩
      · rw [htr]
        rw [hcm, hstk, stackCoinAt] at h3
        simpa [State.Entry.coinVal] using h3

/-- **Theorem 5a (`txFeeConservationDetailed`)**: Every transaction conserves coin down to its exact fee:
`sumCoin out.state + tx.fees.toNat = sumCoin s`. -/
theorem txFeeConservationDetailed {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s)
    (hap : applyTxDetailed rt start level height s tx = some out) :
    sumCoin out.state + tx.fees.toNat = sumCoin s := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    obtain ⟨hcan_p, hnb_p, hcoin_p⟩ := payAndRotate_inv_and_coin hinv hp
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height paidMap s.book tx with
    | none =>
      simp only [he, Option.some.injEq] at hap
      subst hap
      exact hcoin_p
    | some res =>
      rcases res with ⟨s', wL, cC, tr⟩
      simp only [he, Option.some.injEq] at hap
      subst hap
      obtain ⟨stDone, hmap, _, _, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
      have hce := hd_inv.coinEq
      rw [hstk, stackCoinSum, List.foldr_nil, Nat.add_zero] at hce
      unfold sumCoin
      dsimp only
      rw [hmap, hce]
      exact hcoin_p

/-- **Theorem 5b (`txFeeConservation`)**: `sumCoin s' + tx.fees.toNat = sumCoin s`. -/
theorem txFeeConservation {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {tx : Tx}
    (hinv : LedgerInv s)
    (hap : applyTx rt start level height s tx = some s') :
    sumCoin s' + tx.fees.toNat = sumCoin s := by
  unfold applyTx at hap
  obtain ⟨out, hd, rfl⟩ := Option.map_eq_some_iff.mp hap
  exact txFeeConservationDetailed hinv hd

theorem applyTxList_feeConservation {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {txns : List Tx} {totalFees : Nat}
    (hinv : LedgerInv s)
    (hap : applyTxList rt start level height s txns = some (s', totalFees)) :
    sumCoin s' + totalFees = sumCoin s ∧
    (∀ c coin main stat, s.map.get c = some (.contract coin main stat) →
      ∃ coin' stat', s'.map.get c = some (.contract coin' main stat')) := by
  induction txns generalizing s totalFees with
  | nil =>
    simp only [applyTxList, Option.some.injEq, Prod.mk.injEq] at hap
    obtain ⟨rfl, rfl⟩ := hap
    exact ⟨Nat.add_zero _, fun _ c m st hc => ⟨c, st, hc⟩⟩
  | cons tx rest ih =>
    simp only [applyTxList, bind, Option.bind] at hap
    cases h1 : applyTx rt start level height s tx with
    | none => simp [h1] at hap
    | some s1 =>
      simp only [h1] at hap
      cases h2 : applyTxList rt start level height s1 rest with
      | none => simp [h2] at hap
      | some res =>
        rcases res with ⟨sFinal, rFees⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hap
        obtain ⟨rfl, rfl⟩ := hap
        have hc1 := txFeeConservation hinv h1
        have hinv1 := applyTx_preserves_inv hinv h1
        obtain ⟨hc_rest, hcont_rest⟩ := ih hinv1 h2
        refine ⟨by omega, ?_⟩
        intro c coin main stat hc
        unfold applyTx at h1
        obtain ⟨out1, hd1, rfl⟩ := Option.map_eq_some_iff.mp h1
        obtain ⟨c1, st1, hcm1, _, _, _⟩ := contractCustody hinv hd1 hc
        exact hcont_rest c c1 main st1 hcm1

/-- **Theorem 5c (`blockExactIssuance`)**:
Every applied block enforces `BlockBudgetsOk`, increases `sumCoin` by *exactly* `blockReward height`
(all transaction fees transfer to `mine` with zero burn and zero inflation), and preserves any
contract at `mine` without altering its `main` index. -/
theorem blockExactIssuance {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {mine : Hash} {txns : List Tx}
    (hinv : LedgerInv s)
    (hap : applyBlock rt start level height s mine txns = some s') :
    BlockBudgetsOk txns ∧
    sumCoin s' = sumCoin s + blockReward height ∧
    (∀ coin main stat, s.map.get mine = some (.contract coin main stat) →
      ∃ coin' stat', s'.map.get mine = some (.contract coin' main stat')) := by
  unfold applyBlock at hap
  cases hbud : checkBlockBudgets txns with
  | false => simp [hbud] at hap
  | true =>
    have hbok := (checkBlockBudgets_iff txns).mp hbud
    simp only [hbud, ↓reduceIte, bind, Option.bind] at hap
    cases hlist : applyTxList rt start level height s txns with
    | none => simp [hlist] at hap
    | some res =>
      rcases res with ⟨sAfter, totalFees⟩
      simp only [hlist] at hap
      cases hcm : creditMiner sAfter.map mine (blockReward height + totalFees) with
      | none => simp [hcm] at hap
      | some mapFinal =>
        simp only [hcm, Option.some.injEq] at hap
        subst hap
        have hinv_after := applyTxList_preserves_inv hinv hlist
        obtain ⟨hcoin_list, hcont_list⟩ := applyTxList_feeConservation hinv hlist
        obtain ⟨_, _, hcoin_cm, hcont_cm⟩ :=
          creditMiner_preserves_inv_and_coin hinv_after.canonical hinv_after.noBusy hcm
        refine ⟨hbok, ?_, ?_⟩
        · unfold sumCoin at hcoin_list ⊢
          dsimp only
          omega
        · intro coin main stat hc
          obtain ⟨c1, st1, hc1⟩ := hcont_list mine coin main stat hc
          obtain ⟨c2, hc2⟩ := hcont_cm c1 main st1 hc1
          exact ⟨c2, st1, hc2⟩

/-- Multi-block chain execution trace starting from empty Genesis (`LedgerState.genesis`). -/
inductive ChainTrace (rt : VmRuntime) (start level : UInt64) :
    Nat → LedgerState → List Tx → Prop where
  | genesis : ChainTrace rt start level 0 LedgerState.genesis []
  | step {h : Nat} {s s' : LedgerState} {hist txns : List Tx} {mine : Hash} :
      ChainTrace rt start level h s hist →
      applyBlock rt start level h s mine txns = some s' →
      ChainTrace rt start level (h + 1) s' (hist ++ txns)

/-- **Theorem 5d (`chainIssuanceBound`)**:
After `h` blocks from `LedgerState.genesis`, `LedgerInv s` holds, `sumCoin s = cumulativeReward h`,
and `sumCoin s < UInt64.size` (`< 2^64`). -/
theorem chainIssuanceBound {rt : VmRuntime} {start level : UInt64}
    {h : Nat} {s : LedgerState} {hist : List Tx}
    (htr : ChainTrace rt start level h s hist) :
    LedgerInv s ∧ sumCoin s = cumulativeReward h ∧ sumCoin s < UInt64.size := by
  induction htr with
  | genesis =>
    refine ⟨LedgerInv.genesis, rfl, ?_⟩
    exact cumulativeReward_lt_u64 0
  | @step h0 s0 s1 hist0 txns mine _ hap ih =>
    obtain ⟨hinv0, hsum0, _⟩ := ih
    have hinv1 := applyBlock_preserves_inv hinv0 hap
    obtain ⟨_, hissu, _⟩ := blockExactIssuance hinv0 hap
    have hsum1 : sumCoin s1 = cumulativeReward (h0 + 1) := by
      simp only [cumulativeReward]
      rw [hissu, hsum0]
    exact ⟨hinv1, hsum1, hsum1 ▸ cumulativeReward_lt_u64 (h0 + 1)⟩

/-! ## §6. Nonce-Free One-Time Key Replay Freedom (`nonceFree_replayFreedom`) -/

/-- **Single-Step Key Rotation & Immediate Non-Replay (`singleStep_keyRotation`)**:
1. If `tx.fromAddr` is not overwritten by `Inst`, `keyOf out.state tx.fromAddr = some tx.nextKey`.
2. Whenever `tx.nextKey ≠ oldKey`, `tx` is **unconditionally** invalid in `out.state` (even if
   `Inst` overwrote `tx.fromAddr` into a contract!). -/
theorem singleStep_keyRotation {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome} {oldKey : Hash} {oldCoin : UInt64}
    (hinv : LedgerInv s)
    (hfrom : s.map.get tx.fromAddr = some (.account oldKey oldCoin))
    (hap : applyTxDetailed rt start level height s tx = some out) :
    ((∀ maker mainIdx initIdx salt,
        ExecEvent.inst maker mainIdx initIdx salt tx.fromAddr ∉ out.trace) →
      keyOf out.state tx.fromAddr = some tx.nextKey) ∧
    (tx.nextKey ≠ oldKey → ¬ TxValid start level out.state.map tx) := by
  have hvalid0 : TxValid start level s.map tx :=
    (valid_iff_applyTxDetailed_isSome rt start level height s tx).mpr (Option.isSome_iff_exists.mpr ⟨out, hap⟩)
  obtain ⟨_, k0, c0, hk0, _, _, hopen0⟩ := hvalid0
  rw [hfrom] at hk0
  injection hk0 with hk0'
  injection hk0' with hkeq _
  subst hkeq
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    obtain ⟨_, k1, c1, hk1, _, hpm_eq⟩ :=
      (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
    obtain ⟨hcan_p, hnb_p, _⟩ := payAndRotate_inv_and_coin hinv hp
    have hp_from : paidMap.get tx.fromAddr = some (.account tx.nextKey (c1 - tx.fees)) := by
      rw [hpm_eq, State.Trie.get_insert_same]
    have hout_from :
        (∃ c', out.state.map.get tx.fromAddr = some (.account tx.nextKey c')) ∨
        ((∃ maker mI iI sl, ExecEvent.inst maker mI iI sl tx.fromAddr ∈ out.trace) ∧
          ∀ k' c', out.state.map.get tx.fromAddr ≠ some (.account k' c')) := by
      simp only [hp, bind, Option.bind] at hap
      cases he : execStep2 rt height paidMap s.book tx with
      | none =>
        simp only [he, Option.some.injEq] at hap
        subst hap
        exact .inl ⟨c1 - tx.fees, hp_from⟩
      | some res =>
        rcases res with ⟨s', wL, tr⟩
        simp only [he, Option.some.injEq] at hap
        subst hap
        obtain ⟨stDone, hmap, _, htr, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
        dsimp only
        rw [hmap, htr]
        rcases hd_inv.fromSafe tx.nextKey (c1 - tx.fees) hp_from with ⟨c', hmf⟩ | ⟨⟨mk, mI, iI, sl, hm, _⟩, hcs⟩
        · exact .inl ⟨c', hmf⟩
        · refine .inr ⟨⟨mk, mI, iI, sl, hm⟩, ?_⟩
          rcases hcs with ⟨cc, mm, ss, hcm⟩ | hst
          · intro k' c' ha; rw [hcm] at ha; cases ha
          · simp [hstk] at hst
    refine ⟨?_, ?_⟩
    · intro hno_inst
      rcases hout_from with ⟨c', hmf⟩ | ⟨⟨mk, mI, iI, sl, hm⟩, _⟩
      · simp [keyOf, hmf]
      · exact absurd hm (hno_inst mk mI iI sl)
    · intro hne_key hvalid1
      obtain ⟨_, k2, c2, hk2, _, _, hopen2⟩ := hvalid1
      have hkeq : k2 = oldKey := hopen2.symm.trans hopen0
      subst hkeq
      rcases hout_from with ⟨c', hmf⟩ | ⟨_, hno_acct⟩
      · rw [hmf] at hk2
        cases hk2
        exact hne_key rfl
      · exact hno_acct k2 c2 hk2

/-- Helper characterizing how *any* `applyTx` can evolve an existing entry at `addr`:
- If `addr` is `.contract`, `s'.map.get addr` remains `.contract` (`keyOf s' addr = none`);
- If `addr` is `.account k c`:
  - if `tx.fromAddr ≠ addr`, either `keyOf s' addr = some k` or `s'.map.get addr` becomes `.contract`;
  - if `tx.fromAddr = addr`, either `keyOf s' addr = some tx.nextKey` or `s'.map.get addr` becomes `.contract`. -/
theorem applyTx_key_evolution {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {tx : Tx} (hinv : LedgerInv s)
    (hap : applyTx rt start level height s tx = some s') (addr : Hash) :
    ((∃ c m st, s.map.get addr = some (.contract c m st)) →
      ∃ c' m' st', s'.map.get addr = some (.contract c' m' st')) ∧
    (∀ k c, s.map.get addr = some (.account k c) →
      (tx.fromAddr ≠ addr →
        (∃ c', s'.map.get addr = some (.account k c')) ∨
        (∃ c' m' st', s'.map.get addr = some (.contract c' m' st'))) ∧
      (tx.fromAddr = addr →
        (∃ c', s'.map.get addr = some (.account tx.nextKey c')) ∨
        (∃ c' m' st', s'.map.get addr = some (.contract c' m' st')))) := by
  unfold applyTx at hap
  obtain ⟨out, hd, rfl⟩ := Option.map_eq_some_iff.mp hap
  refine ⟨?_, ?_⟩
  · rintro ⟨c, m, st, hc⟩
    obtain ⟨c', st', hcm, _, _, _⟩ := contractCustody hinv hd hc
    exact ⟨c', m, st', hcm⟩
  · intro k c ha
    unfold applyTxDetailed at hd
    cases hp : payAndRotate start level s.map tx with
    | none => simp [hp, bind, Option.bind] at hd
    | some paidMap =>
      obtain ⟨_, k1, c1, hk1, _, hpm_eq⟩ :=
        (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
      obtain ⟨hcan_p, hnb_p, _⟩ := payAndRotate_inv_and_coin hinv hp
      simp only [hp, bind, Option.bind] at hd
      refine ⟨?_, ?_⟩
      · intro hne
        have ha_paid : paidMap.get addr = some (.account k c) := by
          rw [hpm_eq, State.Trie.get_insert_ne s.map _ (Ne.symm hne), ha]
        cases he : execStep2 rt height paidMap s.book tx with
        | none =>
          simp only [he, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨c, ha_paid⟩
        | some res =>
          rcases res with ⟨s2, wL, cC, tr⟩
          simp only [he, Option.some.injEq] at hd
          subst hd
          obtain ⟨stDone, hmap, _, _, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
          dsimp only; rw [hmap]
          rcases hd_inv.acctSafe addr k c (Ne.symm hne) ha_paid with ⟨c', hma, _⟩ | ⟨_, hcs⟩
          · exact .inl ⟨c', hma⟩
          · rcases hcs with hc0 | hst
            · exact .inr hc0
            · simp [hstk] at hst
      · rintro rfl
        have hp_from : paidMap.get tx.fromAddr = some (.account tx.nextKey (c1 - tx.fees)) := by
          rw [hpm_eq, State.Trie.get_insert_same]
        cases he : execStep2 rt height paidMap s.book tx with
        | none =>
          simp only [he, Option.some.injEq] at hd
          subst hd
          exact .inl ⟨c1 - tx.fees, hp_from⟩
        | some res =>
          rcases res with ⟨s2, wL, cC, tr⟩
          simp only [he, Option.some.injEq] at hd
          subst hd
          obtain ⟨stDone, hmap, _, _, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
          dsimp only; rw [hmap]
          rcases hd_inv.fromSafe tx.nextKey (c1 - tx.fees) hp_from with ⟨c', hmf⟩ | ⟨_, hcs⟩
          · exact .inl ⟨c', hmf⟩
          · rcases hcs with hc0 | hst
            · exact .inr hc0
            · simp [hstk] at hst

/-- A multi-step sequence of applied transactions where every transaction chooses a `nextKey`
fresh with respect to keys previously held by `tx.fromAddr`. -/
inductive FreshKeyTxTrace (rt : VmRuntime) (start level : UInt64) :
    LedgerState → (Hash → List Hash) → LedgerState → List Tx → Prop where
  | nil (s : LedgerState) (seen : Hash → List Hash) :
      FreshKeyTxTrace rt start level s seen s []
  | step {s0 s1 s2 : LedgerState} {seen : Hash → List Hash}
      {h : Nat} {tx : Tx} {rest : List Tx} {curKey : Hash} {curCoin : UInt64} :
      s0.map.get tx.fromAddr = some (.account curKey curCoin) →
      tx.nextKey ≠ curKey →
      tx.nextKey ∉ seen tx.fromAddr →
      applyTx rt start level h s0 tx = some s1 →
      FreshKeyTxTrace rt start level s1
        (fun a => if a = tx.fromAddr then curKey :: seen a else seen a) s2 rest →
      FreshKeyTxTrace rt start level s0 seen s2 (tx :: rest)

private theorem key_absent_persists {rt : VmRuntime} {start level : UInt64}
    {s1 s2 : LedgerState} {seen : Hash → List Hash} {txs : List Tx}
    (htr : FreshKeyTxTrace rt start level s1 seen s2 txs)
    (hinv1 : LedgerInv s1)
    (addr bannedKey : Hash)
    (hbanned_in_seen : bannedKey ∈ seen addr)
    (hcur : (∃ k c, s1.map.get addr = some (.account k c) ∧ k ≠ bannedKey) ∨
            (∃ c m st, s1.map.get addr = some (.contract c m st))) :
    (∀ tx ∈ txs, ¬ (tx.fromAddr = addr ∧
      Crypto.openKeySha3 tx.sign (txDigest start level tx) = bannedKey)) ∧
    ¬ (∃ c, s2.map.get addr = some (.account bannedKey c)) := by
  induction htr generalizing addr bannedKey with
  | nil s seen =>
    refine ⟨by simp, ?_⟩
    rintro ⟨c, ha⟩
    rcases hcur with ⟨k, c0, hk, hne⟩ | ⟨c0, m0, st0, hc0⟩
    · rw [hk] at ha
      injection ha with ha'
      injection ha' with hkeq _
      exact hne hkeq
    · rw [hc0] at ha; cases ha
  | @step s0 sMid sEnd seen0 h tx0 rest curKey curCoin hfrom0 hne0 hnot_seen0 hap0 hrest ih =>
    have hinvMid := applyTx_preserves_inv hinv1 hap0
    have hvalid0 : TxValid start level s0.map tx0 :=
      (valid_iff_applyTx_isSome rt start level h s0 tx0).mpr (Option.isSome_iff_exists.mpr ⟨sMid, hap0⟩)
    obtain ⟨_, k0, c0, hk0, _, _, hopen0⟩ := hvalid0
    rw [hfrom0] at hk0
    cases hk0
    have hnot_head : ¬ (tx0.fromAddr = addr ∧
        Crypto.openKeySha3 tx0.sign (txDigest start level tx0) = bannedKey) := by
      rintro ⟨rfl, hopen_eq⟩
      have hcur_eq : curKey = bannedKey := hopen0.symm.trans hopen_eq
      subst hcur_eq
      rcases hcur with ⟨k, c, hk, hne⟩ | ⟨c, m, st, hc⟩
      · rw [hfrom0] at hk
        cases hk
        exact hne rfl
      · rw [hfrom0] at hc; cases hc
    have hbanned_next :
        bannedKey ∈ (if addr = tx0.fromAddr then curKey :: seen0 addr else seen0 addr) := by
      split
      · exact List.mem_cons_of_mem _ hbanned_in_seen
      · exact hbanned_in_seen
    obtain ⟨hevol_cont, hevol_acct⟩ := applyTx_key_evolution hinv1 hap0 addr
    have hcur_mid :
        (∃ k c, sMid.map.get addr = some (.account k c) ∧ k ≠ bannedKey) ∨
        (∃ c m st, sMid.map.get addr = some (.contract c m st)) := by
      rcases hcur with ⟨k, c, hk, hne⟩ | hcont
      · by_cases hfa : tx0.fromAddr = addr
        · subst hfa
          rcases (hevol_acct k c hk).2 rfl with ⟨c', ha'⟩ | hcont'
          · refine .inl ⟨tx0.nextKey, c', ha', ?_⟩
            intro hnx
            exact hnot_seen0 (hnx ▸ hbanned_in_seen)
          · exact .inr hcont'
        · rcases (hevol_acct k c hk).1 hfa with ⟨c', ha'⟩ | hcont'
          · exact .inl ⟨k, c', ha', hne⟩
          · exact .inr hcont'
      · exact .inr (hevol_cont hcont)
    obtain ⟨hrest_no, hend_no⟩ := ih hinvMid addr bannedKey hbanned_next hcur_mid
    refine ⟨?_, hend_no⟩
    intro tx hm
    rcases List.mem_cons.mp hm with rfl | hmr
    · exact hnot_head
    · exact hrest_no tx hmr

/-- **Theorem 6a (`nonceFree_replayFreedom`)**:
Along any multi-step transaction trace `FreshKeyTxTrace` starting from any `LedgerInv` state `s0`
where every transaction rotates its `fromAddr` to a fresh `nextKey`:
1. Every executed transaction list `txs` is strictly duplicate-free (`txs.Nodup`);
2. No executed transaction is `TxValid` again in the terminal state `sFinal`! -/
theorem nonceFree_replayFreedom {rt : VmRuntime} {start level : UInt64}
    {s0 sFinal : LedgerState} {seen : Hash → List Hash} {txs : List Tx}
    (hinv0 : LedgerInv s0)
    (htr : FreshKeyTxTrace rt start level s0 seen sFinal txs) :
    txs.Nodup ∧ ∀ tx ∈ txs, ¬ TxValid start level sFinal.map tx := by
  induction htr with
  | nil =>
    exact ⟨List.nodup_nil, by simp⟩
  | @step sA sB sC seen0 h tx0 rest curKey curCoin hfrom0 hne0 hnot_seen0 hap0 hrest ih =>
    have hinvB := applyTx_preserves_inv hinv0 hap0
    obtain ⟨hnodup_rest, hnot_valid_rest⟩ := ih hinvB
    have hvalid0 : TxValid start level sA.map tx0 :=
      (valid_iff_applyTx_isSome rt start level h sA tx0).mpr (Option.isSome_iff_exists.mpr ⟨sB, hap0⟩)
    obtain ⟨_, k0, c0, hk0, _, _, hopen0⟩ := hvalid0
    rw [hfrom0] at hk0
    cases hk0
    obtain ⟨_, hevol_acct⟩ := applyTx_key_evolution hinv0 hap0 tx0.fromAddr
    have hcurB :
        (∃ k c, sB.map.get tx0.fromAddr = some (.account k c) ∧ k ≠ curKey) ∨
        (∃ c m st, sB.map.get tx0.fromAddr = some (.contract c m st)) := by
      rcases (hevol_acct curKey curCoin hfrom0).2 rfl with ⟨c', ha'⟩ | hcont'
      · exact .inl ⟨tx0.nextKey, c', ha', hne0⟩
      · exact .inr hcont'
    have hseen_in :
        curKey ∈ (if tx0.fromAddr = tx0.fromAddr then curKey :: seen0 tx0.fromAddr else seen0 tx0.fromAddr) := by
      simp
    obtain ⟨hno_match_rest, hno_acct_end⟩ :=
      key_absent_persists hrest hinvB tx0.fromAddr curKey hseen_in hcurB
    have htx0_not_in_rest : tx0 ∉ rest := by
      intro hmem
      exact hno_match_rest tx0 hmem ⟨rfl, hopen0⟩
    have htx0_not_valid_end : ¬ TxValid start level sC.map tx0 := by
      rintro ⟨_, kEnd, cEnd, hkEnd, _, _, hopenEnd⟩
      have hk_same : kEnd = curKey := hopenEnd.symm.trans hopen0
      subst hk_same
      exact hno_acct_end ⟨cEnd, hkEnd⟩
    refine ⟨List.nodup_cons.mpr ⟨htx0_not_in_rest, hnodup_rest⟩, ?_⟩
    intro tx hm
    rcases List.mem_cons.mp hm with rfl | hmr
    · exact htx0_not_valid_end
    · exact hnot_valid_rest tx hmr

/-! ## §7. Existential Bounded-Size, Bounded-Work Account Liveness (`neverStranded`) -/

private theorem nearWalk_le_of_sub {V : Type} [State.ValHash V] (addr : Hash) :
    ∀ {d : Nat} {t : State.Trie V},
      State.Trie.SubtreeCanonical d t → (t.nearWalk addr).2 ≤ 256 - d
  | _, .empty, hsub => nomatch hsub
  | _, .leaf _ _ _, _ => by simp [State.Trie.nearWalk]
  | d, .node _ b _ l r, ⟨hdb, hb256, _, _, hl, hr, _, _⟩ => by
    unfold State.Trie.nearWalk
    cases addr.bit b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := nearWalk_le_of_sub addr hl
      omega
    · simp only [↓reduceIte]
      have ih := nearWalk_le_of_sub addr hr
      omega

theorem walkNodes_le_256 {V : Type} [State.ValHash V] {t : State.Trie V}
    (hc : State.Trie.Canonical t) (addr : Hash) : t.walkNodes addr ≤ 256 := by
  rcases hc with rfl | hsub
  · simp [State.Trie.walkNodes, State.Trie.nearWalk]
  · exact nearWalk_le_of_sub addr hsub

private theorem walkSetNodes_le_of_sub {V : Type} [State.ValHash V] (split : Nat) (addr : Hash) :
    ∀ {d : Nat} {t : State.Trie V},
      State.Trie.SubtreeCanonical d t → t.walkSetNodes split addr ≤ 256 - d
  | _, .empty, hsub => nomatch hsub
  | _, .leaf _ _ _, _ => by simp [State.Trie.walkSetNodes]
  | d, .node _ b _ l r, ⟨hdb, hb256, _, _, hl, hr, _, _⟩ => by
    unfold State.Trie.walkSetNodes
    split
    · cases addr.bit b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := walkSetNodes_le_of_sub split addr hl
        omega
      · simp only [↓reduceIte]
        have ih := walkSetNodes_le_of_sub split addr hr
        omega
    · omega

theorem writeWalkNodes_le_512 {V : Type} [State.ValHash V] {t : State.Trie V}
    (hc : State.Trie.Canonical t) (addr : Hash) : t.writeWalkNodes addr ≤ 512 := by
  unfold State.Trie.writeWalkNodes
  have hw1 : (t.nearWalk addr).2 ≤ 256 := walkNodes_le_256 hc addr
  cases hnw : t.nearWalk addr with
  | mk near? met1 =>
    have hm1 : met1 ≤ 256 := by simpa [hnw] using hw1
    cases near? with
    | none => exact Nat.le_trans hm1 (by decide)
    | some atAddr =>
      dsimp only
      rcases hc with rfl | hsub
      · simp [State.Trie.walkSetNodes] at hm1 ⊢; omega
      · have hw2 := walkSetNodes_le_of_sub ((State.Trie.diverge addr atAddr 0 256).getD 256) addr hsub
        omega

private theorem entryBodyNewCells_nil_le (addr : Hash) (e : State.Entry) :
    entryBodyNewCells [] addr e ≤ 4 := by
  cases e <;> simp [entryBodyNewCells, lookupFreshStat?]

private theorem dirtyGo_nil {V : Type} (f : Hash → V → Nat) :
    ∀ (t : State.Trie V), State.Trie.dirtyBatchCells.go f t [] = 0
  | .empty => rfl
  | .leaf _ _ _ => by simp [State.Trie.dirtyBatchCells.go]
  | .node _ _ _ _ _ => by simp [State.Trie.dirtyBatchCells.go]

private theorem dirtyGo_singleton_le {V : Type} [State.ValHash V] (f : Hash → V → Nat)
    (hf : ∀ a v, f a v ≤ 4) (x : Hash) :
    ∀ {d : Nat} {t : State.Trie V},
      State.Trie.SubtreeCanonical d t →
      State.Trie.dirtyBatchCells.go f t [x] ≤ 2 * (256 - d) + 8
  | _, .empty, hsub => nomatch hsub
  | d, .leaf _ addr val, _ => by
    simp only [State.Trie.dirtyBatchCells.go]
    have h4 := hf addr val
    split <;> omega
  | d, .node _ b _ l r, ⟨hdb, hb256, _, _, hl, hr, _, _⟩ => by
    unfold State.Trie.dirtyBatchCells.go
    cases hxb : x.bit b
    · simp only [List.filter, hxb, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.isEmpty_cons, Bool.false_and]
      rw [dirtyGo_nil f r]
      have ihl := dirtyGo_singleton_le f hf x hl
      omega
    · simp only [List.filter, hxb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, List.isEmpty_cons, Bool.true_and]
      rw [dirtyGo_nil f l]
      have ihr := dirtyGo_singleton_le f hf x hr
      omega

private theorem dirtyGo_cons_le {V : Type} (f : Hash → V → Nat) (x : Hash) :
    ∀ (t : State.Trie V) (ds : List Hash),
      State.Trie.dirtyBatchCells.go f t (x :: ds) ≤
        State.Trie.dirtyBatchCells.go f t [x] + State.Trie.dirtyBatchCells.go f t ds
  | .empty, _ => Nat.le_refl 0
  | .leaf _ addr val, ds => by
    simp only [State.Trie.dirtyBatchCells.go, List.mem_cons]
    by_cases hx : addr = x
    · simp [hx]
    · simp [hx]
  | .node _ b _ l r, ds => by
    unfold State.Trie.dirtyBatchCells.go
    let dl := ds.filter fun a => !a.bit b
    let dr := ds.filter fun a => a.bit b
    cases hxb : x.bit b
    · simp only [List.filter, hxb, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.isEmpty_cons, Bool.false_and]
      rw [dirtyGo_nil f r]
      have ihl := dirtyGo_cons_le f x l dl
      by_cases hemp : (dl.isEmpty && dr.isEmpty) = true
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        obtain ⟨hdl0, hdr0⟩ := hemp
        change 2 + State.Trie.dirtyBatchCells.go f l (x :: dl) +
            State.Trie.dirtyBatchCells.go f r dr ≤
          2 + State.Trie.dirtyBatchCells.go f l [x] + 0 +
          (if dl.isEmpty && dr.isEmpty then 0
           else 2 + State.Trie.dirtyBatchCells.go f l dl + State.Trie.dirtyBatchCells.go f r dr)
        rw [hdl0, hdr0, dirtyGo_nil f r]
        simp
      · change 2 + State.Trie.dirtyBatchCells.go f l (x :: dl) +
            State.Trie.dirtyBatchCells.go f r dr ≤
          2 + State.Trie.dirtyBatchCells.go f l [x] + 0 +
          (if dl.isEmpty && dr.isEmpty then 0
           else 2 + State.Trie.dirtyBatchCells.go f l dl + State.Trie.dirtyBatchCells.go f r dr)
        simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [List.filter, hxb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_nil, List.isEmpty_cons, Bool.and_false]
      rw [dirtyGo_nil f l]
      have ihr := dirtyGo_cons_le f x r dr
      by_cases hemp : (dl.isEmpty && dr.isEmpty) = true
      · simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
        obtain ⟨hdl0, hdr0⟩ := hemp
        change 2 + State.Trie.dirtyBatchCells.go f l dl +
            State.Trie.dirtyBatchCells.go f r (x :: dr) ≤
          2 + 0 + State.Trie.dirtyBatchCells.go f r [x] +
          (if dl.isEmpty && dr.isEmpty then 0
           else 2 + State.Trie.dirtyBatchCells.go f l dl + State.Trie.dirtyBatchCells.go f r dr)
        rw [hdl0, hdr0, dirtyGo_nil f l]
        simp
      · change 2 + State.Trie.dirtyBatchCells.go f l dl +
            State.Trie.dirtyBatchCells.go f r (x :: dr) ≤
          2 + 0 + State.Trie.dirtyBatchCells.go f r [x] +
          (if dl.isEmpty && dr.isEmpty then 0
           else 2 + State.Trie.dirtyBatchCells.go f l dl + State.Trie.dirtyBatchCells.go f r dr)
        simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        omega

private theorem dirtyGo_list_le {V : Type} [State.ValHash V] (f : Hash → V → Nat)
    (hf : ∀ a v, f a v ≤ 4) {t : State.Trie V} (hc : State.Trie.Canonical t) :
    ∀ (ds : List Hash), State.Trie.dirtyBatchCells.go f t ds ≤ 520 * ds.length
  | [] => by simp [dirtyGo_nil]
  | x :: rest => by
    have hcons := dirtyGo_cons_le f x t rest
    have hx : State.Trie.dirtyBatchCells.go f t [x] ≤ 520 := by
      rcases hc with rfl | hsub
      · simp [State.Trie.dirtyBatchCells.go]
      · simpa using dirtyGo_singleton_le f hf x hsub
    have ih := dirtyGo_list_le f hf hc rest
    simp only [List.length_cons, Nat.mul_succ]
    omega

private theorem eraseDups_two_len_le (a b : Hash) :
    ([a, b].eraseDups).length ≤ 2 := by
  simp only [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop,
    List.any_nil, List.any_cons, Bool.or_false]
  split <;> simp

private theorem dirtyBatchCells_two_le {t : State.Trie State.Entry}
    (hc : State.Trie.Canonical t) (a b : Hash) :
    State.Trie.dirtyBatchCells (entryBodyNewCells []) t [a, b] ≤ 1040 := by
  unfold State.Trie.dirtyBatchCells
  dsimp only
  have h1 := dirtyGo_list_le (entryBodyNewCells []) entryBodyNewCells_nil_le hc ([a, b].eraseDups)
  have h2 := eraseDups_two_len_le a b
  omega

private theorem stateCells_insert_account_same {t : State.Trie State.Entry}
    (hc : State.Trie.Canonical t) {addr kOld kNew : Hash} {cOld cNew : UInt64}
    (hget : t.get addr = some (.account kOld cOld)) :
    State.stateCells (t.insert addr (.account kNew cNew)) = State.stateCells t := by
  have hent := entries_insert hc addr (.account kNew cNew)
  rw [hget] at hent
  dsimp only at hent
  have hent_eq : (t.insert addr (.account kNew cNew)).entries = t.entries := by omega
  have hsum := State.Trie.sumBy_insert (fun e : State.Entry => 4 + e.bodyCells) hc addr
    (.account kNew cNew)
  rw [hget] at hsum
  dsimp only at hsum
  have hbOld : (State.Entry.account kOld cOld).bodyCells = 4 := rfl
  have hbNew : (State.Entry.account kNew cNew).bodyCells = 4 := rfl
  rw [hbOld, hbNew] at hsum
  have hsum_eq : (t.insert addr (.account kNew cNew)).sumBy (fun e => 4 + e.bodyCells) =
      t.sumBy (fun e => 4 + e.bodyCells) := Nat.add_right_cancel hsum
  unfold State.stateCells
  rw [hent_eq, hsum_eq]

private theorem stateCells_insert_account_none {t : State.Trie State.Entry}
    (hc : State.Trie.Canonical t) (hnonempty : 1 ≤ t.entries)
    {addr kNew : Hash} {cNew : UInt64} (hget : t.get addr = none) :
    State.stateCells (t.insert addr (.account kNew cNew)) = State.stateCells t + 10 := by
  have hent := entries_insert hc addr (.account kNew cNew)
  rw [hget] at hent
  dsimp only at hent
  have hent_eq : (t.insert addr (.account kNew cNew)).entries = t.entries + 1 := by omega
  have hsum := State.Trie.sumBy_insert (fun e : State.Entry => 4 + e.bodyCells) hc addr
    (.account kNew cNew)
  rw [hget] at hsum
  dsimp only at hsum
  have hbNew : (State.Entry.account kNew cNew).bodyCells = 4 := rfl
  rw [hbNew] at hsum
  have hsum_eq : (t.insert addr (.account kNew cNew)).sumBy (fun e => 4 + e.bodyCells) =
      t.sumBy (fun e => 4 + e.bodyCells) + 8 := by omega
  have hne0 : t.entries ≠ 0 := by omega
  have hne1 : t.entries + 1 ≠ 0 := by omega
  unfold State.stateCells
  rw [hent_eq, hsum_eq]
  simp only [hne0, hne1, ↓reduceIte]
  omega

private theorem bytesUpToZero_go_size (b : ByteArray) :
    ∀ (i : Nat) (acc : ByteArray),
      acc.size + (b.size - i) ≤ b.size →
      (State.bytesUpToZero.go b i acc).size ≤ b.size := by
  intro i acc hinv
  unfold State.bytesUpToZero.go
  split
  · rename_i hi
    dsimp only
    split
    · omega
    · apply bytesUpToZero_go_size b (i + 1) (acc.push b[i])
      rw [ByteArray.size_push]
      omega
  · omega
termination_by i _ => b.size - i

private theorem bytesUpToZero_size_le (b : ByteArray) :
    (State.bytesUpToZero b).size ≤ b.size := by
  have he : ByteArray.empty.size = 0 := rfl
  exact bytesUpToZero_go_size b 0 ByteArray.empty (by omega)

private theorem reachEntries_nil (b : State.Book) :
    b.reachEntries [] [] = (0, []) := by
  unfold State.Book.reachEntries
  simp only [List.filterMap_nil, List.length_nil]
  generalize b.files.size * (b.entries.size + 1) + 0 + 1 = K
  cases K <;> rfl

/-- Specification that `rt : VmRuntime` executes `transferBody` (`≤ 256` bytes) as a standard
two-step pure transfer:
1. On initial state `-$` (`bodyInitStatePVal`), emits an `IoActn` decoding to
   `Exec(Send(recipient, sendAmt, []), +$)` (`afterSendStatPVal`) spending `≤ 32` VM work;
2. On continuation state `+$` (`afterSendStatPVal`), emits an `IoActn` decoding to
   `Done(+$, [])` spending `≤ 32` VM work. -/
def afterSendStatPVal : State.PVal :=
  .inj (.fresh 0) true .one

structure SupportsTransferBody (rt : VmRuntime) (transferBody : ByteArray)
    (recipient : Hash) (sendAmt : UInt64) : Prop where
  body_short : transferBody.size ≤ 256
  body_loads : ∀ b, b.HasGenesis → rt.checkTxBody b (State.bytesUpToZero transferBody) = some []
  step_send  : ∀ b, b.HasGenesis → ∀ fromA h w far, 64 ≤ w →
    let (arg, farIn) := allocMainCallArg bodyInitStatePVal fromA 0 h emptyDataPVal far
    ∃ pvOut w' far', w - 64 ≤ w' ∧ w' ≤ w ∧ far'.coldLeft = far.coldLeft ∧
      decodeIoActn? pvOut = some (.exec (.send recipient sendAmt []) afterSendStatPVal) ∧
      rt.runTxBody b transferBody arg w farIn = some (pvOut, w', far')
  step_done  : ∀ b, b.HasGenesis → ∀ fromA h w far, 64 ≤ w →
    let (arg, farIn) := allocMainCallArg afterSendStatPVal fromA 0 h emptyDataPVal far
    ∃ pvOut w' far', w - 64 ≤ w' ∧ w' ≤ w ∧ far'.coldLeft = far.coldLeft ∧
      decodeIoActn? pvOut = some (.done afterSendStatPVal []) ∧
      rt.runTxBody b transferBody arg w farIn = some (pvOut, w', far')

/-- Concrete witness `VmRuntime` supporting `SupportsTransferBody` for any `(recipient, sendAmt)`,
confirming the interface hypothesis is constructively inhabited (`0` vacuity). -/
def standardTransferRuntime (recipient : Hash) (sendAmt : UInt64) : VmRuntime where
  checkTxBody := fun _ _ => some []
  loadDefn := fun _ _ => none
  runTxBody := fun _ _ arg w far =>
    if 16 ≤ w then
      match arg with
      | .tup _ (.inj _ false .one) _ =>
        some (encodeIoPVal (.exec (.send recipient sendAmt []) afterSendStatPVal), w - 16, far)
      | .tup _ (.inj _ true .one) _ =>
        some (encodeIoPVal (.done afterSendStatPVal []), w - 16, far)
      | _ => none
    else none
  runContract := fun _ _ _ _ _ => none
  runTxBody_work_le := by
    intro b body arg w far pv w' far' h
    split at h
    · cases arg with
      | tup _ st _ =>
        cases st with
        | inj _ side inner =>
          cases inner with
          | one =>
            cases side <;>
              simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
              (obtain ⟨_, rfl, rfl⟩ := h; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩)
          | _ =>
            cases side <;> cases h
        | _ => cases h
      | _ => cases h
    · cases h
  runContract_work_le := by intro _ _ _ _ _ _ _ _ h; cases h

theorem standardTransferRuntime_supports (recipient : Hash) (sendAmt : UInt64) :
    SupportsTransferBody (standardTransferRuntime recipient sendAmt) ByteArray.empty
      recipient sendAmt where
  body_short := by decide
  body_loads := fun _ _ => rfl
  step_send := fun _ _ fromA h w far hw =>
    ⟨encodeIoPVal (.exec (.send recipient sendAmt []) afterSendStatPVal), w - 16,
      (allocMainCallArg bodyInitStatePVal fromA 0 h emptyDataPVal far).2,
      by omega, Nat.sub_le _ _, rfl, decodeIoActn?_encodeIoPVal _,
      by have hw16 : 16 ≤ w := by omega
         simp [standardTransferRuntime, hw16, allocMainCallArg, bodyInitStatePVal]⟩
  step_done := fun _ _ fromA h w far hw =>
    ⟨encodeIoPVal (.done afterSendStatPVal []), w - 16,
      (allocMainCallArg afterSendStatPVal fromA 0 h emptyDataPVal far).2,
      by omega, Nat.sub_le _ _, rfl, decodeIoActn?_encodeIoPVal _,
      by have hw16 : 16 ≤ w := by omega
         simp [standardTransferRuntime, hw16, allocMainCallArg, afterSendStatPVal]⟩

/-- Unsigned transfer template used for salt grinding (`txDigest` does not read `sign`). -/
def mkUnsignedTransferTx (fromAddr nextKey : Hash) (fees : UInt64)
    (transferBody : ByteArray) (salt : UInt64) : Tx where
  fromAddr := fromAddr
  nextKey  := nextKey
  fees     := fees
  work     := 1048576 -- `2^20 ≤ 2^28 = blockWorkMax`
  size     := UInt64.ofNat (txEmptyBytes + transferBody.size + 14 * cellBytes)
  salt     := salt
  body     := transferBody
  sign     := default

theorem txDigest_sign_irrel (start level : UInt64) (tx : Tx) (sig' : Crypto.Signature) :
    txDigest start level { tx with sign := sig' } = txDigest start level tx := rfl

/-- **Theorem 6b (`neverStranded` — Existential Block-Admissible Key Rotation & Coin Transfer)**:
For *every* `LedgerInv` state `s` with `sumCoin s < UInt64.size` (hence every reachable chain state
by `chainIssuanceBound`), * regardless of how many contracts or cells exist elsewhere on chain*,
for any account `s.map.get fromAddr = some (.account (Crypto.pubkeySha3 secret) coin)`, any
`fees ≤ coin`, any `sendAmt ≤ coin - fees`, any non-contract `recipient ≠ fromAddr`, any `nextKey`,
and any salt achieving `(txDigest ...).byteSum = 4080`, there exists a valid, block-admissible
transaction `tx` (`tx.work ≤ 2^28`, `tx.size ≤ 2^14` with just `14` cells of headroom) whose body
succeeds (`out.bodyOk = true`), rotates `fromAddr`'s key to `nextKey`, and transfers `sendAmt` to
`recipient`! -/
theorem neverStranded {rt : VmRuntime} {start level : UInt64} (height : Nat)
    {s : LedgerState} (hinv : LedgerInv s) (hbook : s.book.HasGenesis)
    (hsupply : sumCoin s < UInt64.size)
    {fromAddr : Hash} {secret : Hash} {coin : UInt64}
    (hfrom : s.map.get fromAddr = some (.account (Crypto.pubkeySha3 secret) coin))
    {fees sendAmt : UInt64} (hfees : fees ≤ coin) (hamt : sendAmt ≤ coin - fees)
    {recipient : Hash} (hne : recipient ≠ fromAddr)
    (hrec_kind : s.map.get recipient = none ∨ ∃ rk rc, s.map.get recipient = some (.account rk rc))
    (nextKey : Hash)
    {transferBody : ByteArray}
    (hbody : SupportsTransferBody rt transferBody recipient sendAmt)
    {salt : UInt64}
    (hsalt : (txDigest start level
      (mkUnsignedTransferTx fromAddr nextKey fees transferBody salt)).byteSum = Crypto.signSum) :
    ∃ (tx : Tx) (out : TxOutcome),
      tx.fromAddr = fromAddr ∧
      tx.nextKey = nextKey ∧
      tx.fees = fees ∧
      tx.work.toNat ≤ blockWorkMax ∧
      tx.size.toNat ≤ blockSizeMax ∧
      TxValid start level s.map tx ∧
      applyTxDetailed rt start level height s tx = some out ∧
      out.bodyOk = true ∧
      keyOf out.state fromAddr = some nextKey ∧
      coinOf out.state fromAddr = coin.toNat - fees.toNat - sendAmt.toNat ∧
      coinOf out.state recipient = coinOf s recipient + sendAmt.toNat := by
  let uTx := mkUnsignedTransferTx fromAddr nextKey fees transferBody salt
  let sig := Crypto.signSha3 secret (txDigest start level uTx)
  let tx : Tx := { uTx with sign := sig }
  have hbody_le : transferBody.size ≤ 256 := hbody.body_short
  have hsz_lt_u64 : txEmptyBytes + transferBody.size + 14 * cellBytes < UInt64.size := by
    have : txEmptyBytes = 1128 := rfl
    have : cellBytes = 16 := rfl
    have : 1128 + 256 + 14 * 16 < UInt64.size := by decide
    omega
  have htx_size_nat : tx.size.toNat = txEmptyBytes + transferBody.size + 14 * cellBytes :=
    UInt64.toNat_ofNat_of_lt hsz_lt_u64
  have htx_work_nat : tx.work.toNat = 1048576 := rfl
  have htx_work_le : tx.work.toNat ≤ blockWorkMax := by
    rw [htx_work_nat]; decide
  have htx_size_le : tx.size.toNat ≤ blockSizeMax := by
    rw [htx_size_nat]
    have : txEmptyBytes = 1128 := rfl
    have : cellBytes = 16 := rfl
    have : blockSizeMax = 16384 := rfl
    omega
  have htx_bytes_le : tx.byteSize ≤ tx.size.toNat := by
    rw [htx_size_nat]; unfold Tx.byteSize
    have : tx.body = transferBody := rfl
    rw [this]; omega
  have hdig_eq : txDigest start level tx = txDigest start level uTx :=
    txDigest_sign_irrel start level uTx sig
  have hver : Crypto.verifiesDigest Crypto.sha3_256 (Crypto.pubkeySha3 secret)
      (txDigest start level tx) tx.sign := by
    rw [hdig_eq]
    exact Crypto.verifies_sign Crypto.sha3_256 secret (txPreimage start level uTx) hsalt
  have hvalid : TxValid start level s.map tx :=
    ⟨htx_bytes_le, Crypto.pubkeySha3 secret, coin, hfrom, hfees, hver⟩
  let paidMap := s.map.insert fromAddr (.account nextKey (coin - fees))
  have hp : payAndRotate start level s.map tx = some paidMap :=
    (payAndRotate_eq_some_iff start level s.map tx paidMap).mpr
      ⟨hvalid, Crypto.pubkeySha3 secret, coin, hfrom, hfees, rfl⟩
  have hcan_p : State.Trie.Canonical paidMap := hinv.canonical.insert _ _
  have hp_from : paidMap.get fromAddr = some (.account nextKey (coin - fees)) :=
    State.Trie.get_insert_same _ _ _
  have hent_p_pos : 1 ≤ paidMap.entries := by
    rw [entries_eq_sumBy_one]
    have hg := get_le_sumBy (fun _ => 1) paidMap fromAddr
    rw [hp_from] at hg
    exact hg
  have hp_rec : paidMap.get recipient = s.map.get recipient :=
    State.Trie.get_insert_ne s.map _ hne
  -- Step-2 trace evaluation
  have hsrc_le : (State.bytesUpToZero tx.body).size ≤ txBodyMax := by
    have h1 := bytesUpToZero_size_le transferBody
    have : txBodyMax = 65535 := rfl
    have : tx.body = transferBody := rfl
    rw [this]; omega
  have hchk : rt.checkTxBody s.book (State.bytesUpToZero tx.body) = some [] :=
    hbody.body_loads s.book hbook
  have hreach0 : s.book.reachEntries [] [] = (0, []) := reachEntries_nil s.book
  let hU64 := UInt64.ofNat height
  let initSt : Step2State := {
    map        := paidMap
    book       := s.book
    work       := tx.work.toNat - 0
    far        := NanoBend.FarState.init tx.work.toNat
    metNodes   := 0
    codeCells  := 0
    reached    := []
    dirtyAddrs := []
    freshStats := []
    rootStat   := bodyInitStatePVal
    stack      := []
    trace      := []
  }
  -- Call 1
  have hw1_ge : 64 ≤ tx.work.toNat - 0 - (workCall + 0 * workNode) := by
    rw [htx_work_nat]; decide
  obtain ⟨pvSend, wAfter1, farAfter1, hwA1_lo, hwA1_hi, hcl1, hdec1_actn, hrun1⟩ :=
    hbody.step_send s.book hbook fromAddr hU64 (tx.work.toNat - 0 - (workCall + 0 * workNode)) initSt.far hw1_ge
  have hex_argmP1 : ∃ argmP : State.PVal,
      decodeIoStep? pvSend =
        some (.exec (.send recipient sendAmt [] argmP) afterSendStatPVal) := by
    have hmap := (decodeIoStep?_map_toIoActn pvSend).trans hdec1_actn
    obtain ⟨step1, hdec1_step, hstep1_to⟩ := Option.map_eq_some_iff.mp hmap
    cases step1 with
    | done _ _ _ => cases hstep1_to
    | exec actnP statP =>
      simp only [IoStepPVal.toIoActn, IoActn.exec.injEq] at hstep1_to
      obtain ⟨hactn_eq, rfl⟩ := hstep1_to
      cases actnP with
      | defn _ | inst _ _ _ _ _ | hash _ => cases hactn_eq
      | send a c xs argmP =>
        simp only [ActnPVal.toActn, Actn.send.injEq] at hactn_eq
        obtain ⟨rfl, rfl, rfl⟩ := hactn_eq
        exact ⟨argmP, hdec1_step⟩
  obtain ⟨argmP1, hdec1⟩ := hex_argmP1
  have hcall1 : callTopMain rt s.book tx hU64 initSt bodyInitStatePVal 0 emptyDataPVal =
      some (pvSend, { initSt with work := wAfter1, far := farAfter1, metNodes := 0 }) := by
    unfold callTopMain
    have hpay1 : workCall + initSt.metNodes * workNode ≤ initSt.work := by
      dsimp [initSt]; rw [htx_work_nat]; decide
    simp only [hpay1, ↓reduceIte]
    dsimp only [initSt]
    have htf : tx.fromAddr = fromAddr := rfl
    have htb : tx.body = transferBody := rfl
    rw [htf, htb]
    dsimp only [initSt, allocMainCallArg, allocHashFresh] at hrun1 ⊢
    rw [hrun1]
  have hwA1_val_lo : 1047488 ≤ wAfter1 := by
    rw [htx_work_nat] at hwA1_lo
    have : workCall = 1024 := rfl
    omega
  -- `stepSend` on `st0Saved`
  let st0 : Step2State := { initSt with work := wAfter1, far := farAfter1, metNodes := 0 }
  let st0Saved := setTopStat st0 afterSendStatPVal
  let map1 := paidMap.insert fromAddr (.account nextKey (coin - fees - sendAmt))
  have hcan_1 : State.Trie.Canonical map1 := hcan_p.insert _ _
  have hm1_cells : State.stateCells map1 = State.stateCells paidMap :=
    stateCells_insert_account_same hcan_p hp_from
  have hm1_from : map1.get fromAddr = some (.account nextKey (coin - fees - sendAmt)) :=
    State.Trie.get_insert_same _ _ _
  have hm1_ent_pos : 1 ≤ map1.entries := by
    rw [entries_eq_sumBy_one]
    have hg := get_le_sumBy (fun _ => 1) map1 fromAddr
    rw [hm1_from] at hg
    exact hg
  have hm1_rec : map1.get recipient = s.map.get recipient := by
    rw [State.Trie.get_insert_ne paidMap _ hne, hp_rec]
  have hmet_self_le : paidMap.walkNodes fromAddr + paidMap.writeWalkNodes fromAddr ≤ 768 := by
    have a1 := walkNodes_le_256 hcan_p fromAddr
    have a2 := writeWalkNodes_le_512 hcan_p fromAddr
    omega
  have hmet_recv_le : map1.walkNodes recipient + map1.writeWalkNodes recipient ≤ 768 := by
    have a1 := walkNodes_le_256 hcan_1 recipient
    have a2 := writeWalkNodes_le_512 hcan_1 recipient
    omega
  -- Unify the two non-contract cases (`none` vs `some (.account rk rc)`) into `(map2, hsend, ...)`
  have hex_map2 :
      ∃ (map2 : State.Trie State.Entry) (metTotal : Nat) (farSend : NanoBend.FarState),
        metTotal ≤ 1536 ∧
        farSend.coldLeft = farAfter1.coldLeft ∧
        State.Trie.Canonical map2 ∧
        State.stateCells map2 ≤ State.stateCells paidMap + 10 ∧
        map2.get fromAddr = some (.account nextKey (coin - fees - sendAmt)) ∧
        (match map2.get recipient with | some e => e.coinVal | none => 0) =
          coinOf s recipient + sendAmt.toNat ∧
        stepSend tx st0Saved recipient sendAmt argmP1 = some (.answer {
          map        := map2
          book       := s.book
          work       := wAfter1 - workSend
          far        := farSend
          metNodes   := metTotal
          codeCells  := 0
          reached    := []
          dirtyAddrs := [recipient, fromAddr]
          freshStats := []
          rootStat   := afterSendStatPVal
          stack      := []
          trace      := [.send fromAddr true recipient sendAmt false]
        }) := by
    have hws_le : workSend ≤ st0Saved.work := by
      have hw0 : st0Saved.work = wAfter1 := rfl
      rw [hw0]
      simp only [workSend]
      omega
    let farDeb := farAfter1.bump
      (State.statePutCells paidMap fromAddr (.account nextKey (coin - fees - sendAmt)))
    rcases hrec_kind with hrec_none | ⟨rk, rc, hrec_acct⟩
    · refine ⟨map1.insert recipient (.account recipient sendAmt),
        0 + (paidMap.walkNodes fromAddr + paidMap.writeWalkNodes fromAddr) +
          map1.walkNodes recipient + map1.writeWalkNodes recipient,
        farDeb.bump (State.statePutCells map1 recipient (.account recipient sendAmt)),
        by omega, rfl, hcan_1.insert _ _, ?_, ?_, ?_, ?_⟩
      · rw [stateCells_insert_account_none hcan_1 hm1_ent_pos (hm1_rec.trans hrec_none), hm1_cells]
        exact Nat.le_refl _
      · rw [State.Trie.get_insert_ne map1 _ hne.symm]
        exact State.Trie.get_insert_same _ _ _
      · rw [State.Trie.get_insert_same]
        simp [coinOf, hrec_none, State.Entry.coinVal]
      · unfold stepSend
        simp only [hws_le, ↓reduceIte]
        dsimp only [st0Saved, setTopStat, st0, initSt, currentSelf]
        have htf : tx.fromAddr = fromAddr := rfl
        simp only [htf, hp_from, hamt, ↓reduceIte]
        rw [show paidMap.insert fromAddr (.account nextKey (coin - fees - sendAmt)) = map1 from rfl]
        rw [hm1_rec, hrec_none]
        rfl
    · have hfit : rc.toNat + sendAmt.toNat < UInt64.size := by
        have htwo := two_get_le_sumBy State.Entry.coinVal s.map hne
        rw [hrec_acct, hfrom] at htwo
        simp only [State.Entry.coinVal] at htwo
        have hsub1 : (coin - fees).toNat = coin.toNat - fees.toNat :=
          UInt64.toNat_sub_of_le _ _ hfees
        have hamt_le : sendAmt.toNat ≤ (coin - fees).toNat := hamt
        unfold sumCoin at hsupply
        omega
      let newRecCoin := UInt64.ofNat (rc.toNat + sendAmt.toNat)
      refine ⟨map1.insert recipient (.account rk newRecCoin),
        0 + (paidMap.walkNodes fromAddr + paidMap.writeWalkNodes fromAddr) +
          map1.walkNodes recipient + map1.writeWalkNodes recipient,
        farDeb.bump (State.statePutCells map1 recipient (.account rk newRecCoin)),
        by omega, rfl, hcan_1.insert _ _, ?_, ?_, ?_, ?_⟩
      · rw [stateCells_insert_account_same hcan_1 (hm1_rec.trans hrec_acct), hm1_cells]
        omega
      · rw [State.Trie.get_insert_ne map1 _ hne.symm]
        exact State.Trie.get_insert_same _ _ _
      · rw [State.Trie.get_insert_same]
        dsimp only [State.Entry.coinVal, newRecCoin]
        rw [u64_toNat_ofNat_of_lt hfit]
        simp [coinOf, hrec_acct, State.Entry.coinVal]
      · unfold stepSend
        simp only [hws_le, ↓reduceIte]
        dsimp only [st0Saved, setTopStat, st0, initSt, currentSelf]
        have htf : tx.fromAddr = fromAddr := rfl
        simp only [htf, hp_from, hamt, ↓reduceIte]
        rw [show paidMap.insert fromAddr (.account nextKey (coin - fees - sendAmt)) = map1 from rfl]
        rw [hm1_rec, hrec_acct]
        simp only [hfit, ↓reduceIte]
        rfl
  obtain ⟨map2, metTotal, farSend, hmet_le, hclS, hcan_2, hcells_2, hm2_from, hm2_rec, hsend_eq⟩ := hex_map2
  -- Call 2 & Done
  let st1 : Step2State := {
    map        := map2
    book       := s.book
    work       := wAfter1 - workSend
    far        := farSend
    metNodes   := metTotal
    codeCells  := 0
    reached    := []
    dirtyAddrs := [recipient, fromAddr]
    freshStats := []
    rootStat   := afterSendStatPVal
    stack      := []
    trace      := [.send fromAddr true recipient sendAmt false]
  }
  have hpay2 : workCall + st1.metNodes * workNode ≤ st1.work := by
    dsimp only [st1]
    simp only [workCall, workNode, workSend]
    omega
  have hw2_ge : 64 ≤ st1.work - (workCall + st1.metNodes * workNode) := by
    dsimp only [st1]
    simp only [workCall, workNode, workSend]
    omega
  obtain ⟨pvDone, wAfter2, farAfter2, hwA2_lo, hwA2_hi, hcl2, hdec2_actn, hrun2⟩ :=
    hbody.step_done s.book hbook fromAddr hU64 (st1.work - (workCall + st1.metNodes * workNode)) st1.far hw2_ge
  have hex_retrP2 : ∃ retrP : State.PVal,
      decodeIoStep? pvDone = some (.done afterSendStatPVal [] retrP) := by
    have hmap := (decodeIoStep?_map_toIoActn pvDone).trans hdec2_actn
    obtain ⟨step2, hdec2_step, hstep2_to⟩ := Option.map_eq_some_iff.mp hmap
    cases step2 with
    | exec _ _ => cases hstep2_to
    | done sP r xsP =>
      simp only [IoStepPVal.toIoActn, IoActn.done.injEq] at hstep2_to
      obtain ⟨rfl, rfl⟩ := hstep2_to
      exact ⟨xsP, hdec2_step⟩
  obtain ⟨retrP2, hdec2⟩ := hex_retrP2
  have hcall2 : callTopMain rt s.book tx hU64 st1 (getTopStat st1) 0 emptyDataPVal =
      some (pvDone, { st1 with work := wAfter2, far := farAfter2, metNodes := 0 }) := by
    unfold callTopMain
    simp only [hpay2, ↓reduceIte]
    dsimp only [st1, getTopStat]
    have htf : tx.fromAddr = fromAddr := rfl
    have htb : tx.body = transferBody := rfl
    rw [htf, htb]
    dsimp only [st1, allocMainCallArg, allocHashFresh] at hrun2 ⊢
    rw [hrun2]
  have hwA2_big : 800000 ≤ wAfter2 := by
    dsimp only [st1] at hwA2_lo
    simp only [workCall, workNode, workSend] at hwA2_lo
    omega
  let st2 : Step2State := { st1 with work := wAfter2, far := farAfter2, metNodes := 0 }
  have hloop2 : execLoop rt s.book tx hU64 pvDone st2 = some (setTopStat st2 afterSendStatPVal) := by
    rw [execLoop]
    simp [hdec2, st2, st1]
  have hloop1 : execLoop rt s.book tx hU64 pvSend st0 =
      some (setTopStat st2 afterSendStatPVal) := by
    rw [execLoop]
    simp only [hdec1]
    rw [show setTopStat st0 afterSendStatPVal = st0Saved from rfl, hsend_eq]
    dsimp only
    rw [hcall2]
    dsimp only
    exact hloop2
  -- Keep work & cell size checks in `execStep2`
  let stDone := setTopStat st2 afterSendStatPVal
  have hdirty_le :
      State.Trie.dirtyBatchCells (entryBodyNewCells stDone.freshStats)
        stDone.map stDone.dirtyAddrs ≤ 1040 := by
    simpa [stDone, setTopStat, st2, st1] using dirtyBatchCells_two_le hcan_2 recipient fromAddr
  have hkeep_ok :
      State.Trie.dirtyBatchCells (entryBodyNewCells stDone.freshStats)
        stDone.map stDone.dirtyAddrs * keepWorkPerCell ≤ stDone.work := by
    have hd_w : stDone.work = wAfter2 := rfl
    rw [hd_w]
    simp only [keepWorkPerCell]
    omega
  have hbudget_14 : (tx.size.toNat - tx.byteSize) / cellBytes = 14 := by
    rw [htx_size_nat]
    unfold Tx.byteSize
    have htb : tx.body = transferBody := rfl
    have hcb : cellBytes = 16 := rfl
    rw [htb, hcb]
    omega
  have hsize_ok :
      State.stateCells stDone.map + stDone.codeCells ≤
        State.stateCells paidMap + (tx.size.toNat - tx.byteSize) / cellBytes := by
    rw [hbudget_14]
    have hd_m : stDone.map = map2 := rfl
    have hd_c : stDone.codeCells = 0 := rfl
    rw [hd_m, hd_c]
    omega
  have hcold_eq : stDone.far.coldLeft = tx.work.toNat := by
    have hd_f : stDone.far = farAfter2 := rfl
    have hinit_c : initSt.far.coldLeft = tx.work.toNat := rfl
    rw [hd_f, hcl2, hclS, hcl1, hinit_c]
  have hwA2_le_tx : wAfter2 ≤ tx.work.toNat := by
    dsimp only [st1] at hwA2_hi
    omega
  have hstep2_ok :
      execStep2 rt height paidMap s.book tx =
        some ({ map := map2, book := s.book },
          wAfter2 - State.Trie.dirtyBatchCells (entryBodyNewCells []) map2 [recipient, fromAddr] * keepWorkPerCell,
          0,
          [.send fromAddr true recipient sendAmt false]) := by
    unfold execStep2
    simp only [hsrc_le, ↓reduceIte, hchk, hreach0]
    have hw0_ok : 0 ≤ tx.work.toNat := Nat.zero_le _
    simp only [hw0_ok, ↓reduceIte]
    have hinit_eq :
        ({
          map := paidMap, book := s.book, work := tx.work.toNat - 0,
          far := NanoBend.FarState.init tx.work.toNat, metNodes := 0,
          codeCells := 0, reached := [], dirtyAddrs := [], freshStats := [],
          rootStat := bodyInitStatePVal, stack := [], trace := []
        } : Step2State) = initSt := rfl
    rw [hinit_eq, hcall1]
    dsimp only
    rw [show ({ initSt with work := wAfter1, far := farAfter1, metNodes := 0 } : Step2State) = st0 from rfl, hloop1]
    dsimp only
    rw [show setTopStat st2 afterSendStatPVal = stDone from rfl]
    simp only [hkeep_ok, hsize_ok, ↓reduceIte, hcold_eq]
    have hd_m : stDone.map = map2 := rfl
    have hd_b : stDone.book = s.book := rfl
    have hd_w : stDone.work = wAfter2 := rfl
    have hd_c : stDone.codeCells = 0 := rfl
    have hd_fs : stDone.freshStats = [] := rfl
    have hd_da : stDone.dirtyAddrs = [recipient, fromAddr] := rfl
    have hd_tr : stDone.trace = [.send fromAddr true recipient sendAmt false] := rfl
    rw [hd_m, hd_b, hd_w, hd_c, hd_fs, hd_da, hd_tr]
    simp only [Nat.min_def]
    split
    · rfl
    · omega
  let out : TxOutcome := {
    state     := { map := map2, book := s.book }
    paidMap   := paidMap
    bodyOk    := true
    workLeft  := wAfter2 - State.Trie.dirtyBatchCells (entryBodyNewCells []) map2 [recipient, fromAddr] * keepWorkPerCell
    codeCells := 0
    trace     := [.send fromAddr true recipient sendAmt false]
  }
  refine ⟨tx, out, rfl, rfl, rfl, htx_work_le, htx_size_le, hvalid, ?_, rfl, ?_, ?_, ?_⟩
  · unfold applyTxDetailed
    simp [out, hp, hstep2_ok, bind, Option.bind]
  · simp [out, keyOf, hm2_from]
  · simp only [out, coinOf, hm2_from, State.Entry.coinVal]
    have hs1 : (coin - fees - sendAmt).toNat = (coin - fees).toNat - sendAmt.toNat :=
      UInt64.toNat_sub_of_le _ _ hamt
    have hs2 : (coin - fees).toNat = coin.toNat - fees.toNat :=
      UInt64.toNat_sub_of_le _ _ hfees
    omega
  · exact hm2_rec

end Kindliad.Ledger
