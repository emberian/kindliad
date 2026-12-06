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

Machine-checked invariants and safety theorems for the Kindelia Ledger layer over arbitrary `VmRuntime`:
1. **Rest Invariant Preservation (`applyTx_preserves_inv`, `applyBlock_preserves_inv`)**:
   `Canonical map` and `NoBusyAtRest` hold across every transaction and block.
2. **Validity Domain & Atomic Step-2 Rollback (`valid_iff_applyTx_isSome`, `failedBodyAtomicity`)**:
   `applyTx` succeeds iff `TxValid` holds; any Step-2 failure restores `(paidMap, oldBook)`.
3. **Account Custody & Constructive Collision (`accountCustody`, `inst_account_takeover_collision`)**:
   Non-sender coin (`coin ≤ coin'`) and `key` are protected unless `Inst` collides with WOTS (`40 ≠ 1024`).
4. **Contract Custody & Non-Reentrancy (`contractCustody`, `busy_send_reentrancy_fails`)**:
   Contracts preserve `main`, reject reentrant `.busy` `Send`, and conserve exact send coin flows.
5. **Fee Conservation & Chain Issuance (`txFeeConservation`, `blockExactIssuance`, `chainIssuanceBound`)**:
   Transactions conserve `sumCoin s' + fees = sumCoin s`; blocks mint `blockReward h` (`< 2^64`).
6. **Nonce-Free Replay Freedom & Liveness (`nonceFree_replayFreedom`, `neverStranded`)**:
   Multi-step `Nodup` key-rotation non-replay and bounded-`size`/`work` existential transfer liveness.
-/

namespace Kindliad.Ledger

private theorem u64_toNat_ofNat_of_lt {n : Nat} (h : n < UInt64.size) :
    (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt h

/-- Local tactic: split an `Option`-returning guard/match in `h` and discharge dead `none = some _`
branches immediately without adding indentation levels. -/
local macro "unwrap_opt " h:ident : tactic =>
  `(tactic| ((try dsimp only at $h:ident); (split at $h:ident <;> try (cases $h:term; done))))

/-! ## §1. Trie Sum, Entry Count, Walk Depth, and `NoBusyAtRest` Lemmas -/

theorem NoBusyAtRest.insert {m : State.Trie State.Entry} (h : NoBusyAtRest m)
    (k : Hash) (v : State.Entry) (hv : v ≠ .busy) : NoBusyAtRest (m.insert k v) := by
  intro a; rw [State.Trie.get_insert]; split
  · simp [hv]
  · exact h a

private def optVal {V : Type} (f : V → Nat) : Option V → Nat
  | some v => f v
  | none => 0

private theorem sumBy_insert_optVal {V : Type} [State.ValHash V] (f : V → Nat)
    {t : State.Trie V} (hc : State.Trie.Canonical t) (k : Hash) (v : V) :
    (t.insert k v).sumBy f + optVal f (t.get k) = t.sumBy f + f v := by
  have h := State.Trie.sumBy_insert f hc k v
  cases hget : t.get k <;> simpa [hget, optVal] using h

private theorem busyIff_insert_nonbusy {m : State.Trie State.Entry} {s : List Hash}
    (hb : ∀ a, m.get a = some .busy ↔ a ∈ s) {k : Hash} {v : State.Entry}
    (hv : v ≠ .busy) (hk : k ∉ s) (a : Hash) :
    (m.insert k v).get a = some .busy ↔ a ∈ s := by
  rw [State.Trie.get_insert]
  by_cases ha : a = k
  · subst ha; simp [hv, hk]
  · simp only [ha, ↓reduceIte]; exact hb a

private theorem get_insert_ne_of_get {V : Type} [State.ValHash V] {m : State.Trie V}
    {a k : Hash} {va vk : V} (v : V) (ha : m.get a = some va) (hk : m.get k = some vk)
    (hd : va ≠ vk) : (m.insert k v).get a = some va := by
  rw [State.Trie.get_insert_ne m _ (by rintro rfl; rw [hk] at ha; exact hd (Option.some.inj ha).symm)]
  exact ha

private theorem optVal_node_le {V : Type} (f : V → Nat) (k : Hash)
    (d : Nat) (h : Hash) (b : Nat) (rep : Hash) (l r : State.Trie V) :
    optVal f (State.Trie.getAt k d (.node h b rep l r)) ≤
      if k.bit b then optVal f (State.Trie.getAt k (b + 1) r)
      else optVal f (State.Trie.getAt k (b + 1) l) := by
  simp only [State.Trie.getAt]
  cases State.Trie.diverge k rep d b
  · cases k.bit b <;> simp [optVal]
  · simp [optVal]

private theorem getAt_le_sumBy {V : Type} (f : V → Nat) (k : Hash) :
    ∀ (d : Nat) (t : State.Trie V), optVal f (State.Trie.getAt k d t) ≤ t.sumBy f
  | _, .empty => Nat.le_refl 0
  | _, .leaf _ _ _ => by simp only [State.Trie.getAt, State.Trie.sumBy]; split <;> simp [optVal]
  | d, .node h b rep l r => by
    have hstep := optVal_node_le f k d h b rep l r
    simp only [State.Trie.sumBy]
    cases hkb : k.bit b
    · have ih := getAt_le_sumBy f k (b + 1) l
      simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hstep; omega
    · have ih := getAt_le_sumBy f k (b + 1) r
      simp only [hkb, ↓reduceIte] at hstep; omega

theorem get_le_sumBy {V : Type} (f : V → Nat) (t : State.Trie V) (k : Hash) :
    (match t.get k with | some v => f v | none => 0) ≤ t.sumBy f := getAt_le_sumBy f k 0 t

private theorem two_getAt_le_sumBy {V : Type} (f : V → Nat) {k1 k2 : Hash} (hne : k1 ≠ k2) :
    ∀ (d : Nat) (t : State.Trie V),
      optVal f (State.Trie.getAt k1 d t) + optVal f (State.Trie.getAt k2 d t) ≤ t.sumBy f
  | _, .empty => Nat.le_refl 0
  | _, .leaf _ addr _ => by
    simp only [State.Trie.getAt, State.Trie.sumBy]
    by_cases h1 : k1 = addr
    · simp [h1, show k2 ≠ addr from fun hc => hne (h1.trans hc.symm), optVal]
    · by_cases h2 : k2 = addr <;> simp [h1, h2, optVal]
  | d, .node h b rep l r => by
    have hs1 := optVal_node_le f k1 d h b rep l r
    have hs2 := optVal_node_le f k2 d h b rep l r
    simp only [State.Trie.sumBy]
    cases hb1 : k1.bit b <;> cases hb2 : k2.bit b
    · have ih := two_getAt_le_sumBy f hne (b + 1) l
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; omega
    · have ih1 := getAt_le_sumBy f k1 (b + 1) l; have ih2 := getAt_le_sumBy f k2 (b + 1) r
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; omega
    · have ih1 := getAt_le_sumBy f k1 (b + 1) r; have ih2 := getAt_le_sumBy f k2 (b + 1) l
      simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; omega
    · have ih := two_getAt_le_sumBy f hne (b + 1) r
      simp only [hb1, hb2, ↓reduceIte] at hs1 hs2; omega

theorem two_get_le_sumBy {V : Type} (f : V → Nat) (t : State.Trie V) {k1 k2 : Hash} (hne : k1 ≠ k2) :
    (match t.get k1 with | some v1 => f v1 | none => 0) +
    (match t.get k2 with | some v2 => f v2 | none => 0) ≤ t.sumBy f := two_getAt_le_sumBy f hne 0 t

theorem entries_eq_sumBy_one {V : Type} (t : State.Trie V) : t.entries = t.sumBy (fun _ => 1) := by
  induction t with
  | empty | leaf _ _ _ => rfl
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
        map.get tx.fromAddr = some (.account key coin) ∧ tx.fees ≤ coin ∧
        paidMap = map.insert tx.fromAddr (.account tx.nextKey (coin - tx.fees)) := by
  unfold payAndRotate TxValid
  generalize txDigest start level tx = d
  constructor
  · intro h
    unwrap_opt h; rename_i hsz_b
    cases hget : map.get tx.fromAddr with
    | none => simp [hget] at h
    | some entry =>
      cases entry with
      | account key coin =>
        simp only [hget] at h
        unwrap_opt h; rename_i hf_b; unwrap_opt h; rename_i hsig
        simp only [Option.some.injEq] at h
        have hver : Crypto.verifiesDigest Crypto.sha3_256 key d tx.sign := by
          simpa [Crypto.verifiesDigest, Bool.and_eq_true, beq_iff_eq] using hsig
        exact ⟨⟨of_decide_eq_true hsz_b, key, coin, rfl, of_decide_eq_true hf_b, hver⟩,
          key, coin, rfl, of_decide_eq_true hf_b, h.symm⟩
      | contract _ _ _ | busy => simp [hget] at h
  · rintro ⟨⟨hsz, key, coin, hget, hf, hsum, hopen⟩, _, _, hget', _, rfl⟩
    rw [hget] at hget'; cases hget'
    simp only [hsz, decide_true, ↓reduceIte, hget, hf, hsum, hopen, beq_self_eq_true, Bool.and_self]

theorem payAndRotate_isSome_iff_valid (start level : UInt64)
    (map : State.Trie State.Entry) (tx : Tx) :
    (payAndRotate start level map tx).isSome ↔ TxValid start level map tx := by
  constructor
  · intro his
    obtain ⟨paidMap, hp⟩ := Option.isSome_iff_exists.mp his
    exact ((payAndRotate_eq_some_iff start level map tx paidMap).mp hp).1
  · rintro ⟨hsz, key, coin, hget, hfee, hver⟩
    let pm := map.insert tx.fromAddr (.account tx.nextKey (coin - tx.fees))
    exact Option.isSome_iff_exists.mpr ⟨pm, (payAndRotate_eq_some_iff start level map tx pm).mpr
      ⟨⟨hsz, key, coin, hget, hfee, hver⟩, key, coin, hget, hfee, rfl⟩⟩

/-- **Validity Domain (`valid_iff_applyTxDetailed_isSome`)**. -/
theorem valid_iff_applyTxDetailed_isSome (rt : VmRuntime) (start level : UInt64)
    (height : Nat) (s : LedgerState) (tx : Tx) :
    TxValid start level s.map tx ↔ (applyTxDetailed rt start level height s tx).isSome := by
  rw [← payAndRotate_isSome_iff_valid start level s.map tx]; unfold applyTxDetailed
  cases payAndRotate start level s.map tx with
  | none => simp [bind, Option.bind]
  | some paidMap => simp only [bind, Option.bind]; cases execStep2 rt height paidMap s.book tx <;> simp

/-- **Validity Domain (`valid_iff_applyTx_isSome`)**. -/
theorem valid_iff_applyTx_isSome (rt : VmRuntime) (start level : UInt64)
    (height : Nat) (s : LedgerState) (tx : Tx) :
    TxValid start level s.map tx ↔ (applyTx rt start level height s tx).isSome := by
  unfold applyTx; rw [Option.isSome_map]; exact valid_iff_applyTxDetailed_isSome rt start level height s tx

/-- **Failed-Body Atomicity (`failedBodyAtomicity`)**: Step-2 failure restores `(paidMap, s.book)`. -/
theorem failedBodyAtomicity {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hap : applyTxDetailed rt start level height s tx = some out) (hfail : out.bodyOk = false) :
    out.state.book = s.book ∧ out.state.map = out.paidMap ∧ out.trace = [] ∧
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
      rcases res with ⟨_, _, _, _⟩; simp only [he, Option.some.injEq] at hap; subst hap; cases hfail
    | none =>
      simp only [he, Option.some.injEq] at hap; subst hap
      obtain ⟨_, _, _, hget0, _, rfl⟩ := (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
      refine ⟨rfl, rfl, rfl, fun _ _ hget => ?_, fun _ hne => State.Trie.get_insert_ne s.map _ hne⟩
      rw [hget0] at hget; cases hget; simp

theorem payAndRotate_inv_and_coin {start level : UInt64} {s : LedgerState} {tx : Tx}
    {paidMap : State.Trie State.Entry} (hinv : LedgerInv s)
    (hp : payAndRotate start level s.map tx = some paidMap) :
    State.Trie.Canonical paidMap ∧ NoBusyAtRest paidMap ∧
    paidMap.sumBy State.Entry.coinVal + tx.fees.toNat = sumCoin s := by
  obtain ⟨_, key, coin, hget, hfee, rfl⟩ := (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
  refine ⟨hinv.canonical.insert _ _, hinv.noBusy.insert _ _ (fun h => by cases h), ?_⟩
  have hsum := sumBy_insert_optVal State.Entry.coinVal hinv.canonical tx.fromAddr
    (.account tx.nextKey (coin - tx.fees))
  have hge := get_le_sumBy State.Entry.coinVal s.map tx.fromAddr
  rw [hget] at hsum hge
  simp only [optVal, State.Entry.coinVal, UInt64.toNat_sub_of_le _ _ hfee] at hsum hge
  have hle : tx.fees.toNat ≤ coin.toNat := hfee; unfold sumCoin; omega

/-! ## §3. Action Inversion Lemmas, Non-Reentrancy, and Contract Flow Definitions -/

def SendOutcome.state : SendOutcome → Step2State
  | .answer st => st
  | .enteredContract _ _ st => st

private theorem callTopMain_inv {rt : VmRuntime} {oldBook : State.Book} {tx : Tx}
    {height : UInt64} {st st' : Step2State} {stat : State.PVal} {coin : UInt64} {argmP io : State.PVal}
    (h : callTopMain rt oldBook tx height st stat coin argmP = some (io, st')) :
    st'.map = st.map ∧ st'.book = st.book ∧ st'.stack = st.stack ∧ st'.trace = st.trace := by
  unfold callTopMain at h; unwrap_opt h
  cases hstk : st.stack with
  | nil =>
    simp only [hstk] at h
    rcases hal : allocMainCallArg stat tx.fromAddr coin height argmP st.far with ⟨arg, far1⟩
    simp only [hal] at h; unwrap_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons f rest =>
    simp only [hstk] at h; unwrap_opt h
    rcases hal : allocMainCallArg stat f.fromAddr coin height argmP st.far with ⟨arg, far1⟩
    simp only [hal] at h; unwrap_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem stepDefn_inv {rt : VmRuntime} {tx : Tx} {st st' : Step2State}
    {code : List UInt64} {ansP : State.PVal} (h : stepDefn rt tx st code = some (ansP, st')) :
    st'.map = st.map ∧ st'.stack = st.stack ∧
    st'.trace = st.trace ++ [.defn (currentSelf tx st.stack) code.length] := by
  unfold stepDefn at h; unwrap_opt h; unwrap_opt h; unwrap_opt h; unwrap_opt h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

private theorem stepHash_inv {tx : Tx} {st st' : Step2State}
    {data : List UInt64} {ansP : State.PVal} (h : stepHash tx st data = some (ansP, st')) :
    st'.map = st.map ∧ st'.stack = st.stack ∧
    st'.trace = st.trace ++ [.hash (currentSelf tx st.stack) data.length] := by
  unfold stepHash at h; unwrap_opt h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

private theorem stepInst_inv {rt : VmRuntime} {tx : Tx} {st st' : Step2State}
    {mainU initU salt : UInt64} {argmP ansP : State.PVal}
    (h : stepInst rt tx st mainU initU salt argmP = some (ansP, st')) :
    let maker := currentSelf tx st.stack
    let addr := Crypto.hashWith maker salt
    ∃ (inhCoin : UInt64) (firstVal : NanoBend.Val),
      ((st.map.get addr = none ∧ inhCoin = 0) ∨ (∃ k, st.map.get addr = some (.account k inhCoin))) ∧
      st'.map = st.map.insert addr (.contract inhCoin mainU.toNat firstVal) ∧
      st'.stack = st.stack ∧
      st'.trace = st.trace ++ [.inst maker mainU.toNat initU.toNat salt addr] := by
  unfold stepInst at h; unwrap_opt h; unwrap_opt h
  cases hget : st.map.get (Crypto.hashWith (currentSelf tx st.stack) salt) with
  | none =>
    simp only [hget] at h; unwrap_opt h; unwrap_opt h; rename_i firstP _ _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
    exact ⟨0, firstP.toVal, .inl ⟨hget, rfl⟩, rfl, rfl, rfl⟩
  | some entry =>
    cases entry with
    | account k c =>
      simp only [hget] at h; unwrap_opt h; unwrap_opt h; rename_i firstP _ _ _
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨c, firstP.toVal, .inr ⟨k, hget⟩, rfl, rfl, rfl⟩
    | contract _ _ _ | busy => simp [hget] at h

private inductive DebitStep (tx : Tx) (st : Step2State) (coin : UInt64) :
    State.Trie State.Entry → List ContractFrame → Bool → Prop where
  | rootAcct {key sc} : st.stack = [] → st.map.get tx.fromAddr = some (.account key sc) → coin ≤ sc →
      DebitStep tx st coin (st.map.insert tx.fromAddr (.account key (sc - coin))) [] true
  | rootCont {sc m sv} : st.stack = [] → st.map.get tx.fromAddr = some (.contract sc m sv) → coin ≤ sc →
      DebitStep tx st coin (st.map.insert tx.fromAddr (.contract (sc - coin) m sv)) [] true
  | frame {f rest} : st.stack = f :: rest → coin ≤ f.coin →
      DebitStep tx st coin st.map ({ f with coin := f.coin - coin } :: rest) false

private inductive CreditStep (st : Step2State) (addr : Hash) (coin : UInt64)
    (sender : Hash) (isRoot : Bool) (map1 : State.Trie State.Entry)
    (stack1 : List ContractFrame) (st' : Step2State) : Prop where
  | unalloc : map1.get addr = none → st'.map = map1.insert addr (.account addr coin) →
      st'.stack = stack1 → st'.trace = st.trace ++ [.send sender isRoot addr coin false] →
      CreditStep st addr coin sender isRoot map1 stack1 st'
  | acct {rKey rCoin} : map1.get addr = some (.account rKey rCoin) →
      rCoin.toNat + coin.toNat < UInt64.size →
      st'.map = map1.insert addr (.account rKey (UInt64.ofNat (rCoin.toNat + coin.toNat))) →
      st'.stack = stack1 → st'.trace = st.trace ++ [.send sender isRoot addr coin false] →
      CreditStep st addr coin sender isRoot map1 stack1 st'
  | cont {rCoin rMain rStat initStatP} : map1.get addr = some (.contract rCoin rMain rStat) →
      rCoin.toNat + coin.toNat < UInt64.size → st'.map = map1.insert addr .busy →
      st'.stack =
        { self := addr, fromAddr := sender, main := rMain,
          coin := UInt64.ofNat (rCoin.toNat + coin.toNat), stat := initStatP } :: stack1 →
      st'.trace = st.trace ++ [.send sender isRoot addr coin true] →
      CreditStep st addr coin sender isRoot map1 stack1 st'

private theorem stepSend_inv {tx : Tx} {st : Step2State} {addr : Hash}
    {coin : UInt64} {argmP : State.PVal} {out : SendOutcome}
    (h : stepSend tx st addr coin argmP = some out) :
    ∃ map1 stack1 isRoot,
      DebitStep tx st coin map1 stack1 isRoot ∧
      CreditStep st addr coin (currentSelf tx st.stack) isRoot map1 stack1 out.state := by
  unfold stepSend at h; unwrap_opt h; unwrap_opt h; rename_i map1 stack1 _ _ isRoot _ hdeb
  refine ⟨map1, stack1, isRoot, ?_, ?_⟩
  · clear h; cases hstk : st.stack with
    | nil =>
      rw [hstk] at hdeb; dsimp only at hdeb
      cases hfrom : st.map.get tx.fromAddr with
      | none => simp [hfrom] at hdeb
      | some entry =>
        cases entry with
        | account key sc =>
          simp only [hfrom] at hdeb; unwrap_opt hdeb; rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hdeb
          obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hdeb; exact .rootAcct hstk hfrom hle
        | contract sc m sv =>
          simp only [hfrom] at hdeb; unwrap_opt hdeb; rename_i hle
          simp only [Option.some.injEq, Prod.mk.injEq] at hdeb
          obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hdeb; exact .rootCont hstk hfrom hle
        | busy => simp [hfrom] at hdeb
    | cons f rest =>
      rw [hstk] at hdeb; unwrap_opt hdeb; rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hdeb
      obtain ⟨rfl, rfl, _, _, rfl, _⟩ := hdeb; exact .frame hstk hle
  · cases hrecv : map1.get addr with
    | none => simp only [hrecv, Option.some.injEq] at h; subst h; exact .unalloc hrecv rfl rfl rfl
    | some entry =>
      cases entry with
      | account rKey rCoin =>
        simp only [hrecv] at h; unwrap_opt h; rename_i hfit
        simp only [Option.some.injEq] at h; subst h; exact .acct hrecv hfit rfl rfl rfl
      | contract rCoin rMain rStat =>
        simp only [hrecv] at h; unwrap_opt h; rename_i hfit
        simp only [Option.some.injEq] at h; subst h; exact .cont hrecv hfit rfl rfl rfl
      | busy => simp [hrecv] at h

/-- **Non-Reentrancy (`busy_send_reentrancy_fails`)**: `Send` to a `.busy` contract returns `none`. -/
theorem busy_send_reentrancy_fails (tx : Tx) (st : Step2State) (c : Hash)
    (coin : UInt64) (argmP : State.PVal) (hbusy : st.map.get c = some .busy) :
    stepSend tx st c coin argmP = none := by
  cases hs : stepSend tx st c coin argmP with
  | none => rfl
  | some out =>
    obtain ⟨map1, _, _, hdeb, hcred⟩ := stepSend_inv hs
    have hm1 : map1.get c = some .busy := by
      cases hdeb with
      | rootAcct _ hf _ => exact get_insert_ne_of_get _ hbusy hf (by simp)
      | rootCont _ hf _ => exact get_insert_ne_of_get _ hbusy hf (by simp)
      | frame _ _ => exact hbusy
    cases hcred with
    | unalloc hc _ _ _ | acct hc _ _ _ _ | cont hc _ _ _ _ => rw [hm1] at hc; cases hc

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
  | f :: rest, c => (if f.self = c then f.coin.toNat else 0) + stackCoinAt rest c

@[simp] private theorem outgoing_append (t1 t2 : List ExecEvent) (c : Hash) :
    outgoingContractSends (t1 ++ t2) c = outgoingContractSends t1 c + outgoingContractSends t2 c := by
  induction t1 with
  | nil => simp [outgoingContractSends]
  | cons ev _ ih =>
    cases ev with
    | send _ isRoot _ _ _ => cases isRoot <;> simp [outgoingContractSends, ih, Nat.add_assoc]
    | _ => exact ih

@[simp] private theorem incoming_append (t1 t2 : List ExecEvent) (c : Hash) :
    incomingContractSends (t1 ++ t2) c = incomingContractSends t1 c + incomingContractSends t2 c := by
  induction t1 with
  | nil => simp [incomingContractSends]
  | cons ev _ ih =>
    cases ev with
    | send _ _ _ _ _ => simp [incomingContractSends, ih, Nat.add_assoc]
    | _ => exact ih

private theorem stackCoinAt_eq_zero_of_not_mem {stack : List ContractFrame} {c : Hash}
    (h : c ∉ stack.map (·.self)) : stackCoinAt stack c = 0 := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [stackCoinAt, Ne.symm h.1, ih h.2]

private theorem send_flow_other {tr : List ExecEvent} {sender addr c : Hash} {isRoot ent : Bool}
    {coin : UInt64} {lhs rhs : Nat} (hne : addr ≠ c)
    (h3 : lhs + (if isRoot = false ∧ sender = c then coin.toNat else 0) +
          outgoingContractSends tr c = rhs + incomingContractSends tr c) :
    lhs + outgoingContractSends (tr ++ [.send sender isRoot addr coin ent]) c =
      rhs + incomingContractSends (tr ++ [.send sender isRoot addr coin ent]) c := by
  simp only [outgoing_append, incoming_append, incomingContractSends, hne, ↓reduceIte, Nat.add_zero]
  cases isRoot <;> simp only [outgoingContractSends, Bool.true_eq_false, false_and, true_and,
    ↓reduceIte, Nat.add_zero] at h3 ⊢ <;> omega

/-! ## §4. Master Step-2 Inductive Invariant (`Step2LoopInv`) & Reusable `execLoop` Eliminator -/

/-- Unified Step-2 invariant maintained across every micro-step of `execLoop`. -/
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

private abbrev InstAt (trace : List ExecEvent) (map : State.Trie State.Entry)
    (stack : List ContractFrame) (a : Hash) : Prop :=
  (∃ maker mainIdx initIdx salt,
    ExecEvent.inst maker mainIdx initIdx salt a ∈ trace ∧ a = Crypto.hashWith maker salt) ∧
  ((∃ c' m' s', map.get a = some (.contract c' m' s')) ∨ a ∈ stack.map (·.self))

private theorem InstAt.append_trace {tr extra : List ExecEvent} {map : State.Trie State.Entry}
    {stack : List ContractFrame} {a : Hash} : InstAt tr map stack a → InstAt (tr ++ extra) map stack a
  | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩ => ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, hcs⟩

private theorem InstAt.insert_noncont {tr : List ExecEvent} (extra : List ExecEvent)
    {map : State.Trie State.Entry} {stack : List ContractFrame} {a addr : Hash} (v : State.Entry)
    (hnc : ∀ c m s, map.get addr ≠ some (.contract c m s))
    (hnot_stk : addr ∉ stack.map (·.self)) :
    InstAt tr map stack a → InstAt (tr ++ extra) (map.insert addr v) stack a
  | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩ => by
    have ha_ne : a ≠ addr := by
      rintro rfl; rcases hcs with ⟨cc, mm, ss, hcm⟩ | hst
      · exact hnc cc mm ss hcm
      · exact hnot_stk hst
    exact ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩,
      hcs.imp (fun ⟨cc, mm, ss, hcm⟩ => ⟨cc, mm, ss, (State.Trie.get_insert_ne map v ha_ne).trans hcm⟩) id⟩

private theorem InstAt.enter_busy {tr : List ExecEvent} (extra : List ExecEvent)
    {map : State.Trie State.Entry} {stack : List ContractFrame} (into : ContractFrame) {a : Hash} :
    InstAt tr map stack a → InstAt (tr ++ extra) (map.insert into.self .busy) (into :: stack) a
  | ⟨⟨mk, mI, iI, sl, hm, heq⟩, hcs⟩ => by
    refine ⟨⟨mk, mI, iI, sl, List.mem_append_left _ hm, heq⟩, ?_⟩
    by_cases ha : a = into.self
    · exact .inr (by simp [ha])
    · exact hcs.imp (fun ⟨c, m, s, hc⟩ => ⟨c, m, s, (State.Trie.get_insert_ne map _ ha).trans hc⟩)
        (fun hst => by simp [hst])

private theorem InstAt.pop_cont {tr : List ExecEvent} {map : State.Trie State.Entry}
    {f : ContractFrame} {rest : List ContractFrame} {a : Hash} {sVal : NanoBend.Val} :
    InstAt tr map (f :: rest) a → InstAt tr (map.insert f.self (.contract f.coin f.main sVal)) rest a
  | ⟨hinst, hcs⟩ => by
    refine ⟨hinst, ?_⟩
    by_cases ha : a = f.self
    · exact .inl ⟨f.coin, f.main, sVal, ha ▸ State.Trie.get_insert_same _ _ _⟩
    · rcases hcs with ⟨c, m, s, hc⟩ | hstk0
      · exact .inl ⟨c, m, s, (State.Trie.get_insert_ne map _ ha).trans hc⟩
      · rw [List.map_cons, List.mem_cons] at hstk0; exact .inr (hstk0.resolve_left ha)

private theorem frameHead_replace {stack : List ContractFrame} {f f' : ContractFrame}
    {rest : List ContractFrame} {c : Hash} {main : Nat}
    (hstk : stack = f :: rest) (hs : f'.self = f.self) (hm : f'.main = f.main)
    (h : ∃ g ∈ stack, g.self = c ∧ g.main = main) : ∃ g ∈ f' :: rest, g.self = c ∧ g.main = main := by
  obtain ⟨g, hg, hgs, hgm⟩ := h
  rw [hstk] at hg; rcases List.mem_cons.mp hg with rfl | hgr
  · exact ⟨f', List.mem_cons_self, hs.trans hgs, hm.trans hgm⟩
  · exact ⟨g, List.mem_cons_of_mem _ hgr, hgs, hgm⟩

private theorem ne_of_cont_or_stack {map : State.Trie State.Entry} {stack : List ContractFrame}
    {c addr : Hash} {main : Nat}
    (hnc : ∀ c0 m0 s0, map.get addr ≠ some (.contract c0 m0 s0))
    (hns : addr ∉ stack.map (·.self))
    (h1 : (∃ coin' stat', map.get c = some (.contract coin' main stat')) ∨
          (∃ f ∈ stack, f.self = c ∧ f.main = main)) : c ≠ addr := by
  rintro rfl; rcases h1 with ⟨c', s', hcm⟩ | ⟨f, hf, hfs, _⟩
  · exact hnc c' main s' hcm
  · exact hns (hfs ▸ List.mem_map_of_mem hf)

private theorem Step2LoopInv.congr_state {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st st' : Step2State} (hinv : Step2LoopInv paidMap fromAddr st)
    (hm : st'.map = st.map) (hs : st'.stack = st.stack) (ht : st'.trace = st.trace) :
    Step2LoopInv paidMap fromAddr st' where
  canonical := hm ▸ hinv.canonical
  stackNodup := hs ▸ hinv.stackNodup
  busyIff := fun a => by rw [hm, hs]; exact hinv.busyIff a
  coinEq := by rw [hm, hs]; exact hinv.coinEq
  acctSafe := fun a k c hne ha => by rw [hm, hs, ht]; exact hinv.acctSafe a k c hne ha
  fromSafe := fun k c ha => by rw [hm, hs, ht]; exact hinv.fromSafe k c ha
  contSafe := fun c c0 m s0 hc hne => by rw [hm, hs, ht]; exact hinv.contSafe c c0 m s0 hc hne

private theorem Step2LoopInv.of_rest {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st : Step2State} (hcan : State.Trie.Canonical paidMap) (hnb : NoBusyAtRest paidMap)
    (hm : st.map = paidMap) (hs : st.stack = []) (ht : st.trace = []) :
    Step2LoopInv paidMap fromAddr st where
  canonical := hm ▸ hcan
  stackNodup := hs ▸ List.nodup_nil
  busyIff := fun a => ⟨fun hb => absurd (hm ▸ hb) (hnb a), fun hmem => by simp [hs] at hmem⟩
  coinEq := by simp [hm, hs, stackCoinSum]
  acctSafe := fun _ _ coin0 _ ha => .inl ⟨coin0, hm ▸ ha, Nat.le_refl _⟩
  fromSafe := fun _ coin0 ha => .inl ⟨coin0, hm ▸ ha⟩
  contSafe := fun _ coin0 _ stat0 hc _ => by
    refine ⟨.inl ⟨coin0, stat0, hm ▸ hc⟩, fun _ => hm ▸ hc, ?_⟩
    simp [hm, hs, ht, hc, State.Entry.coinVal, stackCoinAt, outgoingContractSends, incomingContractSends]

private theorem Step2LoopInv.append_nonSend {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st st' : Step2State} {ev : ExecEvent} (hinv : Step2LoopInv paidMap fromAddr st)
    (hm : st'.map = st.map) (hs : st'.stack = st.stack) (ht : st'.trace = st.trace ++ [ev])
    (hns : ∀ sdr isR dst amt ent, ev ≠ .send sdr isR dst amt ent) :
    Step2LoopInv paidMap fromAddr st' where
  canonical := hm ▸ hinv.canonical
  stackNodup := hs ▸ hinv.stackNodup
  busyIff := fun a => by rw [hm, hs]; exact hinv.busyIff a
  coinEq := by rw [hm, hs]; exact hinv.coinEq
  acctSafe := fun a k c hne ha => by rw [hm, hs, ht]; exact (hinv.acctSafe a k c hne ha).imp id InstAt.append_trace
  fromSafe := fun k c ha => by rw [hm, hs, ht]; exact (hinv.fromSafe k c ha).imp id InstAt.append_trace
  contSafe := fun c coin0 main stat0 hc hne => by
    obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
    rw [hm, hs, ht]
    have ho0 : outgoingContractSends [ev] c = 0 := by cases ev with | send s i d a e => exact absurd rfl (hns s i d a e) | _ => rfl
    have hi0 : incomingContractSends [ev] c = 0 := by cases ev with | send s i d a e => exact absurd rfl (hns s i d a e) | _ => rfl
    refine ⟨h1, fun hno => h2 (fun s i a hm0 => hno s i a (List.mem_append_left _ hm0)), ?_⟩
    simp [ho0, hi0, h3]

private theorem setTopStat_preserves_inv {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st : Step2State} (hinv : Step2LoopInv paidMap fromAddr st) (nextStat : State.PVal) :
    Step2LoopInv paidMap fromAddr (setTopStat st nextStat) := by
  unfold setTopStat
  cases hstk : st.stack with
  | nil => exact hinv.congr_state rfl (by simp [hstk]) rfl
  | cons f rest =>
    have hself_eq : (({ f with stat := nextStat } :: rest).map (·.self)) = st.stack.map (·.self) := by simp [hstk]
    exact {
      canonical := hinv.canonical
      stackNodup := hself_eq ▸ hinv.stackNodup
      busyIff := fun a => hself_eq.symm ▸ hinv.busyIff a
      coinEq := by simpa [hstk, stackCoinSum] using hinv.coinEq
      acctSafe := fun a k c hne ha => by dsimp only; rw [hself_eq]; exact hinv.acctSafe a k c hne ha
      fromSafe := fun k c ha => by dsimp only; rw [hself_eq]; exact hinv.fromSafe k c ha
      contSafe := fun c coin0 main stat0 hc hne =>
        let ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
        ⟨h1.imp id (frameHead_replace hstk rfl rfl), h2, by simpa [hstk, stackCoinAt] using h3⟩
    }

private theorem callTopMain_preserves_inv {rt : VmRuntime} {oldBook : State.Book} {tx : Tx}
    {height : UInt64} {paidMap : State.Trie State.Entry} {st st' : Step2State}
    {stat : State.PVal} {coin : UInt64} {argmP io : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hcall : callTopMain rt oldBook tx height st stat coin argmP = some (io, st')) :
    Step2LoopInv paidMap tx.fromAddr st' :=
  let ⟨hm, _, hs, ht⟩ := callTopMain_inv hcall; hinv.congr_state hm hs ht

private theorem stepDefn_preserves_inv {rt : VmRuntime} {tx : Tx}
    {paidMap : State.Trie State.Entry} {st st' : Step2State} {code : List UInt64} {ansP : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st) (hstep : stepDefn rt tx st code = some (ansP, st')) :
    Step2LoopInv paidMap tx.fromAddr st' :=
  let ⟨hm, hs, ht⟩ := stepDefn_inv hstep; hinv.append_nonSend hm hs ht (by intro _ _ _ _ _ h; cases h)

private theorem stepHash_preserves_inv {tx : Tx} {paidMap : State.Trie State.Entry}
    {st st' : Step2State} {data : List UInt64} {ansP : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st) (hstep : stepHash tx st data = some (ansP, st')) :
    Step2LoopInv paidMap tx.fromAddr st' :=
  let ⟨hm, hs, ht⟩ := stepHash_inv hstep; hinv.append_nonSend hm hs ht (by intro _ _ _ _ _ h; cases h)

private theorem stepInst_preserves_inv {rt : VmRuntime} {tx : Tx}
    {paidMap : State.Trie State.Entry} {st st' : Step2State}
    {mainU initU salt : UInt64} {argmP ansP : State.PVal}
    (hinv : Step2LoopInv paidMap tx.fromAddr st)
    (hstep : stepInst rt tx st mainU initU salt argmP = some (ansP, st')) :
    Step2LoopInv paidMap tx.fromAddr st' := by
  obtain ⟨inhCoin, firstVal, hold, hm, hs, ht⟩ := stepInst_inv hstep
  let maker := currentSelf tx st.stack
  let addr := Crypto.hashWith maker salt
  have hnot_cont : ∀ c0 m0 s0, st.map.get addr ≠ some (.contract c0 m0 s0) := by
    rcases hold with ⟨hg, _⟩ | ⟨_, hg⟩ <;> simp [addr, maker, hg]
  have hnot_busy : st.map.get addr ≠ some .busy := by
    rcases hold with ⟨hg, _⟩ | ⟨_, hg⟩ <;> simp [addr, maker, hg]
  have hnot_stk : addr ∉ st.stack.map (·.self) := fun hmem => hnot_busy ((hinv.busyIff addr).mpr hmem)
  have hcoin_match : optVal State.Entry.coinVal (st.map.get addr) = inhCoin.toNat := by
    rcases hold with ⟨hg, rfl⟩ | ⟨_, hg⟩ <;> simp [addr, maker, hg, optVal, State.Entry.coinVal]
  have hinst_self : ∀ x, x = addr →
      InstAt (st.trace ++ [.inst maker mainU.toNat initU.toNat salt addr])
        (st.map.insert addr (.contract inhCoin mainU.toNat firstVal)) st.stack x := by
    rintro _ rfl
    exact ⟨⟨maker, mainU.toNat, initU.toNat, salt,
      List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩,
      .inl ⟨inhCoin, mainU.toNat, firstVal, State.Trie.get_insert_same _ _ _⟩⟩
  refine Step2LoopInv.congr_state (st := { st with
      map := st.map.insert addr (.contract inhCoin mainU.toNat firstVal)
      trace := st.trace ++ [.inst maker mainU.toNat initU.toNat salt addr] }) ?_ hm hs ht
  refine {
    canonical := hinv.canonical.insert _ _
    stackNodup := hinv.stackNodup
    busyIff := busyIff_insert_nonbusy hinv.busyIff (fun h => by cases h) hnot_stk
    coinEq := by
      dsimp only
      have hsum := sumBy_insert_optVal State.Entry.coinVal hinv.canonical addr
        (.contract inhCoin mainU.toNat firstVal)
      have hce := hinv.coinEq; simp only [State.Entry.coinVal] at hsum; omega
    acctSafe := fun a key coin0 hne ha => by
      dsimp only; by_cases ha_eq : a = addr
      · exact .inr (hinst_self a ha_eq)
      · rw [State.Trie.get_insert_ne st.map _ ha_eq]
        exact (hinv.acctSafe a key coin0 hne ha).imp id InstAt.append_trace
    fromSafe := fun key coin0 ha => by
      dsimp only; by_cases hf_eq : tx.fromAddr = addr
      · exact .inr (hinst_self tx.fromAddr hf_eq)
      · rw [State.Trie.get_insert_ne st.map _ hf_eq]
        exact (hinv.fromSafe key coin0 ha).imp id InstAt.append_trace
    contSafe := fun c coin0 main stat0 hc hne => by
      obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
      dsimp only; rw [State.Trie.get_insert_ne st.map _ (ne_of_cont_or_stack hnot_cont hnot_stk h1)]
      exact ⟨h1, fun hno => h2 (fun s i a hm0 => hno s i a (List.mem_append_left _ hm0)),
        by simpa [outgoingContractSends, incomingContractSends] using h3⟩
  }

private def donePopState (st : Step2State) (f : ContractFrame)
    (rest : List ContractFrame) (finalStatP : State.PVal) : Step2State :=
  let newCont := State.Entry.contract f.coin f.main finalStatP.toVal
  { st with
    map := st.map.insert f.self newCont, far := st.far.bump (State.statePutCells st.map f.self newCont)
    metNodes := st.metNodes + st.map.writeWalkNodes f.self, dirtyAddrs := f.self :: st.dirtyAddrs
    freshStats := (f.self, finalStatP) :: st.freshStats, stack := rest }

private theorem donePop_preserves_inv {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st : Step2State} {f : ContractFrame} {rest : List ContractFrame}
    (hinv : Step2LoopInv paidMap fromAddr st) (hstk : st.stack = f :: rest)
    (finalStatP : State.PVal) :
    Step2LoopInv paidMap fromAddr (donePopState st f rest finalStatP) := by
  obtain ⟨hf_not_rest, hrest_nodup⟩ := List.nodup_cons.mp (hstk ▸ hinv.stackNodup)
  have hf_busy : st.map.get f.self = some .busy := (hinv.busyIff f.self).mpr (by simp [hstk])
  refine {
    canonical := hinv.canonical.insert _ _
    stackNodup := hrest_nodup
    busyIff := fun a => by
      dsimp only [donePopState]; rw [State.Trie.get_insert]
      by_cases ha : a = f.self
      · subst ha; simp [hf_not_rest]
      · have hb := hinv.busyIff a; rw [hstk, List.map_cons, List.mem_cons] at hb; simpa [ha] using hb
    coinEq := by
      dsimp only [donePopState]
      have hsum := sumBy_insert_optVal State.Entry.coinVal hinv.canonical f.self
        (.contract f.coin f.main finalStatP.toVal)
      rw [hf_busy] at hsum; simp only [optVal, State.Entry.coinVal] at hsum
      have hce := hinv.coinEq; rw [hstk, stackCoinSum, List.foldr_cons] at hce
      unfold stackCoinSum; omega
    acctSafe := fun a key coin0 hne ha =>
      (hinv.acctSafe a key coin0 hne ha).imp
        (fun ⟨c', hm, hl⟩ => ⟨c', get_insert_ne_of_get _ hm hf_busy (by simp), hl⟩)
        (fun hi => InstAt.pop_cont (hstk ▸ hi))
    fromSafe := fun key coin0 ha =>
      (hinv.fromSafe key coin0 ha).imp
        (fun ⟨c', hm⟩ => ⟨c', get_insert_ne_of_get _ hm hf_busy (by simp)⟩)
        (fun hi => InstAt.pop_cont (hstk ▸ hi))
    contSafe := fun c coin0 main stat0 hc hne => by
      obtain ⟨h1, h2, h3⟩ := hinv.contSafe c coin0 main stat0 hc hne
      dsimp only [donePopState]
      by_cases hcf : c = f.self
      · subst hcf
        have hm_eq : f.main = main := by
          rcases h1 with ⟨_, _, hcm⟩ | ⟨g, hg, hgs, hgm⟩
          · rw [hf_busy] at hcm; cases hcm
          · rw [hstk] at hg; rcases List.mem_cons.mp hg with rfl | hgr
            · exact hgm
            · have hmem : g.self ∈ rest.map (·.self) := List.mem_map_of_mem hgr
              rw [hgs] at hmem; exact absurd hmem hf_not_rest
        subst hm_eq
        refine ⟨.inl ⟨f.coin, finalStatP.toVal, State.Trie.get_insert_same _ _ _⟩,
          (fun hno => by have hcm := h2 hno; rw [hf_busy] at hcm; cases hcm), ?_⟩
        rw [State.Trie.get_insert_same, stackCoinAt_eq_zero_of_not_mem hf_not_rest]
        rw [hf_busy, hstk, stackCoinAt] at h3
        simp only [↓reduceIte, stackCoinAt_eq_zero_of_not_mem hf_not_rest, State.Entry.coinVal] at h3 ⊢; omega
      · rw [State.Trie.get_insert_ne st.map _ hcf]
        refine ⟨?_, h2, by rw [hstk, stackCoinAt] at h3; simpa [Ne.symm hcf] using h3⟩
        rcases h1 with hmap | ⟨g, hg, hgs, hgm⟩
        · exact .inl hmap
        · rw [hstk] at hg; rcases List.mem_cons.mp hg with rfl | hgr
          · exact absurd hgs.symm hcf
          · exact .inr ⟨g, hgr, hgs, hgm⟩
  }

/-- Intermediate invariant holding right after `stepSend`'s sender debit phase. -/
private structure PostDebit (paidMap : State.Trie State.Entry) (fromAddr : Hash)
    (st : Step2State) (coin : UInt64) (sender : Hash) (isRoot : Bool)
    (map1 : State.Trie State.Entry) (stack1 : List ContractFrame) : Prop where
  canonical  : State.Trie.Canonical map1
  stackNodup : (stack1.map (·.self)).Nodup
  busyIff    : ∀ a, map1.get a = some .busy ↔ a ∈ stack1.map (·.self)
  coinDebit  : map1.sumBy State.Entry.coinVal + stackCoinSum stack1 + coin.toNat =
                 paidMap.sumBy State.Entry.coinVal
  acctSafe   : ∀ a key coin0, a ≠ fromAddr → paidMap.get a = some (.account key coin0) →
                 (∃ coin', map1.get a = some (.account key coin') ∧ coin0.toNat ≤ coin'.toNat) ∨
                 InstAt st.trace map1 stack1 a
  fromSafe   : ∀ key coin0, paidMap.get fromAddr = some (.account key coin0) →
                 (∃ coin', map1.get fromAddr = some (.account key coin')) ∨
                 InstAt st.trace map1 stack1 fromAddr
  contSafe   : ∀ c coin0 main stat0, paidMap.get c = some (.contract coin0 main stat0) → c ≠ fromAddr →
                 ((∃ coin' stat', map1.get c = some (.contract coin' main stat')) ∨
                  (∃ f ∈ stack1, f.self = c ∧ f.main = main)) ∧
                 ((∀ sdr isR amt, ExecEvent.send sdr isR c amt true ∉ st.trace) →
                   map1.get c = some (.contract coin0 main stat0)) ∧
                 ((match map1.get c with | some e => e.coinVal | none => 0) +
                   stackCoinAt stack1 c + (if isRoot = false ∧ sender = c then coin.toNat else 0) +
                   outgoingContractSends st.trace c = coin0.toNat + incomingContractSends st.trace c)
  senderBusy : isRoot = false → map1.get sender = some .busy

private theorem PostDebit.of_root {tx : Tx} {paidMap : State.Trie State.Entry} {st : Step2State}
    {coin selfCoin : UInt64} {newSelf : State.Entry}
    (hinv : Step2LoopInv paidMap tx.fromAddr st) (hstk : st.stack = [])
    (hle : coin ≤ selfCoin) (hnb : newSelf ≠ .busy)
    (hold_val : optVal State.Entry.coinVal (st.map.get tx.fromAddr) = selfCoin.toNat)
    (hnew_val : newSelf.coinVal = (selfCoin - coin).toNat)
    (hfrom_pres : ∀ k0 c0, paidMap.get tx.fromAddr = some (.account k0 c0) →
      (∃ c', (st.map.insert tx.fromAddr newSelf).get tx.fromAddr = some (.account k0 c')) ∨
      InstAt st.trace (st.map.insert tx.fromAddr newSelf) [] tx.fromAddr) :
    PostDebit paidMap tx.fromAddr st coin tx.fromAddr true
      (st.map.insert tx.fromAddr newSelf) [] where
  canonical := hinv.canonical.insert _ _
  stackNodup := List.nodup_nil
  busyIff := busyIff_insert_nonbusy (fun a => by simpa [hstk] using hinv.busyIff a) hnb (by simp)
  coinDebit := by
    have hsum := sumBy_insert_optVal State.Entry.coinVal hinv.canonical tx.fromAddr newSelf
    have hce := hinv.coinEq
    simp only [hstk, stackCoinSum, List.foldr_nil, Nat.add_zero] at hce ⊢
    have hsub := UInt64.toNat_sub_of_le _ _ hle
    have hle_nat : coin.toNat ≤ selfCoin.toNat := hle; omega
  acctSafe := fun a k0 c0 hne ha => by
    rcases hinv.acctSafe a k0 c0 hne ha with ⟨c', hma, hle0⟩ | ⟨hi, ⟨cc, mm, ss, hcm⟩ | hm⟩
    · exact .inl ⟨c', (State.Trie.get_insert_ne st.map _ hne).trans hma, hle0⟩
    · exact .inr ⟨hi, .inl ⟨cc, mm, ss, (State.Trie.get_insert_ne st.map _ hne).trans hcm⟩⟩
    · simp [hstk] at hm
  fromSafe := hfrom_pres
  contSafe := fun c c0 main s0 hc hne => by
    obtain ⟨h1, h2, h3⟩ := hinv.contSafe c c0 main s0 hc hne
    rw [State.Trie.get_insert_ne st.map _ hne]
    refine ⟨?_, h2, by simpa [hstk, stackCoinAt] using h3⟩
    rcases h1 with hmap | ⟨g, hg, _⟩; exact .inl hmap; simp [hstk] at hg
  senderBusy := fun h => by cases h

private theorem PostDebit.of_frame {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st : Step2State} {f : ContractFrame} {rest : List ContractFrame} {coin : UInt64}
    (hinv : Step2LoopInv paidMap fromAddr st) (hstk : st.stack = f :: rest) (hle : coin ≤ f.coin) :
    PostDebit paidMap fromAddr st coin f.self false st.map ({ f with coin := f.coin - coin } :: rest) := by
  have hsub := UInt64.toNat_sub_of_le _ _ hle
  have hle_nat : coin.toNat ≤ f.coin.toNat := hle
  have hself_eq : (({ f with coin := f.coin - coin } :: rest).map (·.self)) = st.stack.map (·.self) := by simp [hstk]
  exact {
    canonical := hinv.canonical
    stackNodup := hself_eq ▸ hinv.stackNodup
    busyIff := fun a => hself_eq.symm ▸ hinv.busyIff a
    coinDebit := by
      have hce := hinv.coinEq; rw [hstk, stackCoinSum, List.foldr_cons] at hce
      simp only [stackCoinSum, List.foldr_cons, hsub]; omega
    acctSafe := fun a k c hne ha => by rw [InstAt, hself_eq]; exact hinv.acctSafe a k c hne ha
    fromSafe := fun k c ha => by rw [InstAt, hself_eq]; exact hinv.fromSafe k c ha
    contSafe := fun c c0 main s0 hc hne => by
      obtain ⟨h1, h2, h3⟩ := hinv.contSafe c c0 main s0 hc hne
      refine ⟨h1.imp id (frameHead_replace hstk rfl rfl), h2, ?_⟩
      rw [hstk, stackCoinAt] at h3; simp only [stackCoinAt, true_and]
      by_cases hfc : f.self = c <;> simp only [hfc, ↓reduceIte, hsub] at h3 ⊢ <;> omega
    senderBusy := fun _ => (hinv.busyIff f.self).mpr (by simp [hstk])
  }

private theorem PostDebit.creditAccount {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st st' : Step2State} {addr sender : Hash} {coin newCoin : UInt64} {newKey : Hash}
    {isRoot : Bool} {map1 : State.Trie State.Entry} {stack1 : List ContractFrame}
    (hd : PostDebit paidMap fromAddr st coin sender isRoot map1 stack1)
    (hm : st'.map = map1.insert addr (.account newKey newCoin)) (hs : st'.stack = stack1)
    (ht : st'.trace = st.trace ++ [.send sender isRoot addr coin false])
    (hnc : ∀ c m s, map1.get addr ≠ some (.contract c m s)) (hnb : map1.get addr ≠ some .busy)
    (hcoin : optVal State.Entry.coinVal (map1.get addr) + coin.toNat = newCoin.toNat)
    (hacct_keep : ∀ k c, map1.get addr = some (.account k c) → k = newKey ∧ c.toNat ≤ newCoin.toNat) :
    Step2LoopInv paidMap fromAddr st' := by
  have hnot_stk : addr ∉ stack1.map (·.self) := fun hmem => hnb ((hd.busyIff addr).mpr hmem)
  refine Step2LoopInv.congr_state (st := { st with
      map := map1.insert addr (.account newKey newCoin), stack := stack1
      trace := st.trace ++ [.send sender isRoot addr coin false] }) ?_ hm hs ht
  refine {
    canonical := hd.canonical.insert _ _
    stackNodup := hd.stackNodup
    busyIff := busyIff_insert_nonbusy hd.busyIff (fun h => by cases h) hnot_stk
    coinEq := by
      dsimp only
      have hsum := sumBy_insert_optVal State.Entry.coinVal hd.canonical addr (.account newKey newCoin)
      have hcd := hd.coinDebit; simp only [State.Entry.coinVal] at hsum; omega
    acctSafe := fun a key coin0 hne ha => by
      dsimp only; rcases hd.acctSafe a key coin0 hne ha with ⟨c', hma, hle⟩ | hinst
      · by_cases ha_eq : a = addr
        · subst ha_eq; obtain ⟨rfl, hle2⟩ := hacct_keep key c' hma
          exact .inl ⟨newCoin, State.Trie.get_insert_same _ _ _, Nat.le_trans hle hle2⟩
        · exact .inl ⟨c', (State.Trie.get_insert_ne map1 _ ha_eq).trans hma, hle⟩
      · exact .inr (hinst.insert_noncont _ _ hnc hnot_stk)
    fromSafe := fun key coin0 ha => by
      dsimp only; rcases hd.fromSafe key coin0 ha with ⟨c', hmf⟩ | hinst
      · by_cases hf_eq : fromAddr = addr
        · subst hf_eq; obtain ⟨rfl, _⟩ := hacct_keep key c' hmf
          exact .inl ⟨newCoin, State.Trie.get_insert_same _ _ _⟩
        · exact .inl ⟨c', (State.Trie.get_insert_ne map1 _ hf_eq).trans hmf⟩
      · exact .inr (hinst.insert_noncont _ _ hnc hnot_stk)
    contSafe := fun c coin0 main stat0 hc hne => by
      obtain ⟨h1, h2, h3⟩ := hd.contSafe c coin0 main stat0 hc hne
      have hc_ne := ne_of_cont_or_stack hnc hnot_stk h1
      dsimp only; rw [State.Trie.get_insert_ne map1 _ hc_ne]
      exact ⟨h1, fun hno => h2 (fun s i a hm0 => hno s i a (List.mem_append_left _ hm0)),
        send_flow_other (Ne.symm hc_ne) h3⟩
  }

private theorem PostDebit.enterContract {paidMap : State.Trie State.Entry} {fromAddr : Hash}
    {st st' : Step2State} {addr sender : Hash} {coin rCoin : UInt64} {rMain : Nat}
    {rStat : NanoBend.Val} {initStatP : State.PVal} {isRoot : Bool}
    {map1 : State.Trie State.Entry} {stack1 : List ContractFrame}
    (hd : PostDebit paidMap fromAddr st coin sender isRoot map1 stack1)
    (hcont : map1.get addr = some (.contract rCoin rMain rStat))
    (hfit : rCoin.toNat + coin.toNat < UInt64.size) (hm : st'.map = map1.insert addr .busy)
    (hs : st'.stack =
      { self := addr, fromAddr := sender, main := rMain,
        coin := UInt64.ofNat (rCoin.toNat + coin.toNat), stat := initStatP } :: stack1)
    (ht : st'.trace = st.trace ++ [.send sender isRoot addr coin true]) :
    Step2LoopInv paidMap fromAddr st' := by
  have hnot_stk : addr ∉ stack1.map (·.self) :=
    fun hmem => by have hb := (hd.busyIff addr).mpr hmem; rw [hcont] at hb; cases hb
  let into : ContractFrame :=
    { self := addr, fromAddr := sender, main := rMain,
      coin := UInt64.ofNat (rCoin.toNat + coin.toNat), stat := initStatP }
  refine Step2LoopInv.congr_state (st := { st with
      map := map1.insert addr .busy, stack := into :: stack1
      trace := st.trace ++ [.send sender isRoot addr coin true] }) ?_ hm hs ht
  refine {
    canonical := hd.canonical.insert _ _
    stackNodup := List.nodup_cons.mpr ⟨hnot_stk, hd.stackNodup⟩
    busyIff := fun a => by
      dsimp only [into]; rw [State.Trie.get_insert, List.map_cons, List.mem_cons]
      by_cases ha : a = addr
      · subst ha; simp
      · simp [ha, hd.busyIff a]
    coinEq := by
      dsimp only [into]
      have hsum := sumBy_insert_optVal State.Entry.coinVal hd.canonical addr .busy
      rw [hcont] at hsum; simp only [optVal, State.Entry.coinVal] at hsum
      have hcd := hd.coinDebit
      simp only [stackCoinSum, List.foldr_cons, u64_toNat_ofNat_of_lt hfit] at hcd ⊢; omega
    acctSafe := fun a key coin0 hne ha =>
      (hd.acctSafe a key coin0 hne ha).imp
        (fun ⟨c', hm0, hl⟩ => ⟨c', get_insert_ne_of_get _ hm0 hcont (by simp), hl⟩)
        (InstAt.enter_busy _ into)
    fromSafe := fun key coin0 ha =>
      (hd.fromSafe key coin0 ha).imp
        (fun ⟨c', hm0⟩ => ⟨c', get_insert_ne_of_get _ hm0 hcont (by simp)⟩)
        (InstAt.enter_busy _ into)
    contSafe := fun c coin0 main stat0 hc hne => by
      obtain ⟨h1, h2, h3⟩ := hd.contSafe c coin0 main stat0 hc hne
      dsimp only [into]
      by_cases hc_eq : c = addr
      · subst hc_eq
        have hm_eq : rMain = main := by
          rcases h1 with ⟨_, _, hcm⟩ | ⟨g, hg, hgs, _⟩
          · rw [hcont] at hcm; cases hcm; rfl
          · exact absurd (hgs ▸ List.mem_map_of_mem hg) hnot_stk
        subst hm_eq
        have hnot_sender : ¬ (isRoot = false ∧ sender = c) := by
          rintro ⟨hr, rfl⟩; have hb := hd.senderBusy hr; rw [hcont] at hb; cases hb
        refine ⟨.inr ⟨_, List.mem_cons_self, rfl, rfl⟩,
          (fun hno => absurd (List.mem_append_right _ (List.mem_singleton.mpr rfl)) (hno sender isRoot coin)), ?_⟩
        rw [State.Trie.get_insert_same, stackCoinAt]
        simp only [↓reduceIte, stackCoinAt_eq_zero_of_not_mem hnot_stk, Nat.add_zero,
          outgoing_append, incoming_append, incomingContractSends, u64_toNat_ofNat_of_lt hfit, State.Entry.coinVal]
        rw [hcont, stackCoinAt_eq_zero_of_not_mem hnot_stk] at h3
        simp only [State.Entry.coinVal] at h3
        cases isRoot
        · have hsc : sender ≠ c := fun hs0 => hnot_sender ⟨rfl, hs0⟩
          simp only [outgoingContractSends, true_and, hsc, ↓reduceIte, Nat.add_zero] at h3 ⊢; omega
        · simp only [outgoingContractSends, Bool.true_eq_false, false_and, ↓reduceIte, Nat.add_zero] at h3 ⊢; omega
      · rw [State.Trie.get_insert_ne map1 _ hc_eq, stackCoinAt]
        simp only [Ne.symm hc_eq, ↓reduceIte, Nat.zero_add]
        exact ⟨h1.imp id (fun ⟨g, hg, hgs, hgm⟩ => ⟨g, List.mem_cons_of_mem _ hg, hgs, hgm⟩),
          fun hno => h2 (fun s i a hm0 => hno s i a (List.mem_append_left _ hm0)),
          send_flow_other (Ne.symm hc_eq) h3⟩
  }

private theorem stepSend_preserves_inv {tx : Tx} {paidMap : State.Trie State.Entry}
    {st : Step2State} {addr : Hash} {coin : UInt64} {argmP : State.PVal} {out : SendOutcome}
    (hinv : Step2LoopInv paidMap tx.fromAddr st) (hstep : stepSend tx st addr coin argmP = some out) :
    Step2LoopInv paidMap tx.fromAddr out.state := by
  obtain ⟨map1, stack1, isRoot, hdeb, hcred⟩ := stepSend_inv hstep
  have hpost : PostDebit paidMap tx.fromAddr st coin (currentSelf tx st.stack) isRoot map1 stack1 := by
    cases hdeb with
    | rootAcct hstk hf hle =>
      simp only [currentSelf, hstk]
      refine PostDebit.of_root hinv hstk hle (fun h => by cases h) (by simp [hf, optVal, State.Entry.coinVal]) rfl ?_
      intro k0 c0 ha; rcases hinv.fromSafe k0 c0 ha with ⟨_, hmf⟩ | ⟨_, ⟨_, _, _, hcm⟩ | hm⟩
      · rw [hf] at hmf; cases hmf; exact .inl ⟨_, State.Trie.get_insert_same _ _ _⟩
      · rw [hf] at hcm; cases hcm
      · simp [hstk] at hm
    | rootCont hstk hf hle =>
      simp only [currentSelf, hstk]
      refine PostDebit.of_root hinv hstk hle (fun h => by cases h) (by simp [hf, optVal, State.Entry.coinVal]) rfl ?_
      intro k0 c0 ha; rcases hinv.fromSafe k0 c0 ha with ⟨_, hmf⟩ | ⟨hinst, _⟩
      · rw [hf] at hmf; cases hmf
      · exact .inr ⟨hinst, .inl ⟨_, _, _, State.Trie.get_insert_same _ _ _⟩⟩
    | frame hstk hle => simpa [currentSelf, hstk] using PostDebit.of_frame hinv hstk hle
  cases hcred with
  | unalloc hnone hm hs ht =>
    exact hpost.creditAccount hm hs ht (by simp [hnone]) (by simp [hnone]) (by simp [hnone, optVal]) (by simp [hnone])
  | @acct rKey rCoin hacct hfit hm hs ht =>
    exact hpost.creditAccount hm hs ht (by simp [hacct]) (by simp [hacct])
      (by rw [u64_toNat_ofNat_of_lt hfit]; simp [hacct, optVal, State.Entry.coinVal])
      (fun k c h => by rw [hacct] at h; cases h; rw [u64_toNat_ofNat_of_lt hfit]; exact ⟨rfl, Nat.le_add_right _ _⟩)
  | cont hcont hfit hm hs ht => exact hpost.enterContract hcont hfit hm hs ht

/-- Pre-`callTopMain` micro-step relation factoring all 5 non-terminal branches of `execLoop`. -/
private inductive PreCallStep (rt : VmRuntime) (tx : Tx) (st : Step2State) : Step2State → Prop where
  | donePop {f rest} (s : State.PVal) : st.stack = f :: rest → PreCallStep rt tx st (donePopState st f rest s)
  | defn (s : State.PVal) {code ans st1} : stepDefn rt tx (setTopStat st s) code = some (ans, st1) → PreCallStep rt tx st st1
  | inst (s : State.PVal) {m i sl arg ans st1} : stepInst rt tx (setTopStat st s) m i sl arg = some (ans, st1) → PreCallStep rt tx st st1
  | send (s : State.PVal) {a c arg out} : stepSend tx (setTopStat st s) a c arg = some out → PreCallStep rt tx st out.state
  | hash (s : State.PVal) {d ans st1} : stepHash tx (setTopStat st s) d = some (ans, st1) → PreCallStep rt tx st st1

private theorem PreCallStep.work_le {rt : VmRuntime} {tx : Tx} {st st1 : Step2State}
    (h : PreCallStep rt tx st st1) : st1.work ≤ st.work := by
  have hsw : ∀ s, (setTopStat st s).work = st.work := fun _ => by unfold setTopStat; cases st.stack <;> rfl
  cases h with
  | donePop _ _ => exact Nat.le_refl _
  | defn s ha => exact hsw s ▸ stepDefn_work_le ha
  | inst s ha => exact hsw s ▸ stepInst_work_le ha
  | send s ha =>
    rename_i out
    have hw : out.state.work ≤ (setTopStat st s).work := by cases out <;> exact stepSend_work_le ha
    exact hsw s ▸ hw
  | hash s ha => exact hsw s ▸ stepHash_work_le ha

/-- Reusable strong-induction eliminator on `st.work` over `execLoop`. -/
private theorem execLoop_induct {rt : VmRuntime} {oldBook : State.Book} {tx : Tx}
    {height : UInt64} (P : Step2State → Step2State → Prop)
    (hBase : ∀ st s, st.stack = [] → P st (setTopStat st s))
    (hStep : ∀ {st st1 stNext stDone ioNext stat c arg},
      PreCallStep rt tx st st1 →
      callTopMain rt oldBook tx height st1 stat c arg = some (ioNext, stNext) →
      P stNext stDone → P st stDone)
    {io : State.PVal} {st stDone : Step2State}
    (hloop : execLoop rt oldBook tx height io st = some stDone) : P st stDone := by
  refine WellFounded.induction
    (C := fun s => ∀ io stDone, execLoop rt oldBook tx height io s = some stDone → P s stDone)
    (measure Step2State.work).wf st (fun st ih io stDone hloop => ?_) io stDone hloop
  have go : ∀ {st1 ioNext stNext stat c arg}, PreCallStep rt tx st st1 →
      callTopMain rt oldBook tx height st1 stat c arg = some (ioNext, stNext) →
      execLoop rt oldBook tx height ioNext stNext = some stDone → P st stDone := by
    intro st1 ioNext stNext _ _ _ hs1 hc hl
    have := hs1.work_le; have := callTopMain_work_lt hc
    exact hStep hs1 hc (ih stNext (show stNext.work < st.work by omega) ioNext stDone hl)
  rw [execLoop] at hloop
  cases hdec : decodeIoStep? io with
  | none => simp [hdec] at hloop
  | some ioAct =>
    simp only [hdec] at hloop
    cases ioAct with
    | done finalStatP _ _ =>
      cases hstk : st.stack with
      | nil => simp only [hstk, Option.some.injEq] at hloop; subst hloop; exact hBase st finalStatP hstk
      | cons _ _ => simp only [hstk] at hloop; unwrap_opt hloop; exact go (.donePop _ hstk) ‹_› hloop
    | exec actn nextStatP =>
      cases actn with
      | defn _ => unwrap_opt hloop; unwrap_opt hloop; exact go (.defn nextStatP ‹_›) ‹_› hloop
      | inst _ _ _ _ _ => unwrap_opt hloop; unwrap_opt hloop; exact go (.inst nextStatP ‹_›) ‹_› hloop
      | send _ _ _ _ =>
        dsimp only at hloop; split at hloop
        · cases hloop
        · rename_i hact; unwrap_opt hloop; exact go (.send nextStatP hact) ‹_› hloop
        · rename_i hact; unwrap_opt hloop; exact go (.send nextStatP hact) ‹_› hloop
      | hash _ => unwrap_opt hloop; unwrap_opt hloop; exact go (.hash nextStatP ‹_›) ‹_› hloop

/-- Generic invariant combinator: any `Step2State` predicate `Inv` preserved by `setTopStat`,
`PreCallStep`, and `callTopMain` is preserved across `execLoop` and terminates with `stack = []`. -/
private theorem execLoop_preserves_inv {rt : VmRuntime} {oldBook : State.Book}
    {tx : Tx} {height : UInt64} (Inv : Step2State → Prop)
    (hSet : ∀ {st} (s : State.PVal), Inv st → Inv (setTopStat st s))
    (hPre : ∀ {st st1}, Inv st → PreCallStep rt tx st st1 → Inv st1)
    (hCall : ∀ {st stat c arg io st'}, Inv st →
      callTopMain rt oldBook tx height st stat c arg = some (io, st') → Inv st')
    {io : State.PVal} {st stDone : Step2State}
    (hinv : Inv st) (hloop : execLoop rt oldBook tx height io st = some stDone) :
    Inv stDone ∧ stDone.stack = [] :=
  execLoop_induct (fun s sDone => Inv s → Inv sDone ∧ sDone.stack = [])
    (fun _ s hstk h => ⟨hSet s h, by simp [setTopStat, hstk]⟩)
    (fun hs1 hc ih h => ih (hCall (hPre h hs1) hc))
    hloop hinv

private theorem execStep2_inv {rt : VmRuntime} {height : Nat}
    {paidMap : State.Trie State.Entry} {oldBook : State.Book} {tx : Tx}
    {s' : LedgerState} {workLeft codeCells : Nat} {trace : List ExecEvent}
    (hcan : State.Trie.Canonical paidMap) (hnb : NoBusyAtRest paidMap)
    (hstep2 : execStep2 rt height paidMap oldBook tx = some (s', workLeft, codeCells, trace)) :
    ∃ stDone : Step2State,
      s'.map = stDone.map ∧ s'.book = stDone.book ∧ trace = stDone.trace ∧
      stDone.stack = [] ∧ Step2LoopInv paidMap tx.fromAddr stDone := by
  unfold execStep2 at hstep2
  unwrap_opt hstep2; unwrap_opt hstep2; unwrap_opt hstep2
  unwrap_opt hstep2; rename_i io0 st0 hcall0
  unwrap_opt hstep2; rename_i stDone hloop
  unwrap_opt hstep2; unwrap_opt hstep2
  simp only [Option.some.injEq, Prod.mk.injEq] at hstep2; obtain ⟨hs', _, _, rfl⟩ := hstep2
  have hst0 := callTopMain_preserves_inv (Step2LoopInv.of_rest hcan hnb rfl rfl rfl) hcall0
  obtain ⟨hd_inv, hd_stk⟩ := execLoop_preserves_inv (Step2LoopInv paidMap tx.fromAddr)
    (fun s h => setTopStat_preserves_inv h s)
    (fun h hp => by
      cases hp with
      | donePop s hs => exact donePop_preserves_inv h hs s
      | defn s ha => exact stepDefn_preserves_inv (setTopStat_preserves_inv h s) ha
      | inst s ha => exact stepInst_preserves_inv (setTopStat_preserves_inv h s) ha
      | send s ha => exact stepSend_preserves_inv (setTopStat_preserves_inv h s) ha
      | hash s ha => exact stepHash_preserves_inv (setTopStat_preserves_inv h s) ha)
    callTopMain_preserves_inv hst0 hloop
  exact ⟨stDone, by rw [← hs'], by rw [← hs'], rfl, hd_stk, hd_inv⟩

/-- Unified `applyTxDetailed` inversion covering both Step-2 commit (`bodyOk = true`) and atomic
rollback (`bodyOk = false`, witnessed by the 0-step `paidMap` state). -/
private theorem applyTxDetailed_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome} (hinv : LedgerInv s)
    (hap : applyTxDetailed rt start level height s tx = some out) :
    TxValid start level s.map tx ∧
    (∃ key0 coin0,
      s.map.get tx.fromAddr = some (.account key0 coin0) ∧ tx.fees ≤ coin0 ∧
      Crypto.verifiesDigest Crypto.sha3_256 key0 (txDigest start level tx) tx.sign ∧
      out.paidMap = s.map.insert tx.fromAddr (.account tx.nextKey (coin0 - tx.fees))) ∧
    out.paidMap.sumBy State.Entry.coinVal + tx.fees.toNat = sumCoin s ∧
    (out.bodyOk = false → out.state.map = out.paidMap ∧ out.state.book = s.book ∧ out.trace = []) ∧
    ∃ stDone : Step2State,
      out.state.map = stDone.map ∧ out.trace = stDone.trace ∧
      stDone.stack = [] ∧ Step2LoopInv out.paidMap tx.fromAddr stDone := by
  unfold applyTxDetailed at hap
  cases hp : payAndRotate start level s.map tx with
  | none => simp [hp, bind, Option.bind] at hap
  | some paidMap =>
    obtain ⟨hval, key0, coin0, hfrom, hfee, hpm_eq⟩ :=
      (payAndRotate_eq_some_iff start level s.map tx paidMap).mp hp
    have ⟨_, sk, _, hsk, _, hsig⟩ := hval
    rw [hfrom] at hsk; injection hsk with hsk'; injection hsk' with hkeq _; subst hkeq
    obtain ⟨hcan_p, hnb_p, hcoin_p⟩ := payAndRotate_inv_and_coin hinv hp
    simp only [hp, bind, Option.bind] at hap
    cases he : execStep2 rt height paidMap s.book tx with
    | none =>
      simp only [he, Option.some.injEq] at hap; subst hap
      let st0 : Step2State := {
        map := paidMap, book := s.book, work := 0, far := NanoBend.FarState.init 0,
        metNodes := 0, codeCells := 0, reached := [], dirtyAddrs := [], freshStats := [],
        rootStat := bodyInitStatePVal, stack := [], trace := [] }
      exact ⟨hval, ⟨key0, coin0, hfrom, hfee, hsig, hpm_eq⟩, hcoin_p, fun _ => ⟨rfl, rfl, rfl⟩,
        ⟨st0, rfl, rfl, rfl, Step2LoopInv.of_rest hcan_p hnb_p rfl rfl rfl⟩⟩
    | some res =>
      rcases res with ⟨s', wL, cC, tr⟩
      simp only [he, Option.some.injEq] at hap; subst hap
      obtain ⟨stDone, hmap, _, htr, hstk, hd_inv⟩ := execStep2_inv hcan_p hnb_p he
      exact ⟨hval, ⟨key0, coin0, hfrom, hfee, hsig, hpm_eq⟩, hcoin_p,
        (fun hf => by cases hf), ⟨stDone, hmap, htr, hstk, hd_inv⟩⟩

/-! ## §5. Exported Theorems 1–5: Invariants, Custody, Collision Extractor, Conservation, Issuance -/

/-- **Theorem 1a (`applyTxDetailed_preserves_inv`)**: Every `applyTxDetailed` preserves `LedgerInv`. -/
theorem applyTxDetailed_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s) (hap : applyTxDetailed rt start level height s tx = some out) :
    LedgerInv out.state := by
  obtain ⟨_, _, _, _, stDone, hmap, _, hstk, hd_inv⟩ := applyTxDetailed_inv hinv hap
  refine ⟨hmap ▸ hd_inv.canonical, fun a hb => ?_⟩
  have hm := (hd_inv.busyIff a).mp (hmap ▸ hb); simp [hstk] at hm

/-- **Theorem 1b (`applyTx_preserves_inv`)**: Every `applyTx` preserves `LedgerInv`. -/
theorem applyTx_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {tx : Tx} (hinv : LedgerInv s)
    (hap : applyTx rt start level height s tx = some s') : LedgerInv s' := by
  obtain ⟨out, hd, rfl⟩ := Option.map_eq_some_iff.mp hap
  exact applyTxDetailed_preserves_inv hinv hd

theorem applyTxList_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {txns : List Tx} {fees : Nat} (hinv : LedgerInv s)
    (hap : applyTxList rt start level height s txns = some (s', fees)) : LedgerInv s' := by
  induction txns generalizing s fees with
  | nil => simp only [applyTxList, Option.some.injEq, Prod.mk.injEq] at hap; exact hap.1 ▸ hinv
  | cons tx rest ih =>
    simp only [applyTxList, bind, Option.bind] at hap
    cases h1 : applyTx rt start level height s tx with
    | none => simp [h1] at hap
    | some s1 =>
      simp only [h1] at hap; unwrap_opt hap; rename_i res h2; rcases res with ⟨_, _⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hap; obtain ⟨rfl, _⟩ := hap
      exact ih (applyTx_preserves_inv hinv h1) h2

theorem creditMiner_preserves_inv_and_coin {map map' : State.Trie State.Entry}
    {mine : Hash} {credit : Nat} (hcan : State.Trie.Canonical map) (hnb : NoBusyAtRest map)
    (hcm : creditMiner map mine credit = some map') :
    State.Trie.Canonical map' ∧ NoBusyAtRest map' ∧
    map'.sumBy State.Entry.coinVal = map.sumBy State.Entry.coinVal + credit ∧
    (∀ coin main stat, map.get mine = some (.contract coin main stat) →
      ∃ coin', map'.get mine = some (.contract coin' main stat)) := by
  have hcore : ∀ (newEntry : State.Entry),
      newEntry.coinVal = optVal State.Entry.coinVal (map.get mine) + credit →
      (map.insert mine newEntry).sumBy State.Entry.coinVal = map.sumBy State.Entry.coinVal + credit := by
    intro newEntry hv; have := sumBy_insert_optVal State.Entry.coinVal hcan mine newEntry; omega
  unfold creditMiner at hcm
  cases hget : map.get mine with
  | none =>
    simp only [hget] at hcm; unwrap_opt hcm; rename_i hlt; injection hcm with hcm; subst hcm
    exact ⟨hcan.insert _ _, hnb.insert _ _ (fun h => by cases h),
      hcore _ (by rw [hget]; simp [optVal, State.Entry.coinVal, u64_toNat_ofNat_of_lt hlt]),
      fun _ _ _ hc => by cases hc⟩
  | some entry =>
    cases entry with
    | account key coin =>
      simp only [hget] at hcm; unwrap_opt hcm; rename_i hlt; injection hcm with hcm; subst hcm
      exact ⟨hcan.insert _ _, hnb.insert _ _ (fun h => by cases h),
        hcore _ (by rw [hget]; dsimp [optVal, State.Entry.coinVal]; rw [u64_toNat_ofNat_of_lt hlt]),
        fun _ _ _ hc => by cases hc⟩
    | contract coin main stat =>
      simp only [hget] at hcm; unwrap_opt hcm; rename_i hlt; injection hcm with hcm; subst hcm
      exact ⟨hcan.insert _ _, hnb.insert _ _ (fun h => by cases h),
        hcore _ (by rw [hget]; dsimp [optVal, State.Entry.coinVal]; rw [u64_toNat_ofNat_of_lt hlt]),
        fun _ _ _ hc => by cases hc; exact ⟨_, State.Trie.get_insert_same _ _ _⟩⟩
    | busy => simp [hget] at hcm

/-- **Theorem 3a (`accountCustody` — Coin AND Key!)**. -/
theorem accountCustody {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s) (hap : applyTxDetailed rt start level height s tx = some out) :
    (∃ senderKey senderCoin,
      s.map.get tx.fromAddr = some (.account senderKey senderCoin) ∧ tx.fees ≤ senderCoin ∧
      Crypto.verifiesDigest Crypto.sha3_256 senderKey (txDigest start level tx) tx.sign) ∧
    (∀ a key coin, a ≠ tx.fromAddr → s.map.get a = some (.account key coin) →
      (∃ coin', out.state.map.get a = some (.account key coin') ∧ coin.toNat ≤ coin'.toNat) ∨
      (∃ maker mainIdx initIdx salt,
        ExecEvent.inst maker mainIdx initIdx salt a ∈ out.trace ∧ a = Crypto.hashWith maker salt)) := by
  obtain ⟨_, ⟨sk, sc, hsk, hsf, hsig, hpm_eq⟩, _, _, stDone, hmap, htr, _, hd_inv⟩ :=
    applyTxDetailed_inv hinv hap
  refine ⟨⟨sk, sc, hsk, hsf, hsig⟩, fun a key coin hne ha => ?_⟩
  have ha_paid : out.paidMap.get a = some (.account key coin) := by
    rw [hpm_eq, State.Trie.get_insert_ne s.map _ hne]; exact ha
  rw [hmap, htr]; exact (hd_inv.acctSafe a key coin hne ha_paid).imp id And.left

/-- **Theorem 3b (`inst_account_takeover_collision`, `Type`-valued, `0 Classical.choice`)**. -/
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

/-- **Theorem 4 (`contractCustody`)**: Pre-existing contracts preserve `main`, rollback on failure,
preserve `stat` when unentered, and satisfy exact `incomingContractSends` / `outgoingContractSends` flow. -/
theorem contractCustody {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome} (hinv : LedgerInv s)
    (hap : applyTxDetailed rt start level height s tx = some out)
    {c : Hash} {coin : UInt64} {main : Nat} {stat : NanoBend.Val}
    (hc : s.map.get c = some (.contract coin main stat)) :
    ∃ coin' stat',
      out.state.map.get c = some (.contract coin' main stat') ∧
      (out.bodyOk = false → coin' = coin ∧ stat' = stat) ∧
      ((∀ sender isRoot amt, ExecEvent.send sender isRoot c amt true ∉ out.trace) →
        stat' = stat ∧ coin.toNat ≤ coin'.toNat) ∧
      (coin'.toNat + outgoingContractSends out.trace c = coin.toNat + incomingContractSends out.trace c) := by
  obtain ⟨_, ⟨_, _, hfrom, _, _, hpm_eq⟩, _, hfail, stDone, hmap, htr, hstk, hd_inv⟩ :=
    applyTxDetailed_inv hinv hap
  have hc_ne_from : c ≠ tx.fromAddr := by rintro rfl; rw [hfrom] at hc; cases hc
  have hc_paid : out.paidMap.get c = some (.contract coin main stat) := by
    rw [hpm_eq, State.Trie.get_insert_ne s.map _ hc_ne_from]; exact hc
  obtain ⟨h1, h2, h3⟩ := hd_inv.contSafe c coin main stat hc_paid hc_ne_from
  obtain ⟨coin', stat', hcm⟩ : ∃ coin' stat', stDone.map.get c = some (.contract coin' main stat') := by
    rcases h1 with hm0 | ⟨f, hf, _⟩; exact hm0; simp [hstk] at hf
  refine ⟨coin', stat', hmap ▸ hcm, ?_, ?_, ?_⟩
  · intro hfb; obtain ⟨hm_fail, _, _⟩ := hfail hfb
    have hsame : out.state.map.get c = some (.contract coin' main stat') := hmap ▸ hcm
    rw [hm_fail, hc_paid] at hsame; cases hsame; exact ⟨rfl, rfl⟩
  · intro hno; have hun := h2 (htr ▸ hno); rw [hcm] at hun; cases hun; exact ⟨rfl, Nat.le_refl _⟩
  · rw [htr]; rw [hcm, hstk, stackCoinAt] at h3; simpa [State.Entry.coinVal] using h3

/-- **Theorem 5a (`txFeeConservationDetailed`)**: `sumCoin out.state + tx.fees.toNat = sumCoin s`. -/
theorem txFeeConservationDetailed {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome}
    (hinv : LedgerInv s) (hap : applyTxDetailed rt start level height s tx = some out) :
    sumCoin out.state + tx.fees.toNat = sumCoin s := by
  obtain ⟨_, _, hcoin_p, _, stDone, hmap, _, hstk, hd_inv⟩ := applyTxDetailed_inv hinv hap
  have hce := hd_inv.coinEq; rw [hstk, stackCoinSum, List.foldr_nil, Nat.add_zero] at hce
  unfold sumCoin; rw [hmap, hce]; exact hcoin_p

/-- **Theorem 5b (`txFeeConservation`)**: `sumCoin s' + tx.fees.toNat = sumCoin s`. -/
theorem txFeeConservation {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {tx : Tx} (hinv : LedgerInv s)
    (hap : applyTx rt start level height s tx = some s') :
    sumCoin s' + tx.fees.toNat = sumCoin s := by
  obtain ⟨out, hd, rfl⟩ := Option.map_eq_some_iff.mp hap
  exact txFeeConservationDetailed hinv hd

theorem applyTxList_feeConservation {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {txns : List Tx} {totalFees : Nat} (hinv : LedgerInv s)
    (hap : applyTxList rt start level height s txns = some (s', totalFees)) :
    sumCoin s' + totalFees = sumCoin s ∧
    (∀ c coin main stat, s.map.get c = some (.contract coin main stat) →
      ∃ coin' stat', s'.map.get c = some (.contract coin' main stat')) := by
  induction txns generalizing s totalFees with
  | nil =>
    simp only [applyTxList, Option.some.injEq, Prod.mk.injEq] at hap; obtain ⟨rfl, rfl⟩ := hap
    exact ⟨Nat.add_zero _, fun _ c _ st hc => ⟨c, st, hc⟩⟩
  | cons tx rest ih =>
    simp only [applyTxList, bind, Option.bind] at hap
    cases h1 : applyTx rt start level height s tx with
    | none => simp [h1] at hap
    | some s1 =>
      simp only [h1] at hap; unwrap_opt hap; rename_i res h2; rcases res with ⟨_, _⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hap; obtain ⟨rfl, rfl⟩ := hap
      have hc1 := txFeeConservation hinv h1
      obtain ⟨hc_rest, hcont_rest⟩ := ih (applyTx_preserves_inv hinv h1) h2
      refine ⟨by omega, fun c coin main stat hc => ?_⟩
      obtain ⟨out1, hd1, rfl⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨c1, st1, hcm1, _, _, _⟩ := contractCustody hinv hd1 hc
      exact hcont_rest c c1 main st1 hcm1

private theorem applyBlock_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {mine : Hash} {txns : List Tx} (hinv : LedgerInv s)
    (hap : applyBlock rt start level height s mine txns = some s') :
    LedgerInv s' ∧ BlockBudgetsOk txns ∧ sumCoin s' = sumCoin s + blockReward height ∧
    (∀ coin main stat, s.map.get mine = some (.contract coin main stat) →
      ∃ coin' stat', s'.map.get mine = some (.contract coin' main stat')) := by
  unfold applyBlock at hap
  cases hbud : checkBlockBudgets txns with
  | false => simp [hbud] at hap
  | true =>
    simp only [hbud, ↓reduceIte, bind, Option.bind] at hap
    unwrap_opt hap; rename_i res hlist; rcases res with ⟨sAfter, totalFees⟩
    unwrap_opt hap; rename_i mapFinal hcm; injection hap with hap; subst hap
    have hinv_after := applyTxList_preserves_inv hinv hlist
    obtain ⟨hcoin_list, hcont_list⟩ := applyTxList_feeConservation hinv hlist
    obtain ⟨hcan_f, hnb_f, hcoin_cm, hcont_cm⟩ :=
      creditMiner_preserves_inv_and_coin hinv_after.canonical hinv_after.noBusy hcm
    refine ⟨⟨hcan_f, hnb_f⟩, (checkBlockBudgets_iff txns).mp hbud, ?_, fun coin main stat hc => ?_⟩
    · unfold sumCoin at hcoin_list ⊢; dsimp only; omega
    · obtain ⟨c1, st1, hc1⟩ := hcont_list mine coin main stat hc
      obtain ⟨c2, hc2⟩ := hcont_cm c1 main st1 hc1; exact ⟨c2, st1, hc2⟩

/-- **Theorem 1c (`applyBlock_preserves_inv`)**: Every `applyBlock` preserves `LedgerInv`. -/
theorem applyBlock_preserves_inv {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {mine : Hash} {txns : List Tx} (hinv : LedgerInv s)
    (hap : applyBlock rt start level height s mine txns = some s') : LedgerInv s' :=
  (applyBlock_inv hinv hap).1

/-- **Theorem 5c (`blockExactIssuance`)**: Exact block issuance `blockReward height` and miner contract preservation. -/
theorem blockExactIssuance {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s s' : LedgerState} {mine : Hash} {txns : List Tx} (hinv : LedgerInv s)
    (hap : applyBlock rt start level height s mine txns = some s') :
    BlockBudgetsOk txns ∧ sumCoin s' = sumCoin s + blockReward height ∧
    (∀ coin main stat, s.map.get mine = some (.contract coin main stat) →
      ∃ coin' stat', s'.map.get mine = some (.contract coin' main stat')) :=
  (applyBlock_inv hinv hap).2

/-- Multi-block chain execution trace starting from empty Genesis (`LedgerState.genesis`). -/
inductive ChainTrace (rt : VmRuntime) (start level : UInt64) :
    Nat → LedgerState → List Tx → Prop where
  | genesis : ChainTrace rt start level 0 LedgerState.genesis []
  | step {h : Nat} {s s' : LedgerState} {hist txns : List Tx} {mine : Hash} :
      ChainTrace rt start level h s hist → applyBlock rt start level h s mine txns = some s' →
      ChainTrace rt start level (h + 1) s' (hist ++ txns)

/-- **Theorem 5d (`chainIssuanceBound`)**: `LedgerInv s ∧ sumCoin s = cumulativeReward h ∧ sumCoin s < 2^64`. -/
theorem chainIssuanceBound {rt : VmRuntime} {start level : UInt64}
    {h : Nat} {s : LedgerState} {hist : List Tx} (htr : ChainTrace rt start level h s hist) :
    LedgerInv s ∧ sumCoin s = cumulativeReward h ∧ sumCoin s < UInt64.size := by
  induction htr with
  | genesis => exact ⟨LedgerInv.genesis, rfl, cumulativeReward_lt_u64 0⟩
  | @step h0 _ s1 _ _ _ _ hap ih =>
    obtain ⟨hinv0, hsum0, _⟩ := ih; obtain ⟨_, hissu, _⟩ := blockExactIssuance hinv0 hap
    have hsum1 : sumCoin s1 = cumulativeReward (h0 + 1) := by simp only [cumulativeReward]; rw [hissu, hsum0]
    exact ⟨applyBlock_preserves_inv hinv0 hap, hsum1, hsum1 ▸ cumulativeReward_lt_u64 (h0 + 1)⟩

/-! ## §6. Nonce-Free One-Time Key Replay Freedom (`nonceFree_replayFreedom`) -/

/-- **Single-Step Key Rotation & Immediate Non-Replay (`singleStep_keyRotation`)**. -/
theorem singleStep_keyRotation {rt : VmRuntime} {start level : UInt64} {height : Nat}
    {s : LedgerState} {tx : Tx} {out : TxOutcome} {oldKey : Hash} {oldCoin : UInt64}
    (hinv : LedgerInv s) (hfrom : s.map.get tx.fromAddr = some (.account oldKey oldCoin))
    (hap : applyTxDetailed rt start level height s tx = some out) :
    ((∀ maker mainIdx initIdx salt,
        ExecEvent.inst maker mainIdx initIdx salt tx.fromAddr ∉ out.trace) →
      keyOf out.state tx.fromAddr = some tx.nextKey) ∧
    (tx.nextKey ≠ oldKey → ¬ TxValid start level out.state.map tx) := by
  obtain ⟨_, ⟨k0, c0, hk0, _, ⟨_, hopen0⟩, hpm_eq⟩, _, _, stDone, hmap, htr, hstk, hd_inv⟩ :=
    applyTxDetailed_inv hinv hap
  rw [hfrom] at hk0; injection hk0 with hk0'; injection hk0' with hkeq _; subst hkeq
  have hp_from : out.paidMap.get tx.fromAddr = some (.account tx.nextKey (c0 - tx.fees)) := by
    rw [hpm_eq, State.Trie.get_insert_same]
  rcases hd_inv.fromSafe tx.nextKey (c0 - tx.fees) hp_from with ⟨c', hmf⟩ | ⟨⟨mk, mI, iI, sl, hm, _⟩, hcs⟩
  · refine ⟨fun _ => by simp [keyOf, hmap, hmf], fun hne_key ⟨_, k2, _, hk2, _, _, hopen2⟩ => ?_⟩
    have hkeq : k2 = oldKey := hopen2.symm.trans hopen0; subst hkeq
    rw [hmap, hmf] at hk2; cases hk2; exact hne_key rfl
  · refine ⟨fun hno => absurd (htr ▸ hm) (hno mk mI iI sl), fun _ ⟨_, _, _, hk2, _⟩ => ?_⟩
    rcases hcs with ⟨_, _, _, hcm⟩ | hst
    · rw [hmap, hcm] at hk2; cases hk2
    · simp [hstk] at hst

/-- Helper characterizing how *any* `applyTx` can evolve an existing entry at `addr`. -/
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
  obtain ⟨out, hd, rfl⟩ := Option.map_eq_some_iff.mp hap
  obtain ⟨_, ⟨_, c1, _, _, _, hpm_eq⟩, _, _, stDone, hmap, _, hstk, hd_inv⟩ :=
    applyTxDetailed_inv hinv hd
  refine ⟨fun ⟨c, m, st, hc⟩ => ?_, fun k c ha => ⟨fun hne => ?_, fun heq => ?_⟩⟩
  · obtain ⟨c', st', hcm, _, _, _⟩ := contractCustody hinv hd hc; exact ⟨c', m, st', hcm⟩
  · have ha_paid : out.paidMap.get addr = some (.account k c) := by
      rw [hpm_eq, State.Trie.get_insert_ne s.map _ (Ne.symm hne), ha]
    rw [hmap]
    rcases hd_inv.acctSafe addr k c (Ne.symm hne) ha_paid with ⟨c', hma, _⟩ | ⟨_, hc0 | hst⟩
    · exact .inl ⟨c', hma⟩
    · exact .inr hc0
    · simp [hstk] at hst
  · subst heq
    have hp_from : out.paidMap.get tx.fromAddr = some (.account tx.nextKey (c1 - tx.fees)) := by
      rw [hpm_eq, State.Trie.get_insert_same]
    rw [hmap]
    rcases hd_inv.fromSafe tx.nextKey (c1 - tx.fees) hp_from with ⟨c', hmf⟩ | ⟨_, hc0 | hst⟩
    · exact .inl ⟨c', hmf⟩
    · exact .inr hc0
    · simp [hstk] at hst

/-- A multi-step sequence of applied transactions where every transaction chooses a fresh `nextKey`. -/
inductive FreshKeyTxTrace (rt : VmRuntime) (start level : UInt64) :
    LedgerState → (Hash → List Hash) → LedgerState → List Tx → Prop where
  | nil (s : LedgerState) (seen : Hash → List Hash) : FreshKeyTxTrace rt start level s seen s []
  | step {s0 s1 s2 : LedgerState} {seen : Hash → List Hash}
      {h : Nat} {tx : Tx} {rest : List Tx} {curKey : Hash} {curCoin : UInt64} :
      s0.map.get tx.fromAddr = some (.account curKey curCoin) →
      tx.nextKey ≠ curKey → tx.nextKey ∉ seen tx.fromAddr →
      applyTx rt start level h s0 tx = some s1 →
      FreshKeyTxTrace rt start level s1
        (fun a => if a = tx.fromAddr then curKey :: seen a else seen a) s2 rest →
      FreshKeyTxTrace rt start level s0 seen s2 (tx :: rest)

private theorem key_absent_persists {rt : VmRuntime} {start level : UInt64}
    {s1 s2 : LedgerState} {seen : Hash → List Hash} {txs : List Tx}
    (htr : FreshKeyTxTrace rt start level s1 seen s2 txs)
    (hinv1 : LedgerInv s1) (addr bannedKey : Hash) (hbanned_in_seen : bannedKey ∈ seen addr)
    (hcur : (∃ k c, s1.map.get addr = some (.account k c) ∧ k ≠ bannedKey) ∨
            (∃ c m st, s1.map.get addr = some (.contract c m st))) :
    (∀ tx ∈ txs, ¬ (tx.fromAddr = addr ∧
      Crypto.openKeySha3 tx.sign (txDigest start level tx) = bannedKey)) ∧
    ¬ (∃ c, s2.map.get addr = some (.account bannedKey c)) := by
  induction htr generalizing addr bannedKey with
  | nil =>
    refine ⟨by simp, fun ⟨_, ha⟩ => ?_⟩
    rcases hcur with ⟨_, _, hk, hne⟩ | ⟨_, _, _, hc0⟩
    · rw [hk] at ha; injection ha with ha'; injection ha' with hkeq _; exact hne hkeq
    · rw [hc0] at ha; cases ha
  | @step s0 sMid _ seen0 h tx0 _ curKey _ hfrom0 _ hnot_seen0 hap0 _ ih =>
    obtain ⟨_, _, _, hk0, _, _, hopen0⟩ : TxValid start level s0.map tx0 :=
      (valid_iff_applyTx_isSome rt start level h s0 tx0).mpr (Option.isSome_iff_exists.mpr ⟨sMid, hap0⟩)
    rw [hfrom0] at hk0; cases hk0
    have hnot_head : ¬ (tx0.fromAddr = addr ∧
        Crypto.openKeySha3 tx0.sign (txDigest start level tx0) = bannedKey) := by
      rintro ⟨rfl, hopen_eq⟩
      have hcur_eq : curKey = bannedKey := hopen0.symm.trans hopen_eq; subst hcur_eq
      rcases hcur with ⟨_, _, hk, hne⟩ | ⟨_, _, _, hc⟩
      · rw [hfrom0] at hk; cases hk; exact hne rfl
      · rw [hfrom0] at hc; cases hc
    have hbanned_next : bannedKey ∈ (if addr = tx0.fromAddr then curKey :: seen0 addr else seen0 addr) := by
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
          exact ((hevol_acct k c hk).2 rfl).imp
            (fun ⟨c', ha'⟩ => ⟨tx0.nextKey, c', ha', fun hnx => hnot_seen0 (hnx ▸ hbanned_in_seen)⟩) id
        · exact ((hevol_acct k c hk).1 hfa).imp (fun ⟨c', ha'⟩ => ⟨k, c', ha', hne⟩) id
      · exact .inr (hevol_cont hcont)
    obtain ⟨hrest_no, hend_no⟩ := ih (applyTx_preserves_inv hinv1 hap0) addr bannedKey hbanned_next hcur_mid
    exact ⟨fun tx hm => (List.mem_cons.mp hm).elim (fun he => he ▸ hnot_head) (hrest_no tx), hend_no⟩

/-- **Theorem 6a (`nonceFree_replayFreedom`)**: Executed transactions along `FreshKeyTxTrace` are
`Nodup` and invalid in `sFinal`. -/
theorem nonceFree_replayFreedom {rt : VmRuntime} {start level : UInt64}
    {s0 sFinal : LedgerState} {seen : Hash → List Hash} {txs : List Tx}
    (hinv0 : LedgerInv s0) (htr : FreshKeyTxTrace rt start level s0 seen sFinal txs) :
    txs.Nodup ∧ ∀ tx ∈ txs, ¬ TxValid start level sFinal.map tx := by
  induction htr with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | @step sA sB sC seen0 h tx0 _ curKey curCoin hfrom0 hne0 _ hap0 hrest ih =>
    have hinvB := applyTx_preserves_inv hinv0 hap0
    obtain ⟨hnodup_rest, hnot_valid_rest⟩ := ih hinvB
    obtain ⟨_, _, _, hk0, _, _, hopen0⟩ : TxValid start level sA.map tx0 :=
      (valid_iff_applyTx_isSome rt start level h sA tx0).mpr (Option.isSome_iff_exists.mpr ⟨sB, hap0⟩)
    rw [hfrom0] at hk0; cases hk0
    obtain ⟨_, hevol_acct⟩ := applyTx_key_evolution hinv0 hap0 tx0.fromAddr
    have hcurB : (∃ k c, sB.map.get tx0.fromAddr = some (.account k c) ∧ k ≠ curKey) ∨
        (∃ c m st, sB.map.get tx0.fromAddr = some (.contract c m st)) :=
      ((hevol_acct curKey curCoin hfrom0).2 rfl).imp (fun ⟨c', ha'⟩ => ⟨tx0.nextKey, c', ha', hne0⟩) id
    obtain ⟨hno_match_rest, hno_acct_end⟩ :=
      key_absent_persists hrest hinvB tx0.fromAddr curKey (by simp) hcurB
    have htx0_not_valid_end : ¬ TxValid start level sC.map tx0 := by
      rintro ⟨_, kEnd, cEnd, hkEnd, _, _, hopenEnd⟩
      exact hno_acct_end ⟨cEnd, (hopenEnd.symm.trans hopen0) ▸ hkEnd⟩
    exact ⟨List.nodup_cons.mpr ⟨fun hm => hno_match_rest tx0 hm ⟨rfl, hopen0⟩, hnodup_rest⟩,
      fun tx hm => (List.mem_cons.mp hm).elim (fun he => he ▸ htx0_not_valid_end) (hnot_valid_rest tx)⟩

/-! ## §7. Existential Bounded-Size, Bounded-Work Account Liveness (`neverStranded`) -/

private theorem nearWalk_le_of_sub {V : Type} [State.ValHash V] (addr : Hash) :
    ∀ {d : Nat} {t : State.Trie V}, State.Trie.SubtreeCanonical d t → (t.nearWalk addr).2 ≤ 256 - d
  | _, .empty, hsub => nomatch hsub
  | _, .leaf _ _ _, _ => by simp [State.Trie.nearWalk]
  | _, .node _ b _ l r, ⟨_, _, _, _, hl, hr, _, _⟩ => by
    unfold State.Trie.nearWalk; cases addr.bit b
    · have ih := nearWalk_le_of_sub addr hl; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have ih := nearWalk_le_of_sub addr hr; simp only [↓reduceIte]; omega

theorem walkNodes_le_256 {V : Type} [State.ValHash V] {t : State.Trie V}
    (hc : State.Trie.Canonical t) (addr : Hash) : t.walkNodes addr ≤ 256 := by
  rcases hc with rfl | hsub
  · simp [State.Trie.walkNodes, State.Trie.nearWalk]
  · exact nearWalk_le_of_sub addr hsub

private theorem walkSetNodes_le_of_sub {V : Type} [State.ValHash V] (split : Nat) (addr : Hash) :
    ∀ {d : Nat} {t : State.Trie V}, State.Trie.SubtreeCanonical d t → t.walkSetNodes split addr ≤ 256 - d
  | _, .empty, hsub => nomatch hsub
  | _, .leaf _ _ _, _ => by simp [State.Trie.walkSetNodes]
  | _, .node _ b _ l r, ⟨_, _, _, _, hl, hr, _, _⟩ => by
    unfold State.Trie.walkSetNodes; split
    · cases addr.bit b
      · have ih := walkSetNodes_le_of_sub split addr hl; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have ih := walkSetNodes_le_of_sub split addr hr; simp only [↓reduceIte]; omega
    · omega

theorem writeWalkNodes_le_512 {V : Type} [State.ValHash V] {t : State.Trie V}
    (hc : State.Trie.Canonical t) (addr : Hash) : t.writeWalkNodes addr ≤ 512 := by
  unfold State.Trie.writeWalkNodes
  have hw1 : (t.nearWalk addr).2 ≤ 256 := walkNodes_le_256 hc addr
  rcases hnw : t.nearWalk addr with ⟨near?, met1⟩
  have hm1 : met1 ≤ 256 := by simpa [hnw] using hw1
  cases near? with
  | none => dsimp only; omega
  | some atAddr =>
    rcases hc with rfl | hsub
    · simp [State.Trie.walkSetNodes] at hm1 ⊢; omega
    · have hw2 := walkSetNodes_le_of_sub ((State.Trie.diverge addr atAddr 0 256).getD 256) addr hsub
      dsimp only; omega

private theorem filter_not_add_filter_len {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (xs.filter (!p ·)).length + (xs.filter p).length = xs.length
  | [] => rfl
  | x :: rest => by
    have ih := filter_not_add_filter_len p rest
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

private theorem dirtyGo_sub_le {V : Type} [State.ValHash V] (f : Hash → V → Nat) (hf : ∀ a v, f a v ≤ 4) :
    ∀ {d : Nat} {t : State.Trie V}, State.Trie.SubtreeCanonical d t →
      ∀ (ds : List Hash), State.Trie.dirtyBatchCells.go f t ds ≤ (2 * (256 - d) + 8) * ds.length
  | _, .empty, hsub, _ => nomatch hsub
  | d, .leaf _ addr val, _, ds => by
    cases ds with
    | nil => simp [State.Trie.dirtyBatchCells.go]
    | cons _ rest =>
      simp only [State.Trie.dirtyBatchCells.go, List.length_cons]
      have h4 := hf addr val
      have h8 : 8 ≤ (2 * (256 - d) + 8) * (rest.length + 1) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      split <;> omega
  | d, .node _ b _ l r, ⟨hdb, hb256, _, _, hl, hr, _, _⟩, ds => by
    unfold State.Trie.dirtyBatchCells.go; dsimp only
    let dl := ds.filter fun a => !a.bit b; let dr := ds.filter fun a => a.bit b
    have hpart : dl.length + dr.length = ds.length := filter_not_add_filter_len (·.bit b) ds
    split
    · exact Nat.zero_le _
    · rename_i hne_empty
      have hpos : 1 ≤ ds.length := by cases ds with | nil => simp at hne_empty | cons _ _ => simp
      let K := 2 * (256 - (b + 1)) + 8
      have ihl := dirtyGo_sub_le f hf hl dl
      have ihr := dirtyGo_sub_le f hf hr dr
      calc 2 + State.Trie.dirtyBatchCells.go f l dl + State.Trie.dirtyBatchCells.go f r dr
        _ ≤ 2 + (K * dl.length + K * dr.length) := by
            rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.add_le_add ihl ihr) 2
        _ = 2 * 1 + K * ds.length := by rw [← Nat.mul_add, hpart, Nat.mul_one]
        _ ≤ 2 * ds.length + K * ds.length := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpos) _
        _ = (2 + K) * ds.length := (Nat.add_mul 2 K ds.length).symm
        _ ≤ (2 * (256 - d) + 8) * ds.length := Nat.mul_le_mul_right ds.length (by dsimp [K]; omega)

private theorem dirtyBatchCells_two_le {t : State.Trie State.Entry}
    (hc : State.Trie.Canonical t) (a b : Hash) :
    State.Trie.dirtyBatchCells (entryBodyNewCells []) t [a, b] ≤ 1040 := by
  unfold State.Trie.dirtyBatchCells; dsimp only
  have hlen : ([a, b].eraseDups).length ≤ 2 := by
    simp only [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, List.any_nil, List.any_cons, Bool.or_false]
    split <;> simp
  rcases hc with rfl | hsub
  · simp [State.Trie.dirtyBatchCells.go]
  · have h1 := dirtyGo_sub_le (entryBodyNewCells [])
      (fun _ e => by cases e <;> simp [entryBodyNewCells, lookupFreshStat?]) hsub ([a, b].eraseDups)
    omega

private theorem stateCells_insert_account {t : State.Trie State.Entry}
    (hc : State.Trie.Canonical t) {addr kNew : Hash} {cNew : UInt64} :
    (∀ kOld cOld, t.get addr = some (.account kOld cOld) →
      State.stateCells (t.insert addr (.account kNew cNew)) = State.stateCells t) ∧
    (1 ≤ t.entries → t.get addr = none →
      State.stateCells (t.insert addr (.account kNew cNew)) = State.stateCells t + 10) := by
  have hent := entries_insert hc addr (.account kNew cNew)
  have hsum := State.Trie.sumBy_insert (fun e : State.Entry => 4 + e.bodyCells) hc addr (.account kNew cNew)
  have hbNew : (State.Entry.account kNew cNew).bodyCells = 4 := rfl
  refine ⟨fun kOld cOld hget => ?_, fun hpos hget => ?_⟩
  · have hbOld : (State.Entry.account kOld cOld).bodyCells = 4 := rfl
    rw [hget] at hent hsum; dsimp only at hent hsum; rw [hbOld, hbNew] at hsum; unfold State.stateCells
    rw [show (t.insert addr (.account kNew cNew)).entries = t.entries by omega, Nat.add_right_cancel hsum]
  · rw [hget] at hent hsum; dsimp only at hent hsum; rw [hbNew] at hsum
    have hent_eq : (t.insert addr (.account kNew cNew)).entries = t.entries + 1 := by omega
    have hsum_eq : (t.insert addr (.account kNew cNew)).sumBy (fun e => 4 + e.bodyCells) =
        t.sumBy (fun e => 4 + e.bodyCells) + 8 := by omega
    have hne0 : t.entries ≠ 0 := by omega
    have hne1 : t.entries + 1 ≠ 0 := by omega
    unfold State.stateCells; rw [hent_eq, hsum_eq]; simp only [hne0, hne1, ↓reduceIte]; omega

private theorem bytesUpToZero_go_size (b : ByteArray) :
    ∀ (i : Nat) (acc : ByteArray),
      acc.size + (b.size - i) ≤ b.size → (State.bytesUpToZero.go b i acc).size ≤ b.size := by
  intro i acc hinv; unfold State.bytesUpToZero.go
  split
  · dsimp only; split
    · omega
    · apply bytesUpToZero_go_size b (i + 1) (acc.push b[i]); rw [ByteArray.size_push]; omega
  · omega
termination_by i _ => b.size - i

private theorem bytesUpToZero_size_le (b : ByteArray) : (State.bytesUpToZero b).size ≤ b.size :=
  bytesUpToZero_go_size b 0 ByteArray.empty (by change 0 + (b.size - 0) ≤ b.size; omega)

private theorem reachEntries_nil (b : State.Book) : b.reachEntries [] [] = (0, []) := by
  unfold State.Book.reachEntries; simp only [List.filterMap_nil, List.length_nil]
  generalize b.files.size * (b.entries.size + 1) + 0 + 1 = K; cases K <;> rfl

private theorem callTopMain_root_eq {rt : VmRuntime} {oldBook : State.Book} {tx : Tx}
    {height : UInt64} {st : Step2State} {stat : State.PVal} {coin : UInt64}
    {argmP pv : State.PVal} {w2 : Nat} {far2 : NanoBend.FarState}
    (hstk : st.stack = []) (hpay : workCall + st.metNodes * workNode ≤ st.work)
    (hrun : rt.runTxBody oldBook tx.body
      (allocMainCallArg stat tx.fromAddr coin height argmP st.far).1
      (st.work - (workCall + st.metNodes * workNode))
      (allocMainCallArg stat tx.fromAddr coin height argmP st.far).2 = some (pv, w2, far2)) :
    callTopMain rt oldBook tx height st stat coin argmP =
      some (pv, { st with work := w2, far := far2, metNodes := 0 }) := by
  unfold callTopMain; simp only [hpay, ↓reduceIte, hstk]
  rcases hal : allocMainCallArg stat tx.fromAddr coin height argmP st.far with ⟨arg, far1⟩
  simp only [hal] at hrun ⊢; rw [hrun]

/-- Continuation state `+$` after `Send` in a standard two-step transfer. -/
def afterSendStatPVal : State.PVal := .inj (.fresh 0) true .one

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

/-- Concrete witness `VmRuntime` supporting `SupportsTransferBody` for any `(recipient, sendAmt)`. -/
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
    intro _ _ arg _ _ _ _ _ h; unwrap_opt h
    cases arg with
    | tup _ st _ =>
      cases st with
      | inj _ side inner =>
        cases inner with
        | one =>
          cases side <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
            (obtain ⟨_, rfl, rfl⟩ := h; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩)
        | _ => cases side <;> cases h
      | _ => cases h
    | _ => cases h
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
      by simp [standardTransferRuntime, show 16 ≤ w by omega, allocMainCallArg, bodyInitStatePVal]⟩
  step_done := fun _ _ fromA h w far hw =>
    ⟨encodeIoPVal (.done afterSendStatPVal []), w - 16,
      (allocMainCallArg afterSendStatPVal fromA 0 h emptyDataPVal far).2,
      by omega, Nat.sub_le _ _, rfl, decodeIoActn?_encodeIoPVal _,
      by simp [standardTransferRuntime, show 16 ≤ w by omega, allocMainCallArg, afterSendStatPVal]⟩

/-- Unsigned transfer template used for salt grinding (`txDigest` does not read `sign`). -/
def mkUnsignedTransferTx (fromAddr nextKey : Hash) (fees : UInt64)
    (transferBody : ByteArray) (salt : UInt64) : Tx :=
  { fromAddr, nextKey, fees, work := 1048576,
    size := UInt64.ofNat (txEmptyBytes + transferBody.size + 14 * cellBytes),
    salt, body := transferBody, sign := default }

theorem txDigest_sign_irrel (start level : UInt64) (tx : Tx) (sig' : Crypto.Signature) :
    txDigest start level { tx with sign := sig' } = txDigest start level tx := rfl

/-- **Theorem 6b (`neverStranded` — Existential Block-Admissible Key Rotation & Coin Transfer)**. -/
theorem neverStranded {rt : VmRuntime} {start level : UInt64} (height : Nat)
    {s : LedgerState} (hinv : LedgerInv s) (hbook : s.book.HasGenesis)
    (hsupply : sumCoin s < UInt64.size)
    {fromAddr : Hash} {secret : Hash} {coin : UInt64}
    (hfrom : s.map.get fromAddr = some (.account (Crypto.pubkeySha3 secret) coin))
    {fees sendAmt : UInt64} (hfees : fees ≤ coin) (hamt : sendAmt ≤ coin - fees)
    {recipient : Hash} (hne : recipient ≠ fromAddr)
    (hrec_kind : s.map.get recipient = none ∨ ∃ rk rc, s.map.get recipient = some (.account rk rc))
    (nextKey : Hash) {transferBody : ByteArray}
    (hbody : SupportsTransferBody rt transferBody recipient sendAmt) {salt : UInt64}
    (hsalt : (txDigest start level
      (mkUnsignedTransferTx fromAddr nextKey fees transferBody salt)).byteSum = Crypto.signSum) :
    ∃ (tx : Tx) (out : TxOutcome),
      tx.fromAddr = fromAddr ∧ tx.nextKey = nextKey ∧ tx.fees = fees ∧
      tx.work.toNat ≤ blockWorkMax ∧ tx.size.toNat ≤ blockSizeMax ∧
      TxValid start level s.map tx ∧
      applyTxDetailed rt start level height s tx = some out ∧
      out.bodyOk = true ∧ keyOf out.state fromAddr = some nextKey ∧
      coinOf out.state fromAddr = coin.toNat - fees.toNat - sendAmt.toNat ∧
      coinOf out.state recipient = coinOf s recipient + sendAmt.toNat := by
  let uTx := mkUnsignedTransferTx fromAddr nextKey fees transferBody salt
  let tx : Tx := { uTx with sign := Crypto.signSha3 secret (txDigest start level uTx) }
  have hbody_le : transferBody.size ≤ 256 := hbody.body_short
  have htx_size_nat : tx.size.toNat = txEmptyBytes + transferBody.size + 14 * cellBytes := by
    apply UInt64.toNat_ofNat_of_lt
    simp only [txEmptyBytes, cellBytes]; have : 1128 + 256 + 14 * 16 < UInt64.size := by decide
    omega
  have htx_work_nat : tx.work.toNat = 1048576 := rfl
  have htx_work_le : tx.work.toNat ≤ blockWorkMax := by rw [htx_work_nat]; decide
  have htx_size_le : tx.size.toNat ≤ blockSizeMax := by
    rw [htx_size_nat]; simp only [txEmptyBytes, cellBytes, blockSizeMax]; omega
  have htx_bytes_le : tx.byteSize ≤ tx.size.toNat := by
    rw [htx_size_nat]; change txEmptyBytes + transferBody.size ≤ _; omega
  have hver : Crypto.verifiesDigest Crypto.sha3_256 (Crypto.pubkeySha3 secret)
      (txDigest start level tx) tx.sign := by
    rw [txDigest_sign_irrel]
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
  let hU64 := UInt64.ofNat height
  let initSt : Step2State := {
    map := paidMap, book := s.book, work := tx.work.toNat - 0,
    far := NanoBend.FarState.init tx.work.toNat, metNodes := 0, codeCells := 0,
    reached := [], dirtyAddrs := [], freshStats := [],
    rootStat := bodyInitStatePVal, stack := [], trace := [] }
  obtain ⟨pvSend, wAfter1, farAfter1, hwA1_lo, hwA1_hi, hcl1, hdec1_actn, hrun1⟩ :=
    hbody.step_send s.book hbook fromAddr hU64 (tx.work.toNat - 0 - (workCall + 0 * workNode))
      initSt.far (by rw [htx_work_nat]; decide)
  obtain ⟨argmP1, hdec1⟩ : ∃ argmP : State.PVal,
      decodeIoStep? pvSend = some (.exec (.send recipient sendAmt [] argmP) afterSendStatPVal) := by
    obtain ⟨step1, hdec1_step, hto⟩ :=
      Option.map_eq_some_iff.mp ((decodeIoStep?_map_toIoActn pvSend).trans hdec1_actn)
    cases step1 with
    | done _ _ _ => cases hto
    | exec actnP _ =>
      simp only [IoStepPVal.toIoActn, IoActn.exec.injEq] at hto; obtain ⟨ha, rfl⟩ := hto
      cases actnP with
      | send _ _ _ argmP =>
        simp only [ActnPVal.toActn, Actn.send.injEq] at ha; obtain ⟨rfl, rfl, rfl⟩ := ha
        exact ⟨argmP, hdec1_step⟩
      | _ => cases ha
  have hcall1 : callTopMain rt s.book tx hU64 initSt bodyInitStatePVal 0 emptyDataPVal =
      some (pvSend, { initSt with work := wAfter1, far := farAfter1, metNodes := 0 }) :=
    callTopMain_root_eq rfl (by dsimp [initSt]; rw [htx_work_nat]; decide) hrun1
  have hwA1_val_lo : 1047488 ≤ wAfter1 := by
    rw [htx_work_nat] at hwA1_lo; simp only [workCall] at hwA1_lo; omega
  let st0 : Step2State := { initSt with work := wAfter1, far := farAfter1, metNodes := 0 }
  let st0Saved := setTopStat st0 afterSendStatPVal
  let map1 := paidMap.insert fromAddr (.account nextKey (coin - fees - sendAmt))
  have hcan_1 : State.Trie.Canonical map1 := hcan_p.insert _ _
  have hm1_cells : State.stateCells map1 = State.stateCells paidMap :=
    (stateCells_insert_account hcan_p).1 _ _ hp_from
  have hm1_from : map1.get fromAddr = some (.account nextKey (coin - fees - sendAmt)) :=
    State.Trie.get_insert_same _ _ _
  have hm1_ent_pos : 1 ≤ map1.entries := by
    rw [entries_eq_sumBy_one]; have hg := get_le_sumBy (fun _ => 1) map1 fromAddr; rw [hm1_from] at hg; exact hg
  have hm1_rec : map1.get recipient = s.map.get recipient := by
    rw [State.Trie.get_insert_ne paidMap _ hne, State.Trie.get_insert_ne s.map _ hne]
  let metTotal := 0 + (paidMap.walkNodes fromAddr + paidMap.writeWalkNodes fromAddr) +
    map1.walkNodes recipient + map1.writeWalkNodes recipient
  have hmet_le : metTotal ≤ 1536 := by
    have := walkNodes_le_256 hcan_p fromAddr; have := writeWalkNodes_le_512 hcan_p fromAddr
    have := walkNodes_le_256 hcan_1 recipient; have := writeWalkNodes_le_512 hcan_1 recipient
    dsimp [metTotal]; omega
  have hws_le : workSend ≤ st0Saved.work := by change workSend ≤ wAfter1; simp only [workSend]; omega
  let farDeb := farAfter1.bump
    (State.statePutCells paidMap fromAddr (.account nextKey (coin - fees - sendAmt)))
  obtain ⟨recKey, newRecCoin, hcells_2, hrec_val, hsend_eq⟩ :
      ∃ rk nc,
        State.stateCells (map1.insert recipient (.account rk nc)) ≤ State.stateCells paidMap + 10 ∧
        nc.toNat = coinOf s recipient + sendAmt.toNat ∧
        stepSend tx st0Saved recipient sendAmt argmP1 = some (.answer {
          map := map1.insert recipient (.account rk nc), book := s.book, work := wAfter1 - workSend,
          far := farDeb.bump (State.statePutCells map1 recipient (.account rk nc)),
          metNodes := metTotal, codeCells := 0, reached := [], dirtyAddrs := [recipient, fromAddr],
          freshStats := [], rootStat := afterSendStatPVal, stack := [],
          trace := [.send fromAddr true recipient sendAmt false] }) := by
    rcases hrec_kind with hrec_none | ⟨rk, rc, hrec_acct⟩
    · refine ⟨recipient, sendAmt, ?_, by simp [coinOf, hrec_none], ?_⟩
      · rw [(stateCells_insert_account hcan_1).2 hm1_ent_pos (hm1_rec.trans hrec_none), hm1_cells]
        exact Nat.le_refl _
      · unfold stepSend; simp only [hws_le, ↓reduceIte]
        dsimp only [st0Saved, setTopStat, st0, initSt, currentSelf]
        simp only [show tx.fromAddr = fromAddr from rfl, hp_from, hamt, ↓reduceIte]
        rw [show paidMap.insert fromAddr (.account nextKey (coin - fees - sendAmt)) = map1 from rfl,
            hm1_rec, hrec_none]; rfl
    · have hfit : rc.toNat + sendAmt.toNat < UInt64.size := by
        have htwo := two_get_le_sumBy State.Entry.coinVal s.map hne
        rw [hrec_acct, hfrom] at htwo; simp only [State.Entry.coinVal] at htwo
        have hsub1 := UInt64.toNat_sub_of_le _ _ hfees
        have hamt_le : sendAmt.toNat ≤ (coin - fees).toNat := hamt
        unfold sumCoin at hsupply; omega
      refine ⟨rk, UInt64.ofNat (rc.toNat + sendAmt.toNat), ?_, ?_, ?_⟩
      · rw [(stateCells_insert_account hcan_1).1 _ _ (hm1_rec.trans hrec_acct), hm1_cells]; omega
      · rw [u64_toNat_ofNat_of_lt hfit]; simp [coinOf, hrec_acct, State.Entry.coinVal]
      · unfold stepSend; simp only [hws_le, ↓reduceIte]
        dsimp only [st0Saved, setTopStat, st0, initSt, currentSelf]
        simp only [show tx.fromAddr = fromAddr from rfl, hp_from, hamt, ↓reduceIte]
        rw [show paidMap.insert fromAddr (.account nextKey (coin - fees - sendAmt)) = map1 from rfl,
            hm1_rec, hrec_acct]; simp only [hfit, ↓reduceIte]; rfl
  let map2 := map1.insert recipient (.account recKey newRecCoin)
  let farSend := farDeb.bump (State.statePutCells map1 recipient (.account recKey newRecCoin))
  have hcan_2 : State.Trie.Canonical map2 := hcan_1.insert _ _
  have hm2_from : map2.get fromAddr = some (.account nextKey (coin - fees - sendAmt)) :=
    (State.Trie.get_insert_ne map1 _ hne.symm).trans hm1_from
  have hm2_rec : coinOf { map := map2, book := s.book } recipient = coinOf s recipient + sendAmt.toNat := by
    simp [coinOf, map2, State.Trie.get_insert_same, State.Entry.coinVal, hrec_val]
  let st1 : Step2State := {
    map := map2, book := s.book, work := wAfter1 - workSend, far := farSend,
    metNodes := metTotal, codeCells := 0, reached := [], dirtyAddrs := [recipient, fromAddr],
    freshStats := [], rootStat := afterSendStatPVal, stack := [],
    trace := [.send fromAddr true recipient sendAmt false] }
  have hpay2 : workCall + st1.metNodes * workNode ≤ st1.work := by
    dsimp [st1]; simp only [workCall, workNode, workSend]; omega
  obtain ⟨pvDone, wAfter2, farAfter2, hwA2_lo, hwA2_hi, hcl2, hdec2_actn, hrun2⟩ :=
    hbody.step_done s.book hbook fromAddr hU64 (st1.work - (workCall + st1.metNodes * workNode))
      st1.far (by dsimp [st1]; simp only [workCall, workNode, workSend]; omega)
  obtain ⟨retrP2, hdec2⟩ : ∃ retrP : State.PVal,
      decodeIoStep? pvDone = some (.done afterSendStatPVal [] retrP) := by
    obtain ⟨step2, hdec2_step, hto⟩ :=
      Option.map_eq_some_iff.mp ((decodeIoStep?_map_toIoActn pvDone).trans hdec2_actn)
    cases step2 with
    | exec _ _ => cases hto
    | done _ _ xsP =>
      simp only [IoStepPVal.toIoActn, IoActn.done.injEq] at hto
      obtain ⟨rfl, rfl⟩ := hto; exact ⟨xsP, hdec2_step⟩
  have hcall2 : callTopMain rt s.book tx hU64 st1 (getTopStat st1) 0 emptyDataPVal =
      some (pvDone, { st1 with work := wAfter2, far := farAfter2, metNodes := 0 }) :=
    callTopMain_root_eq rfl hpay2 hrun2
  let st2 : Step2State := { st1 with work := wAfter2, far := farAfter2, metNodes := 0 }
  let stDone := setTopStat st2 afterSendStatPVal
  have hloop1 : execLoop rt s.book tx hU64 pvSend st0 = some stDone := by
    rw [execLoop]; simp only [hdec1]
    rw [show setTopStat st0 afterSendStatPVal = st0Saved from rfl, hsend_eq]; dsimp only
    rw [hcall2]; dsimp only; rw [execLoop]; simp [hdec2, st2, st1, stDone]
  have hwA2_big : 800000 ≤ wAfter2 := by
    dsimp [st1] at hwA2_lo; simp only [workCall, workNode, workSend] at hwA2_lo; omega
  have hdirty_le := dirtyBatchCells_two_le hcan_2 recipient fromAddr
  have hkeep_ok :
      State.Trie.dirtyBatchCells (entryBodyNewCells []) map2 [recipient, fromAddr] * keepWorkPerCell ≤ wAfter2 := by
    simp only [keepWorkPerCell]; omega
  have hbudget_14 : (tx.size.toNat - tx.byteSize) / cellBytes = 14 := by
    rw [htx_size_nat]; change (_ - (txEmptyBytes + transferBody.size)) / cellBytes = 14
    simp only [cellBytes]; omega
  have hsize_ok : State.stateCells map2 + 0 ≤ State.stateCells paidMap + (tx.size.toNat - tx.byteSize) / cellBytes := by
    rw [hbudget_14]; dsimp [map2]; omega
  have hcold_eq : farAfter2.coldLeft = tx.work.toNat := by rw [hcl2]; exact hcl1
  have hwA2_le_tx : wAfter2 ≤ tx.work.toNat := by dsimp [st1] at hwA2_hi; omega
  have hsrc_le : (State.bytesUpToZero tx.body).size ≤ txBodyMax := by
    have := bytesUpToZero_size_le transferBody; simp only [txBodyMax]
    change (State.bytesUpToZero transferBody).size ≤ _; omega
  have hstep2_ok :
      execStep2 rt height paidMap s.book tx =
        some ({ map := map2, book := s.book },
          wAfter2 - State.Trie.dirtyBatchCells (entryBodyNewCells []) map2 [recipient, fromAddr] * keepWorkPerCell,
          0, [.send fromAddr true recipient sendAmt false]) := by
    unfold execStep2
    simp only [hsrc_le, ↓reduceIte]
    rw [show tx.body = transferBody from rfl, hbody.body_loads s.book hbook]
    dsimp only; rw [reachEntries_nil s.book]
    simp only [Nat.zero_le, ↓reduceIte]
    dsimp only [initSt] at hcall1; rw [hcall1]; dsimp only
    dsimp only [st0, initSt] at hloop1; rw [hloop1]
    dsimp only [stDone, setTopStat, st2, st1]
    simp only [hkeep_ok, hsize_ok, ↓reduceIte, hcold_eq, Nat.min_def]
    split
    · rfl
    · omega
  let out : TxOutcome := {
    state := { map := map2, book := s.book }, paidMap := paidMap, bodyOk := true,
    workLeft := wAfter2 - State.Trie.dirtyBatchCells (entryBodyNewCells []) map2 [recipient, fromAddr] * keepWorkPerCell,
    codeCells := 0, trace := [.send fromAddr true recipient sendAmt false] }
  refine ⟨tx, out, rfl, rfl, rfl, htx_work_le, htx_size_le, hvalid, ?_, rfl, ?_, ?_, hm2_rec⟩
  · unfold applyTxDetailed; simp [out, hp, hstep2_ok, bind, Option.bind]
  · simp [out, keyOf, hm2_from]
  · simp only [out, coinOf, hm2_from, State.Entry.coinVal,
      UInt64.toNat_sub_of_le _ _ hamt, UInt64.toNat_sub_of_le _ _ hfees]

end Kindliad.Ledger
