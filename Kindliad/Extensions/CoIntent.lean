import Kindliad.Bytes
import Kindliad.Crypto.Sha3

/-!
# `Receipt ⊣ Intent` (`CoIntent`) & Atomic Shapley–Scarf Ring Settlement

Mechanizes intent-centric settlement *above* Kindelia's first-order pure `IO S` contract substrate
(`DIVERGENCE.md` §1), demonstrating why pure first-order state contracts require zero consensus TCB
bloat, reentrancy, or higher-order VM callbacks to express multi-party coordination:

1. **4-Face `CoIntent` & Affine One-Shot `EscrowLock`**:
   - Boundary (`offered : AssetAmt`, `wantedToken : Hash`, `minWanted : Nat`)
   - Predicate (`predicate : Nat → Hash → Bool` — decidable NanoBend fill check over
     `(deliveredAmt, witnessHash)`)
   - Resource (`EscrowLock`: `.open CoIntent | .filled FillReceipt | .cancelled`)
   - Validity (`deadlineHeight : Nat`)
2. **Authenticated Discharge, Affinity, Conservation & Third-Party Custody**:
   - Explicit binding of authenticated `(caller : Hash)` (`fromAddr`) and consensus
     `(blockHeight : Nat)` from Kindelia's `main` contract tuple `(stat, fromAddr, coin, height, argm)`
   - `fulfill_requires_predicate_and_deadline`
   - `no_double_fulfill`
   - `fulfill_conserves` & `stepCoIntentContract_conserves`
   - `coIntent_thirdParty_custody`: no third-party account `acct ≠ caller` can ever lose free balance
     across any `stepCoIntentContract` transition
3. **`FIND` vs `VERIFY` Separation (`solver_untrusted_soundness`)**:
   Arbitrary untrusted off-chain solver search `find : EscrowState → CandidateSolution` composed
   with small deterministic on-chain `verifyAndSettle` guarantees maker satisfaction, deadline
   compliance, and token conservation.
4. **$N$-Party Shapley–Scarf Ring Settlement (`settleRing_atomic_and_conserves`)**:
   Circular $N$-party settlement (`legs.length ≥ 2`) requiring `0` external solver liquidity,
   proved all-or-nothing atomic, individually rational (satisfying every leg), and conserving every
   token exactly.
5. **Negative Floor (`uncheckedSolver_violates_intent`)**:
   Omitting the on-chain `ci.predicate` check allows an adversarial solver to drain `ci.offered`
   while violating the maker's fill predicate.
-/

namespace Kindliad.Extensions

/-! ## §1. 4-Face `CoIntent`, Dual `FillReceipt`, and Affine `EscrowLock` -/

/-- Quantity of a 32-byte Kindelia token/contract identifier. -/
structure AssetAmt where
  token : Hash
  amount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A 4-face Co-Intent (`Receipt ⊣ Intent` co-receipt carrying a typed fill hole):
1. **Boundary**: offers `offered : AssetAmt` demanding `≥ minWanted` of `wantedToken`.
2. **Predicate**: `predicate : Nat → Hash → Bool`, decidable NanoBend-evaluatable fill check over
   `(deliveredAmt, witnessHash)`.
3. **Resource**: backed by a one-shot affine `EscrowLock` in `EscrowState`.
4. **Validity**: `deadlineHeight : Nat` block-height window. -/
structure CoIntent where
  id : Hash
  maker : Hash
  offered : AssetAmt
  wantedToken : Hash
  minWanted : Nat
  predicate : Nat → Hash → Bool
  deadlineHeight : Nat

instance : Inhabited CoIntent where
  default := {
    id := Hash.zero
    maker := Hash.zero
    offered := default
    wantedToken := Hash.zero
    minWanted := 0
    predicate := fun _ _ => false
    deadlineHeight := 0
  }

/-- Discharging receipt produced when an open `CoIntent` is annihilated by a valid fill. -/
structure FillReceipt where
  intentId : Hash
  solver : Hash
  deliveredAmt : Nat
  witnessHash : Hash
  settledHeight : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Affine one-shot lifecycle of an escrowed intent (`EscrowLock`):
`.open ci` holds `ci.offered` locked in escrow; `.filled rec` and `.cancelled` consume the lock
permanently (`no_double_fulfill`). -/
inductive EscrowLock where
  | open (ci : CoIntent)
  | filled (rec : FillReceipt)
  | cancelled

abbrev IntentStatus := EscrowLock

instance : Inhabited EscrowLock := ⟨.cancelled⟩

/-! ## §2. `IntentBook`, `BalanceSheet`, `EscrowState`, and Token Accounting -/

/-- Contract intent book mapping `intentId : Hash` to its `EscrowLock` state. -/
abbrev IntentBook := List (Hash × EscrowLock)

/-- Free account token ledger mapping `(account, token)` entries to `Nat` balances. -/
abbrev BalanceSheet := List ((Hash × Hash) × Nat)

/-- Pure first-order contract state `S` (`IO S` state payload) for the `CoIntent` settlement book. -/
structure EscrowState where
  book : IntentBook
  balances : BalanceSheet
  deriving Inhabited

namespace IntentBook

/-- Look up the first matching `EscrowLock` for `id`. -/
def lookup : IntentBook → Hash → Option EscrowLock
  | [], _ => none
  | (k, lock) :: rest, id =>
    if k == id then some lock else lookup rest id

/-- Update the first matching `(id, _)` entry in `book` to `(id, newLock)`. -/
def setStatus : IntentBook → Hash → EscrowLock → IntentBook
  | [], _, _ => []
  | (k, lock) :: rest, id, newLock =>
    if k == id then (k, newLock) :: rest
    else (k, lock) :: setStatus rest id newLock

theorem lookup_setStatus_self {book : IntentBook} {id : Hash} {oldLock : EscrowLock}
    (newLock : EscrowLock) (hlook : book.lookup id = some oldLock) :
    (book.setStatus id newLock).lookup id = some newLock := by
  induction book with
  | nil => simp [lookup] at hlook
  | cons hd rest ih =>
    rcases hd with ⟨k, lock⟩
    unfold lookup at hlook
    unfold setStatus
    split at hlook
    · rename_i heq
      simp [heq, lookup]
    · rename_i hne
      simp [hne, lookup, ih hlook]

theorem lookup_setStatus_ne (book : IntentBook) {id id' : Hash} (newLock : EscrowLock)
    (hne : id' ≠ id) :
    (book.setStatus id newLock).lookup id' = book.lookup id' := by
  induction book with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, lock⟩
    unfold setStatus lookup
    by_cases hk : k = id
    · subst hk
      have hne' : (k == id') = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp [hne']
    · have hk' : (k == id) = false := beq_eq_false_iff_ne.mpr hk
      simp only [hk', Bool.false_eq_true, ↓reduceIte]
      by_cases hk2 : k == id'
      · simp [hk2]
      · simp [hk2, ih]

end IntentBook

/-- Escrowed amount of `tok` held inside a single `EscrowLock`. -/
def lockEscrowedAmt (lock : EscrowLock) (tok : Hash) : Nat :=
  match lock with
  | .open ci => if ci.offered.token == tok then ci.offered.amount else 0
  | .filled _ => 0
  | .cancelled => 0

/-- Total escrowed quantity of `tok` across `book`. -/
def sumEscrowedToken : IntentBook → Hash → Nat
  | [], _ => 0
  | (_, lock) :: rest, tok => lockEscrowedAmt lock tok + sumEscrowedToken rest tok

theorem sumEscrowedToken_setStatus_release {book : IntentBook} {id : Hash} {ci : CoIntent}
    {newLock : EscrowLock} (hlook : book.lookup id = some (.open ci))
    (hrel : ∀ t, lockEscrowedAmt newLock t = 0) (tok : Hash) :
    sumEscrowedToken book tok =
      (if ci.offered.token == tok then ci.offered.amount else 0) +
        sumEscrowedToken (book.setStatus id newLock) tok := by
  induction book with
  | nil => simp [IntentBook.lookup] at hlook
  | cons hd rest ih =>
    rcases hd with ⟨k, lock⟩
    unfold IntentBook.lookup at hlook
    unfold IntentBook.setStatus
    split at hlook
    · rename_i heq
      injection hlook with hlock
      subst hlock
      simp only [heq, ↓reduceIte, sumEscrowedToken]
      rw [hrel tok]
      dsimp only [lockEscrowedAmt]
      omega
    · rename_i hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, sumEscrowedToken]
      have hrec := ih hlook
      omega

/-- Free balance of `(acct, tok)` in `bs`. -/
def balanceOf : BalanceSheet → Hash → Hash → Nat
  | [], _, _ => 0
  | ((a, t), amt) :: rest, acct, tok =>
    (if a == acct && t == tok then amt else 0) + balanceOf rest acct tok

/-- Total free quantity of `tok` across all accounts in `bs`. -/
def sumFreeToken : BalanceSheet → Hash → Nat
  | [], _ => 0
  | ((_, t), amt) :: rest, tok =>
    (if t == tok then amt else 0) + sumFreeToken rest tok

/-- Credit `delta` units of `tok` to `acct` in `bs`. -/
def creditBal : BalanceSheet → Hash → Hash → Nat → BalanceSheet
  | [], acct, tok, delta => [((acct, tok), delta)]
  | ((a, t), amt) :: rest, acct, tok, delta =>
    if a == acct && t == tok then
      ((a, t), amt + delta) :: rest
    else
      ((a, t), amt) :: creditBal rest acct tok delta

/-- Debit `delta` units of `tok` from `acct` in `bs` (exact when `delta ≤ balanceOf bs acct tok`). -/
def debitBal : BalanceSheet → Hash → Hash → Nat → BalanceSheet
  | [], _, _, _ => []
  | ((a, t), amt) :: rest, acct, tok, delta =>
    if a == acct && t == tok then
      if delta ≤ amt then
        ((a, t), amt - delta) :: rest
      else
        ((a, t), 0) :: debitBal rest acct tok (delta - amt)
    else
      ((a, t), amt) :: debitBal rest acct tok delta

theorem balanceOf_le_sumFreeToken (bs : BalanceSheet) (acct tok : Hash) :
    balanceOf bs acct tok ≤ sumFreeToken bs tok := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons hd rest ih =>
    rcases hd with ⟨⟨a, t⟩, amt⟩
    simp only [balanceOf, sumFreeToken]
    by_cases ha : a == acct <;> by_cases ht : t == tok <;> simp [ha, ht] <;> omega

theorem balanceOf_creditBal (bs : BalanceSheet) (acct tok : Hash) (delta : Nat) (a t : Hash) :
    balanceOf (creditBal bs acct tok delta) a t =
      balanceOf bs a t + (if a == acct && t == tok then delta else 0) := by
  induction bs with
  | nil =>
    simp only [creditBal, balanceOf]
    by_cases ha : a = acct <;> by_cases ht : t = tok
    · subst ha; subst ht; simp
    · simp [ha, ht, Ne.symm ht]
    · simp [ha, Ne.symm ha]
    · simp [ha, Ne.symm ha]
  | cons hd rest ih =>
    rcases hd with ⟨⟨a0, t0⟩, amt⟩
    unfold creditBal
    by_cases h0 : a0 = acct ∧ t0 = tok
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, balanceOf]
      by_cases ha : a = a0 <;> by_cases ht : t = t0
      · subst ha; subst ht; simp; omega
      · simp [ha, ht, Ne.symm ht]
      · simp [ha, Ne.symm ha]
      · simp [ha, Ne.symm ha]
    · have h0b : (a0 == acct && t0 == tok) = false := by
        cases ha0 : a0 == acct <;> cases ht0 : t0 == tok <;> simp_all
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte, balanceOf, ih]
      omega

theorem sumFreeToken_creditBal (bs : BalanceSheet) (acct tok : Hash) (delta : Nat) (t : Hash) :
    sumFreeToken (creditBal bs acct tok delta) t =
      sumFreeToken bs t + (if t == tok then delta else 0) := by
  induction bs with
  | nil =>
    simp only [creditBal, sumFreeToken]
    by_cases ht : t = tok
    · subst ht; simp
    · simp [ht, Ne.symm ht]
  | cons hd rest ih =>
    rcases hd with ⟨⟨a0, t0⟩, amt⟩
    unfold creditBal
    by_cases h0 : a0 == acct && t0 == tok
    · simp only [h0, ↓reduceIte, sumFreeToken]
      have ht0 : t0 = tok := eq_of_beq (Bool.and_eq_true_iff.mp h0).2
      subst ht0
      by_cases ht : t = t0
      · subst ht; simp; omega
      · simp [ht, Ne.symm ht]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, sumFreeToken, ih]
      omega

theorem balanceOf_debitBal (bs : BalanceSheet) (acct tok : Hash) (delta : Nat)
    (hle : delta ≤ balanceOf bs acct tok) (a t : Hash) :
    balanceOf (debitBal bs acct tok delta) a t =
      if a == acct && t == tok then balanceOf bs a t - delta else balanceOf bs a t := by
  induction bs generalizing delta with
  | nil =>
    simp only [balanceOf] at hle
    have hd0 : delta = 0 := by omega
    subst hd0
    simp [debitBal, balanceOf]
  | cons hd rest ih =>
    rcases hd with ⟨⟨a0, t0⟩, amt⟩
    unfold debitBal
    by_cases h0 : a0 = acct ∧ t0 = tok
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [balanceOf, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hle ⊢
      by_cases hda : delta ≤ amt
      · simp only [hda, ↓reduceIte, balanceOf]
        by_cases ha : a = a0 <;> by_cases ht : t = t0
        · subst ha; subst ht; simp; omega
        · simp [ha, ht, Ne.symm ht]
        · simp [ha, Ne.symm ha]
        · simp [ha, Ne.symm ha]
      · simp only [hda, ↓reduceIte, balanceOf]
        have hrem : delta - amt ≤ balanceOf rest a0 t0 := by omega
        rw [ih (delta - amt) hrem]
        by_cases ha : a = a0 <;> by_cases ht : t = t0
        · subst ha; subst ht; simp; omega
        · simp [ha, ht, Ne.symm ht]
        · simp [ha, Ne.symm ha]
        · simp [ha, Ne.symm ha]
    · have h0b : (a0 == acct && t0 == tok) = false := by
        cases ha0 : a0 == acct <;> cases ht0 : t0 == tok <;> simp_all
      simp only [balanceOf, h0b, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hle
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte, balanceOf, ih delta hle]
      by_cases hat : a == acct && t == tok
      · have ha : a = acct := eq_of_beq (Bool.and_eq_true_iff.mp hat).1
        have ht : t = tok := eq_of_beq (Bool.and_eq_true_iff.mp hat).2
        subst ha; subst ht
        simp [h0b]
      · simp [hat]

theorem sumFreeToken_debitBal (bs : BalanceSheet) (acct tok : Hash) (delta : Nat)
    (hle : delta ≤ balanceOf bs acct tok) (t : Hash) :
    sumFreeToken (debitBal bs acct tok delta) t =
      if t == tok then sumFreeToken bs t - delta else sumFreeToken bs t := by
  induction bs generalizing delta with
  | nil =>
    simp only [balanceOf] at hle
    have hd0 : delta = 0 := by omega
    subst hd0
    simp [debitBal, sumFreeToken]
  | cons hd rest ih =>
    rcases hd with ⟨⟨a0, t0⟩, amt⟩
    unfold debitBal
    by_cases h0 : a0 = acct ∧ t0 = tok
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [balanceOf, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hle ⊢
      by_cases hda : delta ≤ amt
      · simp only [hda, ↓reduceIte, sumFreeToken]
        by_cases ht : t = t0
        · subst ht; simp; omega
        · simp [ht, Ne.symm ht]
      · simp only [hda, ↓reduceIte, sumFreeToken]
        have hrem : delta - amt ≤ balanceOf rest a0 t0 := by omega
        have hsum_ge : balanceOf rest a0 t0 ≤ sumFreeToken rest t0 :=
          balanceOf_le_sumFreeToken rest a0 t0
        rw [ih (delta - amt) hrem]
        by_cases ht : t = t0
        · subst ht; simp; omega
        · simp [ht, Ne.symm ht]
    · have h0b : (a0 == acct && t0 == tok) = false := by
        cases ha0 : a0 == acct <;> cases ht0 : t0 == tok <;> simp_all
      simp only [balanceOf, h0b, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hle
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte, sumFreeToken, ih delta hle]
      by_cases ht : t = tok
      · subst ht
        have hsum_ge : balanceOf rest acct t ≤ sumFreeToken rest t :=
          balanceOf_le_sumFreeToken rest acct t
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · simp [ht]

namespace EscrowState

/-- Look up the `EscrowLock` of intent `id`. -/
def lookup (s : EscrowState) (id : Hash) : Option EscrowLock :=
  s.book.lookup id

/-- Free balance of `(acct, tok)` in `s`. -/
def balance (s : EscrowState) (acct tok : Hash) : Nat :=
  balanceOf s.balances acct tok

end EscrowState

/-- Total circulating + escrowed supply of `tok` across all accounts and open `EscrowLock`s. -/
def totalToken (s : EscrowState) (tok : Hash) : Nat :=
  sumFreeToken s.balances tok + sumEscrowedToken s.book tok

/-! ## §3. `openIntent`, `fulfill`, `cancel`, & Core Conservation / Affinity / Custody Theorems -/

/-- Open a new `CoIntent` authenticated by `caller : Hash` (`fromAddr` from Kindelia's `main`
environment): requires `caller == ci.maker` and locks `ci.offered` from `ci.maker`'s free balance
into a fresh `.open ci` escrow entry. -/
def openIntent (caller : Hash) (s : EscrowState) (ci : CoIntent) : Option EscrowState :=
  if caller == ci.maker then
    match s.lookup ci.id with
    | none =>
      if decide (ci.offered.amount ≤ s.balance ci.maker ci.offered.token) then
        let b' := debitBal s.balances ci.maker ci.offered.token ci.offered.amount
        some { book := (ci.id, .open ci) :: s.book, balances := b' }
      else
        none
    | some _ => none
  else
    none

/-- Fulfill an open `CoIntent` at authenticated `caller : Hash` and consensus block `height`:
verifies `caller == solver`, deadline `height ≤ ci.deadlineHeight`, minimum wanted amount, NanoBend
fill predicate `ci.predicate`, and solver solvency, then atomically delivers `deliveredAmt` of
`ci.wantedToken` from `solver` to `ci.maker`, releases `ci.offered` to `solver`, and transitions
`id` from `.open ci` to `.filled fillRec`. -/
def fulfill (caller : Hash) (s : EscrowState) (id solver : Hash) (deliveredAmt : Nat)
    (witness : Hash) (height : Nat) : Option EscrowState :=
  if caller == solver then
    match s.lookup id with
    | some (.open ci) =>
      if decide (height ≤ ci.deadlineHeight) &&
         decide (ci.minWanted ≤ deliveredAmt) &&
         ci.predicate deliveredAmt witness &&
         decide (deliveredAmt ≤ s.balance solver ci.wantedToken) then
        let fillRec : FillReceipt := {
          intentId := id
          solver := solver
          deliveredAmt := deliveredAmt
          witnessHash := witness
          settledHeight := height
        }
        let b1 := debitBal s.balances solver ci.wantedToken deliveredAmt
        let b2 := creditBal b1 ci.maker ci.wantedToken deliveredAmt
        let b3 := creditBal b2 solver ci.offered.token ci.offered.amount
        let book' := s.book.setStatus id (.filled fillRec)
        some { book := book', balances := b3 }
      else
        none
    | _ => none
  else
    none

/-- Cancel an open `CoIntent` at authenticated `(caller, height)` (by `caller == ci.maker`, or
permissionlessly once `ci.deadlineHeight < height`) and refund `ci.offered` from escrow back to
`ci.maker`. -/
def cancel (caller : Hash) (s : EscrowState) (id : Hash) (height : Nat) : Option EscrowState :=
  match s.lookup id with
  | some (.open ci) =>
    if caller == ci.maker || decide (ci.deadlineHeight < height) then
      let b' := creditBal s.balances ci.maker ci.offered.token ci.offered.amount
      let book' := s.book.setStatus id .cancelled
      some { book := book', balances := b' }
    else
      none
  | _ => none

/-- **Caller, Predicate & Deadline Gate (`fulfill_requires_predicate_and_deadline`)**:
`fulfill` succeeds iff `caller = solver`, `id` is `.open ci`, `height ≤ ci.deadlineHeight`,
`ci.minWanted ≤ deliveredAmt`, `ci.predicate deliveredAmt witness = true`, and `solver` holds
at least `deliveredAmt` of `ci.wantedToken`. -/
theorem fulfill_requires_predicate_and_deadline
    (caller : Hash) (s : EscrowState) (id solver : Hash) (deliveredAmt : Nat) (witness : Hash)
    (height : Nat) :
    (∃ s', fulfill caller s id solver deliveredAmt witness height = some s') ↔
      ∃ ci : CoIntent,
        caller = solver ∧
        s.lookup id = some (.open ci) ∧
        height ≤ ci.deadlineHeight ∧
        ci.minWanted ≤ deliveredAmt ∧
        ci.predicate deliveredAmt witness = true ∧
        deliveredAmt ≤ s.balance solver ci.wantedToken := by
  unfold fulfill
  by_cases hcs : caller = solver
  · subst hcs
    simp only [beq_self_eq_true, ↓reduceIte, true_and]
    cases hlook : s.lookup id with
    | none =>
      simp
    | some lock =>
      cases lock with
      | «open» ci =>
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨s', hs'⟩
          split at hs'
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨⟨hdead, hmin⟩, hpred⟩, hbal⟩
            exact ⟨ci, rfl, hdead, hmin, hpred, hbal⟩
          · simp at hs'
        · rintro ⟨ci', hci, hdead, hmin, hpred, hbal⟩
          cases hci
          have hcond : (decide (height ≤ ci.deadlineHeight) &&
              decide (ci.minWanted ≤ deliveredAmt) &&
              ci.predicate deliveredAmt witness &&
              decide (deliveredAmt ≤ s.balance caller ci.wantedToken)) = true := by
            simp [hdead, hmin, hpred, hbal]
          rw [hcond]
          exact ⟨_, rfl⟩
      | filled _ =>
        simp
      | cancelled =>
        simp
  · have hcs_false : (caller == solver) = false := beq_eq_false_iff_ne.mpr hcs
    simp [hcs, hcs_false]

/-- **One-Shot Affine Annihilation (`no_double_fulfill`)**:
Once `fulfill` transitions `id` to `.filled rec` (annihilating the open `CoIntent` into its dual
`FillReceipt`), `s'.lookup id = some (.filled rec)` and every subsequent `fulfill` or `cancel` on
`id` returns `none`. -/
theorem no_double_fulfill
    {caller : Hash} {s s' : EscrowState} {id solver : Hash} {deliveredAmt : Nat} {witness : Hash}
    {height : Nat}
    (hful : fulfill caller s id solver deliveredAmt witness height = some s') :
    s'.lookup id = some (.filled {
      intentId := id
      solver := solver
      deliveredAmt := deliveredAmt
      witnessHash := witness
      settledHeight := height
    }) ∧
    (∀ caller2 solver2 amt2 wit2 h2, fulfill caller2 s' id solver2 amt2 wit2 h2 = none) ∧
    (∀ caller2 h2, cancel caller2 s' id h2 = none) := by
  unfold fulfill at hful
  split at hful
  · cases hlook : s.lookup id with
    | none => rw [hlook] at hful; simp at hful
    | some lock =>
      rw [hlook] at hful
      cases lock with
      | «open» ci =>
        dsimp only at hful
        split at hful
        · injection hful with hs'
          subst hs'
          have hfilled : (s.book.setStatus id (.filled {
              intentId := id
              solver := solver
              deliveredAmt := deliveredAmt
              witnessHash := witness
              settledHeight := height
            })).lookup id = some (.filled {
              intentId := id
              solver := solver
              deliveredAmt := deliveredAmt
              witnessHash := witness
              settledHeight := height
            }) :=
            IntentBook.lookup_setStatus_self _ hlook
          refine ⟨hfilled, ?_, ?_⟩
          · intro caller2 solver2 amt2 wit2 h2
            unfold fulfill EscrowState.lookup
            dsimp only
            split
            · rw [hfilled]
            · rfl
          · intro caller2 h2
            unfold cancel EscrowState.lookup
            dsimp only
            rw [hfilled]
        · simp at hful
      | filled _ => simp at hful
      | cancelled => simp at hful
  · simp at hful

/-- **Exact Per-Token Conservation (`fulfill_conserves`)**:
Whenever `fulfill` succeeds, total escrowed + free token balances are conserved for every token
`tok : Hash` (`totalToken s' tok = totalToken s tok`). -/
theorem fulfill_conserves
    {caller : Hash} {s s' : EscrowState} {id solver : Hash} {deliveredAmt : Nat} {witness : Hash}
    {height : Nat}
    (hful : fulfill caller s id solver deliveredAmt witness height = some s') (tok : Hash) :
    totalToken s' tok = totalToken s tok := by
  unfold fulfill at hful
  split at hful
  · cases hlook : s.lookup id with
    | none => rw [hlook] at hful; simp at hful
    | some lock =>
      rw [hlook] at hful
      cases lock with
      | «open» ci =>
        dsimp only at hful
        split at hful
        · rename_i hcond
          injection hful with hs'
          subst hs'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨_, hbal⟩
          unfold totalToken
          dsimp only
          have hb3 := sumFreeToken_creditBal
            (creditBal (debitBal s.balances solver ci.wantedToken deliveredAmt)
              ci.maker ci.wantedToken deliveredAmt)
            solver ci.offered.token ci.offered.amount tok
          have hb2 := sumFreeToken_creditBal
            (debitBal s.balances solver ci.wantedToken deliveredAmt)
            ci.maker ci.wantedToken deliveredAmt tok
          have hb1 := sumFreeToken_debitBal s.balances solver ci.wantedToken deliveredAmt hbal tok
          have hsum_ge : s.balance solver ci.wantedToken ≤ sumFreeToken s.balances ci.wantedToken :=
            balanceOf_le_sumFreeToken s.balances solver ci.wantedToken
          have hesc := sumEscrowedToken_setStatus_release
            (newLock := .filled {
              intentId := id
              solver := solver
              deliveredAmt := deliveredAmt
              witnessHash := witness
              settledHeight := height
            })
            hlook (fun _ => rfl) tok
          have hb21 :
              sumFreeToken
                (creditBal (debitBal s.balances solver ci.wantedToken deliveredAmt)
                  ci.maker ci.wantedToken deliveredAmt) tok =
                sumFreeToken s.balances tok := by
            rw [hb2, hb1]
            by_cases htw : tok = ci.wantedToken
            · subst htw; simp; omega
            · simp [htw]
          rw [hb3, hb21]
          by_cases hto : tok = ci.offered.token
          · subst hto; simp at hesc ⊢; omega
          · have hto' : ci.offered.token ≠ tok := Ne.symm hto
            simp [hto, hto'] at hesc ⊢; omega
        · simp at hful
      | filled _ => simp at hful
      | cancelled => simp at hful
  · simp at hful

theorem openIntent_conserves {caller : Hash} {s s' : EscrowState} {ci : CoIntent}
    (hopen : openIntent caller s ci = some s') (tok : Hash) :
    totalToken s' tok = totalToken s tok := by
  unfold openIntent at hopen
  split at hopen
  · cases hlook : s.lookup ci.id with
    | some _ => rw [hlook] at hopen; simp at hopen
    | none =>
      rw [hlook] at hopen
      dsimp only at hopen
      split at hopen
      · rename_i hbal_dec
        injection hopen with hs'
        subst hs'
        have hbal : ci.offered.amount ≤ s.balance ci.maker ci.offered.token :=
          of_decide_eq_true hbal_dec
        have hsum_ge : s.balance ci.maker ci.offered.token ≤
            sumFreeToken s.balances ci.offered.token :=
          balanceOf_le_sumFreeToken s.balances ci.maker ci.offered.token
        unfold totalToken
        dsimp only [sumEscrowedToken, lockEscrowedAmt]
        rw [sumFreeToken_debitBal s.balances ci.maker ci.offered.token ci.offered.amount hbal tok]
        by_cases ht : tok = ci.offered.token
        · subst ht; simp; omega
        · have ht1 : (tok == ci.offered.token) = false := beq_eq_false_iff_ne.mpr ht
          have ht2 : (ci.offered.token == tok) = false := beq_eq_false_iff_ne.mpr (Ne.symm ht)
          simp [ht1, ht2]
      · simp at hopen
  · simp at hopen

theorem cancel_conserves {caller : Hash} {s s' : EscrowState} {id : Hash} {height : Nat}
    (hcan : cancel caller s id height = some s') (tok : Hash) :
    totalToken s' tok = totalToken s tok := by
  unfold cancel at hcan
  cases hlook : s.lookup id with
  | none => rw [hlook] at hcan; simp at hcan
  | some lock =>
    rw [hlook] at hcan
    cases lock with
    | «open» ci =>
      dsimp only at hcan
      split at hcan
      · injection hcan with hs'
        subst hs'
        unfold totalToken
        dsimp only
        rw [sumFreeToken_creditBal]
        have hesc := sumEscrowedToken_setStatus_release (newLock := .cancelled)
          hlook (fun _ => rfl) tok
        by_cases ht : tok = ci.offered.token
        · subst ht; simp at hesc ⊢; omega
        · have ht1 : (tok == ci.offered.token) = false := beq_eq_false_iff_ne.mpr ht
          have ht2 : (ci.offered.token == tok) = false := beq_eq_false_iff_ne.mpr (Ne.symm ht)
          simp [ht1, ht2] at hesc ⊢; omega
      · simp at hcan
    | filled _ => simp at hcan
    | cancelled => simp at hcan

theorem openIntent_thirdParty_custody {caller : Hash} {s s' : EscrowState} {ci : CoIntent}
    (hopen : openIntent caller s ci = some s') (acct tok : Hash) (hne : acct ≠ caller) :
    s.balance acct tok ≤ s'.balance acct tok := by
  unfold openIntent at hopen
  split at hopen
  · rename_i hcm_beq
    have hcm : caller = ci.maker := eq_of_beq hcm_beq
    subst hcm
    cases hlook : s.lookup ci.id with
    | some _ => rw [hlook] at hopen; simp at hopen
    | none =>
      rw [hlook] at hopen
      dsimp only at hopen
      split at hopen
      · rename_i hbal_dec
        injection hopen with hs'
        subst hs'
        have hbal : ci.offered.amount ≤ s.balance ci.maker ci.offered.token :=
          of_decide_eq_true hbal_dec
        unfold EscrowState.balance
        dsimp only
        rw [balanceOf_debitBal s.balances ci.maker ci.offered.token ci.offered.amount hbal acct tok]
        have hacct : (acct == ci.maker) = false := beq_eq_false_iff_ne.mpr hne
        simp [hacct]
      · simp at hopen
  · simp at hopen

theorem fulfill_thirdParty_custody
    {caller : Hash} {s s' : EscrowState} {id solver : Hash} {deliveredAmt : Nat} {witness : Hash}
    {height : Nat}
    (hful : fulfill caller s id solver deliveredAmt witness height = some s')
    (acct tok : Hash) (hne : acct ≠ caller) :
    s.balance acct tok ≤ s'.balance acct tok := by
  unfold fulfill at hful
  split at hful
  · rename_i hcs_beq
    have hcs : caller = solver := eq_of_beq hcs_beq
    subst hcs
    cases hlook : s.lookup id with
    | none => rw [hlook] at hful; simp at hful
    | some lock =>
      rw [hlook] at hful
      cases lock with
      | «open» ci =>
        dsimp only at hful
        split at hful
        · rename_i hcond
          injection hful with hs'
          subst hs'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨_, hbal⟩
          unfold EscrowState.balance
          dsimp only
          rw [balanceOf_creditBal, balanceOf_creditBal, balanceOf_debitBal _ _ _ _ hbal]
          have hacct : (acct == caller) = false := beq_eq_false_iff_ne.mpr hne
          simp only [hacct, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
          omega
        · simp at hful
      | filled _ => simp at hful
      | cancelled => simp at hful
  · simp at hful

theorem cancel_thirdParty_custody
    {caller : Hash} {s s' : EscrowState} {id : Hash} {height : Nat}
    (hcan : cancel caller s id height = some s') (acct tok : Hash) :
    s.balance acct tok ≤ s'.balance acct tok := by
  unfold cancel at hcan
  cases hlook : s.lookup id with
  | none => rw [hlook] at hcan; simp at hcan
  | some lock =>
    rw [hlook] at hcan
    cases lock with
    | «open» ci =>
      dsimp only at hcan
      split at hcan
      · injection hcan with hs'
        subst hs'
        unfold EscrowState.balance
        dsimp only
        rw [balanceOf_creditBal]
        omega
      · simp at hcan
    | filled _ => simp at hcan
    | cancelled => simp at hcan

/-! ## §4. `FIND` vs `VERIFY` Separation (`solver_untrusted_soundness`) -/

/-- A single intent fill proposed by an off-chain solver. -/
structure FillProposal where
  intentId : Hash
  deliveredAmt : Nat
  witnessHash : Hash
  deriving DecidableEq, Repr, Inhabited

/-- Candidate solution output of an untrusted off-chain `FIND` procedure. -/
structure CandidateSolution where
  solver : Hash
  fills : List FillProposal
  deriving DecidableEq, Repr, Inhabited

/-- Settle one solver proposal on-chain under authenticated `caller : Hash` and `height : Nat`,
requiring `caller == solver` (via `fulfill`) and `solver ≠ ci.maker` so the maker receives a
genuine net credit of `≥ ci.minWanted` in `ci.wantedToken`. -/
def settleProposal (caller : Hash) (s : EscrowState) (solver : Hash) (fp : FillProposal)
    (height : Nat) : Option EscrowState :=
  match s.lookup fp.intentId with
  | some (.open ci) =>
    if solver == ci.maker then none
    else fulfill caller s fp.intentId solver fp.deliveredAmt fp.witnessHash height
  | _ => none

/-- On-chain `VERIFY` + atomic batch settlement (`verifyAndSettle`) under authenticated
`caller : Hash` and consensus `height : Nat`: requires `caller == cand.solver` and validates and
executes every proposed fill in `cand.fills` all-or-nothing. -/
def verifyAndSettle (caller : Hash) (s : EscrowState) (cand : CandidateSolution) (height : Nat) :
    Option EscrowState :=
  if caller == cand.solver then
    cand.fills.foldlM (fun cur fp => settleProposal caller cur cand.solver fp height) s
  else
    none

private theorem settleProposal_step_facts
    {caller : Hash} {s s1 : EscrowState} {solver : Hash} {fp : FillProposal} {height : Nat}
    (hstep : settleProposal caller s solver fp height = some s1) :
    ∃ ci : CoIntent,
      caller = solver ∧
      s.lookup fp.intentId = some (.open ci) ∧
      solver ≠ ci.maker ∧
      height ≤ ci.deadlineHeight ∧
      ci.minWanted ≤ fp.deliveredAmt ∧
      ci.predicate fp.deliveredAmt fp.witnessHash = true ∧
      s1.lookup fp.intentId = some (.filled {
        intentId := fp.intentId
        solver := solver
        deliveredAmt := fp.deliveredAmt
        witnessHash := fp.witnessHash
        settledHeight := height
      }) ∧
      s1.balance ci.maker ci.wantedToken =
        s.balance ci.maker ci.wantedToken + fp.deliveredAmt ∧
      (∀ id', id' ≠ fp.intentId → s1.lookup id' = s.lookup id') ∧
      (∀ acct tok, acct ≠ solver → s.balance acct tok ≤ s1.balance acct tok) ∧
      (∀ tok, totalToken s1 tok = totalToken s tok) := by
  unfold settleProposal at hstep
  cases hlook : s.lookup fp.intentId with
  | none => rw [hlook] at hstep; simp at hstep
  | some lock =>
    rw [hlook] at hstep
    cases lock with
    | «open» ci =>
      dsimp only at hstep
      split at hstep
      · simp at hstep
      · rename_i hne_beq
        have hne : solver ≠ ci.maker := fun heq => hne_beq (beq_iff_eq.mpr heq)
        obtain ⟨_, hcs, hci_eq, hdead, hmin, hpred, hbal⟩ :=
          (fulfill_requires_predicate_and_deadline caller s fp.intentId solver
            fp.deliveredAmt fp.witnessHash height).mp ⟨s1, hstep⟩
        subst hcs
        rw [hlook] at hci_eq
        injection hci_eq with hopen_eq
        injection hopen_eq with hci'
        subst hci'
        have hnodup := (no_double_fulfill hstep).1
        have hcons := fun tok => fulfill_conserves hstep tok
        unfold fulfill at hstep
        simp only [beq_self_eq_true, ↓reduceIte] at hstep
        rw [hlook] at hstep
        dsimp only at hstep
        have hcond : (decide (height ≤ ci.deadlineHeight) &&
            decide (ci.minWanted ≤ fp.deliveredAmt) &&
            ci.predicate fp.deliveredAmt fp.witnessHash &&
            decide (fp.deliveredAmt ≤ s.balance caller ci.wantedToken)) = true := by
          simp [hdead, hmin, hpred, hbal]
        rw [hcond] at hstep
        simp only [↓reduceIte, Option.some.injEq] at hstep
        refine ⟨ci, rfl, rfl, hne, hdead, hmin, hpred, hnodup, ?_, ?_, ?_, hcons⟩
        · subst hstep
          unfold EscrowState.balance
          dsimp only
          rw [balanceOf_creditBal, balanceOf_creditBal, balanceOf_debitBal _ _ _ _ hbal]
          have hms : (ci.maker == caller) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
          simp [hms]
        · intro id' hid'
          subst hstep
          exact IntentBook.lookup_setStatus_ne s.book _ hid'
        · intro acct tok hacct
          subst hstep
          unfold EscrowState.balance
          dsimp only
          rw [balanceOf_creditBal, balanceOf_creditBal, balanceOf_debitBal _ _ _ _ hbal]
          have has : (acct == caller) = false := beq_eq_false_iff_ne.mpr hacct
          simp only [has, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
          omega
    | filled _ => simp at hstep
    | cancelled => simp at hstep

private theorem foldProposals_invariants (caller solver : Hash) (height : Nat) :
    ∀ (fills : List FillProposal) (s s' : EscrowState),
      fills.foldlM (fun cur fp => settleProposal caller cur solver fp height) s = some s' →
      (∀ acct tok, acct ≠ solver → s.balance acct tok ≤ s'.balance acct tok) ∧
      (∀ id rec, s.lookup id = some (.filled rec) → s'.lookup id = some (.filled rec)) ∧
      (∀ tok, totalToken s' tok = totalToken s tok) := by
  intro fills
  induction fills with
  | nil =>
    intro s s' h
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ _ => Nat.le_refl _, fun _ _ h => h, fun _ => rfl⟩
  | cons fp rest ih =>
    intro s s' h
    simp only [List.foldlM_cons, Bind.bind, Option.bind] at h
    cases h1 : settleProposal caller s solver fp height with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨_, _, hopen, _, _, _, _, _, _, hne_id, hmono1, hcons1⟩ :=
        settleProposal_step_facts h1
      obtain ⟨hmono2, hfill2, hcons2⟩ := ih s1 s' h
      refine ⟨?_, ?_, ?_⟩
      · intro acct tok hacct
        exact Nat.le_trans (hmono1 acct tok hacct) (hmono2 acct tok hacct)
      · intro id rec hrec
        have hid_ne : id ≠ fp.intentId := by
          intro heq
          subst heq
          rw [hopen] at hrec
          cases hrec
        exact hfill2 id rec ((hne_id id hid_ne).trans hrec)
      · intro tok
        exact (hcons2 tok).trans (hcons1 tok)

private theorem foldProposals_each_fill (caller solver : Hash) (height : Nat) :
    ∀ (fills : List FillProposal) (s s' : EscrowState),
      fills.foldlM (fun cur fp => settleProposal caller cur solver fp height) s = some s' →
      ∀ fp ∈ fills, ∃ ci : CoIntent,
        s.lookup fp.intentId = some (.open ci) ∧
        solver ≠ ci.maker ∧
        height ≤ ci.deadlineHeight ∧
        ci.minWanted ≤ fp.deliveredAmt ∧
        ci.predicate fp.deliveredAmt fp.witnessHash = true ∧
        s'.lookup fp.intentId = some (.filled {
          intentId := fp.intentId
          solver := solver
          deliveredAmt := fp.deliveredAmt
          witnessHash := fp.witnessHash
          settledHeight := height
        }) ∧
        s.balance ci.maker ci.wantedToken + ci.minWanted ≤
          s'.balance ci.maker ci.wantedToken := by
  intro fills
  induction fills with
  | nil =>
    intro _ _ _ _ hmem
    cases hmem
  | cons head rest ih =>
    intro s s' h fp hmem
    simp only [List.foldlM_cons, Bind.bind, Option.bind] at h
    cases h1 : settleProposal caller s solver head height with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨ci_h, _, hopen_h, hne_h, hdead_h, hmin_h, hpred_h, hfill_h, hbal_h, hne_id, hmono1, _⟩ :=
        settleProposal_step_facts h1
      obtain ⟨hmono_rest, hfill_rest, _⟩ := foldProposals_invariants caller solver height rest s1 s' h
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine ⟨ci_h, hopen_h, hne_h, hdead_h, hmin_h, hpred_h,
          hfill_rest fp.intentId _ hfill_h, ?_⟩
        have hle_rest := hmono_rest ci_h.maker ci_h.wantedToken (Ne.symm hne_h)
        omega
      · obtain ⟨ci, hopen_s1, hne_ci, hdead, hmin, hpred, hfill_s', hbal_s1⟩ :=
          ih s1 s' h fp htail
        have hid_ne : fp.intentId ≠ head.intentId := by
          intro heq
          rw [heq, hfill_h] at hopen_s1
          cases hopen_s1
        have hopen_s : s.lookup fp.intentId = some (.open ci) :=
          (hne_id fp.intentId hid_ne).symm.trans hopen_s1
        have hle1 := hmono1 ci.maker ci.wantedToken (Ne.symm hne_ci)
        exact ⟨ci, hopen_s, hne_ci, hdead, hmin, hpred, hfill_s', by omega⟩

/-- **`FIND` vs `VERIFY` Soundness (`solver_untrusted_soundness`)**:
For *arbitrary* (even Byzantine adversarial) off-chain `find : EscrowState → CandidateSolution`,
whenever on-chain `verifyAndSettle caller s (find s) height = some s'`:
1. `caller = (find s).solver` (authenticated caller matches the debited solver),
2. Every token `tok` is conserved (`totalToken s' tok = totalToken s tok`),
3. Every third-party account `acct ≠ caller` preserves or increases its free balance, and
4. For every settled fill `fp ∈ (find s).fills`, there is a genuine `.open ci` in `s` transitioned
   before `ci.deadlineHeight` into `.filled rec`, satisfying `ci.predicate`, and delivering
   `≥ ci.minWanted` of `ci.wantedToken` to `ci.maker` on the ledger
   (`s.balance ci.maker ci.wantedToken + ci.minWanted ≤ s'.balance ci.maker ci.wantedToken`). -/
theorem solver_untrusted_soundness
    (find : EscrowState → CandidateSolution) (caller : Hash) (s s' : EscrowState) (height : Nat)
    (hver : verifyAndSettle caller s (find s) height = some s') :
    caller = (find s).solver ∧
    (∀ tok : Hash, totalToken s' tok = totalToken s tok) ∧
    (∀ acct tok : Hash, acct ≠ caller → s.balance acct tok ≤ s'.balance acct tok) ∧
    (∀ fp ∈ (find s).fills, ∃ ci : CoIntent,
      s.lookup fp.intentId = some (.open ci) ∧
      height ≤ ci.deadlineHeight ∧
      ci.minWanted ≤ fp.deliveredAmt ∧
      ci.predicate fp.deliveredAmt fp.witnessHash = true ∧
      s'.lookup fp.intentId = some (.filled {
        intentId := fp.intentId
        solver := (find s).solver
        deliveredAmt := fp.deliveredAmt
        witnessHash := fp.witnessHash
        settledHeight := height
      }) ∧
      s.balance ci.maker ci.wantedToken + ci.minWanted ≤
        s'.balance ci.maker ci.wantedToken) := by
  unfold verifyAndSettle at hver
  split at hver
  · rename_i hcs_beq
    have hcs : caller = (find s).solver := eq_of_beq hcs_beq
    obtain ⟨hmono, _, hcons⟩ :=
      foldProposals_invariants caller (find s).solver height (find s).fills s s' hver
    refine ⟨hcs, hcons, fun acct tok hne => hmono acct tok (hcs ▸ hne), ?_⟩
    intro fp hmem
    obtain ⟨ci, hopen, _, hdead, hmin, hpred, hfill, hbal⟩ :=
      foldProposals_each_fill caller (find s).solver height (find s).fills s s' hver fp hmem
    exact ⟨ci, hopen, hdead, hmin, hpred, hfill, hbal⟩
  · simp at hver

/-! ## §5. $N$-Party Shapley–Scarf Ring Settlement (`settleRing`) -/

/-- Resolve each leg in `legs` to its authoritative `.open ci` record in `book`, enforcing key
consistency `ci.id = l.id` and returning `none` if any leg is missing, `.filled`, or `.cancelled`. -/
def resolveOpenLegs (book : IntentBook) : List CoIntent → Option (List CoIntent)
  | [] => some []
  | l :: ls =>
    match book.lookup l.id with
    | some (.open ci) =>
      if ci.id == l.id then
        match resolveOpenLegs book ls with
        | some rest => some (ci :: rest)
        | none => none
      else
        none
    | _ => none

/-- Decidable compatibility and validity check for consecutive ring legs `src → dst`:
both legs are unexpired (`height ≤ deadlineHeight`), `src.offered.token = dst.wantedToken`,
`dst.minWanted ≤ src.offered.amount`, and `dst.predicate` accepts `(src.offered.amount, witness)`. -/
def validRingEdge (src dst : CoIntent) (witnessOf : Hash → Hash) (height : Nat) : Bool :=
  decide (height ≤ src.deadlineHeight) &&
  decide (height ≤ dst.deadlineHeight) &&
  (src.offered.token == dst.wantedToken) &&
  decide (dst.minWanted ≤ src.offered.amount) &&
  dst.predicate src.offered.amount (witnessOf dst.id)

private structure RingStep where
  intentId : Hash
  solverMaker : Hash
  deliveredToSelf : Nat
  selfWitness : Hash
  recipientMaker : Hash

private def execRingStep (s : EscrowState) (st : RingStep) (height : Nat) : Option EscrowState :=
  match s.lookup st.intentId with
  | some (.open ci) =>
    let fillRec : FillReceipt := {
      intentId := st.intentId
      solver := st.solverMaker
      deliveredAmt := st.deliveredToSelf
      witnessHash := st.selfWitness
      settledHeight := height
    }
    let book' := s.book.setStatus st.intentId (.filled fillRec)
    let bal' := creditBal s.balances st.recipientMaker ci.offered.token ci.offered.amount
    some { book := book', balances := bal' }
  | _ => none

/-- Settle an $N$-party Shapley–Scarf circular trade (`legs : List CoIntent`, `legs.length ≥ 2`)
with **zero external solver liquidity**:
1. Resolves every leg's authoritative `.open ci` from `s.book` (failing if any leg is already
   `.filled`, `.cancelled`, or absent),
2. Verifies `2 ≤ N` and `validRingEdge` on every consecutive pair `(i, (i + 1) % N)`, and
3. Atomically consumes each leg's escrow (`ci_i.offered`) directly into `ci_{(i + 1) % N}.maker`
   (automatically rejecting duplicate leg IDs via one-shot `.open → .filled` consumption). -/
def settleRing (s : EscrowState) (legs : List CoIntent)
    (witnessOf : Hash → Hash) (height : Nat) : Option EscrowState :=
  match resolveOpenLegs s.book legs with
  | none => none
  | some openLegs =>
    let n := openLegs.length
    if h2 : 2 ≤ n then
      have hpos : 0 < n := by omega
      let edgesOk := (List.finRange n).all fun i =>
        let nextIdx : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩
        validRingEdge openLegs[i.val] openLegs[nextIdx.val] witnessOf height
      if edgesOk then
        let steps : List RingStep := (List.finRange n).map fun i =>
          let prevIdx : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hpos⟩
          let nextIdx : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩
          let cur := openLegs[i.val]
          let prev := openLegs[prevIdx.val]
          let next := openLegs[nextIdx.val]
          {
            intentId := cur.id
            solverMaker := prev.maker
            deliveredToSelf := prev.offered.amount
            selfWitness := witnessOf cur.id
            recipientMaker := next.maker
          }
        steps.foldlM (fun cur st => execRingStep cur st height) s
      else
        none
    else
      none

private theorem resolveOpenLegs_some {book : IntentBook} :
    ∀ {legs openLegs : List CoIntent},
      resolveOpenLegs book legs = some openLegs →
      ∃ (hlen : openLegs.length = legs.length),
        ∀ (i : Nat) (hi : i < legs.length),
          book.lookup legs[i].id = some (.open (openLegs[i]'(by omega))) ∧
          (openLegs[i]'(by omega)).id = legs[i].id := by
  intro legs
  induction legs with
  | nil =>
    intro openLegs h
    simp only [resolveOpenLegs, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => nomatch hi⟩
  | cons l ls ih =>
    intro openLegs h
    unfold resolveOpenLegs at h
    cases hlook : book.lookup l.id with
    | none => rw [hlook] at h; simp at h
    | some lock =>
      rw [hlook] at h
      cases lock with
      | «open» ci =>
        dsimp only at h
        split at h
        · rename_i hid_beq
          have hid : ci.id = l.id := eq_of_beq hid_beq
          cases hrest : resolveOpenLegs book ls with
          | none => rw [hrest] at h; simp at h
          | some rest =>
            rw [hrest] at h
            injection h with ho
            subst ho
            obtain ⟨hlen, hidx⟩ := ih hrest
            refine ⟨by simp [hlen], ?_⟩
            intro i hi
            cases i with
            | zero => exact ⟨hlook, hid⟩
            | succ k =>
              have hk : k < ls.length := by simp at hi; omega
              exact hidx k hk
        · simp at h
      | filled _ => simp at h
      | cancelled => simp at h

private theorem resolveOpenLegs_none_of_not_open {book : IntentBook} :
    ∀ (legs : List CoIntent) (i : Nat) (hi : i < legs.length),
      (∀ ci, book.lookup legs[i].id ≠ some (.open ci)) →
      resolveOpenLegs book legs = none := by
  intro legs
  induction legs with
  | nil => intro _ hi; nomatch hi
  | cons l ls ih =>
    intro i hi hnot
    unfold resolveOpenLegs
    cases i with
    | zero =>
      cases hlook : book.lookup l.id with
      | none => rfl
      | some lock =>
        cases lock with
        | «open» ci => exact False.elim (hnot ci hlook)
        | filled _ => rfl
        | cancelled => rfl
    | succ k =>
      have hk : k < ls.length := by simp at hi; omega
      have hnone := ih k hk hnot
      cases hlook : book.lookup l.id with
      | none => rfl
      | some lock =>
        cases lock with
        | «open» ci =>
          dsimp only
          split
          · rw [hnone]
          · rfl
        | filled _ => rfl
        | cancelled => rfl

private theorem execRingStep_facts {s s' : EscrowState} {st : RingStep} {height : Nat}
    (hstep : execRingStep s st height = some s') :
    ∃ ci : CoIntent,
      s.lookup st.intentId = some (.open ci) ∧
      s'.lookup st.intentId = some (.filled {
        intentId := st.intentId
        solver := st.solverMaker
        deliveredAmt := st.deliveredToSelf
        witnessHash := st.selfWitness
        settledHeight := height
      }) ∧
      (∀ id', id' ≠ st.intentId → s'.lookup id' = s.lookup id') ∧
      (∀ acct tok, s'.balance acct tok =
        s.balance acct tok +
          (if acct == st.recipientMaker && tok == ci.offered.token then ci.offered.amount else 0)) ∧
      (∀ tok, totalToken s' tok = totalToken s tok) := by
  unfold execRingStep at hstep
  cases hlook : s.lookup st.intentId with
  | none => rw [hlook] at hstep; simp at hstep
  | some lock =>
    rw [hlook] at hstep
    cases lock with
    | «open» ci =>
      injection hstep with hs'
      subst hs'
      refine ⟨ci, rfl, IntentBook.lookup_setStatus_self _ hlook,
        fun id' hne => IntentBook.lookup_setStatus_ne s.book _ hne,
        fun acct tok => balanceOf_creditBal s.balances st.recipientMaker
          ci.offered.token ci.offered.amount acct tok,
        ?_⟩
      intro tok
      unfold totalToken
      dsimp only
      rw [sumFreeToken_creditBal]
      have hesc := sumEscrowedToken_setStatus_release
        (newLock := .filled {
          intentId := st.intentId
          solver := st.solverMaker
          deliveredAmt := st.deliveredToSelf
          witnessHash := st.selfWitness
          settledHeight := height
        })
        hlook (fun _ => rfl) tok
      by_cases ht : tok = ci.offered.token
      · subst ht; simp at hesc ⊢; omega
      · have ht' : ci.offered.token ≠ tok := Ne.symm ht
        simp [ht, ht'] at hesc ⊢; omega
    | filled _ => simp at hstep
    | cancelled => simp at hstep

private theorem foldRingSteps_invariants (height : Nat) :
    ∀ (steps : List RingStep) (s s' : EscrowState),
      steps.foldlM (fun cur st => execRingStep cur st height) s = some s' →
      (∀ acct tok, s.balance acct tok ≤ s'.balance acct tok) ∧
      (∀ id rec, s.lookup id = some (.filled rec) → s'.lookup id = some (.filled rec)) ∧
      (∀ tok, totalToken s' tok = totalToken s tok) := by
  intro steps
  induction steps with
  | nil =>
    intro s s' h
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ _ => Nat.le_refl _, fun _ _ h => h, fun _ => rfl⟩
  | cons st rest ih =>
    intro s s' h
    simp only [List.foldlM_cons, Bind.bind, Option.bind] at h
    cases h1 : execRingStep s st height with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨_, hopen, _, hne_id, hbal1, hcons1⟩ := execRingStep_facts h1
      obtain ⟨hmono2, hfill2, hcons2⟩ := ih s1 s' h
      refine ⟨?_, ?_, ?_⟩
      · intro acct tok
        have hle1 : s.balance acct tok ≤ s1.balance acct tok := by
          rw [hbal1 acct tok]
          omega
        exact Nat.le_trans hle1 (hmono2 acct tok)
      · intro id rec hrec
        have hid_ne : id ≠ st.intentId := by
          intro heq
          subst heq
          rw [hopen] at hrec
          cases hrec
        exact hfill2 id rec ((hne_id id hid_ne).trans hrec)
      · intro tok
        exact (hcons2 tok).trans (hcons1 tok)

private theorem foldRingSteps_each_step (height : Nat) :
    ∀ (steps : List RingStep) (s s' : EscrowState),
      steps.foldlM (fun cur st => execRingStep cur st height) s = some s' →
      ∀ st ∈ steps, ∃ ci : CoIntent,
        s.lookup st.intentId = some (.open ci) ∧
        s'.lookup st.intentId = some (.filled {
          intentId := st.intentId
          solver := st.solverMaker
          deliveredAmt := st.deliveredToSelf
          witnessHash := st.selfWitness
          settledHeight := height
        }) ∧
        s.balance st.recipientMaker ci.offered.token + ci.offered.amount ≤
          s'.balance st.recipientMaker ci.offered.token := by
  intro steps
  induction steps with
  | nil =>
    intro _ _ _ _ hmem
    cases hmem
  | cons hd rest ih =>
    intro s s' h st hmem
    simp only [List.foldlM_cons, Bind.bind, Option.bind] at h
    cases h1 : execRingStep s hd height with
    | none => rw [h1] at h; simp at h
    | some s1 =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨ci_h, hopen_h, hfill_h, hne_id, hbal1, _⟩ := execRingStep_facts h1
      obtain ⟨hmono_rest, hfill_rest, _⟩ := foldRingSteps_invariants height rest s1 s' h
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine ⟨ci_h, hopen_h, hfill_rest st.intentId _ hfill_h, ?_⟩
        have hb1 : s1.balance st.recipientMaker ci_h.offered.token =
            s.balance st.recipientMaker ci_h.offered.token + ci_h.offered.amount := by
          rw [hbal1]
          simp
        have hb2 := hmono_rest st.recipientMaker ci_h.offered.token
        omega
      · obtain ⟨ci, hopen_s1, hfill_s', hbal_s1⟩ := ih s1 s' h st htail
        have hid_ne : st.intentId ≠ hd.intentId := by
          intro heq
          rw [heq, hfill_h] at hopen_s1
          cases hopen_s1
        have hopen_s : s.lookup st.intentId = some (.open ci) :=
          (hne_id st.intentId hid_ne).symm.trans hopen_s1
        have hle1 : s.balance st.recipientMaker ci.offered.token ≤
            s1.balance st.recipientMaker ci.offered.token := by
          rw [hbal1]
          omega
        exact ⟨ci, hopen_s, hfill_s', by omega⟩

private theorem prev_succ_mod (k n : Nat) (hk : k < n) (hn : 1 ≤ n) :
    ((k + n - 1) % n + 1) % n = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h1 : (0 + n - 1) % n = n - 1 := by
      simp only [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - 1 + 1 = n := by omega
    rw [h2, Nat.mod_self]
  · have hrw : k + n - 1 = (k - 1) + n := by omega
    have hklt : k - 1 < n := by omega
    have h3 : k - 1 + 1 = k := by omega
    rw [hrw, Nat.add_mod_right, Nat.mod_eq_of_lt hklt, h3, Nat.mod_eq_of_lt hk]

/-- **$N$-Party Shapley–Scarf Ring Settlement (`settleRing_atomic_and_conserves`)**:
Proves all three guarantees for circular multi-party settlement (`0` external solver liquidity):
1. **All-or-Nothing Atomicity**: If `legs.length < 2`, or any leg in `legs` is missing / already
   `.filled` / `.cancelled` in `s`, or any resolved open leg is expired or fails consecutive token /
   minimum / predicate compatibility around the cycle, `settleRing` returns `none` (leaving `s`
   untouched).
2. **Satisfaction of Every Leg**: Whenever `settleRing s legs witnessOf height = some s'`,
   `2 ≤ legs.length` and every leg `k < legs.length` was `.open ci_k` in `s`, transitions to
   `.filled rec_k` in `s'` at `height ≤ ci_k.deadlineHeight`, has its `ci_k.predicate` and
   `ci_k.minWanted` satisfied by predecessor `(k + N - 1) % N`'s `offered`, and receives
   `≥ ci_k.minWanted` of `ci_k.wantedToken` on the ledger.
3. **Exact Per-Token Conservation**: `totalToken s' tok = totalToken s tok` for every `tok : Hash`. -/
theorem settleRing_atomic_and_conserves
    (s : EscrowState) (legs : List CoIntent) (witnessOf : Hash → Hash) (height : Nat) :
    ((legs.length < 2 ∨
      (∃ (i : Nat) (hi : i < legs.length), ∀ ci, s.lookup legs[i].id ≠ some (.open ci)) ∨
      (∃ openLegs, resolveOpenLegs s.book legs = some openLegs ∧ ∃ h2 : 2 ≤ openLegs.length,
        ∃ (i : Fin openLegs.length),
          validRingEdge openLegs[i.val]
            (openLegs[(i.val + 1) % openLegs.length]'(Nat.mod_lt _ (by omega)))
            witnessOf height = false)) →
      settleRing s legs witnessOf height = none) ∧
    (∀ s', settleRing s legs witnessOf height = some s' →
      2 ≤ legs.length ∧
      (∀ tok : Hash, totalToken s' tok = totalToken s tok) ∧
      ∃ openLegs : List CoIntent,
        resolveOpenLegs s.book legs = some openLegs ∧
        ∃ (hlen : openLegs.length = legs.length),
          ∀ (k : Nat) (hk : k < openLegs.length),
            let n := openLegs.length
            let prevIdx := (k + n - 1) % n
            have hprev : prevIdx < n := Nat.mod_lt _ (by omega)
            let cur := openLegs[k]
            let prev := openLegs[prevIdx]'hprev
            s.lookup (legs[k]'(by omega)).id = some (.open cur) ∧
            height ≤ cur.deadlineHeight ∧
            prev.offered.token = cur.wantedToken ∧
            cur.minWanted ≤ prev.offered.amount ∧
            cur.predicate prev.offered.amount (witnessOf cur.id) = true ∧
            s'.lookup cur.id = some (.filled {
              intentId := cur.id
              solver := prev.maker
              deliveredAmt := prev.offered.amount
              witnessHash := witnessOf cur.id
              settledHeight := height
            }) ∧
            s.balance cur.maker cur.wantedToken + cur.minWanted ≤
              s'.balance cur.maker cur.wantedToken) := by
  refine ⟨?_, ?_⟩
  · -- Part (a): All-or-nothing atomicity
    intro hfail
    rcases hfail with hshort | ⟨i, hi, hnotopen⟩ | ⟨openLegs, hres, h2, idx, hbad⟩
    · unfold settleRing
      cases hres : resolveOpenLegs s.book legs with
      | none => rfl
      | some openLegs =>
        obtain ⟨hlen, _⟩ := resolveOpenLegs_some hres
        have hnot2 : ¬ (2 ≤ openLegs.length) := by omega
        simp [hnot2]
    · unfold settleRing
      unfold EscrowState.lookup at hnotopen
      rw [resolveOpenLegs_none_of_not_open legs i hi hnotopen]
    · unfold settleRing
      rw [hres]
      simp only [h2, ↓reduceDIte]
      have hall_false :
          ((List.finRange openLegs.length).all fun i =>
            validRingEdge openLegs[i.val]
              (openLegs[(i.val + 1) % openLegs.length]'(Nat.mod_lt _ (by omega)))
              witnessOf height) = false := by
        apply Bool.eq_false_iff.mpr
        intro hall
        have hmem := List.mem_finRange idx
        have htrue := List.all_eq_true.mp hall idx hmem
        rw [hbad] at htrue
        cases htrue
      rw [hall_false]
      rfl
  · -- Parts (b) & (c): Leg satisfaction & exact per-token conservation
    intro s' hset
    unfold settleRing at hset
    cases hres : resolveOpenLegs s.book legs with
    | none => rw [hres] at hset; simp at hset
    | some openLegs =>
      rw [hres] at hset
      dsimp only at hset
      obtain ⟨hlen_eq, hlookup_i⟩ := resolveOpenLegs_some hres
      if h2 : 2 ≤ openLegs.length then
        simp only [h2, ↓reduceDIte] at hset
        have hpos : 0 < openLegs.length := by omega
        split at hset
        · rename_i hedges
          have hcons := (foldRingSteps_invariants height _ s s' hset).2.2
          refine ⟨by omega, hcons, openLegs, rfl, hlen_eq, ?_⟩
          intro k hk
          dsimp only
          let n := openLegs.length
          let prevIdx := (k + n - 1) % n
          have hprev_lt : prevIdx < n := Nat.mod_lt _ hpos
          have hk_legs : k < legs.length := by omega
          have hprev_legs : prevIdx < legs.length := by omega
          have hopen_k : s.lookup legs[k].id = some (.open openLegs[k]) :=
            (hlookup_i k hk_legs).1
          have hopen_prev : s.lookup legs[prevIdx].id = some (.open openLegs[prevIdx]) :=
            (hlookup_i prevIdx hprev_legs).1
          have hid_prev : openLegs[prevIdx].id = legs[prevIdx].id :=
            (hlookup_i prevIdx hprev_legs).2
          have hmod_back : (prevIdx + 1) % n = k :=
            prev_succ_mod k n hk (by omega)
          have hedge_prev : validRingEdge openLegs[prevIdx]
              (openLegs[(prevIdx + 1) % n]'(Nat.mod_lt _ hpos)) witnessOf height = true :=
            List.all_eq_true.mp hedges ⟨prevIdx, hprev_lt⟩ (List.mem_finRange _)
          have hedge_k : validRingEdge openLegs[prevIdx] openLegs[k] witnessOf height = true := by
            simpa [hmod_back] using hedge_prev
          unfold validRingEdge at hedge_k
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge_k
          rcases hedge_k with ⟨⟨⟨⟨_, hdead_k⟩, htok_eq⟩, hmin_k⟩, hpred_k⟩
          let mkStep (i : Fin n) : RingStep :=
            let pI : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hpos⟩
            let nI : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩
            {
              intentId := openLegs[i.val].id
              solverMaker := openLegs[pI.val].maker
              deliveredToSelf := openLegs[pI.val].offered.amount
              selfWitness := witnessOf openLegs[i.val].id
              recipientMaker := openLegs[nI.val].maker
            }
          have hmem_step_k : mkStep ⟨k, hk⟩ ∈ (List.finRange n).map mkStep :=
            List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
          have hmem_step_prev : mkStep ⟨prevIdx, hprev_lt⟩ ∈ (List.finRange n).map mkStep :=
            List.mem_map.mpr ⟨⟨prevIdx, hprev_lt⟩, List.mem_finRange _, rfl⟩
          obtain ⟨_, _, hfilled_k, _⟩ :=
            foldRingSteps_each_step height _ s s' hset (mkStep ⟨k, hk⟩) hmem_step_k
          obtain ⟨ci_step_prev, hopen_step_prev, _, hbal_prev⟩ :=
            foldRingSteps_each_step height _ s s' hset (mkStep ⟨prevIdx, hprev_lt⟩) hmem_step_prev
          have hci_eq : ci_step_prev = openLegs[prevIdx] := by
            change s.lookup openLegs[prevIdx].id = some (.open ci_step_prev) at hopen_step_prev
            rw [hid_prev] at hopen_step_prev
            unfold EscrowState.lookup at hopen_prev hopen_step_prev
            rw [hopen_prev] at hopen_step_prev
            injection hopen_step_prev with hopen_eq
            injection hopen_eq with hci_symm
            exact hci_symm.symm
          subst hci_eq
          have hrecip_eq : (mkStep ⟨prevIdx, hprev_lt⟩).recipientMaker = openLegs[k].maker := by
            dsimp only [mkStep]
            simp only [hmod_back]
          rw [hrecip_eq, htok_eq] at hbal_prev
          exact ⟨hopen_k, hdead_k, htok_eq, hmin_k, hpred_k, hfilled_k, by omega⟩
        · simp at hset
      else
        simp [h2] at hset

/-! ## §6. Negative Floor (`uncheckedSolver_violates_intent`) & Pure `IO S` Contract Dispatcher -/

/-- Ring settlement never decreases any account's free balance (all settled value comes strictly
from already-escrowed `.open` locks). -/
theorem settleRing_custody
    {s s' : EscrowState} {legs : List CoIntent} {witnessOf : Hash → Hash} {height : Nat}
    (hset : settleRing s legs witnessOf height = some s') (acct tok : Hash) :
    s.balance acct tok ≤ s'.balance acct tok := by
  unfold settleRing at hset
  cases hres : resolveOpenLegs s.book legs with
  | none => rw [hres] at hset; simp at hset
  | some openLegs =>
    rw [hres] at hset
    dsimp only at hset
    if h2 : 2 ≤ openLegs.length then
      simp only [h2, ↓reduceDIte] at hset
      split at hset
      · exact (foldRingSteps_invariants height _ s s' hset).1 acct tok
      · simp at hset
    else
      simp [h2] at hset

/-- Broken settlement routine that checks caller authentication, deadline, minimum amount, and
solver balance, but omits the on-chain `ci.predicate deliveredAmt witness` verification gate. -/
def uncheckedFulfill (caller : Hash) (s : EscrowState) (id solver : Hash) (deliveredAmt : Nat)
    (witness : Hash) (height : Nat) : Option EscrowState :=
  if caller == solver then
    match s.lookup id with
    | some (.open ci) =>
      if decide (height ≤ ci.deadlineHeight) &&
         decide (ci.minWanted ≤ deliveredAmt) &&
         decide (deliveredAmt ≤ s.balance solver ci.wantedToken) then
        let fillRec : FillReceipt := {
          intentId := id
          solver := solver
          deliveredAmt := deliveredAmt
          witnessHash := witness
          settledHeight := height
        }
        let b1 := debitBal s.balances solver ci.wantedToken deliveredAmt
        let b2 := creditBal b1 ci.maker ci.wantedToken deliveredAmt
        let b3 := creditBal b2 solver ci.offered.token ci.offered.amount
        let book' := s.book.setStatus id (.filled fillRec)
        some { book := book', balances := b3 }
      else
        none
    | _ => none
  else
    none

private def repeatByteHash (b : UInt8) : Hash :=
  ⟨⟨Array.replicate 32 b⟩, by simp [ByteArray.size]⟩

private theorem repeatByteHash_ne {b1 b2 : UInt8} (hne : b1 ≠ b2) :
    repeatByteHash b1 ≠ repeatByteHash b2 := by
  intro heq
  have hdata : (repeatByteHash b1).bytes.data[0]'(by simp [repeatByteHash]) =
      (repeatByteHash b2).bytes.data[0]'(by simp [repeatByteHash]) := by
    simp [heq]
  apply hne
  simpa [repeatByteHash] using hdata

/-- **Negative Floor (`uncheckedSolver_violates_intent`)**:
Even when `caller == solver` is authenticated, omitting the on-chain `ci.predicate` check allows an
adversarial solver to drain `ci.offered` from escrow into its own balance while violating
`ci.predicate` (whereas `fulfill` rejects the adversarial fill with `none`). -/
theorem uncheckedSolver_violates_intent :
    ∃ (s s' : EscrowState) (ci : CoIntent) (solver witness : Hash) (deliveredAmt height : Nat),
      s.lookup ci.id = some (.open ci) ∧
      0 < ci.offered.amount ∧
      ci.predicate deliveredAmt witness = false ∧
      fulfill solver s ci.id solver deliveredAmt witness height = none ∧
      uncheckedFulfill solver s ci.id solver deliveredAmt witness height = some s' ∧
      s'.balance solver ci.offered.token =
        s.balance solver ci.offered.token + ci.offered.amount := by
  let tokOffered := repeatByteHash 1
  let tokWanted := repeatByteHash 2
  let maker := repeatByteHash 10
  let solver := repeatByteHash 20
  let intentId := repeatByteHash 30
  let goodWitness := repeatByteHash 99
  let badWitness := repeatByteHash 0
  let ci : CoIntent := {
    id := intentId
    maker := maker
    offered := { token := tokOffered, amount := 50 }
    wantedToken := tokWanted
    minWanted := 10
    predicate := fun _ w => w == goodWitness
    deadlineHeight := 100
  }
  let s : EscrowState := {
    book := [(intentId, .open ci)]
    balances := [((solver, tokWanted), 10)]
  }
  have htok_ne : tokOffered ≠ tokWanted := repeatByteHash_ne (by decide)
  have hwit_ne : badWitness ≠ goodWitness := repeatByteHash_ne (by decide)
  have hpred_false : ci.predicate 10 badWitness = false :=
    beq_eq_false_iff_ne.mpr hwit_ne
  have hbal_solv : 10 ≤ s.balance solver tokWanted := by
    simp [s, EscrowState.balance, balanceOf]
  have hful_none : fulfill solver s intentId solver 10 badWitness 5 = none := by
    unfold fulfill EscrowState.lookup IntentBook.lookup
    simp [s, ci, hwit_ne]
  let fillRec : FillReceipt := {
    intentId := intentId
    solver := solver
    deliveredAmt := 10
    witnessHash := badWitness
    settledHeight := 5
  }
  let b1 := debitBal s.balances solver tokWanted 10
  let b2 := creditBal b1 maker tokWanted 10
  let b3 := creditBal b2 solver tokOffered 50
  let s' : EscrowState := {
    book := s.book.setStatus intentId (.filled fillRec)
    balances := b3
  }
  refine ⟨s, s', ci, solver, badWitness, 10, 5, ?_, by decide, hpred_false, hful_none, ?_, ?_⟩
  · simp [s, ci, EscrowState.lookup, IntentBook.lookup]
  · unfold uncheckedFulfill EscrowState.lookup IntentBook.lookup
    simp only [s, ci, beq_self_eq_true, ↓reduceIte]
    have hcond : (decide (5 ≤ 100) && decide (10 ≤ 10) &&
        decide (10 ≤ s.balance solver tokWanted)) = true := by
      simp [hbal_solv]
    rw [hcond]
    rfl
  · unfold EscrowState.balance
    dsimp only [s', b3, b2, b1]
    rw [balanceOf_creditBal, balanceOf_creditBal, balanceOf_debitBal _ _ _ _ hbal_solv]
    simp [ci, htok_ne]

/-- First-order pure contract call ADT (`IO S` message payload `argm`) covering the complete
`CoIntent` settlement lifecycle with zero higher-order callbacks or reentrancy.
Caller identity (`fromAddr`) and consensus block height (`height`) are NEVER accepted from the
untrusted call payload; they are supplied from Kindelia's authenticated `main` environment
`(stat, fromAddr, coin, height, argm)`. -/
inductive CoIntentCall where
  | open (ci : CoIntent)
  | fulfill (id : Hash) (deliveredAmt : Nat) (witness : Hash)
  | cancel (id : Hash)
  | batchSettle (cand : CandidateSolution)
  | ringSettle (legs : List CoIntent) (witnessOf : Hash → Hash)

/-- Pure first-order state transition executing `CoIntent` settlement inside Kindelia's `IO S`
contract model under authenticated `caller : Hash` (`fromAddr`) and consensus `blockHeight : Nat`
from `(stat, fromAddr, coin, height, argm)`. -/
def stepCoIntentContract (caller : Hash) (blockHeight : Nat) (s : EscrowState)
    (call : CoIntentCall) : Option EscrowState :=
  match call with
  | .open ci => openIntent caller s ci
  | .fulfill id amt wit => fulfill caller s id caller amt wit blockHeight
  | .cancel id => cancel caller s id blockHeight
  | .batchSettle cand => verifyAndSettle caller s cand blockHeight
  | .ringSettle legs witnessOf => settleRing s legs witnessOf blockHeight

/-- Every transition of the first-order `CoIntent` contract conserves `totalToken` across all
tokens `tok : Hash`. -/
theorem stepCoIntentContract_conserves
    {caller : Hash} {blockHeight : Nat} {s s' : EscrowState} {call : CoIntentCall}
    (hstep : stepCoIntentContract caller blockHeight s call = some s') (tok : Hash) :
    totalToken s' tok = totalToken s tok := by
  cases call with
  | «open» ci => exact openIntent_conserves hstep tok
  | fulfill id amt wit => exact fulfill_conserves hstep tok
  | cancel id => exact cancel_conserves hstep tok
  | batchSettle cand =>
    exact (solver_untrusted_soundness (fun _ => cand) caller s s' blockHeight hstep).2.1 tok
  | ringSettle legs witnessOf =>
    exact ((settleRing_atomic_and_conserves s legs witnessOf blockHeight).2 s' hstep).2.1 tok

/-- **Third-Party Free-Balance Custody (`coIntent_thirdParty_custody`)**:
Across any authenticated transition `stepCoIntentContract caller blockHeight s call = some s'`,
for **every** third-party account `acct ≠ caller` and **every** token `tok : Hash`,
`s.balance acct tok ≤ s'.balance acct tok`:
- `openIntent` requires `caller == ci.maker` and debits only `ci.maker = caller`;
- `fulfill` requires `caller == solver` and debits only `solver = caller` while crediting `ci.maker`;
- `cancel` credits only `ci.maker` without debiting any account;
- `verifyAndSettle` requires `caller == cand.solver` and debits only `cand.solver = caller`;
- `settleRing` requires `0` external solver liquidity and credits makers strictly from
  already-escrowed `.open` locks (so permissionless ring relaying cannot decrease any account's
  free balance). -/
theorem coIntent_thirdParty_custody
    {caller : Hash} {blockHeight : Nat} {s s' : EscrowState} {call : CoIntentCall}
    (hstep : stepCoIntentContract caller blockHeight s call = some s')
    (acct tok : Hash) (hne : acct ≠ caller) :
    s.balance acct tok ≤ s'.balance acct tok := by
  cases call with
  | «open» ci => exact openIntent_thirdParty_custody hstep acct tok hne
  | fulfill id amt wit => exact fulfill_thirdParty_custody hstep acct tok hne
  | cancel id => exact cancel_thirdParty_custody hstep acct tok
  | batchSettle cand =>
    exact (solver_untrusted_soundness (fun _ => cand) caller s s' blockHeight hstep).2.2.1
      acct tok hne
  | ringSettle legs witnessOf =>
    exact settleRing_custody hstep acct tok

end Kindliad.Extensions
