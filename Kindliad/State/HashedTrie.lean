import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.Crypto.Winternitz
import Kindliad.State.Value
import Kindliad.State.Trie
import Kindliad.State.Book
import Kindliad.Ledger.Action
import Kindliad.Ledger.Apply
import Kindliad.Ledger.Proofs

/-!
# Gap 21 Crit-Bit Depth Griefing Refutation & 34-Byte Hashed-Key Trie Fix (`slotKey`)

1. **Exact Refutation of Unkeyed Crit-Bit Depth Griefing (`gap21_exact_229376_griefing`)**:
   Constructs `flipBit` and `griefTrie` (inserting 256 zero-coin accounts `{flipBit victim k | k : Fin 256}`)
   and proves that with **0 coin spent**, it preserves `Canonical` and total coin supply while
   forcing the exact theoretical maxima `walkNodes = 256`, `writeWalkNodes = 512`,
   `dirtyBatchCells = 520`, and **exact `+229,376` extra work** (`98,304` `MET` + `131,072` keep),
   matching `SPEC.md` Gap 21 to the exact unit. Also proves `gap21_strands_low_work_tx`, showing
   an already-signed `tx.work ≤ 98304` transaction fails (`bodyOk = false`, burning fees and
   consuming its one-time WOTS key!) when front-run by `griefTrie`.
2. **34-Byte Domain-Separated Hashed-Key Fix (`slotKey`)**:
   - `slotKeyPreimage addr := #[0x4B, 0x54] ++ addr.bytes` (`34 < 136 = sha3Rate`, single Keccak
     permutation and length-disjoint from every other SHA3-256 preimage in the protocol);
   - Constructive `Type`-valued **`hashedTrie_depth_extracts_prefix_preimage`** (`[propext, Quot.sound]`,
     `0 Classical.choice`): reaching walk depth `D ≥ 1` constructively extracts either a SHA3
     collision or an account `g ≠ victim` in `t` whose `slotKey H g` agrees with `slotKey H victim`
     on all leading bits `0 .. D - 2`;
   - Exact 256-bit prefix-match cardinality (`prefix_match_exact_fraction` & `prefix_match_bijection`).
-/

namespace Kindliad.State

/-! ## §1. Bit-Flipping (`flipBit`) & `griefTrie` -/

private theorem uint8_bit0_iff_ht (z : UInt8) :
    decide ((z &&& 1) = 1) = z.toBitVec[0] := by
  have hz : (z &&& 1).toBitVec = z.toBitVec &&& 1#8 := UInt8.toBitVec_and z 1
  cases hb : z.toBitVec[0]
  · have h0 : z &&& 1 = 0 := by
      apply UInt8.eq_of_toBitVec_eq
      ext i hi
      rw [hz, BitVec.getElem_and]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> try omega
      · simp [hb]
      all_goals simp
    rw [h0]; rfl
  · have h1 : z &&& 1 = 1 := by
      apply UInt8.eq_of_toBitVec_eq
      ext i hi
      rw [hz, BitVec.getElem_and]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> try omega
      · simp [hb]
      all_goals simp
    rw [h1]; rfl

private theorem uint8_bit_eq_getElem (z : UInt8) (r : Nat) (hr : r < 8) :
    decide (((z >>> r.toUInt8) &&& 1) = 1) = z.toBitVec[r] := by
  rw [uint8_bit0_iff_ht]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> try omega
  all_goals simp [UInt8.toBitVec_shiftRight]

private theorem mask_bit_fin8 (r s : Fin 8) :
    ((1 : UInt8) <<< s.val.toUInt8).toBitVec[r.val] = decide (r.val = s.val) := by
  revert r s
  decide

private theorem uint8_xor_shl_bit (z : UInt8) (r s : Nat) (hr : r < 8) (hs : s < 8) :
    decide ((((z ^^^ ((1 : UInt8) <<< s.toUInt8)) >>> r.toUInt8) &&& 1) = 1) =
      if r = s then !decide (((z >>> r.toUInt8) &&& 1) = 1)
      else decide (((z >>> r.toUInt8) &&& 1) = 1) := by
  rw [uint8_bit_eq_getElem _ r hr, uint8_bit_eq_getElem z r hr]
  rw [UInt8.toBitVec_xor, BitVec.getElem_xor]
  have hmask := mask_bit_fin8 ⟨r, hr⟩ ⟨s, hs⟩
  rw [hmask]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

/-- Flip bit `k` (LSB-first, matching `Hash.bit`) of `a`. -/
def flipBit (a : Hash) (k : Fin 256) : Hash :=
  Crypto.hashOfBytes fun i =>
    if i.val = k.val / 8 then
      a.byte i ^^^ ((1 : UInt8) <<< (k.val % 8).toUInt8)
    else
      a.byte i

theorem flipBit_bit (a : Hash) (k : Fin 256) (i : Nat) (hi : i < 256) :
    (flipBit a k).bit i = if i = k.val then !(a.bit i) else a.bit i := by
  have hk := k.isLt
  have hbyte : (flipBit a k).bytes[i / 8]'(by have := (flipBit a k).size_eq; omega) =
      if i / 8 = k.val / 8 then
        (a.bytes[i / 8]'(by have := a.size_eq; omega)) ^^^ ((1 : UInt8) <<< (k.val % 8).toUInt8)
      else
        a.bytes[i / 8]'(by have := a.size_eq; omega) := by
    have := Crypto.hashOfBytes_byte
      (fun j : Fin 32 =>
        if j.val = k.val / 8 then
          a.byte j ^^^ ((1 : UInt8) <<< (k.val % 8).toUInt8)
        else a.byte j)
      ⟨i / 8, by omega⟩
    simpa [flipBit, Hash.byte] using this
  unfold Hash.bit
  simp only [hi, ↓reduceDIte, hbyte]
  by_cases hdiv : i / 8 = k.val / 8
  · simp only [hdiv, ↓reduceIte]
    rw [uint8_xor_shl_bit _ (i % 8) (k.val % 8) (by omega) (by omega)]
    by_cases hmod : i % 8 = k.val % 8
    · have hik : i = k.val := by omega
      simp [hik]
    · have hik : i ≠ k.val := by omega
      simp [hmod, hik]
  · have hik : i ≠ k.val := by omega
    simp [hdiv, hik]

theorem flipBit_ne_self (a : Hash) (k : Fin 256) : flipBit a k ≠ a := by
  intro heq
  have hb := congrArg (fun h : Hash => h.bit k.val) heq
  rw [flipBit_bit a k k.val k.isLt] at hb
  simp only [↓reduceIte] at hb
  cases h : a.bit k.val <;> rw [h] at hb <;> cases hb

theorem flipBit_inj (a : Hash) {k1 k2 : Fin 256} (heq : flipBit a k1 = flipBit a k2) :
    k1 = k2 := by
  by_cases h : k1 = k2
  · exact h
  · exfalso
    have hval : k1.val ≠ k2.val := fun hv => h (Fin.ext hv)
    have hb := congrArg (fun x : Hash => x.bit k1.val) heq
    rw [flipBit_bit a k1 k1.val k1.isLt, flipBit_bit a k2 k1.val k1.isLt] at hb
    simp only [↓reduceIte, hval] at hb
    cases hbit : a.bit k1.val <;> rw [hbit] at hb <;> cases hb

theorem diverge_flipBit_self (a : Hash) (k : Fin 256) (d : Nat) (hd : d ≤ k.val) :
    Trie.diverge (flipBit a k) a d 256 = some k.val := by
  rw [Trie.diverge_some]
  refine ⟨hd, k.isLt, ?_, fun i _ hik => ?_⟩
  · rw [flipBit_bit a k k.val k.isLt]
    simp only [↓reduceIte]
    cases a.bit k.val <;> decide
  · rw [flipBit_bit a k i (by omega)]
    have hne : i ≠ k.val := by omega
    simp [hne]

/-- Insert 256 zero-coin prefix-colliding accounts `{flipBit victim k | k ∈ 0..255}` into `t0`. -/
def griefTrie (t0 : Trie Entry) (victim : Hash) : Trie Entry :=
  (List.finRange 256).foldl
    (fun t k => let g := flipBit victim k; t.insert g (.account g 0)) t0

private def griefPrefix (t0 : Trie Entry) (victim : Hash) : Nat → Trie Entry
  | 0 => t0
  | m + 1 =>
    let prev := griefPrefix t0 victim m
    if hm : m < 256 then
      let g := flipBit victim ⟨m, hm⟩
      prev.insert g (.account g 0)
    else prev

private theorem griefPrefix_eq_take (t0 : Trie Entry) (victim : Hash) :
    ∀ m, m ≤ 256 →
      ((List.finRange 256).take m).foldl
        (fun t k => let g := flipBit victim k; t.insert g (.account g 0)) t0 =
      griefPrefix t0 victim m
  | 0, _ => rfl
  | m + 1, hm => by
    have hlt : m < 256 := by omega
    have hlt_len : m < (List.finRange 256).length := by simp [List.length_finRange]; omega
    rw [List.take_succ_eq_append_getElem hlt_len, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [griefPrefix_eq_take t0 victim m (by omega)]
    simp only [griefPrefix, hlt, ↓reduceDIte, List.getElem_finRange]
    rfl

private theorem griefTrie_eq_griefPrefix (t0 : Trie Entry) (victim : Hash) :
    griefTrie t0 victim = griefPrefix t0 victim 256 := by
  have htake : (List.finRange 256).take 256 = List.finRange 256 := by
    rw [List.take_of_length_le (by simp [List.length_finRange])]
  simpa [griefTrie, htake] using griefPrefix_eq_take t0 victim 256 (Nat.le_refl 256)

/-! ## §2. Spine Invariant & Exact `+229,376` Gap 21 Refutation Theorem -/

/-- Exact chain of internal split nodes `d, d+1, ..., m-1` along `victim`'s path, terminating at
leaf `(victim, e)` at depth `m`. -/
private def VictimSpine (victim : Hash) (e : Entry) : Nat → Nat → Trie Entry → Prop
  | d, m, t =>
    if d < m then
      ∃ h rep l r,
        t = .node h d rep l r ∧
        if victim.bit d then VictimSpine victim e (d + 1) m r
        else VictimSpine victim e (d + 1) m l
    else
      ∃ h, t = .leaf h victim e
termination_by d m _ => m - d

private theorem victimSpine_base {victim : Hash} {e : Entry} {m : Nat} {t : Trie Entry} :
    VictimSpine victim e m m t ↔ ∃ h, t = .leaf h victim e := by
  rw [VictimSpine]
  simp

private theorem victimSpine_step {victim : Hash} {e : Entry} {d m : Nat} {t : Trie Entry}
    (hlt : d < m) :
    VictimSpine victim e d m t ↔
      ∃ h rep l r,
        t = .node h d rep l r ∧
        if victim.bit d then VictimSpine victim e (d + 1) m r
        else VictimSpine victim e (d + 1) m l := by
  rw [VictimSpine]
  simp [hlt]

private theorem insAt_flipBit_extends_spine (victim : Hash) (e : Entry) (m : Nat) (hm : m < 256)
    (v : Entry) :
    ∀ (d : Nat) (t : Trie Entry), d ≤ m →
      VictimSpine victim e d m t →
      VictimSpine victim e d (m + 1) (Trie.insAt (flipBit victim ⟨m, hm⟩) v d t) := by
  intro d
  induction hsteps : m - d generalizing d with
  | zero =>
    intro t hd hsp
    have hdm : d = m := by omega
    subst hdm
    obtain ⟨h, rfl⟩ := (victimSpine_base).mp hsp
    rw [victimSpine_step (by omega)]
    unfold Trie.insAt
    have hne : flipBit victim ⟨d, hm⟩ ≠ victim := flipBit_ne_self victim ⟨d, hm⟩
    have hdiv : Trie.diverge (flipBit victim ⟨d, hm⟩) victim d 256 = some d :=
      diverge_flipBit_self victim ⟨d, hm⟩ d (Nat.le_refl d)
    have hbit : (flipBit victim ⟨d, hm⟩).bit d = !(victim.bit d) := by
      rw [flipBit_bit victim ⟨d, hm⟩ d hm]
      simp
    simp only [hne, ↓reduceIte, hdiv, hbit]
    cases hv : victim.bit d
    · simp only [Bool.not_false, ↓reduceIte, Trie.mkNode, Bool.false_eq_true]
      refine ⟨_, victim, .leaf h victim e, Trie.mkLeaf (flipBit victim ⟨d, hm⟩) v, rfl, ?_⟩
      exact victimSpine_base.mpr ⟨h, rfl⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Trie.mkNode]
      refine ⟨_, flipBit victim ⟨d, hm⟩, Trie.mkLeaf (flipBit victim ⟨d, hm⟩) v, .leaf h victim e, rfl, ?_⟩
      exact victimSpine_base.mpr ⟨h, rfl⟩
  | succ k ih =>
    intro t hd hsp
    have hlt : d < m := by omega
    obtain ⟨h, rep, l, r, rfl, hchild⟩ := (victimSpine_step hlt).mp hsp
    rw [victimSpine_step (by omega)]
    unfold Trie.insAt
    have hdiv_none : Trie.diverge (flipBit victim ⟨m, hm⟩) rep d d = none := by
      simp [Trie.diverge]
    have hbit_eq : (flipBit victim ⟨m, hm⟩).bit d = victim.bit d := by
      rw [flipBit_bit victim ⟨m, hm⟩ d (by omega)]
      have hne : d ≠ m := by omega
      simp [hne]
    simp only [hdiv_none, hbit_eq]
    cases hv : victim.bit d
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchild ⊢
      refine ⟨_, _, _, r, rfl, ih (d + 1) (by omega) l (by omega) hchild⟩
    · simp only [hv, ↓reduceIte] at hchild ⊢
      refine ⟨_, rep, l, _, rfl, ih (d + 1) (by omega) r (by omega) hchild⟩

private theorem insAt_victim_preserves_spine (victim : Hash) (e e' : Entry) (m : Nat) :
    ∀ (d : Nat) (t : Trie Entry), d ≤ m →
      VictimSpine victim e d m t →
      VictimSpine victim e' d m (Trie.insAt victim e' d t) := by
  intro d
  induction hsteps : m - d generalizing d with
  | zero =>
    intro t hd hsp
    have hdm : d = m := by omega
    subst hdm
    obtain ⟨_, rfl⟩ := victimSpine_base.mp hsp
    exact victimSpine_base.mpr ⟨leafHash victim e', by simp [Trie.insAt, Trie.mkLeaf]⟩
  | succ k ih =>
    intro t hd hsp
    have hlt : d < m := by omega
    obtain ⟨h, rep, l, r, rfl, hchild⟩ := (victimSpine_step hlt).mp hsp
    rw [victimSpine_step hlt]
    unfold Trie.insAt
    have hdiv_none : Trie.diverge victim rep d d = none := by simp [Trie.diverge]
    simp only [hdiv_none]
    cases hv : victim.bit d
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchild ⊢
      exact ⟨_, _, _, r, rfl, ih (d + 1) (by omega) l (by omega) hchild⟩
    · simp only [hv, ↓reduceIte] at hchild ⊢
      exact ⟨_, rep, l, _, rfl, ih (d + 1) (by omega) r (by omega) hchild⟩

private theorem griefPrefix_spine (victim : Hash) (e : Entry) :
    ∀ m, m ≤ 256 →
      VictimSpine victim e 0 m (griefPrefix ((Trie.empty : Trie Entry).insert victim e) victim m)
  | 0, _ => by
    exact victimSpine_base.mpr ⟨leafHash victim e, rfl⟩
  | m + 1, hm => by
    have hlt : m < 256 := by omega
    have hprev := griefPrefix_spine victim e m (by omega)
    simp only [griefPrefix, hlt, ↓reduceDIte]
    exact insAt_flipBit_extends_spine victim e m hlt _ 0 _ (Nat.zero_le m) hprev

private theorem victimSpine_nearWalk (victim : Hash) (e : Entry) (m : Nat) :
    ∀ (d : Nat) (t : Trie Entry), d ≤ m →
      VictimSpine victim e d m t →
      t.nearWalk victim = (some victim, m - d) := by
  intro d
  induction hsteps : m - d generalizing d with
  | zero =>
    intro t hd hsp
    have hdm : d = m := by omega
    subst hdm
    obtain ⟨_, rfl⟩ := victimSpine_base.mp hsp
    simp [Trie.nearWalk]
  | succ k ih =>
    intro t hd hsp
    have hlt : d < m := by omega
    obtain ⟨_, _, l, r, rfl, hchild⟩ := (victimSpine_step hlt).mp hsp
    unfold Trie.nearWalk
    cases hv : victim.bit d
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchild ⊢
      rw [ih (d + 1) (by omega) l (by omega) hchild]
    · simp only [hv, ↓reduceIte] at hchild ⊢
      rw [ih (d + 1) (by omega) r (by omega) hchild]

private theorem victimSpine_walkSetNodes (victim : Hash) (e : Entry) (m : Nat) (hm : m ≤ 256) :
    ∀ (d : Nat) (t : Trie Entry), d ≤ m →
      VictimSpine victim e d m t →
      t.walkSetNodes 256 victim = m - d := by
  intro d
  induction hsteps : m - d generalizing d with
  | zero =>
    intro t hd hsp
    have hdm : d = m := by omega
    subst hdm
    obtain ⟨_, rfl⟩ := victimSpine_base.mp hsp
    simp [Trie.walkSetNodes]
  | succ k ih =>
    intro t hd hsp
    have hlt : d < m := by omega
    obtain ⟨_, _, l, r, rfl, hchild⟩ := (victimSpine_step hlt).mp hsp
    unfold Trie.walkSetNodes
    have hd256 : d < 256 := by omega
    simp only [hd256, ↓reduceIte]
    cases hv : victim.bit d
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchild ⊢
      rw [ih (d + 1) (by omega) l (by omega) hchild]
      omega
    · simp only [hv, ↓reduceIte] at hchild ⊢
      rw [ih (d + 1) (by omega) r (by omega) hchild]
      omega

private theorem dirtyGo_nil {V : Type} (f : Hash → V → Nat) (t : Trie V) :
    Trie.dirtyBatchCells.go f t [] = 0 := by
  cases t <;> simp [Trie.dirtyBatchCells.go]

private theorem victimSpine_dirtyGo (victim k : Hash) (c : UInt64) (m : Nat) :
    ∀ (d : Nat) (t : Trie Entry), d ≤ m →
      VictimSpine victim (.account k c) d m t →
      Trie.dirtyBatchCells.go (Ledger.entryBodyNewCells []) t [victim] = 2 * (m - d) + 8 := by
  intro d
  induction hsteps : m - d generalizing d with
  | zero =>
    intro t hd hsp
    have hdm : d = m := by omega
    subst hdm
    obtain ⟨_, rfl⟩ := victimSpine_base.mp hsp
    simp [Trie.dirtyBatchCells.go, Ledger.entryBodyNewCells]
  | succ j ih =>
    intro t hd hsp
    have hlt : d < m := by omega
    obtain ⟨_, _, l, r, rfl, hchild⟩ := (victimSpine_step hlt).mp hsp
    unfold Trie.dirtyBatchCells.go
    cases hv : victim.bit d
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hchild ⊢
      simp only [List.filter_cons, List.filter_nil, hv, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, List.isEmpty_cons, List.isEmpty_nil, Bool.false_and]
      rw [dirtyGo_nil, ih (d + 1) (by omega) l (by omega) hchild]
      omega
    · simp only [hv, ↓reduceIte] at hchild ⊢
      simp only [List.filter_cons, List.filter_nil, hv, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.isEmpty_nil, List.isEmpty_cons, Bool.true_and]
      rw [dirtyGo_nil, ih (d + 1) (by omega) r (by omega) hchild]
      omega

private theorem foldl_grief_canonical_and_supply (victim : Hash) :
    ∀ (ks : List (Fin 256)) (t0 : Trie Entry),
      ks.Nodup →
      Trie.Canonical t0 →
      (∀ k ∈ ks, t0.get (flipBit victim k) = none) →
      let tF := ks.foldl (fun t k => let g := flipBit victim k; t.insert g (.account g 0)) t0
      Trie.Canonical tF ∧ tF.sumBy Entry.coinVal = t0.sumBy Entry.coinVal
  | [], t0, _, hcan, _ => ⟨hcan, rfl⟩
  | k :: rest, t0, hnd, hcan, hnone => by
    obtain ⟨hk_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    let g := flipBit victim k
    let t1 := t0.insert g (.account g 0)
    have hcan1 : Trie.Canonical t1 := hcan.insert _ _
    have hsum1 : t1.sumBy Entry.coinVal = t0.sumBy Entry.coinVal := by
      have h := Trie.sumBy_insert Entry.coinVal hcan g (.account g 0)
      have hg0 : t0.get g = none := hnone k List.mem_cons_self
      rw [hg0] at h
      simp only [Entry.coinVal, UInt64.toNat_zero, Nat.add_zero] at h
      exact h
    have hnone1 : ∀ k' ∈ rest, t1.get (flipBit victim k') = none := by
      intro k' hk'
      have hne_k : k' ≠ k := fun heq => hk_not_mem (heq ▸ hk')
      have hne_g : flipBit victim k' ≠ g := fun heq => hne_k (flipBit_inj victim heq)
      rw [Trie.get_insert_ne t0 _ hne_g]
      exact hnone k' (List.mem_cons_of_mem k hk')
    obtain ⟨hcanF, hsumF⟩ := foldl_grief_canonical_and_supply victim rest t1 hnd_rest hcan1 hnone1
    exact ⟨hcanF, hsumF.trans hsum1⟩

/-- **Sharp Refutation Theorem (`gap21_exact_229376_griefing`)**:
On singleton `tClean = Trie.empty.insert victim (.account k c)`, inserting 256 zero-coin accounts
`{flipBit victim j | j ∈ 0..255}`:
1. Preserves `Canonical` and total coin supply (`0` coin spent!);
2. Attains the exact theoretical maxima `walkNodes = 256`, `writeWalkNodes = 512`, and
   `dirtyBatchCells [victim] = 520`;
3. Imposes **exactly `229,376`** extra work (`98,304` `MET` + `131,072` keep) over `tClean`! -/
theorem gap21_exact_229376_griefing (victim : Hash) (e : Entry) {k : Hash} {c : UInt64}
    (he : e = .account k c) :
    let tClean := (Trie.empty : Trie Entry).insert victim e
    let tGrief := griefTrie tClean victim
    Trie.Canonical tGrief ∧
    tGrief.sumBy Entry.coinVal = tClean.sumBy Entry.coinVal ∧
    tGrief.walkNodes victim = 256 ∧
    tGrief.writeWalkNodes victim = 512 ∧
    Trie.dirtyBatchCells (Ledger.entryBodyNewCells []) tGrief [victim] = 520 ∧
    (tGrief.walkNodes victim + tGrief.writeWalkNodes victim) * Ledger.workNode +
      (Trie.dirtyBatchCells (Ledger.entryBodyNewCells []) tGrief [victim] -
       Trie.dirtyBatchCells (Ledger.entryBodyNewCells []) tClean [victim]) *
        Ledger.keepWorkPerCell = 229376 := by
  subst he
  let tClean := (Trie.empty : Trie Entry).insert victim (.account k c)
  let tGrief := griefTrie tClean victim
  have hcan_clean : Trie.Canonical tClean := Trie.Canonical.empty.insert _ _
  have hnone_clean : ∀ j ∈ List.finRange 256, tClean.get (flipBit victim j) = none := by
    intro j _
    rw [Trie.get_insert_ne Trie.empty _ (flipBit_ne_self victim j)]
    rfl
  obtain ⟨hcan_g, hsum_g⟩ :=
    foldl_grief_canonical_and_supply victim (List.finRange 256) tClean
      (List.nodup_finRange 256) hcan_clean hnone_clean
  have hspine : VictimSpine victim (.account k c) 0 256 tGrief := by
    change VictimSpine victim (.account k c) 0 256 (griefTrie tClean victim)
    rw [griefTrie_eq_griefPrefix]
    exact griefPrefix_spine victim (.account k c) 256 (Nat.le_refl 256)
  have hnear : tGrief.nearWalk victim = (some victim, 256) :=
    victimSpine_nearWalk victim (.account k c) 256 0 tGrief (Nat.zero_le 256) hspine
  have hwalk : tGrief.walkNodes victim = 256 := by
    simp [Trie.walkNodes, hnear]
  have hset : tGrief.walkSetNodes 256 victim = 256 :=
    victimSpine_walkSetNodes victim (.account k c) 256 (Nat.le_refl 256) 0 tGrief (Nat.zero_le 256) hspine
  have hwrite : tGrief.writeWalkNodes victim = 512 := by
    unfold Trie.writeWalkNodes
    rw [hnear]
    dsimp only
    have hdiv : Trie.diverge victim victim 0 256 = none :=
      Trie.diverge_none.mpr (fun _ _ _ => rfl)
    rw [hdiv]
    dsimp only [Option.getD]
    rw [hset]
  have hdirty_g : Trie.dirtyBatchCells (Ledger.entryBodyNewCells []) tGrief [victim] = 520 := by
    unfold Trie.dirtyBatchCells
    change Trie.dirtyBatchCells.go (Ledger.entryBodyNewCells []) tGrief [victim] = 520
    exact victimSpine_dirtyGo victim k c 256 0 tGrief (Nat.zero_le 256) hspine
  have hdirty_c : Trie.dirtyBatchCells (Ledger.entryBodyNewCells []) tClean [victim] = 8 := by
    unfold Trie.dirtyBatchCells
    change Trie.dirtyBatchCells.go (Ledger.entryBodyNewCells []) tClean [victim] = 8
    exact victimSpine_dirtyGo victim k c 0 0 tClean (Nat.le_refl 0)
      (griefPrefix_spine victim (.account k c) 0 (Nat.zero_le 256))
  refine ⟨hcan_g, hsum_g, hwalk, hwrite, hdirty_g, ?_⟩
  rw [hwalk, hwrite, hdirty_g, hdirty_c]
  decide

private theorem decodeIoStep?_send_encode (recipient : Hash) (sendAmt : UInt64) :
    Ledger.decodeIoStep?
      (Ledger.encodeIoPVal (.exec (.send recipient sendAmt []) Ledger.afterSendStatPVal)) =
    some (.exec (.send recipient sendAmt [] (PVal.ofFresh (dataToVal []))) Ledger.afterSendStatPVal) := by
  simp [Ledger.decodeIoStep?, Ledger.decodeActnPVal?, Ledger.encodeIoPVal, Ledger.encodeActn,
    PVal.ofFresh]

private theorem stepSend_root_metNodes_ge {tx : Ledger.Tx} {st : Ledger.Step2State}
    {addr : Hash} {coin : UInt64} {argmP : PVal} {out : Ledger.SendOutcome}
    {k : Hash} {c : UInt64}
    (hstk : st.stack = [])
    (hget : st.map.get tx.fromAddr = some (.account k c))
    (hwalk : st.map.walkNodes tx.fromAddr = 256)
    (hwrite : st.map.writeWalkNodes tx.fromAddr = 512)
    (hsend : Ledger.stepSend tx st addr coin argmP = some out) :
    768 ≤ out.state.metNodes ∧ out.state.work ≤ st.work := by
  unfold Ledger.stepSend at hsend
  split at hsend
  · dsimp only at hsend
    rw [hstk, hget] at hsend
    dsimp only at hsend
    by_cases hcoin : coin ≤ c
    · simp only [hcoin, ↓reduceIte] at hsend
      cases hrecv : (st.map.insert tx.fromAddr (.account k (c - coin))).get addr with
      | none =>
        rw [hrecv] at hsend
        injection hsend with hout; subst hout
        dsimp only [Ledger.SendOutcome.state]
        rw [hwalk, hwrite]; omega
      | some re =>
        cases re with
        | account rk rc =>
          rw [hrecv] at hsend; dsimp only at hsend
          split at hsend
          · injection hsend with hout; subst hout
            dsimp only [Ledger.SendOutcome.state]
            rw [hwalk, hwrite]; omega
          · cases hsend
        | contract rc rm rs =>
          rw [hrecv] at hsend; dsimp only at hsend
          split at hsend
          · injection hsend with hout; subst hout
            dsimp only [Ledger.SendOutcome.state]
            rw [hwalk, hwrite]; omega
          · cases hsend
        | busy => rw [hrecv] at hsend; cases hsend
    · simp [hcoin] at hsend
  · cases hsend

private theorem callTopMain_none_of_gt {rt : Ledger.VmRuntime} {oldBook : Book} {tx : Ledger.Tx}
    {height : UInt64} {st : Ledger.Step2State} {stat : PVal} {coin : UInt64} {argmP : PVal}
    (hgt : st.work < Ledger.workCall + st.metNodes * Ledger.workNode) :
    Ledger.callTopMain rt oldBook tx height st stat coin argmP = none := by
  unfold Ledger.callTopMain
  have hnot : ¬ (Ledger.workCall + st.metNodes * Ledger.workNode ≤ st.work) := by omega
  simp [hnot]

private theorem callTopMain_stdTransfer_init (recipient : Hash) (sendAmt : UInt64)
    (oldBook : Book) (tx : Ledger.Tx) (height : UInt64) (st : Ledger.Step2State)
    (hstk : st.stack = []) {io0 : PVal} {st0 : Ledger.Step2State}
    (hcall : Ledger.callTopMain (Ledger.standardTransferRuntime recipient sendAmt)
      oldBook tx height st Ledger.bodyInitStatePVal 0 Ledger.emptyDataPVal = some (io0, st0)) :
    io0 = Ledger.encodeIoPVal (.exec (.send recipient sendAmt []) Ledger.afterSendStatPVal) ∧
    st0.map = st.map ∧ st0.stack = [] ∧ st0.work ≤ st.work := by
  unfold Ledger.callTopMain at hcall
  dsimp only at hcall
  split at hcall
  · rw [hstk] at hcall
    dsimp only [Ledger.standardTransferRuntime, Ledger.allocMainCallArg,
      Ledger.bodyInitStatePVal] at hcall
    by_cases h16 : 16 ≤ st.work - (Ledger.workCall + st.metNodes * Ledger.workNode)
    · simp only [h16, ↓reduceIte] at hcall
      injection hcall with hp; injection hp with hio hst; subst hio hst
      exact ⟨rfl, rfl, rfl, by dsimp only; omega⟩
    · simp [h16] at hcall
  · cases hcall

private theorem victimSpine_256_strands_low_work_tx (start level : UInt64) (height : Nat)
    (victim k : Hash) (c : UInt64) (recipient : Hash) (sendAmt : UInt64)
    (t : Trie Entry) (hspine_g : VictimSpine victim (.account k c) 0 256 t)
    (hget_v : t.get victim = some (.account k c))
    (tx : Ledger.Tx) (hfrom : tx.fromAddr = victim) (hwork : tx.work.toNat ≤ 98304)
    (hvalid : Ledger.TxValid start level t tx) :
    ∃ out : Ledger.TxOutcome,
      Ledger.applyTxDetailed (Ledger.standardTransferRuntime recipient sendAmt) start level height
        { map := t, book := Book.genesis } tx = some out ∧
      out.bodyOk = false ∧
      Ledger.keyOf out.state victim = some tx.nextKey := by
  have his := (Ledger.valid_iff_applyTxDetailed_isSome
    (Ledger.standardTransferRuntime recipient sendAmt) start level height
    { map := t, book := Book.genesis } tx).mp hvalid
  obtain ⟨out, hap⟩ := Option.isSome_iff_exists.mp his
  have ⟨_, k0, c0, hk0, hfee0, _⟩ := hvalid
  rw [hfrom, hget_v] at hk0
  cases hk0
  let paidMap := t.insert victim (.account tx.nextKey (c - tx.fees))
  have hp : Ledger.payAndRotate start level t tx = some paidMap :=
    (Ledger.payAndRotate_eq_some_iff start level t tx paidMap).mpr
      ⟨hvalid, k, c, by rw [hfrom]; exact hget_v, hfee0, by rw [hfrom]⟩
  have hspine_p : VictimSpine victim (.account tx.nextKey (c - tx.fees)) 0 256 paidMap :=
    insAt_victim_preserves_spine victim (.account k c) (.account tx.nextKey (c - tx.fees)) 256
      0 t (Nat.zero_le 256) hspine_g
  have hnear_p : paidMap.nearWalk victim = (some victim, 256) :=
    victimSpine_nearWalk victim (.account tx.nextKey (c - tx.fees)) 256 0 paidMap
      (Nat.zero_le 256) hspine_p
  have hwalk_p : paidMap.walkNodes victim = 256 := by simp [Trie.walkNodes, hnear_p]
  have hwrite_p : paidMap.writeWalkNodes victim = 512 := by
    unfold Trie.writeWalkNodes
    rw [hnear_p]
    dsimp only
    have hdiv : Trie.diverge victim victim 0 256 = none :=
      Trie.diverge_none.mpr (fun _ _ _ => rfl)
    rw [hdiv]
    dsimp only [Option.getD]
    rw [victimSpine_walkSetNodes victim (.account tx.nextKey (c - tx.fees)) 256 (Nat.le_refl 256)
      0 paidMap (Nat.zero_le 256) hspine_p]
  have hreach_nil : Book.genesis.reachEntries [] [] = (0, []) := by
    unfold Book.reachEntries
    simp only [List.filterMap_nil, List.length_nil]
    generalize Book.genesis.files.size * (Book.genesis.entries.size + 1) +
      Book.genesis.files.foldl (fun acc f => acc + f.termBookDeps.length) 0 + 0 + 1 = K
    cases K <;> rfl
  have hstep2_none : Ledger.execStep2 (Ledger.standardTransferRuntime recipient sendAmt)
      height paidMap Book.genesis tx = none := by
    unfold Ledger.execStep2
    by_cases hsrc : (bytesUpToZero tx.body).size ≤ Ledger.txBodyMax
    · have hchk : (Ledger.standardTransferRuntime recipient sendAmt).checkTxBody
          Book.genesis (bytesUpToZero tx.body) = some [] := rfl
      simp only [hsrc, ↓reduceIte, hchk]
      rw [hreach_nil]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      cases hcall1 : Ledger.callTopMain (Ledger.standardTransferRuntime recipient sendAmt)
          Book.genesis tx (UInt64.ofNat height)
          { map := paidMap, book := Book.genesis, work := tx.work.toNat,
            far := NanoBend.FarState.init tx.work.toNat, metNodes := 0, codeCells := 0,
            reached := [], dirtyAddrs := [], freshStats := [],
            rootStat := Ledger.bodyInitStatePVal, stack := [], trace := [] }
          Ledger.bodyInitStatePVal 0 Ledger.emptyDataPVal with
      | none => rfl
      | some res0 =>
        rcases res0 with ⟨io0, st0⟩
        dsimp only
        have hio0 := callTopMain_stdTransfer_init recipient sendAmt Book.genesis tx
          (UInt64.ofNat height) _ rfl hcall1
        obtain ⟨rfl, hmap0, hstk0, hw0⟩ := hio0
        rw [Ledger.execLoop, decodeIoStep?_send_encode]
        dsimp only
        let st0s := Ledger.setTopStat st0 Ledger.afterSendStatPVal
        have hstk0s : st0s.stack = [] := by simp [st0s, Ledger.setTopStat, hstk0]
        have hmap0s : st0s.map = paidMap := by simp [st0s, Ledger.setTopStat, hstk0, hmap0]
        have hw0s : st0s.work ≤ tx.work.toNat := by simp [st0s, Ledger.setTopStat, hstk0]; exact hw0
        cases hsend : Ledger.stepSend tx st0s recipient sendAmt (PVal.ofFresh (dataToVal [])) with
        | none => rfl
        | some sendRes =>
          have hmet := stepSend_root_metNodes_ge hstk0s
            (by rw [hmap0s, hfrom]; exact Trie.get_insert_same _ _ _)
            (by rw [hmap0s, hfrom]; exact hwalk_p)
            (by rw [hmap0s, hfrom]; exact hwrite_p)
            hsend
          cases sendRes with
          | answer st1 =>
            dsimp only [Ledger.SendOutcome.state] at hmet ⊢
            have hlt : st1.work < Ledger.workCall + st1.metNodes * Ledger.workNode := by
              simp only [Ledger.workCall, Ledger.workNode]; omega
            rw [callTopMain_none_of_gt hlt]
          | enteredContract cAmt cArgmP st1 =>
            dsimp only [Ledger.SendOutcome.state] at hmet ⊢
            have hlt : st1.work < Ledger.workCall + st1.metNodes * Ledger.workNode := by
              simp only [Ledger.workCall, Ledger.workNode]; omega
            rw [callTopMain_none_of_gt hlt]
    · simp [hsrc]
  have hout_eq : out = {
      state := { map := paidMap, book := Book.genesis }
      paidMap := paidMap, bodyOk := false, workLeft := 0, codeCells := 0, trace := [] } := by
    unfold Ledger.applyTxDetailed at hap
    simp only [hp, bind, Option.bind, hstep2_none, Option.some.injEq] at hap
    exact hap.symm
  refine ⟨out, hap, by rw [hout_eq], ?_⟩
  rw [hout_eq]
  simp [Ledger.keyOf, paidMap]

/-- **OTS Front-Run Stranding Corollary (`gap21_strands_low_work_tx`)**:
If `victim` has an already-signed valid standard transfer `tx` (`tx.work.toNat ≤ 98304`, e.g.
`50,000`), front-running `victim` with `griefTrie` forces `out.bodyOk = false` inside
`Ledger.applyTxDetailed` — burning `tx.fees` and permanently consuming `victim`'s WOTS key! -/
theorem gap21_strands_low_work_tx (start level : UInt64) (height : Nat)
    (victim k : Hash) (c : UInt64) (recipient : Hash) (sendAmt : UInt64)
    (tx : Ledger.Tx) (hfrom : tx.fromAddr = victim) (hwork : tx.work.toNat ≤ 98304)
    (hvalid : Ledger.TxValid start level (griefTrie ((Trie.empty : Trie Entry).insert victim (.account k c)) victim) tx) :
    ∃ out : Ledger.TxOutcome,
      Ledger.applyTxDetailed (Ledger.standardTransferRuntime recipient sendAmt) start level height
        { map := griefTrie ((Trie.empty : Trie Entry).insert victim (.account k c)) victim
          book := Book.genesis } tx = some out ∧
      out.bodyOk = false ∧
      Ledger.keyOf out.state victim = some tx.nextKey := by
  have hspine_g : VictimSpine victim (.account k c) 0 256
      (griefTrie ((Trie.empty : Trie Entry).insert victim (.account k c)) victim) := by
    rw [griefTrie_eq_griefPrefix]
    exact griefPrefix_spine victim (.account k c) 256 (Nat.le_refl 256)
  have hget_v : (griefTrie ((Trie.empty : Trie Entry).insert victim (.account k c)) victim).get victim =
      some (.account k c) := by
    have hv_walk : ∀ (m : Nat) (hm : m ≤ 256),
        (griefPrefix ((Trie.empty : Trie Entry).insert victim (.account k c)) victim m).get victim =
          some (.account k c) := by
      intro m hm
      induction m with
      | zero => exact Trie.get_insert_same _ _ _
      | succ j ih =>
        have hj : j < 256 := by omega
        simp only [griefPrefix, hj, ↓reduceDIte]
        rw [Trie.get_insert_ne _ _ (Ne.symm (flipBit_ne_self victim ⟨j, hj⟩))]
        exact ih (by omega)
    rw [griefTrie_eq_griefPrefix]
    exact hv_walk 256 (Nat.le_refl 256)
  exact victimSpine_256_strands_low_work_tx start level height victim k c recipient sendAmt
    _ hspine_g hget_v tx hfrom hwork hvalid

/-! ## §3. 34-Byte Domain-Separated Hashed-Key Fix (`slotKey`) & Constructive Prefix-Preimage Extractor -/

private theorem byteArray_ext_ht {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

private theorem byteArray_congr_elem_ht {a b : ByteArray} (h : a = b) (i : Nat) (ha : i < a.size) :
    a[i]'ha = b[i]'(h ▸ ha) := by
  subst h; rfl

private theorem byteArray_append_inj_left {a1 b1 a2 b2 : ByteArray}
    (hsize : a1.size = a2.size) (heq : a1 ++ b1 = a2 ++ b2) : a1 = a2 := by
  apply byteArray_ext_ht hsize
  intro i hi1 hi2
  have ha1 : i < (a1 ++ b1).size := by simp [ByteArray.size_append]; omega
  have h1 : (a1 ++ b1)[i]'ha1 = a1[i]'hi1 := ByteArray.getElem_append_left hi1
  have h2 : (a2 ++ b2)[i]'(heq ▸ ha1) = a2[i]'hi2 := ByteArray.getElem_append_left hi2
  exact h1.symm.trans ((byteArray_congr_elem_ht heq i ha1).trans h2)

private theorem byteArray_append_inj_right {a1 b1 a2 b2 : ByteArray}
    (hsize : a1.size = a2.size) (heq : a1 ++ b1 = a2 ++ b2) : b1 = b2 := by
  have hbsize : b1.size = b2.size := by
    have h := congrArg ByteArray.size heq
    simp only [ByteArray.size_append] at h
    omega
  apply byteArray_ext_ht hbsize
  intro i hi1 hi2
  have ha1 : a1.size + i < (a1 ++ b1).size := by simp [ByteArray.size_append]; omega
  have h1 : (a1 ++ b1)[a1.size + i]'ha1 = b1[i]'hi1 := by
    rw [ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have h2 : (a2 ++ b2)[a2.size + i]'(by simp [ByteArray.size_append]; omega) = b2[i]'hi2 := by
    rw [ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have hcong := byteArray_congr_elem_ht heq (a1.size + i) ha1
  simp only [hsize] at hcong h1
  exact h1.symm.trans (hcong.trans h2)

/-- Canonical injective serialization for `(Hash × V)` leaves storing `(rawAddr, entry)`. -/
instance {V : Type} [ValHash V] : ValHash (Hash × V) where
  encode p := p.1.bytes ++ ValHash.encode p.2
  encode_inj := by
    intro a b h
    have hsz : a.1.bytes.size = b.1.bytes.size := a.1.size_eq.trans b.1.size_eq.symm
    have h1 : a.1.bytes = b.1.bytes := byteArray_append_inj_left hsz h
    have h2 : ValHash.encode a.2 = ValHash.encode b.2 := byteArray_append_inj_right hsz h
    exact Prod.ext (Hash.ext h1) (ValHash.encode_inj h2)

/-- 34-byte domain-separated trie slot preimage (`0x4B 0x54 || addr`, single SHA3-256 block). -/
def slotKeyPreimage (addr : Hash) : ByteArray :=
  ⟨#[0x4B, 0x54]⟩ ++ addr.bytes

/-- Domain-separated hashed crit-bit trie key `H(0x4B 0x54 || addr)`. -/
def slotKey (H : Crypto.HashFn) (addr : Hash) : Hash :=
  H (slotKeyPreimage addr)

theorem slotKeyPreimage_size (addr : Hash) :
    (slotKeyPreimage addr).size = 34 := by
  simp [slotKeyPreimage, ByteArray.size_append, addr.size_eq]
  rfl

theorem slotKeyPreimage_lt_sha3Rate (addr : Hash) :
    (slotKeyPreimage addr).size < Crypto.sha3Rate := by
  rw [slotKeyPreimage_size]
  decide

theorem slotKeyPreimage_inj {a b : Hash} (h : slotKeyPreimage a = slotKeyPreimage b) : a = b :=
  Hash.ext (byteArray_append_inj_right rfl h)

/-- Constructive collision extractor (`0 Classical.choice`): any two distinct addresses with
identical `slotKey H` yield an explicit 34-byte `HashBreak.collision` of `H`. -/
def slotKey_collision_extractor (H : Crypto.HashFn) {a b : Hash}
    (hne : a ≠ b) (heq : slotKey H a = slotKey H b) :
    Crypto.HashBreak H (fun _ => False) :=
  .collision (slotKeyPreimage a) (slotKeyPreimage b) (fun hp => hne (slotKeyPreimage_inj hp)) heq

/-- Computable leftmost leaf `(key, val)` in a `Trie`. -/
def leftmostLeaf? {V : Type} : Trie V → Option (Hash × V)
  | .empty => none
  | .leaf _ addr val => some (addr, val)
  | .node _ _ _ l _ => leftmostLeaf? l

/-- Computable extractor walking down `t` along `kv` to the deepest internal node on `kv`'s path
and returning `(splitBit, siblingLeafKey, siblingLeafVal)` from the opposite child subtree. -/
def deepestSibling? {V : Type} (kv : Hash) : Trie V → Option (Nat × Hash × V)
  | .empty => none
  | .leaf _ _ _ => none
  | .node _ b _ l r =>
    if kv.bit b then
      match deepestSibling? kv r with
      | some res => some res
      | none =>
        match leftmostLeaf? l with
        | some (ks, vs) => some (b, ks, vs)
        | none => none
    else
      match deepestSibling? kv l with
      | some res => some res
      | none =>
        match leftmostLeaf? r with
        | some (ks, vs) => some (b, ks, vs)
        | none => none

private theorem leftmostLeaf?_sound {V : Type} [ValHash V] :
    ∀ {d : Nat} {t : Trie V}, Trie.SubtreeCanonical d t →
      ∃ ks vs, leftmostLeaf? t = some (ks, vs) ∧ ks ∈ t.keys ∧ Trie.getAt ks d t = some vs
  | _, .empty, hsub => nomatch hsub
  | _, .leaf _ addr val, _ =>
    ⟨addr, val, rfl, List.mem_singleton.mpr rfl, by simp [Trie.getAt]⟩
  | d, .node _ b rep l r, ⟨_, _, _, _, hl, _, hlk, _⟩ => by
    obtain ⟨ks, vs, hlm, hmem, hget⟩ := leftmostLeaf?_sound hl
    obtain ⟨hpre, hbit⟩ := hlk ks hmem
    have hdiv : Trie.diverge ks rep d b = none := Trie.diverge_none.mpr hpre
    refine ⟨ks, vs, hlm, List.mem_append_left _ hmem, ?_⟩
    simp [Trie.getAt, hdiv, hbit, hget]

private theorem deepestSibling?_sound {V : Type} [ValHash V] (kv : Hash) :
    ∀ {d : Nat} {t : Trie V} {vv : V},
      Trie.SubtreeCanonical d t →
      Trie.getAt kv d t = some vv →
      1 ≤ (t.nearWalk kv).2 →
      ∃ bLast ks vs,
        deepestSibling? kv t = some (bLast, ks, vs) ∧
        d + (t.nearWalk kv).2 - 1 ≤ bLast ∧
        bLast < 256 ∧
        ks ∈ t.keys ∧
        Trie.getAt ks d t = some vs ∧
        ks.bit bLast ≠ kv.bit bLast ∧
        ∀ i, d ≤ i → i < bLast → ks.bit i = kv.bit i
  | _, .empty, _, hsub, _, _ => nomatch hsub
  | _, .leaf _ _ _, _, _, _, hdeep => by simp [Trie.nearWalk] at hdeep
  | d, .node h b rep l r, vv, ⟨hdb, hb256, _, _, hl, hr, hlk, hrk⟩, hget_kv, hdeep => by
    unfold Trie.getAt at hget_kv
    cases hdiv_kv : Trie.diverge kv rep d b with
    | some _ => simp [hdiv_kv] at hget_kv
    | none =>
      simp only [hdiv_kv] at hget_kv
      have hpre_kv : ∀ i, d ≤ i → i < b → kv.bit i = rep.bit i := Trie.diverge_none.mp hdiv_kv
      cases hkvb : kv.bit b
      · -- `kv` goes left (`l`), sibling is right (`r`)
        simp only [hkvb, Bool.false_eq_true, ↓reduceIte] at hget_kv
        have hnw : ((Trie.node h b rep l r).nearWalk kv).2 = (l.nearWalk kv).2 + 1 := by
          simp [Trie.nearWalk, hkvb]
        if hl_pos : 1 ≤ (l.nearWalk kv).2 then
          obtain ⟨bLast, ks, vs, hds, hb_lo, hb_hi, hks_mem, hks_get, hks_ne, hks_pre⟩ :=
            deepestSibling?_sound kv hl hget_kv hl_pos
          obtain ⟨hks_rep, hks_b⟩ := hlk ks hks_mem
          have hdiv_ks : Trie.diverge ks rep d b = none := Trie.diverge_none.mpr hks_rep
          refine ⟨bLast, ks, vs, ?_, by omega, hb_hi, List.mem_append_left _ hks_mem, ?_, hks_ne, ?_⟩
          · simp [deepestSibling?, hkvb, hds]
          · simp [Trie.getAt, hdiv_ks, hks_b, hks_get]
          · intro i hdi hib
            if hltb : i < b then
              exact (hks_rep i hdi hltb).trans (hpre_kv i hdi hltb).symm
            else if heqb : i = b then
              subst heqb; rw [hks_b, hkvb]
            else
              exact hks_pre i (by omega) hib
        else
          have hl_zero : (l.nearWalk kv).2 = 0 := by omega
          have hds_l : deepestSibling? kv l = none := by
            cases l with
            | empty => rfl
            | leaf _ _ _ => rfl
            | node _ bl _ ll rl =>
              exfalso
              unfold Trie.nearWalk at hl_zero
              cases hbit : kv.bit bl <;> simp [hbit] at hl_zero
          obtain ⟨ks, vs, hlm_r, hks_mem, hks_get⟩ := leftmostLeaf?_sound hr
          obtain ⟨hks_rep, hks_b⟩ := hrk ks hks_mem
          have hdiv_ks : Trie.diverge ks rep d b = none := Trie.diverge_none.mpr hks_rep
          refine ⟨b, ks, vs, ?_, by omega, hb256, List.mem_append_right _ hks_mem, ?_, ?_, ?_⟩
          · simp [deepestSibling?, hkvb, hds_l, hlm_r]
          · simp [Trie.getAt, hdiv_ks, hks_b, hks_get]
          · rw [hks_b, hkvb]; decide
          · intro i hdi hib
            exact (hks_rep i hdi hib).trans (hpre_kv i hdi hib).symm
      · -- `kv` goes right (`r`), sibling is left (`l`)
        simp only [hkvb, ↓reduceIte] at hget_kv
        have hnw : ((Trie.node h b rep l r).nearWalk kv).2 = (r.nearWalk kv).2 + 1 := by
          simp [Trie.nearWalk, hkvb]
        if hr_pos : 1 ≤ (r.nearWalk kv).2 then
          obtain ⟨bLast, ks, vs, hds, hb_lo, hb_hi, hks_mem, hks_get, hks_ne, hks_pre⟩ :=
            deepestSibling?_sound kv hr hget_kv hr_pos
          obtain ⟨hks_rep, hks_b⟩ := hrk ks hks_mem
          have hdiv_ks : Trie.diverge ks rep d b = none := Trie.diverge_none.mpr hks_rep
          refine ⟨bLast, ks, vs, ?_, by omega, hb_hi, List.mem_append_right _ hks_mem, ?_, hks_ne, ?_⟩
          · simp [deepestSibling?, hkvb, hds]
          · simp [Trie.getAt, hdiv_ks, hks_b, hks_get]
          · intro i hdi hib
            if hltb : i < b then
              exact (hks_rep i hdi hltb).trans (hpre_kv i hdi hltb).symm
            else if heqb : i = b then
              subst heqb; rw [hks_b, hkvb]
            else
              exact hks_pre i (by omega) hib
        else
          have hr_zero : (r.nearWalk kv).2 = 0 := by omega
          have hds_r : deepestSibling? kv r = none := by
            cases r with
            | empty => rfl
            | leaf _ _ _ => rfl
            | node _ br _ lr rr =>
              exfalso
              unfold Trie.nearWalk at hr_zero
              cases hbit : kv.bit br <;> simp [hbit] at hr_zero
          obtain ⟨ks, vs, hlm_l, hks_mem, hks_get⟩ := leftmostLeaf?_sound hl
          obtain ⟨hks_rep, hks_b⟩ := hlk ks hks_mem
          have hdiv_ks : Trie.diverge ks rep d b = none := Trie.diverge_none.mpr hks_rep
          refine ⟨b, ks, vs, ?_, by omega, hb256, List.mem_append_left _ hks_mem, ?_, ?_, ?_⟩
          · simp [deepestSibling?, hkvb, hds_r, hlm_l]
          · simp [Trie.getAt, hdiv_ks, hks_b, hks_get]
          · rw [hks_b, hkvb]; decide
          · intro i hdi hib
            exact (hks_rep i hdi hib).trans (hpre_kv i hdi hib).symm

/-- **Positive Theorem (`hashedTrie_depth_extracts_prefix_preimage`, `Type`, `0 Classical.choice`)**:
In any canonical trie `t` whose leaves store `(addr, entry)` keyed by `slotKey H addr`:
if `victim` is in `t` at walk depth `D ≥ 1` (`D ≤ t.walkNodes (slotKey H victim)`), we
**constructively extract** another address `g ≠ victim` present in `t` such that:
- EITHER `H` has an explicit `HashBreak.collision`,
- OR `slotKey H g` and `slotKey H victim` agree on **at least `D - 1` leading bits**
  (`∀ i < D - 1, (slotKey H g).bit i = (slotKey H victim).bit i`).
In particular, reaching `D = 256` constructively yields a **255-bit partial second-preimage**
of `slotKey H victim`! -/
def hashedTrie_depth_extracts_prefix_preimage {V : Type} [ValHash V] (H : Crypto.HashFn)
    (t : Trie (Hash × V)) (hc : Trie.Canonical t)
    (hkeyed : ∀ k a e, t.get k = some (a, e) → k = slotKey H a)
    (victim : Hash) (ev : V)
    (hmem : t.get (slotKey H victim) = some (victim, ev))
    (D : Nat) (hD : 1 ≤ D) (hdeep : D ≤ t.walkNodes (slotKey H victim)) :
    Sum (Crypto.HashBreak H (fun _ => False))
        { g : Hash // g ≠ victim ∧
          (∃ eg, t.get (slotKey H g) = some (g, eg)) ∧
          ∀ i < D - 1, (slotKey H g).bit i = (slotKey H victim).bit i } :=
  match hds : deepestSibling? (slotKey H victim) t with
  | some (bLast, ks, (g, eg)) =>
    .inr ⟨g, by
      have hsub : Trie.SubtreeCanonical 0 t := by
        rcases hc with rfl | hs
        · simp [Trie.get, Trie.getAt] at hmem
        · exact hs
      have hpos : 1 ≤ (t.nearWalk (slotKey H victim)).2 := by
        unfold Trie.walkNodes at hdeep; omega
      obtain ⟨b', ks', vs', hds', hb_lo, _, _, hget', hne_bit, hpre'⟩ :=
        deepestSibling?_sound (slotKey H victim) hsub hmem hpos
      rw [hds] at hds'
      injection hds' with hp
      injection hp with hb_eq hp2
      injection hp2 with hks_eq hvs_eq
      subst hb_eq hks_eq hvs_eq
      have hks_slot : ks = slotKey H g := hkeyed ks g eg hget'
      have hg_ne : g ≠ victim := by
        intro hgv
        subst hgv
        rw [hks_slot] at hne_bit
        exact hne_bit rfl
      refine ⟨hg_ne, ⟨eg, hks_slot ▸ hget'⟩, fun i hi => ?_⟩
      have hi_b : i < bLast := by
        unfold Trie.walkNodes at hdeep
        omega
      rw [← hks_slot]
      exact hpre' i (Nat.zero_le i) hi_b⟩
  | none =>
    False.elim (by
      have hsub : Trie.SubtreeCanonical 0 t := by
        rcases hc with rfl | hs
        · simp [Trie.get, Trie.getAt] at hmem
        · exact hs
      have hpos : 1 ≤ (t.nearWalk (slotKey H victim)).2 := by
        unfold Trie.walkNodes at hdeep; omega
      obtain ⟨_, _, _, hds', _⟩ := deepestSibling?_sound (slotKey H victim) hsub hmem hpos
      rw [hds] at hds'
      cases hds')

/-- **Exact Prefix-Match Fraction (`prefix_match_exact_fraction`)**:
Out of all `2^256` 256-bit digests, the exact count matching a fixed target on bits `0 .. k - 1`
(`k ≤ 256`) is `2 ^ (256 - k)`, since `2 ^ (256 - k) * 2 ^ k = 2 ^ 256`. -/
theorem prefix_match_exact_fraction (k : Nat) (hk : k ≤ 256) :
    2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]

/-- Explicit bijection witnessing that exactly `2 ^ (256 - k)` values in `[0, 2^256)` agree with
any fixed `k`-bit prefix `prefixVal < 2 ^ k`: `q ↦ prefixVal + q * 2 ^ k` with inverse `n ↦ n / 2 ^ k`. -/
theorem prefix_match_exact_bijection (k prefixVal : Nat) (hk : k ≤ 256) (hp : prefixVal < 2 ^ k) :
    (∀ q < 2 ^ (256 - k),
      prefixVal + q * 2 ^ k < 2 ^ 256 ∧
      (prefixVal + q * 2 ^ k) % 2 ^ k = prefixVal ∧
      (prefixVal + q * 2 ^ k) / 2 ^ k = q) ∧
    (∀ n < 2 ^ 256, n % 2 ^ k = prefixVal →
      n / 2 ^ k < 2 ^ (256 - k) ∧
      prefixVal + (n / 2 ^ k) * 2 ^ k = n) := by
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hmul : 2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := prefix_match_exact_fraction k hk
  refine ⟨fun q hq => ?_, fun n hn hmod => ?_⟩
  · have hq1 : (q + 1) * 2 ^ k ≤ 2 ^ (256 - k) * 2 ^ k :=
      Nat.mul_le_mul_right (2 ^ k) hq
    rw [Nat.add_mul, Nat.one_mul, hmul] at hq1
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
    · rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hp, Nat.zero_add]
  · refine ⟨?_, ?_⟩
    · rw [← hmul] at hn
      exact (Nat.div_lt_iff_lt_mul hpow_pos).mpr hn
    · have hdiv := Nat.div_add_mod n (2 ^ k)
      rw [hmod, Nat.mul_comm] at hdiv
      omega

end Kindliad.State
