import Kindliad.NanoBend.Syntax

/-!
# NanoBend Equi-Recursive and Nominal Type Equality

Implements NanoBend's type table (`TyDef`: file-local transparent alias / `μ` fixed-point
unfolding vs cross-file nominal `@N` Book types per `SPEC.md` §6 L235–243) and the finite
visited-pair coinductive bisimulation decision procedure `tyEq`, together with equivalence
proofs of reflexivity, symmetry, transitivity, structural congruence, unfolding, and shape
agreement (`tyEq_implies_shapeEquiv`).
-/

namespace Kindliad.NanoBend

/-- Entry in a file's resolved type table (`SPEC.md` §6 L235-243, `clang/nanobend.c:1339-1374`):
- `localDef body`: file-local type alias or `μX. body`, equal to its unrolling in both shape
  checks and `tyEq`.
- `bookDef bookId body`: cross-file `@bookId` imported from the global `Book`. Its structural
  shape (`body`) is visible to introduction/elimination forms (`$`, `±`, `(,)`, `[a == b]`, `λ$`,
  `λ!`, `λ{}`) and `μ` contractiveness, while in `tyEq` (`var` / `call`), a compound imported
  type (`sum` / `and`) is nominal—equal only to `@bookId` itself (`⊤`, `⊥`, `U64` equal themselves
  across files). -/
inductive TyDef where
  | localDef (body : Ty)
  | bookDef (bookId : Nat) (body : Ty)
  deriving DecidableEq, Repr, Inhabited

def TyDef.body : TyDef → Ty
  | .localDef b => b
  | .bookDef _ b => b

abbrev TyTable := Array TyDef

/-! ## Head Unfolding (`shapeForm` and `eqHead`) -/

def chaseShape (tbl : TyTable) : Nat → Ty → Option Ty
  | 0, _ => none
  | _ + 1, .bot => some .bot
  | _ + 1, .top => some .top
  | _ + 1, .u64 => some .u64
  | _ + 1, .sum a b => some (.sum a b)
  | _ + 1, .and a b => some (.and a b)
  | k + 1, .ref i =>
    match tbl[i]? with
    | some d => chaseShape tbl k d.body
    | none => some (.ref i)

def stepShapeN (tbl : TyTable) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, .ref i =>
    match tbl[i]? with
    | some d => stepShapeN tbl n d.body
    | none => .ref i
  | _ + 1, t => t

/-- Canonical head shape of `t` under `tbl` (`none` iff `t` enters an unguarded `μX. X` cycle). -/
def shapeForm (tbl : TyTable) (t : Ty) : Option Ty :=
  chaseShape tbl (tbl.size + 1) t

/-- Head observation used by `tyEq` (`SPEC.md` §6 L236-243). -/
inductive EqHead where
  | unproductive
  | bot
  | top
  | u64
  | unboundRef (idx : Nat)
  | bookNominal (bookId : Nat) (body : Ty)
  | sum (a b : Ty)
  | and (a b : Ty)
  deriving DecidableEq, Repr

def chaseEqHead (tbl : TyTable) : Nat → Ty → EqHead
  | 0, _ => .unproductive
  | _ + 1, .bot => .bot
  | _ + 1, .top => .top
  | _ + 1, .u64 => .u64
  | _ + 1, .sum a b => .sum a b
  | _ + 1, .and a b => .and a b
  | k + 1, .ref i =>
    match tbl[i]? with
    | none => .unboundRef i
    | some (.localDef body) => chaseEqHead tbl k body
    | some (.bookDef bid body) =>
      match shapeForm tbl body with
      | none => .unproductive
      | some .bot => .bot
      | some .top => .top
      | some .u64 => .u64
      | _ => .bookNominal bid body

def stepEqN (tbl : TyTable) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, .ref i =>
    match tbl[i]? with
    | some (.localDef body) => stepEqN tbl n body
    | _ => .ref i
  | _ + 1, t => t

def eqHead (tbl : TyTable) (t : Ty) : EqHead :=
  chaseEqHead tbl (tbl.size + 1) t

/-! ### Cycle-Erasure Exactness of `tbl.size + 1` Fuel -/

private theorem chaseShape_mono (tbl : TyTable) :
    ∀ {k1 k2 : Nat} {t u : Ty}, k1 ≤ k2 → chaseShape tbl k1 t = some u → chaseShape tbl k2 t = some u
  | 0, _, _, _, _, h => nomatch h
  | _ + 1, 0, _, _, hle, _ => absurd hle (by omega)
  | k1 + 1, k2 + 1, t, u, hle, h => by
    cases t with
    | bot | top | u64 | sum _ _ | and _ _ => exact h
    | ref i =>
      simp only [chaseShape] at h ⊢
      cases hti : tbl[i]? with
      | none => simp only [hti] at h ⊢; exact h
      | some d =>
        simp only [hti] at h ⊢
        exact chaseShape_mono tbl (k1 := k1) (k2 := k2) (by omega) h

private theorem stepShapeN_nonref (tbl : TyTable) (n : Nat) :
    (stepShapeN tbl n .bot = .bot) ∧
    (stepShapeN tbl n .top = .top) ∧
    (stepShapeN tbl n .u64 = .u64) ∧
    (∀ x y, stepShapeN tbl n (.sum x y) = .sum x y) ∧
    (∀ x y, stepShapeN tbl n (.and x y) = .and x y) := by
  cases n <;> simp [stepShapeN]

private theorem chaseShape_split_pos (tbl : TyTable) :
    ∀ (a r : Nat) (t : Ty), chaseShape tbl (a + (r + 1)) t = chaseShape tbl (r + 1) (stepShapeN tbl a t)
  | 0, r, t => by simp [stepShapeN]
  | a + 1, r, t => by
    rw [Nat.succ_add]
    cases t with
    | bot => simp [chaseShape, stepShapeN]
    | top => simp [chaseShape, stepShapeN]
    | u64 => simp [chaseShape, stepShapeN]
    | sum x y => simp [chaseShape, stepShapeN]
    | and x y => simp [chaseShape, stepShapeN]
    | ref i =>
      cases hti : tbl[i]? with
      | none =>
        have hfix : stepShapeN tbl (a + 1) (.ref i) = .ref i := by simp [stepShapeN, hti]
        rw [hfix]
        simp [chaseShape, hti]
      | some d =>
        simp only [chaseShape, stepShapeN, hti]
        exact chaseShape_split_pos tbl a r d.body

private theorem list_pigeonhole {α : Type} [DecidableEq α] :
    ∀ (l : List α) (avail : List α),
      l.Nodup → (∀ x ∈ l, x ∈ avail) → l.length ≤ avail.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, avail, hnd, hsub => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hx_av : x ∈ avail := hsub x (.head _)
    have hsub' : ∀ y ∈ xs, y ∈ avail.erase x := by
      intro y hy
      have hne : y ≠ x := fun he => hx_not (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (.tail _ hy))
    have ih := list_pigeonhole xs (avail.erase x) hnd_xs hsub'
    have hlen := List.length_erase_of_mem hx_av
    have hpos := List.length_pos_of_mem hx_av
    simp only [List.length_cons]
    omega

private theorem duplicate_in_seq (N : Nat) (f : Nat → Nat)
    (hf : ∀ s ≤ N, f s < N) :
    ∃ a b, a < b ∧ b ≤ N ∧ f a = f b := by
  let idxs := List.range (N + 1)
  let vals := idxs.map f
  by_cases hnd : vals.Nodup
  · exfalso
    have hsub : ∀ v ∈ vals, v ∈ List.range N := by
      intro v hv
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (hf s (by have := List.mem_range.mp hs; omega))
    have hle := list_pigeonhole vals (List.range N) hnd hsub
    simp [vals, idxs] at hle
    omega
  · have hex_nd : ∀ (l : List Nat), l.Nodup → ¬ (l.map f).Nodup →
        ∃ a ∈ l, ∃ b ∈ l, a ≠ b ∧ f a = f b := by
      intro l hnd_l
      induction l with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons x xs ih =>
        obtain ⟨hx_not_xs, hnd_xs⟩ := List.nodup_cons.mp hnd_l
        intro h
        rw [List.map_cons, List.nodup_cons] at h
        by_cases hmem : f x ∈ xs.map f
        · obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
          have hxy : x ≠ y := fun he => hx_not_xs (he ▸ hy)
          exact ⟨x, .head _, y, .tail _ hy, hxy, hfy.symm⟩
        · obtain ⟨a, ha, b, hb, hne, heq⟩ := ih hnd_xs (fun h2 => h ⟨hmem, h2⟩)
          exact ⟨a, .tail _ ha, b, .tail _ hb, hne, heq⟩
    obtain ⟨a, ha, b, hb, hne, heq⟩ := hex_nd idxs List.nodup_range hnd
    have ha_lt := List.mem_range.mp ha
    have hb_lt := List.mem_range.mp hb
    by_cases hab : a < b
    · exact ⟨a, b, hab, by omega, heq⟩
    · exact ⟨b, a, by omega, by omega, heq.symm⟩

private def refIdxOrZero : Ty → Nat
  | .ref i => i
  | _ => 0

private theorem stepShape_active_of_none (tbl : TyTable) {t : Ty}
    (hnone : chaseShape tbl (tbl.size + 1) t = none) :
    ∀ s ≤ tbl.size, ∃ idx, idx < tbl.size ∧ stepShapeN tbl s t = .ref idx := by
  intro s hs
  cases hu : stepShapeN tbl s t with
  | bot | top | u64 | sum _ _ | and _ _ =>
    exfalso
    have h1 : chaseShape tbl (s + 1) t ≠ none := by
      simpa [hu, chaseShape] using (chaseShape_split_pos tbl s 0 t ▸ (by simp [hu, chaseShape] :
        chaseShape tbl 1 (stepShapeN tbl s t) ≠ none))
    cases hc : chaseShape tbl (s + 1) t with
    | none => exact h1 hc
    | some v =>
      have := chaseShape_mono tbl (k2 := tbl.size + 1) (by omega) hc
      rw [hnone] at this; nomatch this
  | ref idx =>
    cases hti : tbl[idx]? with
    | none =>
      exfalso
      have h1 : chaseShape tbl (s + 1) t = some (.ref idx) := by
        rw [chaseShape_split_pos tbl s 0 t, hu]; simp [chaseShape, hti]
      have := chaseShape_mono tbl (k2 := tbl.size + 1) (by omega) h1
      rw [hnone] at this; nomatch this
    | some _ =>
      if hlt : idx < tbl.size then
        exact ⟨idx, hlt, rfl⟩
      else
        exfalso
        have : tbl[idx]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
        rw [hti] at this; nomatch this

theorem chaseShape_bounded (tbl : TyTable) {k : Nat} {t u : Ty}
    (hk : chaseShape tbl k t = some u) : shapeForm tbl t = some u := by
  unfold shapeForm
  by_cases hok : (chaseShape tbl (tbl.size + 1) t).isSome
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hok
    by_cases hle : k ≤ tbl.size + 1
    · exact chaseShape_mono tbl hle hk
    · have := chaseShape_mono tbl (Nat.le_of_not_le hle) hw
      rw [hk] at this; injection this with hwu; subst hwu; exact hw
  · exfalso
    have hnone : chaseShape tbl (tbl.size + 1) t = none :=
      Option.not_isSome_iff_eq_none.mp hok
    have hact := stepShape_active_of_none tbl hnone
    let f := fun s => refIdxOrZero (stepShapeN tbl s t)
    have hf : ∀ s ≤ tbl.size, f s < tbl.size := by
      intro s hs
      obtain ⟨idx, hlt, heq⟩ := hact s hs
      simp [f, heq, refIdxOrZero, hlt]
    obtain ⟨a, b, hab, hb_le, hfab⟩ := duplicate_in_seq tbl.size f hf
    obtain ⟨ia, _, hea⟩ := hact a (by omega)
    obtain ⟨ib, _, heb⟩ := hact b hb_le
    have hi_eq : ia = ib := by simpa [f, hea, heb, refIdxOrZero] using hfab
    have hstep_eq : stepShapeN tbl a t = stepShapeN tbl b t := by rw [hea, heb, hi_eq]
    revert hk
    induction k using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm_le : m ≤ tbl.size + 1
      · have := chaseShape_mono tbl hm_le hm
        rw [hnone] at this; nomatch this
      · have hbm : b + 1 ≤ m := by omega
        let r := m - b - 1
        have hm_eq : m = b + (r + 1) := by omega
        have hsplit1 : chaseShape tbl (b + (r + 1)) t = some u := hm_eq ▸ hm
        rw [chaseShape_split_pos tbl b r t, ← hstep_eq, ← chaseShape_split_pos tbl a r t] at hsplit1
        exact ih (a + (r + 1)) (by omega) hsplit1

/-- Unconditional 1-step unfolding law for `shapeForm`. -/
theorem shapeForm_ref (tbl : TyTable) {i : Nat} {d : TyDef} (hi : tbl[i]? = some d) :
    shapeForm tbl (.ref i) = shapeForm tbl d.body := by
  cases h1 : shapeForm tbl d.body with
  | some u =>
    have hk : chaseShape tbl (tbl.size + 2) (.ref i) = some u := by
      simp [chaseShape, hi]; exact h1
    exact chaseShape_bounded tbl hk
  | none =>
    cases h2 : shapeForm tbl (.ref i) with
    | none => rfl
    | some u =>
      unfold shapeForm at h2
      simp only [chaseShape, hi] at h2
      have := chaseShape_bounded tbl h2
      rw [h1] at this; nomatch this

@[simp] theorem shapeForm_bot (tbl : TyTable) : shapeForm tbl .bot = some .bot := rfl
@[simp] theorem shapeForm_top (tbl : TyTable) : shapeForm tbl .top = some .top := rfl
@[simp] theorem shapeForm_u64 (tbl : TyTable) : shapeForm tbl .u64 = some .u64 := rfl
@[simp] theorem shapeForm_sum (tbl : TyTable) (a b : Ty) :
    shapeForm tbl (.sum a b) = some (.sum a b) := rfl
@[simp] theorem shapeForm_and (tbl : TyTable) (a b : Ty) :
    shapeForm tbl (.and a b) = some (.and a b) := rfl

/-! ### Cycle-Erasure Exactness for `eqHead` -/

private theorem chaseEqHead_mono (tbl : TyTable) :
    ∀ {k1 k2 : Nat} {t : Ty} {h : EqHead},
      k1 ≤ k2 → h ≠ .unproductive → chaseEqHead tbl k1 t = h → chaseEqHead tbl k2 t = h
  | 0, _, _, _, _, hne, heq => absurd heq.symm hne
  | _ + 1, 0, _, _, hle, _, _ => absurd hle (by omega)
  | k1 + 1, k2 + 1, t, h, hle, hne, heq => by
    cases t with
    | bot | top | u64 | sum _ _ | and _ _ => exact heq
    | ref i =>
      simp only [chaseEqHead] at heq ⊢
      cases hti : tbl[i]? with
      | none => simp only [hti] at heq ⊢; exact heq
      | some d =>
        simp only [hti] at heq ⊢
        cases d with
        | localDef body =>
          exact chaseEqHead_mono tbl (k1 := k1) (k2 := k2) (by omega) hne heq
        | bookDef _ _ => exact heq

private theorem stepEqN_nonlocal (tbl : TyTable) (n : Nat) :
    (stepEqN tbl n .bot = .bot) ∧
    (stepEqN tbl n .top = .top) ∧
    (stepEqN tbl n .u64 = .u64) ∧
    (∀ x y, stepEqN tbl n (.sum x y) = .sum x y) ∧
    (∀ x y, stepEqN tbl n (.and x y) = .and x y) := by
  cases n <;> simp [stepEqN]

private theorem chaseEqHead_split_pos (tbl : TyTable) :
    ∀ (a r : Nat) (t : Ty), chaseEqHead tbl (a + (r + 1)) t = chaseEqHead tbl (r + 1) (stepEqN tbl a t)
  | 0, _, _ => by simp [stepEqN]
  | a + 1, r, t => by
    rw [Nat.succ_add]
    cases t with
    | bot => simp [chaseEqHead, stepEqN]
    | top => simp [chaseEqHead, stepEqN]
    | u64 => simp [chaseEqHead, stepEqN]
    | sum x y => simp [chaseEqHead, stepEqN]
    | and x y => simp [chaseEqHead, stepEqN]
    | ref i =>
      cases hti : tbl[i]? with
      | none =>
        have hfix : stepEqN tbl (a + 1) (.ref i) = .ref i := by simp [stepEqN, hti]
        rw [hfix]; simp [chaseEqHead, hti]
      | some d =>
        cases d with
        | localDef body =>
          simp only [chaseEqHead, stepEqN, hti]
          exact chaseEqHead_split_pos tbl a r body
        | bookDef bid body =>
          have hfix : stepEqN tbl (a + 1) (.ref i) = .ref i := by simp [stepEqN, hti]
          rw [hfix]; simp [chaseEqHead, hti]

private theorem stepEq_active_of_unprod (tbl : TyTable) {t : Ty}
    (hunp : chaseEqHead tbl (tbl.size + 1) t = .unproductive)
    (hno_bad_book : ∀ s ≤ tbl.size, ∀ idx bid body,
      stepEqN tbl s t = .ref idx → tbl[idx]? = some (.bookDef bid body) → False) :
    ∀ s ≤ tbl.size, ∃ idx, idx < tbl.size ∧ stepEqN tbl s t = .ref idx := by
  intro s hs
  cases hu : stepEqN tbl s t with
  | bot | top | u64 | sum _ _ | and _ _ =>
    exfalso
    have h1 : chaseEqHead tbl (s + 1) t ≠ .unproductive := by
      rw [chaseEqHead_split_pos tbl s 0 t, hu]; simp [chaseEqHead]
    have hm := chaseEqHead_mono tbl (k1 := s + 1) (k2 := tbl.size + 1) (by omega) h1 rfl
    rw [hunp] at hm; exact h1 hm.symm
  | ref idx =>
    cases hti : tbl[idx]? with
    | none =>
      exfalso
      have h1 : chaseEqHead tbl (s + 1) t = .unboundRef idx := by
        rw [chaseEqHead_split_pos tbl s 0 t, hu]; simp [chaseEqHead, hti]
      have hne_u : EqHead.unboundRef idx ≠ .unproductive := EqHead.noConfusion
      have hm := chaseEqHead_mono tbl (k1 := s + 1) (k2 := tbl.size + 1) (by omega) hne_u h1
      rw [hunp] at hm; nomatch hm
    | some d =>
      cases d with
      | bookDef bid body => exact False.elim (hno_bad_book s hs idx bid body hu hti)
      | localDef _ =>
        if hlt : idx < tbl.size then
          exact ⟨idx, hlt, rfl⟩
        else
          exfalso
          have : tbl[idx]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
          rw [hti] at this; nomatch this

theorem chaseEqHead_bounded (tbl : TyTable) {k : Nat} {t : Ty} {h : EqHead}
    (hne : h ≠ .unproductive) (hk : chaseEqHead tbl k t = h) : eqHead tbl t = h := by
  unfold eqHead
  by_cases hok : chaseEqHead tbl (tbl.size + 1) t ≠ .unproductive
  · by_cases hle : k ≤ tbl.size + 1
    · exact chaseEqHead_mono tbl hle hne hk
    · have hm := chaseEqHead_mono tbl (Nat.le_of_not_le hle) hok rfl
      rw [hk] at hm; exact hm.symm
  · exfalso
    have hunp : chaseEqHead tbl (tbl.size + 1) t = .unproductive := Decidable.of_not_not hok
    have hno_bad_book : ∀ s ≤ tbl.size, ∀ idx bid body,
        stepEqN tbl s t = .ref idx → tbl[idx]? = some (.bookDef bid body) → False := by
      intro s hs idx bid body hu hti
      -- If `stepEqN tbl s t = .ref idx` is a `bookDef`, then for ALL `r`, `chaseEqHead tbl (s + (r + 1)) t`
      -- equals `chaseEqHead tbl 1 (.ref idx) = chaseEqHead tbl (s + 1) t = .unproductive`, contradicting `hk`!
      have hstep1 : ∀ r, chaseEqHead tbl (s + (r + 1)) t = chaseEqHead tbl 1 (.ref idx) := by
        intro r
        rw [chaseEqHead_split_pos tbl s r t, hu]
        simp [chaseEqHead, hti]
      have h_at_1 : chaseEqHead tbl 1 (.ref idx) = .unproductive := by
        have h_s1 := hstep1 0
        by_cases hc : chaseEqHead tbl 1 (.ref idx) = .unproductive
        · exact hc
        · have hm := chaseEqHead_mono tbl (k1 := s + 1) (k2 := tbl.size + 1) (by omega) hc h_s1
          rw [hunp] at hm; exact hm.symm
      by_cases hks : k ≤ s + 1
      · have hm := chaseEqHead_mono tbl hks hne hk
        rw [hstep1 0, h_at_1] at hm; exact hne hm.symm
      · let r := k - s - 1
        have hk_eq : k = s + (r + 1) := by omega
        have := hstep1 r
        rw [← hk_eq, hk, h_at_1] at this
        exact hne this
    have hact := stepEq_active_of_unprod tbl hunp hno_bad_book
    let f := fun s => refIdxOrZero (stepEqN tbl s t)
    have hf : ∀ s ≤ tbl.size, f s < tbl.size := by
      intro s hs
      obtain ⟨idx, hlt, heq⟩ := hact s hs
      simp [f, heq, refIdxOrZero, hlt]
    obtain ⟨a, b, hab, hb_le, hfab⟩ := duplicate_in_seq tbl.size f hf
    obtain ⟨ia, _, hea⟩ := hact a (by omega)
    obtain ⟨ib, _, heb⟩ := hact b hb_le
    have hi_eq : ia = ib := by simpa [f, hea, heb, refIdxOrZero] using hfab
    have hstep_eq : stepEqN tbl a t = stepEqN tbl b t := by rw [hea, heb, hi_eq]
    revert hk
    induction k using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm_le : m ≤ tbl.size + 1
      · have := chaseEqHead_mono tbl hm_le hne hm
        rw [hunp] at this; exact hne this.symm
      · let r := m - b - 1
        have hm_eq : m = b + (r + 1) := by omega
        have hsplit1 : chaseEqHead tbl (b + (r + 1)) t = h := hm_eq ▸ hm
        rw [chaseEqHead_split_pos tbl b r t, ← hstep_eq, ← chaseEqHead_split_pos tbl a r t] at hsplit1
        exact ih (a + (r + 1)) (by omega) hsplit1

/-- Unconditional 1-step unfolding law for `eqHead` on `localDef`! -/
theorem eqHead_localDef (tbl : TyTable) {i : Nat} {body : Ty}
    (hi : tbl[i]? = some (.localDef body)) :
    eqHead tbl (.ref i) = eqHead tbl body := by
  by_cases hne : eqHead tbl body ≠ .unproductive
  · have hk : chaseEqHead tbl (tbl.size + 2) (.ref i) = eqHead tbl body := by
      simp [chaseEqHead, hi]; rfl
    exact chaseEqHead_bounded tbl hne hk
  · have hunp : eqHead tbl body = .unproductive := Decidable.of_not_not hne
    rw [hunp]
    by_cases hne2 : eqHead tbl (.ref i) ≠ .unproductive
    · exfalso
      have hstep : chaseEqHead tbl tbl.size body = eqHead tbl (.ref i) := by
        unfold eqHead
        simp [chaseEqHead, hi]
      have hb := chaseEqHead_bounded tbl hne2 hstep
      rw [hunp] at hb
      exact hne2 hb.symm
    · exact Decidable.of_not_not hne2

@[simp] theorem eqHead_bot (tbl : TyTable) : eqHead tbl .bot = .bot := rfl
@[simp] theorem eqHead_top (tbl : TyTable) : eqHead tbl .top = .top := rfl
@[simp] theorem eqHead_u64 (tbl : TyTable) : eqHead tbl .u64 = .u64 := rfl
@[simp] theorem eqHead_sum (tbl : TyTable) (a b : Ty) : eqHead tbl (.sum a b) = .sum a b := rfl
@[simp] theorem eqHead_and (tbl : TyTable) (a b : Ty) : eqHead tbl (.and a b) = .and a b := rfl

/-! ## Infinite-Tree Observation Semantics (`ObsTree`, `TyEquiv`, `ShapeEquiv`) -/

inductive ObsTree where
  | cutoff
  | unproductive
  | bot
  | top
  | u64
  | unboundRef (idx : Nat)
  | bookNominal (bookId : Nat) (bodyObs : ObsTree)
  | sum (a b : ObsTree)
  | and (a b : ObsTree)
  deriving DecidableEq, Repr

/-- Depth-`n` coinductive observation of `t` under `tyEq`'s nominal+equi-recursive rules. -/
def obsEq (tbl : TyTable) : Nat → Ty → ObsTree
  | 0, _ => .cutoff
  | n + 1, t =>
    match eqHead tbl t with
    | .unproductive => .unproductive
    | .bot => .bot
    | .top => .top
    | .u64 => .u64
    | .unboundRef idx => .unboundRef idx
    | .bookNominal bid body => .bookNominal bid (obsEq tbl n body)
    | .sum a b => .sum (obsEq tbl n a) (obsEq tbl n b)
    | .and a b => .and (obsEq tbl n a) (obsEq tbl n b)

/-- Depth-`n` structural shape observation of `t` (unfolding both `localDef` and `bookDef`). -/
def obsShape (tbl : TyTable) : Nat → Ty → ObsTree
  | 0, _ => .cutoff
  | n + 1, t =>
    match shapeForm tbl t with
    | none => .unproductive
    | some .bot => .bot
    | some .top => .top
    | some .u64 => .u64
    | some (.ref idx) => .unboundRef idx
    | some (.sum a b) => .sum (obsShape tbl n a) (obsShape tbl n b)
    | some (.and a b) => .and (obsShape tbl n a) (obsShape tbl n b)

/-- Semantic equi-recursive + nominal type equality. -/
def TyEquiv (tbl : TyTable) (a b : Ty) : Prop :=
  ∀ n : Nat, obsEq tbl n a = obsEq tbl n b

/-- Semantic structural shape equality (ignoring cross-file nominal tags). -/
def ShapeEquiv (tbl : TyTable) (a b : Ty) : Prop :=
  ∀ n : Nat, obsShape tbl n a = obsShape tbl n b

private def obsTrunc : Nat → ObsTree → ObsTree
  | 0, _ => .cutoff
  | _ + 1, .cutoff => .cutoff
  | _ + 1, .unproductive => .unproductive
  | _ + 1, .bot => .bot
  | _ + 1, .top => .top
  | _ + 1, .u64 => .u64
  | _ + 1, .unboundRef i => .unboundRef i
  | k + 1, .bookNominal bid b => .bookNominal bid (obsTrunc k b)
  | k + 1, .sum a b => .sum (obsTrunc k a) (obsTrunc k b)
  | k + 1, .and a b => .and (obsTrunc k a) (obsTrunc k b)

private theorem obsTrunc_obsEq (tbl : TyTable) :
    ∀ (n : Nat) (t : Ty), obsTrunc n (obsEq tbl (n + 1) t) = obsEq tbl n t
  | 0, _ => rfl
  | n + 1, t => by
    have hL : obsEq tbl (n + 1 + 1) t = match eqHead tbl t with
      | .unproductive => .unproductive | .bot => .bot | .top => .top | .u64 => .u64
      | .unboundRef idx => .unboundRef idx
      | .bookNominal bid body => .bookNominal bid (obsEq tbl (n + 1) body)
      | .sum a b => .sum (obsEq tbl (n + 1) a) (obsEq tbl (n + 1) b)
      | .and a b => .and (obsEq tbl (n + 1) a) (obsEq tbl (n + 1) b) := rfl
    have hR : obsEq tbl (n + 1) t = match eqHead tbl t with
      | .unproductive => .unproductive | .bot => .bot | .top => .top | .u64 => .u64
      | .unboundRef idx => .unboundRef idx
      | .bookNominal bid body => .bookNominal bid (obsEq tbl n body)
      | .sum a b => .sum (obsEq tbl n a) (obsEq tbl n b)
      | .and a b => .and (obsEq tbl n a) (obsEq tbl n b) := rfl
    rw [hL, hR]
    cases eqHead tbl t <;> simp [obsTrunc, obsTrunc_obsEq tbl n]

private theorem obsEq_down (tbl : TyTable) {n : Nat} {a b : Ty}
    (h : obsEq tbl (n + 1) a = obsEq tbl (n + 1) b) : obsEq tbl n a = obsEq tbl n b := by
  rw [← obsTrunc_obsEq tbl n a, ← obsTrunc_obsEq tbl n b, h]

/-! ## Finite Visited-Pair Decision Procedure `tyEq` -/

/-- Syntactic subterms of a `Ty`. -/
def tySubterms : Ty → List Ty
  | .bot => [.bot]
  | .top => [.top]
  | .u64 => [.u64]
  | .ref i => [.ref i]
  | .sum a b => .sum a b :: (tySubterms a ++ tySubterms b)
  | .and a b => .and a b :: (tySubterms a ++ tySubterms b)

/-- Reachable subterm universe of `t` together with all bodies in `tbl`. -/
def tyUniverse (tbl : TyTable) (t : Ty) : List Ty :=
  tySubterms t ++ tbl.toList.flatMap (fun d => tySubterms d.body)

/-- Visited-pair coinductive bisimulation loop. -/
def tyEqAux (tbl : TyTable) : Nat → List (Ty × Ty) → Ty → Ty → Bool
  | 0, _, _, _ => false
  | fuel + 1, visited, a, b =>
    if (a, b) ∈ visited then
      true
    else
      let visited' := (a, b) :: visited
      match eqHead tbl a, eqHead tbl b with
      | .unproductive, .unproductive => true
      | .bot, .bot => true
      | .top, .top => true
      | .u64, .u64 => true
      | .unboundRef i, .unboundRef j => i == j
      | .bookNominal id1 body1, .bookNominal id2 body2 =>
        (id1 == id2) && tyEqAux tbl fuel visited' body1 body2
      | .sum a1 a2, .sum b1 b2 =>
        tyEqAux tbl fuel visited' a1 b1 && tyEqAux tbl fuel visited' a2 b2
      | .and a1 a2, .and b1 b2 =>
        tyEqAux tbl fuel visited' a1 b1 && tyEqAux tbl fuel visited' a2 b2
      | _, _ => false

/-- Fuel bound exceeding both `tbl.size * tbl.size + 1` and the syntactic subterm product. -/
def tyEqFuel (tbl : TyTable) (a b : Ty) : Nat :=
  Nat.max (tbl.size * tbl.size + 1) ((tyUniverse tbl a).length * (tyUniverse tbl b).length + 1)

/-- Decidable type equality for NanoBend (`SPEC.md` §6). -/
def tyEq (tbl : TyTable) (a b : Ty) : Bool :=
  tyEqAux tbl (tyEqFuel tbl a b) [] a b

/-! ## Soundness & Completeness of `tyEq` (`tyEq tbl a b = true ↔ TyEquiv tbl a b`) -/

private theorem tyEqAux_sound_n (tbl : TyTable) :
    ∀ (n : Nat) (fuel : Nat) (visited : List (Ty × Ty)) (a b : Ty),
      tyEqAux tbl fuel visited a b = true →
      (∀ p ∈ visited, obsEq tbl n p.1 = obsEq tbl n p.2) →
      obsEq tbl n a = obsEq tbl n b
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, 0, _, _, _, heq, _ => nomatch heq
  | n + 1, fuel + 1, visited, a, b, heq, hvis => by
    have hvis_n : ∀ p ∈ visited, obsEq tbl n p.1 = obsEq tbl n p.2 :=
      fun p hp => obsEq_down tbl (hvis p hp)
    have hab_n : obsEq tbl n a = obsEq tbl n b :=
      tyEqAux_sound_n tbl n (fuel + 1) visited a b heq hvis_n
    simp only [tyEqAux] at heq
    by_cases hmem : (a, b) ∈ visited
    · exact hvis (a, b) hmem
    · simp only [hmem, ↓reduceIte] at heq
      have hvis' : ∀ p ∈ (a, b) :: visited, obsEq tbl n p.1 = obsEq tbl n p.2 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hab_n
        · exact hvis_n p hp'
      simp only [obsEq]
      match ha : eqHead tbl a, hb : eqHead tbl b with
      | .unproductive, .unproductive => rfl
      | .bot, .bot => rfl
      | .top, .top => rfl
      | .u64, .u64 => rfl
      | .unboundRef i, .unboundRef j =>
        simp only [ha, hb, beq_iff_eq] at heq
        rw [heq]
      | .bookNominal id1 body1, .bookNominal id2 body2 =>
        simp only [ha, hb, Bool.and_eq_true, beq_iff_eq] at heq
        dsimp only
        rw [heq.1, tyEqAux_sound_n tbl n fuel _ _ _ heq.2 hvis']
      | .sum a1 a2, .sum b1 b2 =>
        simp only [ha, hb, Bool.and_eq_true] at heq
        dsimp only
        rw [tyEqAux_sound_n tbl n fuel _ _ _ heq.1 hvis',
            tyEqAux_sound_n tbl n fuel _ _ _ heq.2 hvis']
      | .and a1 a2, .and b1 b2 =>
        simp only [ha, hb, Bool.and_eq_true] at heq
        dsimp only
        rw [tyEqAux_sound_n tbl n fuel _ _ _ heq.1 hvis',
            tyEqAux_sound_n tbl n fuel _ _ _ heq.2 hvis']
      | .unproductive, .bot | .unproductive, .top | .unproductive, .u64
      | .unproductive, .unboundRef _ | .unproductive, .bookNominal _ _
      | .unproductive, .sum _ _ | .unproductive, .and _ _
      | .bot, .unproductive | .bot, .top | .bot, .u64
      | .bot, .unboundRef _ | .bot, .bookNominal _ _
      | .bot, .sum _ _ | .bot, .and _ _
      | .top, .unproductive | .top, .bot | .top, .u64
      | .top, .unboundRef _ | .top, .bookNominal _ _
      | .top, .sum _ _ | .top, .and _ _
      | .u64, .unproductive | .u64, .bot | .u64, .top
      | .u64, .unboundRef _ | .u64, .bookNominal _ _
      | .u64, .sum _ _ | .u64, .and _ _
      | .unboundRef _, .unproductive | .unboundRef _, .bot | .unboundRef _, .top | .unboundRef _, .u64
      | .unboundRef _, .bookNominal _ _ | .unboundRef _, .sum _ _ | .unboundRef _, .and _ _
      | .bookNominal _ _, .unproductive | .bookNominal _ _, .bot | .bookNominal _ _, .top | .bookNominal _ _, .u64
      | .bookNominal _ _, .unboundRef _ | .bookNominal _ _, .sum _ _ | .bookNominal _ _, .and _ _
      | .sum _ _, .unproductive | .sum _ _, .bot | .sum _ _, .top | .sum _ _, .u64
      | .sum _ _, .unboundRef _ | .sum _ _, .bookNominal _ _ | .sum _ _, .and _ _
      | .and _ _, .unproductive | .and _ _, .bot | .and _ _, .top | .and _ _, .u64
      | .and _ _, .unboundRef _ | .and _ _, .bookNominal _ _ | .and _ _, .sum _ _ =>
        simp only [ha, hb] at heq; nomatch heq

theorem tyEq_sound (tbl : TyTable) {a b : Ty} (h : tyEq tbl a b = true) : TyEquiv tbl a b :=
  fun n => tyEqAux_sound_n tbl n _ [] a b h (fun _ hm => nomatch hm)

private theorem self_mem_tySubterms (t : Ty) : t ∈ tySubterms t := by
  cases t <;> simp [tySubterms]

private theorem tySubterms_trans :
    ∀ {t x z : Ty}, x ∈ tySubterms t → z ∈ tySubterms x → z ∈ tySubterms t
  | .bot, _, _, hx, hz | .top, _, _, hx, hz | .u64, _, _, hx, hz | .ref _, _, _, hx, hz => by
    simp [tySubterms] at hx; subst hx; exact hz
  | .sum a b, x, z, hx, hz => by
    simp only [tySubterms, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | ha | hb
    · simp [tySubterms] at hz; exact hz
    · exact .inr (.inl (tySubterms_trans ha hz))
    · exact .inr (.inr (tySubterms_trans hb hz))
  | .and a b, x, z, hx, hz => by
    simp only [tySubterms, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | ha | hb
    · simp [tySubterms] at hz; exact hz
    · exact .inr (.inl (tySubterms_trans ha hz))
    · exact .inr (.inr (tySubterms_trans hb hz))

private theorem mem_tyUniverse_closed_sub {tbl : TyTable} {root x z : Ty}
    (hx : x ∈ tyUniverse tbl root) (hz : z ∈ tySubterms x) : z ∈ tyUniverse tbl root := by
  simp only [tyUniverse, List.mem_append] at hx ⊢
  rcases hx with h1 | h2
  · exact .inl (tySubterms_trans h1 hz)
  · obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp h2
    exact .inr (List.mem_flatMap.mpr ⟨d, hd, tySubterms_trans hxd hz⟩)

private theorem tbl_body_mem_tyUniverse (tbl : TyTable) (root : Ty) {i : Nat} {d : TyDef}
    (hi : tbl[i]? = some d) : d.body ∈ tyUniverse tbl root := by
  simp only [tyUniverse, List.mem_append]
  refine .inr (List.mem_flatMap.mpr ⟨d, ?_, self_mem_tySubterms d.body⟩)
  exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)

private def ChildrenMem (tbl : TyTable) (root : Ty) : EqHead → Prop
  | .bookNominal _ body => body ∈ tyUniverse tbl root
  | .sum x y => x ∈ tyUniverse tbl root ∧ y ∈ tyUniverse tbl root
  | .and x y => x ∈ tyUniverse tbl root ∧ y ∈ tyUniverse tbl root
  | _ => True

private theorem chaseEqHead_children_mem (tbl : TyTable) (root : Ty) :
    ∀ (k : Nat) {t : Ty}, t ∈ tyUniverse tbl root →
      ChildrenMem tbl root (chaseEqHead tbl k t)
  | 0, _, _ => trivial
  | k + 1, t, ht => by
    cases t with
    | bot | top | u64 => trivial
    | sum a b =>
      exact ⟨mem_tyUniverse_closed_sub ht (by simp [tySubterms, self_mem_tySubterms]),
             mem_tyUniverse_closed_sub ht (by simp [tySubterms, self_mem_tySubterms])⟩
    | and a b =>
      exact ⟨mem_tyUniverse_closed_sub ht (by simp [tySubterms, self_mem_tySubterms]),
             mem_tyUniverse_closed_sub ht (by simp [tySubterms, self_mem_tySubterms])⟩
    | ref i =>
      simp only [chaseEqHead]
      cases hti : tbl[i]? with
      | none => trivial
      | some d =>
        cases d with
        | localDef body =>
          exact chaseEqHead_children_mem tbl root k (tbl_body_mem_tyUniverse tbl root hti)
        | bookDef bid0 body0 =>
          dsimp only
          have hmem0 : body0 ∈ tyUniverse tbl root := tbl_body_mem_tyUniverse tbl root hti
          cases hs : shapeForm tbl body0 with
          | none => trivial
          | some u =>
            cases u <;> simp [ChildrenMem, hmem0]

private def pairUniverse (ua ub : List Ty) : List (Ty × Ty) :=
  ua.flatMap (fun x => ub.map (fun y => (x, y)))

private theorem mem_pairUniverse {ua ub : List Ty} {x y : Ty}
    (hx : x ∈ ua) (hy : y ∈ ub) : (x, y) ∈ pairUniverse ua ub :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

private theorem length_pairUniverse :
    ∀ (ua ub : List Ty), (pairUniverse ua ub).length = ua.length * ub.length
  | [], _ => by simp [pairUniverse]
  | _ :: xs, ub => by
    have ih := length_pairUniverse xs ub
    simp only [pairUniverse] at ih ⊢
    simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem tyEqAux_complete (tbl : TyTable) (a0 b0 : Ty) :
    ∀ (fuel : Nat) (visited : List (Ty × Ty)) (a b : Ty),
      visited.Nodup →
      (∀ p ∈ visited, p ∈ pairUniverse (tyUniverse tbl a0) (tyUniverse tbl b0)) →
      a ∈ tyUniverse tbl a0 →
      b ∈ tyUniverse tbl b0 →
      (tyUniverse tbl a0).length * (tyUniverse tbl b0).length < fuel + visited.length →
      TyEquiv tbl a b →
      tyEqAux tbl fuel visited a b = true
  | 0, visited, a, b, hnd, hsub, _, _, hbound, _ => by
    exfalso
    have hle := list_pigeonhole visited (pairUniverse (tyUniverse tbl a0) (tyUniverse tbl b0)) hnd hsub
    rw [length_pairUniverse] at hle
    omega
  | fuel + 1, visited, a, b, hnd, hsub, ha_mem, hb_mem, hbound, heqv => by
    simp only [tyEqAux]
    by_cases hmem : (a, b) ∈ visited
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      have hnd' : ((a, b) :: visited).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
      have hsub' : ∀ p ∈ (a, b) :: visited, p ∈ pairUniverse (tyUniverse tbl a0) (tyUniverse tbl b0) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact mem_pairUniverse ha_mem hb_mem
        · exact hsub p hp'
      have hbound' : (tyUniverse tbl a0).length * (tyUniverse tbl b0).length <
          fuel + ((a, b) :: visited).length := by
        simp only [List.length_cons]; omega
      have hobs1 := heqv 1
      have hca := chaseEqHead_children_mem tbl a0 (tbl.size + 1) ha_mem
      have hcb := chaseEqHead_children_mem tbl b0 (tbl.size + 1) hb_mem
      match ha : eqHead tbl a, hb : eqHead tbl b with
      | .unproductive, .unproductive => rfl
      | .bot, .bot => rfl
      | .top, .top => rfl
      | .u64, .u64 => rfl
      | .unboundRef i, .unboundRef j =>
        simp only [obsEq, ha, hb] at hobs1
        injection hobs1 with hij; simp [hij]
      | .bookNominal id1 body1, .bookNominal id2 body2 =>
        simp only [obsEq, ha, hb] at hobs1
        injection hobs1 with hid _
        subst hid
        have hbody_eqv : TyEquiv tbl body1 body2 := by
          intro n
          have hn := heqv (n + 1)
          simp only [obsEq, ha, hb, ObsTree.bookNominal.injEq] at hn
          exact hn.2
        have hb1 : body1 ∈ tyUniverse tbl a0 := by
          change ChildrenMem tbl a0 (eqHead tbl a) at hca
          simpa [ha, ChildrenMem] using hca
        have hb2 : body2 ∈ tyUniverse tbl b0 := by
          change ChildrenMem tbl b0 (eqHead tbl b) at hcb
          simpa [hb, ChildrenMem] using hcb
        simp only [beq_self_eq_true, Bool.true_and]
        exact tyEqAux_complete tbl a0 b0 fuel _ body1 body2 hnd' hsub' hb1 hb2 hbound' hbody_eqv
      | .sum a1 a2, .sum b1 b2 =>
        have h1_eqv : TyEquiv tbl a1 b1 := by
          intro n; have hn := heqv (n + 1)
          simp only [obsEq, ha, hb, ObsTree.sum.injEq] at hn; exact hn.1
        have h2_eqv : TyEquiv tbl a2 b2 := by
          intro n; have hn := heqv (n + 1)
          simp only [obsEq, ha, hb, ObsTree.sum.injEq] at hn; exact hn.2
        have ⟨ha1, ha2⟩ : a1 ∈ tyUniverse tbl a0 ∧ a2 ∈ tyUniverse tbl a0 := by
          change ChildrenMem tbl a0 (eqHead tbl a) at hca
          simpa [ha, ChildrenMem] using hca
        have ⟨hb1, hb2⟩ : b1 ∈ tyUniverse tbl b0 ∧ b2 ∈ tyUniverse tbl b0 := by
          change ChildrenMem tbl b0 (eqHead tbl b) at hcb
          simpa [hb, ChildrenMem] using hcb
        simp only [Bool.and_eq_true]
        exact ⟨tyEqAux_complete tbl a0 b0 fuel _ a1 b1 hnd' hsub' ha1 hb1 hbound' h1_eqv,
               tyEqAux_complete tbl a0 b0 fuel _ a2 b2 hnd' hsub' ha2 hb2 hbound' h2_eqv⟩
      | .and a1 a2, .and b1 b2 =>
        have h1_eqv : TyEquiv tbl a1 b1 := by
          intro n; have hn := heqv (n + 1)
          simp only [obsEq, ha, hb, ObsTree.and.injEq] at hn; exact hn.1
        have h2_eqv : TyEquiv tbl a2 b2 := by
          intro n; have hn := heqv (n + 1)
          simp only [obsEq, ha, hb, ObsTree.and.injEq] at hn; exact hn.2
        have ⟨ha1, ha2⟩ : a1 ∈ tyUniverse tbl a0 ∧ a2 ∈ tyUniverse tbl a0 := by
          change ChildrenMem tbl a0 (eqHead tbl a) at hca
          simpa [ha, ChildrenMem] using hca
        have ⟨hb1, hb2⟩ : b1 ∈ tyUniverse tbl b0 ∧ b2 ∈ tyUniverse tbl b0 := by
          change ChildrenMem tbl b0 (eqHead tbl b) at hcb
          simpa [hb, ChildrenMem] using hcb
        simp only [Bool.and_eq_true]
        exact ⟨tyEqAux_complete tbl a0 b0 fuel _ a1 b1 hnd' hsub' ha1 hb1 hbound' h1_eqv,
               tyEqAux_complete tbl a0 b0 fuel _ a2 b2 hnd' hsub' ha2 hb2 hbound' h2_eqv⟩
      | .unproductive, .bot | .unproductive, .top | .unproductive, .u64
      | .unproductive, .unboundRef _ | .unproductive, .bookNominal _ _
      | .unproductive, .sum _ _ | .unproductive, .and _ _
      | .bot, .unproductive | .bot, .top | .bot, .u64
      | .bot, .unboundRef _ | .bot, .bookNominal _ _
      | .bot, .sum _ _ | .bot, .and _ _
      | .top, .unproductive | .top, .bot | .top, .u64
      | .top, .unboundRef _ | .top, .bookNominal _ _
      | .top, .sum _ _ | .top, .and _ _
      | .u64, .unproductive | .u64, .bot | .u64, .top
      | .u64, .unboundRef _ | .u64, .bookNominal _ _
      | .u64, .sum _ _ | .u64, .and _ _
      | .unboundRef _, .unproductive | .unboundRef _, .bot | .unboundRef _, .top | .unboundRef _, .u64
      | .unboundRef _, .bookNominal _ _ | .unboundRef _, .sum _ _ | .unboundRef _, .and _ _
      | .bookNominal _ _, .unproductive | .bookNominal _ _, .bot | .bookNominal _ _, .top | .bookNominal _ _, .u64
      | .bookNominal _ _, .unboundRef _ | .bookNominal _ _, .sum _ _ | .bookNominal _ _, .and _ _
      | .sum _ _, .unproductive | .sum _ _, .bot | .sum _ _, .top | .sum _ _, .u64
      | .sum _ _, .unboundRef _ | .sum _ _, .bookNominal _ _ | .sum _ _, .and _ _
      | .and _ _, .unproductive | .and _ _, .bot | .and _ _, .top | .and _ _, .u64
      | .and _ _, .unboundRef _ | .and _ _, .bookNominal _ _ | .and _ _, .sum _ _ =>
        simp only [obsEq, ha, hb] at hobs1; nomatch hobs1

theorem tyEq_complete (tbl : TyTable) {a b : Ty} (h : TyEquiv tbl a b) : tyEq tbl a b = true := by
  unfold tyEq
  apply tyEqAux_complete tbl a b (tyEqFuel tbl a b) [] a b List.nodup_nil
    (fun _ hm => nomatch hm)
    (List.mem_append_left _ (self_mem_tySubterms a))
    (List.mem_append_left _ (self_mem_tySubterms b))
  · unfold tyEqFuel
    have := Nat.le_max_right (tbl.size * tbl.size + 1)
      ((tyUniverse tbl a).length * (tyUniverse tbl b).length + 1)
    simp; omega
  · exact h

/-- Exact logical characterization of `tyEq`! -/
theorem tyEq_iff (tbl : TyTable) (a b : Ty) : tyEq tbl a b = true ↔ TyEquiv tbl a b :=
  ⟨tyEq_sound tbl, tyEq_complete tbl⟩

/-! ## Equivalence Relation, Congruence, Unfolding, and Shape Soundness Laws -/

@[simp] theorem tyEq_refl (tbl : TyTable) (t : Ty) : tyEq tbl t t = true :=
  tyEq_complete tbl (fun _ => rfl)

theorem tyEq_symm (tbl : TyTable) {a b : Ty} (h : tyEq tbl a b = true) :
    tyEq tbl b a = true :=
  tyEq_complete tbl (fun n => (tyEq_sound tbl h n).symm)

theorem tyEq_trans (tbl : TyTable) {a b c : Ty}
    (hab : tyEq tbl a b = true) (hbc : tyEq tbl b c = true) :
    tyEq tbl a c = true :=
  tyEq_complete tbl (fun n => (tyEq_sound tbl hab n).trans (tyEq_sound tbl hbc n))

theorem tyEq_unfold_local (tbl : TyTable) {i : Nat} {body : Ty}
    (hi : tbl[i]? = some (.localDef body)) :
    tyEq tbl (.ref i) body = true := by
  apply tyEq_complete tbl
  intro n
  cases n with
  | zero => rfl
  | succ m => simp [obsEq, eqHead_localDef tbl hi]

theorem tyEq_sum (tbl : TyTable) (a1 a2 b1 b2 : Ty) :
    tyEq tbl (.sum a1 a2) (.sum b1 b2) = (tyEq tbl a1 b1 && tyEq tbl a2 b2) := by
  cases h : tyEq tbl a1 b1 && tyEq tbl a2 b2
  · apply Bool.eq_false_iff.mpr
    intro hsum
    have heqv := tyEq_sound tbl hsum
    have h1 : tyEq tbl a1 b1 = true := tyEq_complete tbl fun n => by
      have := heqv (n + 1); simp [obsEq] at this; exact this.1
    have h2 : tyEq tbl a2 b2 = true := tyEq_complete tbl fun n => by
      have := heqv (n + 1); simp [obsEq] at this; exact this.2
    rw [h1, h2] at h; nomatch h
  · simp only [Bool.and_eq_true] at h
    apply tyEq_complete tbl
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp [obsEq, tyEq_sound tbl h.1 m, tyEq_sound tbl h.2 m]

theorem tyEq_and (tbl : TyTable) (a1 a2 b1 b2 : Ty) :
    tyEq tbl (.and a1 a2) (.and b1 b2) = (tyEq tbl a1 b1 && tyEq tbl a2 b2) := by
  cases h : tyEq tbl a1 b1 && tyEq tbl a2 b2
  · apply Bool.eq_false_iff.mpr
    intro hand
    have heqv := tyEq_sound tbl hand
    have h1 : tyEq tbl a1 b1 = true := tyEq_complete tbl fun n => by
      have := heqv (n + 1); simp [obsEq] at this; exact this.1
    have h2 : tyEq tbl a2 b2 = true := tyEq_complete tbl fun n => by
      have := heqv (n + 1); simp [obsEq] at this; exact this.2
    rw [h1, h2] at h; nomatch h
  · simp only [Bool.and_eq_true] at h
    apply tyEq_complete tbl
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      simp [obsEq, tyEq_sound tbl h.1 m, tyEq_sound tbl h.2 m]

/-! ### Linking `eqHead` / `TyEquiv` to `shapeForm` / `ShapeEquiv` -/

private def HeadToShape (tbl : TyTable) (t : Ty) : EqHead → Prop
  | .unproductive => True
  | .bot => shapeForm tbl t = some .bot
  | .top => shapeForm tbl t = some .top
  | .u64 => shapeForm tbl t = some .u64
  | .unboundRef idx => shapeForm tbl t = some (.ref idx)
  | .bookNominal _ body => shapeForm tbl t = shapeForm tbl body ∧ shapeForm tbl body ≠ none
  | .sum x y => shapeForm tbl t = some (.sum x y)
  | .and x y => shapeForm tbl t = some (.and x y)

private theorem eqHead_to_shapeForm (tbl : TyTable) :
    ∀ (k : Nat) (t : Ty), HeadToShape tbl t (chaseEqHead tbl k t)
  | 0, _ => trivial
  | k + 1, t => by
    cases t with
    | bot => rfl
    | top => rfl
    | u64 => rfl
    | sum a b => rfl
    | and a b => rfl
    | ref i =>
      simp only [chaseEqHead]
      cases hti : tbl[i]? with
      | none =>
        change shapeForm tbl (.ref i) = some (.ref i)
        unfold shapeForm; simp [chaseShape, hti]
      | some d =>
        have href := shapeForm_ref tbl hti
        cases d with
        | localDef body =>
          dsimp only
          simp only [TyDef.body] at href
          have ih := eqHead_to_shapeForm tbl k body
          cases hch : chaseEqHead tbl k body <;> rw [hch] at ih
          · trivial
          · exact href.trans ih
          · exact href.trans ih
          · exact href.trans ih
          · exact href.trans ih
          · exact ⟨href.trans ih.1, ih.2⟩
          · exact href.trans ih
          · exact href.trans ih
        | bookDef bid0 body0 =>
          dsimp only
          simp only [TyDef.body] at href
          cases hs : shapeForm tbl body0 with
          | none => trivial
          | some u =>
            cases u <;> simp [HeadToShape, href, hs]

private theorem eqHead_unproductive_iff_shapeForm_none (tbl : TyTable) (t : Ty) :
    eqHead tbl t = .unproductive ↔ shapeForm tbl t = none := by
  constructor
  · intro hunp
    cases hs : shapeForm tbl t with
    | none => rfl
    | some u =>
      exfalso
      have haux : ∀ (k : Nat) (x : Ty), chaseShape tbl k x = some u → eqHead tbl x ≠ .unproductive := by
        intro k
        induction k with
        | zero => intro _ h; nomatch h
        | succ m ih =>
          intro x hx
          cases x with
          | bot | top | u64 | sum _ _ | and _ _ => simp [eqHead, chaseEqHead]
          | ref i =>
            simp only [chaseShape] at hx
            cases hti : tbl[i]? with
            | none =>
              have he : eqHead tbl (.ref i) = .unboundRef i := by simp [eqHead, chaseEqHead, hti]
              rw [he]; exact EqHead.noConfusion
            | some d =>
              simp only [hti] at hx
              cases d with
              | localDef body =>
                rw [eqHead_localDef tbl hti]
                exact ih body hx
              | bookDef bid body =>
                have hs_b : shapeForm tbl body = some u := chaseShape_bounded tbl hx
                unfold eqHead; simp only [chaseEqHead, hti, hs_b]
                cases u <;> exact EqHead.noConfusion
      exact haux (tbl.size + 1) t hs hunp
  · intro hnone
    have hto : HeadToShape tbl t (eqHead tbl t) := eqHead_to_shapeForm tbl (tbl.size + 1) t
    cases he : eqHead tbl t with
    | unproductive => rfl
    | bot => rw [he] at hto; dsimp [HeadToShape] at hto; rw [hnone] at hto; nomatch hto
    | top => rw [he] at hto; dsimp [HeadToShape] at hto; rw [hnone] at hto; nomatch hto
    | u64 => rw [he] at hto; dsimp [HeadToShape] at hto; rw [hnone] at hto; nomatch hto
    | unboundRef idx => rw [he] at hto; dsimp [HeadToShape] at hto; rw [hnone] at hto; nomatch hto
    | bookNominal bid body =>
      rw [he] at hto; dsimp [HeadToShape] at hto
      obtain ⟨hsf, hne⟩ := hto
      rw [hnone] at hsf
      exact absurd hsf.symm hne
    | sum x y => rw [he] at hto; dsimp [HeadToShape] at hto; rw [hnone] at hto; nomatch hto
    | and x y => rw [he] at hto; dsimp [HeadToShape] at hto; rw [hnone] at hto; nomatch hto

private def ShapeMatch (tbl : TyTable) (b : Ty) : Ty → Prop
  | .bot => shapeForm tbl b = some .bot
  | .top => shapeForm tbl b = some .top
  | .u64 => shapeForm tbl b = some .u64
  | .ref idx => shapeForm tbl b = some (.ref idx)
  | .sum a1 a2 => ∃ b1 b2, shapeForm tbl b = some (.sum b1 b2) ∧ TyEquiv tbl a1 b1 ∧ TyEquiv tbl a2 b2
  | .and a1 a2 => ∃ b1 b2, shapeForm tbl b = some (.and b1 b2) ∧ TyEquiv tbl a1 b1 ∧ TyEquiv tbl a2 b2

private theorem shapeMatch_of_head_eq (tbl : TyTable) {a b u : Ty}
    (heqv : TyEquiv tbl a b)
    (hdirect :
      (u = .bot ∧ eqHead tbl a = .bot) ∨
      (u = .top ∧ eqHead tbl a = .top) ∨
      (u = .u64 ∧ eqHead tbl a = .u64) ∨
      (∃ idx, u = .ref idx ∧ eqHead tbl a = .unboundRef idx) ∨
      (∃ a1 a2, u = .sum a1 a2 ∧ eqHead tbl a = .sum a1 a2) ∨
      (∃ a1 a2, u = .and a1 a2 ∧ eqHead tbl a = .and a1 a2)) :
    ShapeMatch tbl b u := by
  have h1 := heqv 1
  have h_to_b : HeadToShape tbl b (eqHead tbl b) := eqHead_to_shapeForm tbl (tbl.size + 1) b
  rcases hdirect with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨idx, rfl, ha⟩ | ⟨a1, a2, rfl, ha⟩ | ⟨a1, a2, rfl, ha⟩
  · cases hb : eqHead tbl b with
    | bot => rw [hb] at h_to_b; exact h_to_b
    | _ => simp [obsEq, ha, hb] at h1
  · cases hb : eqHead tbl b with
    | top => rw [hb] at h_to_b; exact h_to_b
    | _ => simp [obsEq, ha, hb] at h1
  · cases hb : eqHead tbl b with
    | u64 => rw [hb] at h_to_b; exact h_to_b
    | _ => simp [obsEq, ha, hb] at h1
  · cases hb : eqHead tbl b with
    | unboundRef j =>
      simp only [obsEq, ha, hb, ObsTree.unboundRef.injEq] at h1
      subst h1; rw [hb] at h_to_b; exact h_to_b
    | _ => simp [obsEq, ha, hb] at h1
  · cases hb : eqHead tbl b with
    | sum b1 b2 =>
      rw [hb] at h_to_b
      refine ⟨b1, b2, h_to_b, fun m => ?_, fun m => ?_⟩
      · have hm := heqv (m + 1); simp only [obsEq, ha, hb, ObsTree.sum.injEq] at hm; exact hm.1
      · have hm := heqv (m + 1); simp only [obsEq, ha, hb, ObsTree.sum.injEq] at hm; exact hm.2
    | _ => simp [obsEq, ha, hb] at h1
  · cases hb : eqHead tbl b with
    | and b1 b2 =>
      rw [hb] at h_to_b
      refine ⟨b1, b2, h_to_b, fun m => ?_, fun m => ?_⟩
      · have hm := heqv (m + 1); simp only [obsEq, ha, hb, ObsTree.and.injEq] at hm; exact hm.1
      · have hm := heqv (m + 1); simp only [obsEq, ha, hb, ObsTree.and.injEq] at hm; exact hm.2
    | _ => simp [obsEq, ha, hb] at h1

private theorem tyEquiv_shape_step (tbl : TyTable) :
    ∀ (k : Nat) {a b u : Ty},
      chaseShape tbl k a = some u → TyEquiv tbl a b → ShapeMatch tbl b u
  | 0, _, _, _, hk, _ => nomatch hk
  | k + 1, a, b, u, hk, heqv => by
    cases a with
    | bot =>
      injection hk with hu; subst hu
      exact shapeMatch_of_head_eq tbl heqv (.inl ⟨rfl, rfl⟩)
    | top =>
      injection hk with hu; subst hu
      exact shapeMatch_of_head_eq tbl heqv (.inr (.inl ⟨rfl, rfl⟩))
    | u64 =>
      injection hk with hu; subst hu
      exact shapeMatch_of_head_eq tbl heqv (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    | sum a1 a2 =>
      injection hk with hu; subst hu
      exact shapeMatch_of_head_eq tbl heqv (.inr (.inr (.inr (.inr (.inl ⟨a1, a2, rfl, rfl⟩)))))
    | and a1 a2 =>
      injection hk with hu; subst hu
      exact shapeMatch_of_head_eq tbl heqv (.inr (.inr (.inr (.inr (.inr ⟨a1, a2, rfl, rfl⟩)))))
    | ref i =>
      simp only [chaseShape] at hk
      cases hti : tbl[i]? with
      | none =>
        simp only [hti, Option.some.injEq] at hk
        subst hk
        have ha : eqHead tbl (.ref i) = .unboundRef i := by simp [eqHead, chaseEqHead, hti]
        exact shapeMatch_of_head_eq tbl heqv (.inr (.inr (.inr (.inl ⟨i, rfl, ha⟩))))
      | some d =>
        simp only [hti] at hk
        cases d with
        | localDef body =>
          have heqv_body : TyEquiv tbl body b := fun m => by
            cases m with
            | zero => rfl
            | succ r =>
              have hr := heqv (r + 1)
              simpa [obsEq, eqHead_localDef tbl hti] using hr
          exact tyEquiv_shape_step tbl k hk heqv_body
        | bookDef bid body =>
          have hs_body : shapeForm tbl body = some u := chaseShape_bounded tbl hk
          cases u with
          | bot =>
            have ha : eqHead tbl (.ref i) = .bot := by simp [eqHead, chaseEqHead, hti, hs_body]
            exact shapeMatch_of_head_eq tbl heqv (.inl ⟨rfl, ha⟩)
          | top =>
            have ha : eqHead tbl (.ref i) = .top := by simp [eqHead, chaseEqHead, hti, hs_body]
            exact shapeMatch_of_head_eq tbl heqv (.inr (.inl ⟨rfl, ha⟩))
          | u64 =>
            have ha : eqHead tbl (.ref i) = .u64 := by simp [eqHead, chaseEqHead, hti, hs_body]
            exact shapeMatch_of_head_eq tbl heqv (.inr (.inr (.inl ⟨rfl, ha⟩)))
          | ref idx =>
            have ha : eqHead tbl (.ref i) = .bookNominal bid body := by
              simp [eqHead, chaseEqHead, hti, hs_body]
            have h1 := heqv 1
            have h_to_b : HeadToShape tbl b (eqHead tbl b) := eqHead_to_shapeForm tbl (tbl.size + 1) b
            cases hb : eqHead tbl b with
            | bookNominal id2 body2 =>
              rw [hb] at h_to_b; dsimp [HeadToShape] at h_to_b
              have hbody_eqv : TyEquiv tbl body body2 := fun m => by
                have hm := heqv (m + 1)
                simp only [obsEq, ha, hb, ObsTree.bookNominal.injEq] at hm; exact hm.2
              have hsm : shapeForm tbl body2 = some (.ref idx) :=
                tyEquiv_shape_step tbl k hk hbody_eqv
              exact h_to_b.1.trans hsm
            | _ => simp [obsEq, ha, hb] at h1
          | sum a1 a2 =>
            have ha : eqHead tbl (.ref i) = .bookNominal bid body := by
              simp [eqHead, chaseEqHead, hti, hs_body]
            have h1 := heqv 1
            have h_to_b : HeadToShape tbl b (eqHead tbl b) := eqHead_to_shapeForm tbl (tbl.size + 1) b
            cases hb : eqHead tbl b with
            | bookNominal id2 body2 =>
              rw [hb] at h_to_b; dsimp [HeadToShape] at h_to_b
              have hbody_eqv : TyEquiv tbl body body2 := fun m => by
                have hm := heqv (m + 1)
                simp only [obsEq, ha, hb, ObsTree.bookNominal.injEq] at hm; exact hm.2
              obtain ⟨b1, b2, hsm, h1e, h2e⟩ := tyEquiv_shape_step tbl k hk hbody_eqv
              exact ⟨b1, b2, h_to_b.1.trans hsm, h1e, h2e⟩
            | _ => simp [obsEq, ha, hb] at h1
          | and a1 a2 =>
            have ha : eqHead tbl (.ref i) = .bookNominal bid body := by
              simp [eqHead, chaseEqHead, hti, hs_body]
            have h1 := heqv 1
            have h_to_b : HeadToShape tbl b (eqHead tbl b) := eqHead_to_shapeForm tbl (tbl.size + 1) b
            cases hb : eqHead tbl b with
            | bookNominal id2 body2 =>
              rw [hb] at h_to_b; dsimp [HeadToShape] at h_to_b
              have hbody_eqv : TyEquiv tbl body body2 := fun m => by
                have hm := heqv (m + 1)
                simp only [obsEq, ha, hb, ObsTree.bookNominal.injEq] at hm; exact hm.2
              obtain ⟨b1, b2, hsm, h1e, h2e⟩ := tyEquiv_shape_step tbl k hk hbody_eqv
              exact ⟨b1, b2, h_to_b.1.trans hsm, h1e, h2e⟩
            | _ => simp [obsEq, ha, hb] at h1

/-- Every `TyEquiv` pair is also `ShapeEquiv` (`tyEq tbl a b = true` preserves runtime value shapes!). -/
theorem tyEquiv_implies_shapeEquiv (tbl : TyTable) :
    ∀ (n : Nat) {a b : Ty}, TyEquiv tbl a b → obsShape tbl n a = obsShape tbl n b
  | 0, _, _, _ => rfl
  | n + 1, a, b, heqv => by
    cases hsa : shapeForm tbl a with
    | none =>
      have ha : eqHead tbl a = .unproductive :=
        (eqHead_unproductive_iff_shapeForm_none tbl a).mpr hsa
      have h1 := heqv 1
      have hb : eqHead tbl b = .unproductive := by
        cases hbb : eqHead tbl b with
        | unproductive => rfl
        | _ => simp [obsEq, ha, hbb] at h1
      have hsb := (eqHead_unproductive_iff_shapeForm_none tbl b).mp hb
      simp [obsShape, hsa, hsb]
    | some u =>
      have hsm := tyEquiv_shape_step tbl (tbl.size + 1) hsa heqv
      cases u with
      | bot =>
        change shapeForm tbl b = some .bot at hsm
        simp [obsShape, hsa, hsm]
      | top =>
        change shapeForm tbl b = some .top at hsm
        simp [obsShape, hsa, hsm]
      | u64 =>
        change shapeForm tbl b = some .u64 at hsm
        simp [obsShape, hsa, hsm]
      | ref idx =>
        change shapeForm tbl b = some (.ref idx) at hsm
        simp [obsShape, hsa, hsm]
      | sum a1 a2 =>
        obtain ⟨b1, b2, hsb, h1e, h2e⟩ := hsm
        simp [obsShape, hsa, hsb,
          tyEquiv_implies_shapeEquiv tbl n h1e, tyEquiv_implies_shapeEquiv tbl n h2e]
      | and a1 a2 =>
        obtain ⟨b1, b2, hsb, h1e, h2e⟩ := hsm
        simp [obsShape, hsa, hsb,
          tyEquiv_implies_shapeEquiv tbl n h1e, tyEquiv_implies_shapeEquiv tbl n h2e]

theorem tyEq_implies_shapeEquiv (tbl : TyTable) {a b : Ty}
    (h : tyEq tbl a b = true) : ShapeEquiv tbl a b :=
  fun n => tyEquiv_implies_shapeEquiv tbl n (tyEq_sound tbl h)

end Kindliad.NanoBend
