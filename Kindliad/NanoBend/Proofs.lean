import Kindliad.NanoBend.TypeEq
import Kindliad.NanoBend.Check
import Kindliad.NanoBend.Eval

/-!
# NanoBend Metatheory: Progress, Preservation, Cost Determinism, Space Bounds, Linearity & Order

Proves the five core metatheoretic theorems for NanoBend:
1. **Progress & Type Preservation (`typed_never_typeErr`, `preservation`)**:
   Every well-typed `Def` (`checkDefs tbl defs = true`, `checkDef tbl defs d = true`) applied to a
   well-typed value (`HasTy tbl v argTy`) never hits `.typeErr`, and whenever it finishes with
   `.done v' left`, `HasTy tbl v' d.ret` (and `State.PVal.KeptClosed` is preserved). Paired with
   mutation-sensitivity witnesses (`illTyped_returns_typeErr`, `missingArm_returns_noArm`).
2. **Exact Cost Determinism (`oneCost`, `oneArm`, `oneTypeErr`)**:
   Every terminating evaluation has a unique threshold cost `c ≤ w` (`c = w - left` for `.done`)
   such that all budgets `w' ≥ c` yield the identical outcome (with `w' - c` remaining on `.done`)
   and all budgets `w' < c` yield `.outOfWork`.
3. **Unconditional Stack & Cell Space Bounds from Work (`stack_and_cells_bounded_by_work`)**:
   Universally across all NanoBend programs (recursive or non-recursive, typed or untyped),
   `peakStack ≤ w - left + 1` and `cellsBorn ≤ w - left` whenever `.done v' left` is returned
   (and `peakStack ≤ w + 1`, `cellsBorn ≤ w` unconditionally on all runs), closing Kindelia Gap 2.
4. **Linear Handle Conservation (`linear_use_conserved`, `valMass_conserved`)**:
   On every `λ+`-free, `λ-`-free pure linear program (`IsPureLinearDef`, checked by `checkDef`),
   additive resource mass (`linearMass` and arbitrary `UInt64 → Nat` handle valuations) is
   strictly conserved from input to output across arbitrary recursion.
5. **Order-Dependence of Birth-Order `Far` Pricing (`birthOrder_refutes_orderIndependence`)**:
   Exhibits a well-typed linear pair program `(e1, e2)` where `EvalOrder.leftToRight` and
   `EvalOrder.rightToLeft` both succeed on the same input value and budget yet incur different
   `Far` cold-read charges (`0` vs `256`), proved both by kernel reduction on a small window and
   symbolically at `FarConfig.default` (`window = 2^18`).
-/

namespace Kindliad.NanoBend

/-! ## Section 0: State Monotonicity, Potential Drop, and Fuel Irrelevance -/

private theorem nat_max_spec (a b : Nat) :
    a ≤ Nat.max a b ∧ b ≤ Nat.max a b ∧ (Nat.max a b = a ∨ Nat.max a b = b) := by
  by_cases h : a ≤ b
  · exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, .inr (Nat.max_eq_right h)⟩
  · exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, .inl (Nat.max_eq_left (Nat.le_of_not_le h))⟩

private theorem nat_min_spec (a b : Nat) :
    Nat.min a b ≤ a ∧ Nat.min a b ≤ b ∧ (Nat.min a b = a ∨ Nat.min a b = b) := by
  by_cases h : a ≤ b
  · exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, .inl (Nat.min_eq_left h)⟩
  · exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, .inr (Nat.min_eq_right (Nat.le_of_not_le h))⟩

private def freshPage (cfg : FarConfig) (cid : Nat) : Nat :=
  if cfg.pageCells == 0 then cid else cid / cfg.pageCells

private theorem readFreshCell_eq (cfg : FarConfig) (cid : Nat) (st : EvalState) :
    readFreshCell cfg cid st =
      if cid + cfg.window > st.cellsBorn then
        some st
      else if st.hotFifo.contains (freshPage cfg cid) then
        some st
      else if cfg.coldWork ≤ st.coldLeft then
        some { st with
          coldLeft := st.coldLeft - cfg.coldWork
          hotFifo := fifoPush cfg.hotPages st.hotFifo (freshPage cfg cid)
          coldCharges := st.coldCharges + cfg.coldWork }
      else
        none := rfl

/-- Monotonicity relation on `EvalState` budgets across evaluation steps. -/
structure StateStep (defsSize : Nat) (st st' : EvalState) : Prop where
  work_le : st'.workLeft ≤ st.workLeft
  cold_le : st'.coldLeft ≤ st.coldLeft
  cf_bound : st'.constFuel ≤ Nat.max st.constFuel defsSize
  cf_on_eq : st'.workLeft = st.workLeft → st'.constFuel ≤ st.constFuel

private theorem StateStep.refl (D : Nat) (st : EvalState) : StateStep D st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, fun _ => Nat.le_refl _⟩

private theorem StateStep.of_budgets_eq {D : Nat} {st st' : EvalState}
    (hw : st'.workLeft = st.workLeft) (hc : st'.coldLeft = st.coldLeft)
    (hcf : st'.constFuel = st.constFuel) : StateStep D st st' :=
  ⟨by omega, by omega, hcf ▸ Nat.le_max_left _ _, fun _ => by omega⟩

private theorem StateStep.trans {D : Nat} {s1 s2 s3 : EvalState}
    (h12 : StateStep D s1 s2) (h23 : StateStep D s2 s3) : StateStep D s1 s3 where
  work_le := Nat.le_trans h23.work_le h12.work_le
  cold_le := Nat.le_trans h23.cold_le h12.cold_le
  cf_bound := by
    have a := h12.cf_bound
    have b := h23.cf_bound
    have := nat_max_spec s1.constFuel D
    have := nat_max_spec s2.constFuel D
    omega
  cf_on_eq := fun heq => by
    have hw12 : s2.workLeft = s1.workLeft := by have := h12.work_le; have := h23.work_le; omega
    have hw23 : s3.workLeft = s2.workLeft := by omega
    exact Nat.le_trans (h23.cf_on_eq hw23) (h12.cf_on_eq hw12)

private theorem chargeWork_step {D k : Nat} {st st' : EvalState}
    (h : chargeWork D k st = some st') :
    StateStep D st st' ∧ st'.workLeft + k = st.workLeft ∧
      (k > 0 → st'.constFuel = D) := by
  unfold chargeWork at h
  split at h
  · injection h with hst
    subst hst
    refine ⟨⟨Nat.sub_le _ _, Nat.le_refl _, ?_, ?_⟩, by dsimp only; omega, fun hk => by simp [hk]⟩
    · dsimp only
      split
      · exact Nat.le_max_right _ _
      · exact Nat.le_max_left _ _
    · intro heq; dsimp only at heq ⊢
      have hk0 : k = 0 := by omega
      simp [hk0]
  · nomatch h

private theorem readFreshCell_step {cfg : FarConfig} {cid : Nat} {st st' : EvalState}
    (D : Nat) (h : readFreshCell cfg cid st = some st') : StateStep D st st' := by
  rw [readFreshCell_eq] at h
  split at h
  · injection h with hst; subst hst; exact StateStep.refl D st
  · split at h
    · injection h with hst; subst hst; exact StateStep.refl D st
    · split at h
      · injection h with hst; subst hst
        exact ⟨Nat.le_refl _, Nat.sub_le _ _, Nat.le_max_left _ _, fun _ => Nat.le_refl _⟩
      · nomatch h

private theorem chargeCellRead_step {cfg : FarConfig} {D : Nat} {orig : State.Origin}
    {st st' : EvalState} (h : chargeCellRead cfg D orig st = some st') : StateStep D st st' := by
  cases orig with
  | kept => exact (chargeWork_step h).1
  | fresh cid => exact readFreshCell_step D h

private theorem allocInj_step (D : Nat) (side : Bool) (pv : State.PVal) (st : EvalState) :
    StateStep D st (allocInj side pv st).2 := by
  unfold allocInj
  cases injHasCell pv <;> exact StateStep.of_budgets_eq rfl rfl rfl

private theorem allocTup_step (D : Nat) (a b : State.PVal) (st : EvalState) :
    StateStep D st (allocTup a b st).2 := by
  unfold allocTup
  exact StateStep.of_budgets_eq rfl rfl rfl

mutual

theorem evalExpAux_stateStep (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      StateStep defs.size st (evalExpAux cfg order defs fuel env isTail e st).2.2
  | 0, _, _, _, st => StateStep.refl defs.size st
  | fuel + 1, env, isTail, e, st => by
    cases e with
    | one => exact StateStep.refl defs.size st
    | num n =>
      simp only [evalExpAux]
      cases hcw : chargeWork defs.size 1 st with
      | none => exact StateStep.refl defs.size st
      | some st' => exact (chargeWork_step hcw).1
    | var i =>
      simp only [evalExpAux]
      cases env[i]? with
      | none => exact StateStep.refl defs.size st
      | some entry =>
        dsimp only
        cases entry.use with
        | never => exact StateStep.refl defs.size st
        | once =>
          cases entry.used <;> exact StateStep.refl defs.size st
        | many =>
          cases entry.used
          · exact StateStep.refl defs.size st
          · dsimp only
            cases hcw : chargeWork defs.size 1 st with
            | none => exact StateStep.refl defs.size st
            | some st' => exact (chargeWork_step hcw).1
    | inj side sub =>
      simp only [evalExpAux]
      have ih := evalExpAux_stateStep cfg order defs fuel env false sub st
      rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at ih
      cases res with
      | val pv =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st1 with
        | none => exact ih
        | some st2 =>
          dsimp only
          exact (ih.trans (chargeWork_step hcw).1).trans (allocInj_step defs.size side pv st2)
      | _ => exact ih
    | tup a b =>
      simp only [evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpAux_stateStep cfg .leftToRight defs fuel env false a st
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha
        cases ra with
        | val pva =>
          dsimp only
          have ihb := evalExpAux_stateStep cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb
          have hab := iha.trans ihb
          cases rb with
          | val pvb =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hab
            | some st3 =>
              dsimp only
              exact (hab.trans (chargeWork_step hcw).1).trans (allocTup_step defs.size pva pvb st3)
          | _ => exact hab
        | _ => exact iha
      | rightToLeft =>
        have ihb := evalExpAux_stateStep cfg .rightToLeft defs fuel env false b st
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb
        cases rb with
        | val pvb =>
          dsimp only
          have iha := evalExpAux_stateStep cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha
          have hba := ihb.trans iha
          cases ra with
          | val pva =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hba
            | some st3 =>
              dsimp only
              exact (hba.trans (chargeWork_step hcw).1).trans (allocTup_step defs.size pva pvb st3)
          | _ => exact hba
        | _ => exact ihb
    | opr op a b =>
      simp only [evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpAux_stateStep cfg .leftToRight defs fuel env false a st
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha
        cases ra with
        | val pva =>
          dsimp only
          have ihb := evalExpAux_stateStep cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb
          have hab := iha.trans ihb
          cases rb with
          | val pvb =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hab
            | some st3 =>
              have h3 := hab.trans (chargeWork_step hcw).1
              cases pva <;> cases pvb <;> exact h3
          | _ => exact hab
        | _ => exact iha
      | rightToLeft =>
        have ihb := evalExpAux_stateStep cfg .rightToLeft defs fuel env false b st
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb
        cases rb with
        | val pvb =>
          dsimp only
          have iha := evalExpAux_stateStep cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha
          have hba := ihb.trans iha
          cases ra with
          | val pva =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hba
            | some st3 =>
              have h3 := hba.trans (chargeWork_step hcw).1
              cases pva <;> cases pvb <;> exact h3
          | _ => exact hba
        | _ => exact ihb
    | call f arg =>
      simp only [evalExpAux]
      have iha := evalExpAux_stateStep cfg order defs fuel env false arg st
      rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at iha
      cases rarg with
      | val pv =>
        dsimp only
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcw : chargeWork defs.size 1 st1 with
          | none => exact iha
          | some st2 =>
            have hs2 := iha.trans (chargeWork_step hcw).1
            cases defs[f]? with
            | none => exact hs2
            | some df =>
              dsimp only
              cases df.arg.isSome
              · exact hs2
              · simp only [↓reduceIte]
                let stCall := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have hc_step : StateStep defs.size st2 stCall := StateStep.of_budgets_eq rfl rfl rfl
                have ihf := evalFnAux_stateStep cfg order defs fuel [] [pv] df.tree stCall
                rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree stCall with ⟨rf, st3⟩
                simp only [hf] at ihf
                dsimp only
                exact ((hs2.trans hc_step).trans ihf).trans (StateStep.of_budgets_eq rfl rfl rfl)
        · simp only [↓reduceIte]
          cases defs[f]? with
          | none => exact iha
          | some df =>
            dsimp only
            cases df.arg.isSome
            · exact iha
            · simp only [↓reduceIte]
              have ihf := evalFnAux_stateStep cfg order defs fuel [] [pv] df.tree st1
              rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf] at ihf
              exact iha.trans ihf
      | _ => exact iha
    | const c =>
      simp only [evalExpAux]
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcw : chargeWork defs.size 1 st with
        | none => exact StateStep.refl defs.size st
        | some st1 =>
          have hs1 := (chargeWork_step hcw).1
          cases defs[c]? with
          | none => exact hs1
          | some dc =>
            dsimp only
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => exact hs1
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let stCall := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have hc_step : StateStep defs.size st1 stCall := StateStep.of_budgets_eq rfl rfl rfl
                have ihe := evalExpAux_stateStep cfg order defs fuel [] true ec stCall
                rcases he : evalExpAux cfg order defs fuel [] true ec stCall with ⟨rc, _, st2⟩
                simp only [he] at ihe
                dsimp only
                exact ((hs1.trans hc_step).trans ihe).trans (StateStep.of_budgets_eq rfl rfl rfl)
              | _ => exact hs1
      · simp only [↓reduceIte]
        cases st.constFuel == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases defs[c]? with
          | none => exact StateStep.refl defs.size st
          | some dc =>
            dsimp only
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => exact StateStep.refl defs.size st
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let st1 := { st with constFuel := st.constFuel - 1 }
                have hs1 : StateStep defs.size st st1 :=
                  ⟨Nat.le_refl _, Nat.le_refl _,
                   Nat.le_trans (Nat.sub_le _ _) (Nat.le_max_left _ _),
                   fun _ => Nat.sub_le _ _⟩
                have ihe := evalExpAux_stateStep cfg order defs fuel [] true ec st1
                rcases he : evalExpAux cfg order defs fuel [] true ec st1 with ⟨rc, _, st2⟩
                simp only [he] at ihe
                exact hs1.trans ihe
              | _ => exact StateStep.refl defs.size st
        · exact StateStep.refl defs.size st

theorem evalFnAux_stateStep (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      StateStep defs.size st (evalFnAux cfg order defs fuel env todo fn st).2
  | 0, _, _, _, st => StateStep.refl defs.size st
  | fuel + 1, env, todo, fn, st => by
    cases fn with
    | body e =>
      simp only [evalFnAux]
      cases todo with
      | nil =>
        dsimp only
        have ihe := evalExpAux_stateStep cfg order defs fuel env true e st
        rcases he : evalExpAux cfg order defs fuel env true e st with ⟨re, _, st1⟩
        simp only [he] at ihe
        exact ihe
      | cons _ _ => exact StateStep.refl defs.size st
    | lam use body =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact StateStep.refl defs.size st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact StateStep.refl defs.size st
        | some st1 =>
          exact (chargeWork_step hcw).1.trans
            (evalFnAux_stateStep cfg order defs fuel _ rest body st1)
    | uni body =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact StateStep.refl defs.size st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact StateStep.refl defs.size st
        | some st1 =>
          have hs1 := (chargeWork_step hcw).1
          cases pv with
          | one => exact hs1.trans (evalFnAux_stateStep cfg order defs fuel env rest body st1)
          | _ => exact hs1
    | get body =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact StateStep.refl defs.size st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact StateStep.refl defs.size st
        | some st1 =>
          have hs1 := (chargeWork_step hcw).1
          cases pv with
          | tup orig a b =>
            dsimp only
            cases hcc : chargeCellRead cfg defs.size orig st1 with
            | none => exact hs1
            | some st2 =>
              exact (hs1.trans (chargeCellRead_step hcc)).trans
                (evalFnAux_stateStep cfg order defs fuel env (a :: b :: rest) body st2)
          | _ => exact hs1
    | mat l r =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact StateStep.refl defs.size st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact StateStep.refl defs.size st
        | some st1 =>
          have hs1 := (chargeWork_step hcw).1
          cases pv with
          | inj orig side inner =>
            dsimp only
            cases (if side then r else l) with
            | none => exact hs1
            | some armFn =>
              dsimp only
              cases startsWithErase armFn || !(injHasCell inner)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hcc : chargeCellRead cfg defs.size orig st1 with
                | none => exact hs1
                | some st2 =>
                  exact (hs1.trans (chargeCellRead_step hcc)).trans
                    (evalFnAux_stateStep cfg order defs fuel env (inner :: rest) armFn st2)
              · exact hs1.trans (evalFnAux_stateStep cfg order defs fuel env (inner :: rest) armFn st1)
          | _ => exact hs1

end

private theorem expRank_pos : ∀ e : Exp, 1 ≤ expRank e
  | .var _ | .one | .num _ => by simp [expRank]
  | .const _ => by simp [expRank]
  | .inj _ e => by simp [expRank]
  | .tup _ _ => by simp [expRank]
  | .opr _ _ _ => by simp [expRank]
  | .call _ _ => by simp [expRank]

private theorem pot_mono_step {M D : Nat} {st st' : EvalState}
    (hst : StateStep D st st') (hcf : st.constFuel ≤ D) :
    st'.constFuel ≤ D ∧
      M * (D + 2) * st'.workLeft + M * st'.constFuel ≤
        M * (D + 2) * st.workLeft + M * st.constFuel := by
  have hcf' : st'.constFuel ≤ D := by
    have := hst.cf_bound; have := nat_max_spec st.constFuel D; omega
  refine ⟨hcf', ?_⟩
  by_cases hw : st'.workLeft = st.workLeft
  · rw [hw]
    have hle := hst.cf_on_eq hw
    exact Nat.add_le_add_left (Nat.mul_le_mul_left M hle) _
  · have hw_lt : st'.workLeft + 1 ≤ st.workLeft := by have := hst.work_le; omega
    have hmul : M * (D + 2) * st'.workLeft + M * (D + 2) ≤ M * (D + 2) * st.workLeft :=
      (Nat.mul_succ (M * (D + 2)) st'.workLeft).symm ▸
        Nat.mul_le_mul_left (M * (D + 2)) hw_lt
    have hmd : M * (D + 2) = M * D + 2 * M := by rw [Nat.mul_add, Nat.mul_comm M 2]
    have hcf_mul : M * st'.constFuel ≤ M * D := Nat.mul_le_mul_left M hcf'
    omega

private theorem pot_drop_work {M D : Nat} {st st' : EvalState} {r : Nat}
    (hw : st'.workLeft + 1 ≤ st.workLeft) (hcf' : st'.constFuel ≤ D) (hr : r ≤ M) :
    M * (D + 2) * st'.workLeft + M * st'.constFuel + r <
      M * (D + 2) * st.workLeft + M * st.constFuel + 1 := by
  have hmul : M * (D + 2) * st'.workLeft + M * (D + 2) ≤ M * (D + 2) * st.workLeft :=
    (Nat.mul_succ (M * (D + 2)) st'.workLeft).symm ▸
      Nat.mul_le_mul_left (M * (D + 2)) hw
  have hmd : M * (D + 2) = M * D + 2 * M := by rw [Nat.mul_add, Nat.mul_comm M 2]
  have hcf_mul : M * st'.constFuel ≤ M * D := Nat.mul_le_mul_left M hcf'
  omega

private theorem pot_drop_cf {M D : Nat} {st : EvalState} {r : Nat}
    (hpos : 0 < st.constFuel) (hr : r < M) :
    M * (D + 2) * st.workLeft + M * (st.constFuel - 1) + r <
      M * (D + 2) * st.workLeft + M * st.constFuel + 2 := by
  have hsub : st.constFuel = (st.constFuel - 1) + 1 := by omega
  have hmul : M * st.constFuel = M * (st.constFuel - 1) + M := by
    conv => lhs; rw [hsub, Nat.mul_add, Nat.mul_one]
  omega

private theorem foldl_max_ge (f : Def → Nat) (l : List Def) (init : Nat) :
    init ≤ l.foldl (fun acc d => Nat.max acc (f d)) init ∧
      ∀ d ∈ l, f d ≤ l.foldl (fun acc d => Nat.max acc (f d)) init := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hinit, hall⟩ := ih (Nat.max init (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hinit, fun d hd => ?_⟩
    rcases hd with rfl | hxs
    · exact Nat.le_trans (Nat.le_max_right _ _) hinit
    · exact hall d hxs

private theorem rankStepBound_spec (defs : Array Def) (rootFn : Fn) :
    2 ≤ rankStepBound defs rootFn ∧
      fnRank rootFn + 1 ≤ rankStepBound defs rootFn ∧
      ∀ d, d ∈ defs.toList → fnRank d.tree + 1 ≤ rankStepBound defs rootFn := by
  unfold rankStepBound
  dsimp only
  rw [← Array.foldl_toList]
  obtain ⟨_, hall⟩ := foldl_max_ge (fun d => fnRank d.tree) defs.toList 0
  have hr : fnRank rootFn ≤
      Nat.max (defs.toList.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0) (fnRank rootFn) :=
    Nat.le_max_right _ _
  have hl : defs.toList.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0 ≤
      Nat.max (defs.toList.foldl (fun acc d => Nat.max acc (fnRank d.tree)) 0) (fnRank rootFn) :=
    Nat.le_max_left _ _
  refine ⟨by omega, by omega, fun d hd => ?_⟩
  have := hall d hd
  omega

mutual

/-- Fuel irrelevance & non-exhaustion for `evalExpAux`: any two fuels exceeding `expPotential`
produce identical outcomes and never return `.fuelExhausted`. -/
theorem evalExpAux_fuel_irrel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (M : Nat)
    (hM2 : 2 ≤ M) (hDefs : ∀ d ∈ defs.toList, fnRank d.tree + 1 ≤ M) :
    ∀ (fuel1 fuel2 : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      st.constFuel ≤ defs.size →
      expRank e + 1 ≤ M →
      expPotential M defs.size st e < fuel1 →
      expPotential M defs.size st e < fuel2 →
      (evalExpAux cfg order defs fuel1 env isTail e st).1 ≠ .fuelExhausted ∧
        evalExpAux cfg order defs fuel1 env isTail e st =
          evalExpAux cfg order defs fuel2 env isTail e st
  | 0, _, _, _, _, _, _, _, hf1, _ => absurd hf1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, hf2 => absurd hf2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, env, isTail, e, st, hcf, heM, hf1, hf2 => by
    cases e with
    | one =>
      simp [evalExpAux]
    | num n =>
      simp only [evalExpAux]
      cases chargeWork defs.size 1 st <;> simp
    | var i =>
      simp only [evalExpAux]
      cases env[i]? with
      | none => simp
      | some entry =>
        dsimp only
        cases entry.use with
        | never => simp
        | once => cases entry.used <;> simp
        | many =>
          cases entry.used
          · simp
          · dsimp only; cases chargeWork defs.size 1 st <;> simp
    | inj side sub =>
      simp only [evalExpAux]
      have hsubM : expRank sub + 1 ≤ M := by simp [expRank] at heM; omega
      have hsub1 : expPotential M defs.size st sub < f1 := by
        simp only [expPotential, expRank] at hf1 ⊢; omega
      have hsub2 : expPotential M defs.size st sub < f2 := by
        simp only [expPotential, expRank] at hf2 ⊢; omega
      obtain ⟨hne, heq⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env false sub st
        hcf hsubM hsub1 hsub2
      rw [← heq]
      rcases h1 : evalExpAux cfg order defs f1 env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at hne
      cases res with
      | val pv =>
        dsimp only
        cases chargeWork defs.size 1 st1 <;> simp
      | fuelExhausted => exact absurd rfl hne
      | _ => simp
    | tup a b =>
      simp only [evalExpAux]
      have hmax_ab := nat_max_spec (expRank a) (expRank b)
      have haM : expRank a + 1 ≤ M := by simp only [expRank] at heM; omega
      have hbM : expRank b + 1 ≤ M := by simp only [expRank] at heM; omega
      cases order with
      | leftToRight =>
        have ha1 : expPotential M defs.size st a < f1 := by
          simp only [expPotential, expRank] at hf1 ⊢; omega
        have ha2 : expPotential M defs.size st a < f2 := by
          simp only [expPotential, expRank] at hf2 ⊢; omega
        obtain ⟨hnea, heqa⟩ := evalExpAux_fuel_irrel cfg .leftToRight defs M hM2 hDefs
          f1 f2 env false a st hcf haM ha1 ha2
        have hstep_a := evalExpAux_stateStep cfg .leftToRight defs f1 env false a st
        rw [← heqa]
        rcases ha : evalExpAux cfg .leftToRight defs f1 env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at hnea hstep_a
        cases ra with
        | val pva =>
          dsimp only
          obtain ⟨hcf1, hbase1⟩ := pot_mono_step (M := M) hstep_a hcf
          have hb1 : expPotential M defs.size st1 b < f1 := by
            simp only [expPotential, expRank] at hf1 ⊢; omega
          have hb2 : expPotential M defs.size st1 b < f2 := by
            simp only [expPotential, expRank] at hf2 ⊢; omega
          obtain ⟨hneb, heqb⟩ := evalExpAux_fuel_irrel cfg .leftToRight defs M hM2 hDefs
            f1 f2 env1 false b st1 hcf1 hbM hb1 hb2
          rw [← heqb]
          rcases hb : evalExpAux cfg .leftToRight defs f1 env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at hneb
          cases rb with
          | val pvb => dsimp only; cases chargeWork defs.size 1 st2 <;> simp
          | fuelExhausted => exact absurd rfl hneb
          | _ => simp
        | fuelExhausted => exact absurd rfl hnea
        | _ => simp
      | rightToLeft =>
        have hb1 : expPotential M defs.size st b < f1 := by
          simp only [expPotential, expRank] at hf1 ⊢; omega
        have hb2 : expPotential M defs.size st b < f2 := by
          simp only [expPotential, expRank] at hf2 ⊢; omega
        obtain ⟨hneb, heqb⟩ := evalExpAux_fuel_irrel cfg .rightToLeft defs M hM2 hDefs
          f1 f2 env false b st hcf hbM hb1 hb2
        have hstep_b := evalExpAux_stateStep cfg .rightToLeft defs f1 env false b st
        rw [← heqb]
        rcases hb : evalExpAux cfg .rightToLeft defs f1 env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at hneb hstep_b
        cases rb with
        | val pvb =>
          dsimp only
          obtain ⟨hcf1, hbase1⟩ := pot_mono_step (M := M) hstep_b hcf
          have ha1 : expPotential M defs.size st1 a < f1 := by
            simp only [expPotential, expRank] at hf1 ⊢; omega
          have ha2 : expPotential M defs.size st1 a < f2 := by
            simp only [expPotential, expRank] at hf2 ⊢; omega
          obtain ⟨hnea, heqa⟩ := evalExpAux_fuel_irrel cfg .rightToLeft defs M hM2 hDefs
            f1 f2 env1 false a st1 hcf1 haM ha1 ha2
          rw [← heqa]
          rcases ha : evalExpAux cfg .rightToLeft defs f1 env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at hnea
          cases ra with
          | val pva => dsimp only; cases chargeWork defs.size 1 st2 <;> simp
          | fuelExhausted => exact absurd rfl hnea
          | _ => simp
        | fuelExhausted => exact absurd rfl hneb
        | _ => simp
    | opr op a b =>
      simp only [evalExpAux]
      have hmax_ab := nat_max_spec (expRank a) (expRank b)
      have haM : expRank a + 1 ≤ M := by simp only [expRank] at heM; omega
      have hbM : expRank b + 1 ≤ M := by simp only [expRank] at heM; omega
      cases order with
      | leftToRight =>
        have ha1 : expPotential M defs.size st a < f1 := by
          simp only [expPotential, expRank] at hf1 ⊢; omega
        have ha2 : expPotential M defs.size st a < f2 := by
          simp only [expPotential, expRank] at hf2 ⊢; omega
        obtain ⟨hnea, heqa⟩ := evalExpAux_fuel_irrel cfg .leftToRight defs M hM2 hDefs
          f1 f2 env false a st hcf haM ha1 ha2
        have hstep_a := evalExpAux_stateStep cfg .leftToRight defs f1 env false a st
        rw [← heqa]
        rcases ha : evalExpAux cfg .leftToRight defs f1 env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at hnea hstep_a
        cases ra with
        | val pva =>
          dsimp only
          obtain ⟨hcf1, hbase1⟩ := pot_mono_step (M := M) hstep_a hcf
          have hb1 : expPotential M defs.size st1 b < f1 := by
            simp only [expPotential, expRank] at hf1 ⊢; omega
          have hb2 : expPotential M defs.size st1 b < f2 := by
            simp only [expPotential, expRank] at hf2 ⊢; omega
          obtain ⟨hneb, heqb⟩ := evalExpAux_fuel_irrel cfg .leftToRight defs M hM2 hDefs
            f1 f2 env1 false b st1 hcf1 hbM hb1 hb2
          rw [← heqb]
          rcases hb : evalExpAux cfg .leftToRight defs f1 env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at hneb
          cases rb with
          | val pvb =>
            dsimp only
            cases chargeWork defs.size 1 st2 with
            | none => simp
            | some st3 => dsimp only; cases pva <;> cases pvb <;> simp
          | fuelExhausted => exact absurd rfl hneb
          | _ => simp
        | fuelExhausted => exact absurd rfl hnea
        | _ => simp
      | rightToLeft =>
        have hb1 : expPotential M defs.size st b < f1 := by
          simp only [expPotential, expRank] at hf1 ⊢; omega
        have hb2 : expPotential M defs.size st b < f2 := by
          simp only [expPotential, expRank] at hf2 ⊢; omega
        obtain ⟨hneb, heqb⟩ := evalExpAux_fuel_irrel cfg .rightToLeft defs M hM2 hDefs
          f1 f2 env false b st hcf hbM hb1 hb2
        have hstep_b := evalExpAux_stateStep cfg .rightToLeft defs f1 env false b st
        rw [← heqb]
        rcases hb : evalExpAux cfg .rightToLeft defs f1 env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at hneb hstep_b
        cases rb with
        | val pvb =>
          dsimp only
          obtain ⟨hcf1, hbase1⟩ := pot_mono_step (M := M) hstep_b hcf
          have ha1 : expPotential M defs.size st1 a < f1 := by
            simp only [expPotential, expRank] at hf1 ⊢; omega
          have ha2 : expPotential M defs.size st1 a < f2 := by
            simp only [expPotential, expRank] at hf2 ⊢; omega
          obtain ⟨hnea, heqa⟩ := evalExpAux_fuel_irrel cfg .rightToLeft defs M hM2 hDefs
            f1 f2 env1 false a st1 hcf1 haM ha1 ha2
          rw [← heqa]
          rcases ha : evalExpAux cfg .rightToLeft defs f1 env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at hnea
          cases ra with
          | val pva =>
            dsimp only
            cases chargeWork defs.size 1 st2 with
            | none => simp
            | some st3 => dsimp only; cases pva <;> cases pvb <;> simp
          | fuelExhausted => exact absurd rfl hnea
          | _ => simp
        | fuelExhausted => exact absurd rfl hneb
        | _ => simp
    | call f arg =>
      simp only [evalExpAux]
      have haM : expRank arg + 1 ≤ M := by simp [expRank] at heM; omega
      have hpos_arg := expRank_pos arg
      have ha1 : expPotential M defs.size st arg < f1 := by
        simp only [expPotential, expRank] at hf1 ⊢; omega
      have ha2 : expPotential M defs.size st arg < f2 := by
        simp only [expPotential, expRank] at hf2 ⊢; omega
      obtain ⟨hnea, heqa⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefs
        f1 f2 env false arg st hcf haM ha1 ha2
      have hstep_a := evalExpAux_stateStep cfg order defs f1 env false arg st
      rw [← heqa]
      rcases ha : evalExpAux cfg order defs f1 env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at hnea hstep_a
      cases rarg with
      | val pv =>
        dsimp only
        obtain ⟨hcf1, hbase1⟩ := pot_mono_step (M := M) hstep_a hcf
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcw : chargeWork defs.size 1 st1 with
          | none => simp
          | some st2 =>
            dsimp only
            obtain ⟨hs2, hw2, hcf2_eq⟩ := chargeWork_step hcw
            cases hdf : defs[f]? with
            | none => simp
            | some df =>
              dsimp only
              cases df.arg.isSome
              · simp
              · simp only [↓reduceIte]
                have hdf_mem : df ∈ defs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdf)
                have hdfM := hDefs df hdf_mem
                let stCall := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have hcf_call : stCall.constFuel ≤ defs.size := by simp [stCall, hcf2_eq (by decide)]
                have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st1) (st' := stCall) (r := 1)
                  (by simp [stCall]; omega) hcf_call (by omega)
                have hfn1 : fnPotential M defs.size stCall [pv] df.tree < f1 := by
                  simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                  simp only [expPotential, expRank] at hf1
                  omega
                have hfn2 : fnPotential M defs.size stCall [pv] df.tree < f2 := by
                  simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                  simp only [expPotential, expRank] at hf2
                  omega
                obtain ⟨hnef, heqf⟩ := evalFnAux_fuel_irrel cfg order defs M hM2 hDefs
                  f1 f2 [] [pv] df.tree stCall hcf_call hdfM hfn1 hfn2
                rw [← heqf]
                rcases hf : evalFnAux cfg order defs f1 [] [pv] df.tree stCall with ⟨rf, st3⟩
                simp only [hf] at hnef
                exact ⟨hnef, rfl⟩
        · simp only [↓reduceIte]
          cases hdf : defs[f]? with
          | none => simp
          | some df =>
            dsimp only
            cases df.arg.isSome
            · simp
            · simp only [↓reduceIte]
              have hdf_mem : df ∈ defs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdf)
              have hdfM := hDefs df hdf_mem
              have hfn1 : fnPotential M defs.size st1 [pv] df.tree < f1 := by
                simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                simp only [expPotential, expRank] at hf1
                omega
              have hfn2 : fnPotential M defs.size st1 [pv] df.tree < f2 := by
                simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                simp only [expPotential, expRank] at hf2
                omega
              obtain ⟨hnef, heqf⟩ := evalFnAux_fuel_irrel cfg order defs M hM2 hDefs
                f1 f2 [] [pv] df.tree st1 hcf1 hdfM hfn1 hfn2
              rw [← heqf]
              rcases hf : evalFnAux cfg order defs f1 [] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf] at hnef
              exact ⟨hnef, rfl⟩
      | fuelExhausted => exact absurd rfl hnea
      | _ => simp
    | const c =>
      simp only [evalExpAux]
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcw : chargeWork defs.size 1 st with
        | none => simp
        | some st1 =>
          dsimp only
          obtain ⟨_, hw1, hcf1_eq⟩ := chargeWork_step hcw
          cases hdc : defs[c]? with
          | none => simp
          | some dc =>
            dsimp only
            have hdc_mem : dc ∈ defs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdc)
            have hdcM := hDefs dc hdc_mem
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => simp
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                have hecM : expRank ec + 1 ≤ M := by simp [fnRank] at hdcM; omega
                let stCall := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have hcf_call : stCall.constFuel ≤ defs.size := by simp [stCall, hcf1_eq (by decide)]
                have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st) (st' := stCall)
                  (r := expRank ec) (by simp [stCall]; omega) hcf_call (by omega)
                have hec1 : expPotential M defs.size stCall ec < f1 := by
                  simp only [expPotential, expRank] at hf1 ⊢; omega
                have hec2 : expPotential M defs.size stCall ec < f2 := by
                  simp only [expPotential, expRank] at hf2 ⊢; omega
                obtain ⟨hnee, heqe⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefs
                  f1 f2 [] true ec stCall hcf_call hecM hec1 hec2
                rw [← heqe]
                rcases he : evalExpAux cfg order defs f1 [] true ec stCall with ⟨rc, _, st2⟩
                simp only [he] at hnee
                exact ⟨hnee, rfl⟩
              | _ => simp
      · simp only [↓reduceIte]
        cases hcf0 : st.constFuel == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hpos_cf : 0 < st.constFuel := by
            have := beq_eq_false_iff_ne.mp hcf0; omega
          cases hdc : defs[c]? with
          | none => simp
          | some dc =>
            dsimp only
            have hdc_mem : dc ∈ defs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hdc)
            have hdcM := hDefs dc hdc_mem
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => simp
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                have hecM : expRank ec + 1 ≤ M := by simp [fnRank] at hdcM; omega
                let st1 := { st with constFuel := st.constFuel - 1 }
                have hcf1 : st1.constFuel ≤ defs.size := by simp [st1]; omega
                have hdrop := pot_drop_cf (M := M) (D := defs.size) hpos_cf (r := expRank ec) (by omega)
                have hec1 : expPotential M defs.size st1 ec < f1 := by
                  simp only [expPotential, expRank, st1] at hf1 ⊢; omega
                have hec2 : expPotential M defs.size st1 ec < f2 := by
                  simp only [expPotential, expRank, st1] at hf2 ⊢; omega
                obtain ⟨hnee, heqe⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefs
                  f1 f2 [] true ec st1 hcf1 hecM hec1 hec2
                rw [← heqe]
                rcases he : evalExpAux cfg order defs f1 [] true ec st1 with ⟨rc, _, st2⟩
                simp only [he] at hnee
                exact ⟨hnee, rfl⟩
              | _ => simp
        · simp

theorem evalFnAux_fuel_irrel (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (M : Nat)
    (hM2 : 2 ≤ M) (hDefs : ∀ d ∈ defs.toList, fnRank d.tree + 1 ≤ M) :
    ∀ (fuel1 fuel2 : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      st.constFuel ≤ defs.size →
      fnRank fn + 1 ≤ M →
      fnPotential M defs.size st todo fn < fuel1 →
      fnPotential M defs.size st todo fn < fuel2 →
      (evalFnAux cfg order defs fuel1 env todo fn st).1 ≠ .fuelExhausted ∧
        evalFnAux cfg order defs fuel1 env todo fn st =
          evalFnAux cfg order defs fuel2 env todo fn st
  | 0, _, _, _, _, _, _, _, hf1, _ => absurd hf1 (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, hf2 => absurd hf2 (Nat.not_lt_zero _)
  | f1 + 1, f2 + 1, env, todo, fn, st, hcf, hfnM, hf1, hf2 => by
    cases fn with
    | body e =>
      simp only [evalFnAux]
      cases todo with
      | nil =>
        dsimp only
        have heM : expRank e + 1 ≤ M := by simp [fnRank] at hfnM; omega
        have he1 : expPotential M defs.size st e < f1 := by
          simp only [fnPotential, List.isEmpty_nil, ↓reduceIte, fnRank, expPotential] at hf1 ⊢; omega
        have he2 : expPotential M defs.size st e < f2 := by
          simp only [fnPotential, List.isEmpty_nil, ↓reduceIte, fnRank, expPotential] at hf2 ⊢; omega
        obtain ⟨hnee, heqe⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefs
          f1 f2 env true e st hcf heM he1 he2
        rw [← heqe]
        rcases he : evalExpAux cfg order defs f1 env true e st with ⟨re, _, st1⟩
        simp only [he] at hnee
        exact ⟨hnee, rfl⟩
      | cons _ _ => simp
    | lam use body =>
      simp only [evalFnAux]
      cases todo with
      | nil => simp
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => simp
        | some st1 =>
          dsimp only
          obtain ⟨_, hw1, hcf1_eq⟩ := chargeWork_step hcw
          have hcf1 : st1.constFuel ≤ defs.size := by simp [hcf1_eq]
          have hbM : fnRank body + 1 ≤ M := by simp [fnRank] at hfnM; omega
          have hr_le : (if rest.isEmpty then fnRank body else 1) ≤ M := by split <;> omega
          have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st) (st' := st1)
            (r := if rest.isEmpty then fnRank body else 1) (by omega) hcf1 hr_le
          have hb1 : fnPotential M defs.size st1 rest body < f1 := by
            simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; omega
          have hb2 : fnPotential M defs.size st1 rest body < f2 := by
            simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf2 ⊢; omega
          exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 _ rest body st1 hcf1 hbM hb1 hb2
    | uni body =>
      simp only [evalFnAux]
      cases todo with
      | nil => simp
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => simp
        | some st1 =>
          dsimp only
          obtain ⟨_, hw1, hcf1_eq⟩ := chargeWork_step hcw
          have hcf1 : st1.constFuel ≤ defs.size := by simp [hcf1_eq]
          cases pv with
          | one =>
            have hbM : fnRank body + 1 ≤ M := by simp [fnRank] at hfnM; omega
            have hr_le : (if rest.isEmpty then fnRank body else 1) ≤ M := by split <;> omega
            have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st) (st' := st1)
              (r := if rest.isEmpty then fnRank body else 1) (by omega) hcf1 hr_le
            have hb1 : fnPotential M defs.size st1 rest body < f1 := by
              simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; omega
            have hb2 : fnPotential M defs.size st1 rest body < f2 := by
              simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf2 ⊢; omega
            exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefs f1 f2 env rest body st1 hcf1 hbM hb1 hb2
          | _ => simp
    | get body =>
      simp only [evalFnAux]
      cases todo with
      | nil => simp
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => simp
        | some st1 =>
          dsimp only
          obtain ⟨_, hw1, hcf1_eq⟩ := chargeWork_step hcw
          have hcf1 : st1.constFuel ≤ defs.size := by simp [hcf1_eq]
          cases pv with
          | tup orig a b =>
            dsimp only
            cases hcc : chargeCellRead cfg defs.size orig st1 with
            | none => simp
            | some st2 =>
              dsimp only
              have hs2 := chargeCellRead_step hcc
              have hcf2 : st2.constFuel ≤ defs.size := by
                have := hs2.cf_bound; have := nat_max_spec st1.constFuel defs.size; omega
              have hw2 : st2.workLeft + 1 ≤ st.workLeft := by have := hs2.work_le; omega
              have hbM : fnRank body + 1 ≤ M := by simp [fnRank] at hfnM; omega
              have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st) (st' := st2)
                (r := 1) hw2 hcf2 (by omega)
              have hb1 : fnPotential M defs.size st2 (a :: b :: rest) body < f1 := by
                simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; omega
              have hb2 : fnPotential M defs.size st2 (a :: b :: rest) body < f2 := by
                simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf2 ⊢; omega
              exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefs
                f1 f2 env (a :: b :: rest) body st2 hcf2 hbM hb1 hb2
          | _ => simp
    | mat l r =>
      simp only [evalFnAux]
      cases todo with
      | nil => simp
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => simp
        | some st1 =>
          dsimp only
          obtain ⟨_, hw1, hcf1_eq⟩ := chargeWork_step hcw
          have hcf1 : st1.constFuel ≤ defs.size := by simp [hcf1_eq]
          cases pv with
          | inj orig side inner =>
            dsimp only
            cases harm : (if side then r else l) with
            | none => simp
            | some armFn =>
              dsimp only
              have harmM : fnRank armFn + 1 ≤ M := by
                cases side <;> simp only [↓reduceIte, Bool.false_eq_true] at harm <;> subst harm
                · cases r with
                  | none =>
                    simp only [fnRank] at hfnM
                    have := nat_max_spec (fnRank armFn) 0; omega
                  | some fr =>
                    simp only [fnRank] at hfnM
                    have := nat_max_spec (fnRank armFn) (fnRank fr); omega
                · cases l with
                  | none =>
                    simp only [fnRank] at hfnM
                    have := nat_max_spec 0 (fnRank armFn); omega
                  | some fl =>
                    simp only [fnRank] at hfnM
                    have := nat_max_spec (fnRank fl) (fnRank armFn); omega
              cases startsWithErase armFn || !(injHasCell inner)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hcc : chargeCellRead cfg defs.size orig st1 with
                | none => simp
                | some st2 =>
                  dsimp only
                  have hs2 := chargeCellRead_step hcc
                  have hcf2 : st2.constFuel ≤ defs.size := by
                    have := hs2.cf_bound; have := nat_max_spec st1.constFuel defs.size; omega
                  have hw2 : st2.workLeft + 1 ≤ st.workLeft := by have := hs2.work_le; omega
                  have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st) (st' := st2)
                    (r := 1) hw2 hcf2 (by omega)
                  have hb1 : fnPotential M defs.size st2 (inner :: rest) armFn < f1 := by
                    simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; omega
                  have hb2 : fnPotential M defs.size st2 (inner :: rest) armFn < f2 := by
                    simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf2 ⊢; omega
                  exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefs
                    f1 f2 env (inner :: rest) armFn st2 hcf2 harmM hb1 hb2
              · simp only [↓reduceIte]
                have hdrop := pot_drop_work (M := M) (D := defs.size) (st := st) (st' := st1)
                  (r := 1) (by omega) hcf1 (by omega)
                have hb1 : fnPotential M defs.size st1 (inner :: rest) armFn < f1 := by
                  simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢; omega
                have hb2 : fnPotential M defs.size st1 (inner :: rest) armFn < f2 := by
                  simp only [fnPotential, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hf2 ⊢; omega
                exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefs
                  f1 f2 env (inner :: rest) armFn st1 hcf1 harmM hb1 hb2
          | _ => simp

end

/-! ## Section 1: Unconditional Stack & Space Bounds from Work (Kindelia Gap 2) -/

/-- Exact step-level stack and cell accounting invariant (holds for ALL programs, typed or untyped). -/
structure ResourceBound (st st' : EvalState) : Prop where
  work_le : st'.workLeft ≤ st.workLeft
  cold_le : st'.coldLeft ≤ st.coldLeft
  depth_eq : st'.stackDepth = st.stackDepth
  peak_ge : st.peakStack ≤ st'.peakStack
  peak_bound : st'.peakStack ≤ Nat.max st.peakStack (st.stackDepth + (st.workLeft - st'.workLeft))
  born_ge : st.cellsBorn ≤ st'.cellsBorn
  born_bound : st'.cellsBorn - st.cellsBorn ≤ st.workLeft - st'.workLeft

private theorem ResourceBound.refl (st : EvalState) : ResourceBound st st :=
  ⟨Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _, Nat.le_refl _, by omega⟩

private theorem ResourceBound.of_same {st st' : EvalState}
    (hw : st'.workLeft = st.workLeft) (hc : st'.coldLeft = st.coldLeft)
    (hd : st'.stackDepth = st.stackDepth) (hp : st'.peakStack = st.peakStack)
    (hb : st'.cellsBorn = st.cellsBorn) : ResourceBound st st' :=
  ⟨by omega, by omega, hd, by omega, hp ▸ Nat.le_max_left _ _, by omega, by omega⟩

private theorem ResourceBound.trans {s1 s2 s3 : EvalState}
    (h12 : ResourceBound s1 s2) (h23 : ResourceBound s2 s3) : ResourceBound s1 s3 where
  work_le := Nat.le_trans h23.work_le h12.work_le
  cold_le := Nat.le_trans h23.cold_le h12.cold_le
  depth_eq := h23.depth_eq.trans h12.depth_eq
  peak_ge := Nat.le_trans h12.peak_ge h23.peak_ge
  peak_bound := by
    have p12 := h12.peak_bound; have p23 := h23.peak_bound
    have d12 := h12.depth_eq; have w12 := h12.work_le; have w23 := h23.work_le
    have := nat_max_spec s1.peakStack (s1.stackDepth + (s1.workLeft - s2.workLeft))
    have := nat_max_spec s2.peakStack (s2.stackDepth + (s2.workLeft - s3.workLeft))
    have := nat_max_spec s1.peakStack (s1.stackDepth + (s1.workLeft - s3.workLeft))
    omega
  born_ge := Nat.le_trans h12.born_ge h23.born_ge
  born_bound := by
    have b12 := h12.born_bound; have b23 := h23.born_bound
    have g12 := h12.born_ge; have g23 := h23.born_ge
    have w12 := h12.work_le; have w23 := h23.work_le
    omega

private theorem chargeWork_rb {D k : Nat} {st st' : EvalState}
    (h : chargeWork D k st = some st') : ResourceBound st st' ∧ st'.workLeft + k = st.workLeft := by
  unfold chargeWork at h
  split at h
  · injection h with hst; subst hst
    exact ⟨⟨Nat.sub_le _ _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _,
            Nat.le_refl _, by dsimp only; omega⟩, by dsimp only; omega⟩
  · nomatch h

private theorem charge1_birth_rb {D : Nat} {st st1 : EvalState}
    (hcw : chargeWork D 1 st = some st1) :
    ResourceBound st { st1 with cellsBorn := st1.cellsBorn + 1 } := by
  unfold chargeWork at hcw
  split at hcw
  · injection hcw with hst; subst hst
    exact ⟨Nat.sub_le _ _, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_max_left _ _,
           by dsimp only; omega, by dsimp only; omega⟩
  · nomatch hcw

private theorem framed_call_rb {D : Nat} {st st1 st2 : EvalState}
    (hcw : chargeWork D 1 st = some st1)
    (hbody : ResourceBound
      { st1 with stackDepth := st1.stackDepth + 1
                 peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) } st2) :
    ResourceBound st { st2 with stackDepth := st1.stackDepth } := by
  unfold chargeWork at hcw
  split at hcw
  · injection hcw with hst; subst hst
    have hw := hbody.work_le
    have hc := hbody.cold_le
    have hpg := hbody.peak_ge
    have hpb := hbody.peak_bound
    have hbg := hbody.born_ge
    have hbb := hbody.born_bound
    dsimp only at hw hc hpg hpb hbg hbb
    have hm1 := nat_max_spec st.peakStack (st.stackDepth + 1)
    have hm2 := nat_max_spec (Nat.max st.peakStack (st.stackDepth + 1))
      (st.stackDepth + 1 + (st.workLeft - 1 - st2.workLeft))
    have hm3 := nat_max_spec st.peakStack (st.stackDepth + (st.workLeft - st2.workLeft))
    refine ⟨by dsimp only; omega, hc, rfl, ?_, ?_, hbg, ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
  · nomatch hcw

private theorem chargeCellRead_rb {cfg : FarConfig} {D : Nat} {orig : State.Origin}
    {st st' : EvalState} (h : chargeCellRead cfg D orig st = some st') : ResourceBound st st' := by
  cases orig with
  | kept => exact (chargeWork_rb h).1
  | fresh cid =>
    unfold chargeCellRead at h
    dsimp only at h
    rw [readFreshCell_eq] at h
    split at h
    · injection h with hst; subst hst; exact ResourceBound.refl st
    · split at h
      · injection h with hst; subst hst; exact ResourceBound.refl st
      · split at h
        · injection h with hst; subst hst
          exact ⟨Nat.le_refl _, Nat.sub_le _ _, rfl, Nat.le_refl _, Nat.le_max_left _ _,
                 Nat.le_refl _, by dsimp only; omega⟩
        · nomatch h

mutual

theorem evalExpAux_resourceBound (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      ResourceBound st (evalExpAux cfg order defs fuel env isTail e st).2.2
  | 0, _, _, _, st => ResourceBound.refl st
  | fuel + 1, env, isTail, e, st => by
    cases e with
    | one => exact ResourceBound.refl st
    | num n =>
      simp only [evalExpAux]
      cases hcw : chargeWork defs.size 1 st with
      | none => exact ResourceBound.refl st
      | some st' => exact (chargeWork_rb hcw).1
    | var i =>
      simp only [evalExpAux]
      cases env[i]? with
      | none => exact ResourceBound.refl st
      | some entry =>
        dsimp only
        cases entry.use with
        | never => exact ResourceBound.refl st
        | once => cases entry.used <;> exact ResourceBound.refl st
        | many =>
          cases entry.used
          · exact ResourceBound.refl st
          · dsimp only
            cases hcw : chargeWork defs.size 1 st with
            | none => exact ResourceBound.refl st
            | some st' => exact (chargeWork_rb hcw).1
    | inj side sub =>
      simp only [evalExpAux]
      have ih := evalExpAux_resourceBound cfg order defs fuel env false sub st
      rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at ih
      cases res with
      | val pv =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st1 with
        | none => exact ih
        | some st2 =>
          dsimp only
          unfold allocInj
          cases injHasCell pv
          · exact ih.trans (chargeWork_rb hcw).1
          · exact ih.trans (charge1_birth_rb hcw)
      | _ => exact ih
    | tup a b =>
      simp only [evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpAux_resourceBound cfg .leftToRight defs fuel env false a st
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha
        cases ra with
        | val pva =>
          dsimp only
          have ihb := evalExpAux_resourceBound cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb
          have hab := iha.trans ihb
          cases rb with
          | val pvb =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hab
            | some st3 =>
              dsimp only
              unfold allocTup
              exact hab.trans (charge1_birth_rb hcw)
          | _ => exact hab
        | _ => exact iha
      | rightToLeft =>
        have ihb := evalExpAux_resourceBound cfg .rightToLeft defs fuel env false b st
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb
        cases rb with
        | val pvb =>
          dsimp only
          have iha := evalExpAux_resourceBound cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha
          have hba := ihb.trans iha
          cases ra with
          | val pva =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hba
            | some st3 =>
              dsimp only
              unfold allocTup
              exact hba.trans (charge1_birth_rb hcw)
          | _ => exact hba
        | _ => exact ihb
    | opr op a b =>
      simp only [evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpAux_resourceBound cfg .leftToRight defs fuel env false a st
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha
        cases ra with
        | val pva =>
          dsimp only
          have ihb := evalExpAux_resourceBound cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb
          have hab := iha.trans ihb
          cases rb with
          | val pvb =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hab
            | some st3 =>
              have h3 := hab.trans (chargeWork_rb hcw).1
              cases pva <;> cases pvb <;> exact h3
          | _ => exact hab
        | _ => exact iha
      | rightToLeft =>
        have ihb := evalExpAux_resourceBound cfg .rightToLeft defs fuel env false b st
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb
        cases rb with
        | val pvb =>
          dsimp only
          have iha := evalExpAux_resourceBound cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha
          have hba := ihb.trans iha
          cases ra with
          | val pva =>
            dsimp only
            cases hcw : chargeWork defs.size 1 st2 with
            | none => exact hba
            | some st3 =>
              have h3 := hba.trans (chargeWork_rb hcw).1
              cases pva <;> cases pvb <;> exact h3
          | _ => exact hba
        | _ => exact ihb
    | call f arg =>
      simp only [evalExpAux]
      have iha := evalExpAux_resourceBound cfg order defs fuel env false arg st
      rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at iha
      cases rarg with
      | val pv =>
        dsimp only
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hcw : chargeWork defs.size 1 st1 with
          | none => exact iha
          | some st2 =>
            have h12 := iha.trans (chargeWork_rb hcw).1
            cases defs[f]? with
            | none => exact h12
            | some df =>
              dsimp only
              cases df.arg.isSome
              · exact h12
              · simp only [↓reduceIte]
                let stCall := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have ihf := evalFnAux_resourceBound cfg order defs fuel [] [pv] df.tree stCall
                rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree stCall with ⟨rf, st3⟩
                simp only [hf] at ihf
                dsimp only
                exact iha.trans (framed_call_rb hcw ihf)
        · simp only [↓reduceIte]
          cases defs[f]? with
          | none => exact iha
          | some df =>
            dsimp only
            cases df.arg.isSome
            · exact iha
            · simp only [↓reduceIte]
              have ihf := evalFnAux_resourceBound cfg order defs fuel [] [pv] df.tree st1
              rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf] at ihf
              exact iha.trans ihf
      | _ => exact iha
    | const c =>
      simp only [evalExpAux]
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ResourceBound.refl st
        | some st1 =>
          have hr1 := (chargeWork_rb hcw).1
          cases defs[c]? with
          | none => exact hr1
          | some dc =>
            dsimp only
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => exact hr1
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let stCall := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have ihe := evalExpAux_resourceBound cfg order defs fuel [] true ec stCall
                rcases he : evalExpAux cfg order defs fuel [] true ec stCall with ⟨rc, _, st2⟩
                simp only [he] at ihe
                dsimp only
                exact framed_call_rb hcw ihe
              | _ => exact hr1
      · simp only [↓reduceIte]
        cases st.constFuel == 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases defs[c]? with
          | none => exact ResourceBound.refl st
          | some dc =>
            dsimp only
            rcases dc with ⟨arg, ret, tree⟩
            cases arg with
            | some _ => exact ResourceBound.refl st
            | none =>
              cases tree with
              | body ec =>
                dsimp only
                let st1 := { st with constFuel := st.constFuel - 1 }
                have hr1 : ResourceBound st st1 := ResourceBound.of_same rfl rfl rfl rfl rfl
                have ihe := evalExpAux_resourceBound cfg order defs fuel [] true ec st1
                rcases he : evalExpAux cfg order defs fuel [] true ec st1 with ⟨rc, _, st2⟩
                simp only [he] at ihe
                exact hr1.trans ihe
              | _ => exact ResourceBound.refl st
        · exact ResourceBound.refl st

theorem evalFnAux_resourceBound (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn) (st : EvalState),
      ResourceBound st (evalFnAux cfg order defs fuel env todo fn st).2
  | 0, _, _, _, st => ResourceBound.refl st
  | fuel + 1, env, todo, fn, st => by
    cases fn with
    | body e =>
      simp only [evalFnAux]
      cases todo with
      | nil =>
        dsimp only
        have ihe := evalExpAux_resourceBound cfg order defs fuel env true e st
        rcases he : evalExpAux cfg order defs fuel env true e st with ⟨re, _, st1⟩
        simp only [he] at ihe; exact ihe
      | cons _ _ => exact ResourceBound.refl st
    | lam use body =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact ResourceBound.refl st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ResourceBound.refl st
        | some st1 =>
          exact (chargeWork_rb hcw).1.trans
            (evalFnAux_resourceBound cfg order defs fuel _ rest body st1)
    | uni body =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact ResourceBound.refl st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ResourceBound.refl st
        | some st1 =>
          have hr1 := (chargeWork_rb hcw).1
          cases pv with
          | one => exact hr1.trans (evalFnAux_resourceBound cfg order defs fuel env rest body st1)
          | _ => exact hr1
    | get body =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact ResourceBound.refl st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ResourceBound.refl st
        | some st1 =>
          have hr1 := (chargeWork_rb hcw).1
          cases pv with
          | tup orig a b =>
            dsimp only
            cases hcc : chargeCellRead cfg defs.size orig st1 with
            | none => exact hr1
            | some st2 =>
              exact (hr1.trans (chargeCellRead_rb hcc)).trans
                (evalFnAux_resourceBound cfg order defs fuel env (a :: b :: rest) body st2)
          | _ => exact hr1
    | mat l r =>
      simp only [evalFnAux]
      cases todo with
      | nil => exact ResourceBound.refl st
      | cons pv rest =>
        dsimp only
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ResourceBound.refl st
        | some st1 =>
          have hr1 := (chargeWork_rb hcw).1
          cases pv with
          | inj orig side inner =>
            dsimp only
            cases (if side then r else l) with
            | none => exact hr1
            | some armFn =>
              dsimp only
              cases startsWithErase armFn || !(injHasCell inner)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hcc : chargeCellRead cfg defs.size orig st1 with
                | none => exact hr1
                | some st2 =>
                  exact (hr1.trans (chargeCellRead_rb hcc)).trans
                    (evalFnAux_resourceBound cfg order defs fuel env (inner :: rest) armFn st2)
              · exact hr1.trans (evalFnAux_resourceBound cfg order defs fuel env (inner :: rest) armFn st1)
          | _ => exact hr1

end

/-- **Unconditional Stack & Cell Space Bounds from Work (`evalDefWith` form)**:
Universally across all NanoBend programs (recursive or non-recursive, typed or untyped),
whenever `evalDefWith` returns `.done v' left`, `left ≤ w`, `peakStack ≤ w - left + 1`, and
`cellsBorn ≤ w - left`. -/
theorem evalDefWith_stack_and_cells_bounded (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat) {v' : Val} {left : Nat}
    (hdone : (evalDefWith cfg order defs d arg? w).outcome = .done v' left) :
    left ≤ w ∧
      (evalDefWith cfg order defs d arg? w).peakStack ≤ w - left + 1 ∧
      (evalDefWith cfg order defs d arg? w).cellsBorn ≤ w - left := by
  have finish : ∀ {raw : RawOutcome} {stF : EvalState},
      ResourceBound (EvalState.init defs.size w) stF →
      (raw.toStepOutcome stF).1 = .done v' left →
      left ≤ w ∧ stF.peakStack ≤ w - left + 1 ∧ stF.cellsBorn ≤ w - left := by
    intro raw stF hrb hd
    cases raw <;> simp [RawOutcome.toStepOutcome] at hd
    obtain ⟨_, hleft_eq⟩ := hd
    subst hleft_eq
    have hw := hrb.work_le
    have hc := hrb.cold_le
    have hp := hrb.peak_bound
    have hb := hrb.born_bound
    dsimp only [EvalState.init, EvalState.remWork] at hw hc hp hb ⊢
    have hmin := nat_min_spec stF.workLeft stF.coldLeft
    have hmax := nat_max_spec 1 (1 + (w - stF.workLeft))
    omega
  unfold evalDefWith at hdone ⊢
  cases harg : d.arg <;> cases arg?
  · cases htree : d.tree
    all_goals simp only [harg, htree] at hdone ⊢
    all_goals try exact finish (ResourceBound.refl _) hdone
    rename_i e
    have hrb := evalExpAux_resourceBound cfg order defs (initialFuel defs (.body e) w) [] true e
      (EvalState.init defs.size w)
    rcases hrun : evalExpAux cfg order defs (initialFuel defs (.body e) w) [] true e
      (EvalState.init defs.size w) with ⟨raw, _, stF⟩
    rw [hrun] at hrb hdone
    exact finish hrb hdone
  · simp only [harg] at hdone ⊢; exact finish (ResourceBound.refl _) hdone
  · simp only [harg] at hdone ⊢; exact finish (ResourceBound.refl _) hdone
  · rename_i _ pv
    simp only [harg] at hdone ⊢
    have hrb := evalFnAux_resourceBound cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.init defs.size w)
    rcases hrun : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.init defs.size w) with ⟨raw, stF⟩
    rw [hrun] at hrb hdone
    exact finish hrb hdone

/-- **Crown Jewel #3 (`stack_and_cells_bounded_by_work`)**:
Universal stack and fresh-cell bound from work for all NanoBend definitions (recursive included),
closing Kindelia Gap 2 by unconditional theorem. -/
theorem stack_and_cells_bounded_by_work (defs : Array Def) (d : Def) (v : Val) (w : Nat)
    {v' : Val} {left : Nat} (hdone : (eval defs d v w).outcome = .done v' left) :
    left ≤ w ∧
      (eval defs d v w).peakStack ≤ w - left + 1 ∧
      (eval defs d v w).cellsBorn ≤ w - left :=
  evalDefWith_stack_and_cells_bounded FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w hdone

/-- **Outcome-Unconditional Space Bounds (`evalDefWith_always_spaceBounded`)**:
Across ALL four evaluation outcomes (`.done`, `.noArm`, `.outOfWork`, and `.typeErr`), peak call-stack
depth never exceeds `w + 1` and fresh heap cells allocated never exceed `w`. -/
theorem evalDefWith_always_spaceBounded (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat) :
    (evalDefWith cfg order defs d arg? w).peakStack ≤ w + 1 ∧
      (evalDefWith cfg order defs d arg? w).cellsBorn ≤ w := by
  have finish : ∀ {stF : EvalState},
      ResourceBound (EvalState.init defs.size w) stF →
      stF.peakStack ≤ w + 1 ∧ stF.cellsBorn ≤ w := by
    intro stF hrb
    have hw := hrb.work_le
    have hp := hrb.peak_bound
    have hb := hrb.born_bound
    dsimp only [EvalState.init] at hw hp hb
    have hmax := nat_max_spec 1 (1 + (w - stF.workLeft))
    omega
  unfold evalDefWith
  cases d.arg <;> cases arg?
  · cases d.tree
    all_goals dsimp only
    all_goals try exact finish (ResourceBound.refl _)
    rename_i e
    exact finish (evalExpAux_resourceBound cfg order defs (initialFuel defs (.body e) w) [] true e
      (EvalState.init defs.size w))
  · dsimp only; exact finish (ResourceBound.refl _)
  · dsimp only; exact finish (ResourceBound.refl _)
  · rename_i _ pv
    dsimp only
    exact finish (evalFnAux_resourceBound cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.init defs.size w))

theorem always_stack_and_cells_bounded_by_work (defs : Array Def) (d : Def) (v : Val) (w : Nat) :
    (eval defs d v w).peakStack ≤ w + 1 ∧ (eval defs d v w).cellsBorn ≤ w :=
  evalDefWith_always_spaceBounded FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w

/-! ## Section 2: Exact Cost Determinism (`oneCost`, `oneArm`, `oneTypeErr`) -/

/-- Agreement of all non-budget machine fields between two `EvalState`s. -/
structure SameCore (a b : EvalState) : Prop where
  cf : a.constFuel = b.constFuel
  sd : a.stackDepth = b.stackDepth
  ps : a.peakStack = b.peakStack
  cb : a.cellsBorn = b.cellsBorn
  hf : a.hotFifo = b.hotFifo
  cc : a.coldCharges = b.coldCharges

private theorem SameCore.refl (s : EvalState) : SameCore s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `stB` equals `stA` with `dw` more `workLeft` and `dc` more `coldLeft`. -/
def ShiftedBy (dw dc : Nat) (stA stB : EvalState) : Prop :=
  SameCore stA stB ∧ stB.workLeft = stA.workLeft + dw ∧ stB.coldLeft = stA.coldLeft + dc

private theorem chargeWork_upward {D k dw dc : Nat} {stA stB stA' : EvalState}
    (hsh : ShiftedBy dw dc stA stB) (hA : chargeWork D k stA = some stA') :
    ∃ stB', chargeWork D k stB = some stB' ∧ ShiftedBy dw dc stA' stB' := by
  obtain ⟨hc, hw, hcl⟩ := hsh
  unfold chargeWork at hA ⊢
  split at hA
  · rename_i hle
    injection hA with hA'
    subst hA'
    have hleB : k ≤ stB.workLeft := by omega
    simp only [hleB, ↓reduceIte]
    exact ⟨_, rfl, ⟨by simp [hc.cf], hc.sd, hc.ps, hc.cb, hc.hf, hc.cc⟩,
           by simp; omega, by simp; omega⟩
  · nomatch hA

private theorem chargeCellRead_upward {cfg : FarConfig} {D dw dc : Nat} {orig : State.Origin}
    {stA stB stA' : EvalState}
    (hsh : ShiftedBy dw dc stA stB) (hA : chargeCellRead cfg D orig stA = some stA') :
    ∃ stB', chargeCellRead cfg D orig stB = some stB' ∧ ShiftedBy dw dc stA' stB' := by
  cases orig with
  | kept => exact chargeWork_upward hsh hA
  | fresh cid =>
    obtain ⟨hc, hw, hcl⟩ := hsh
    unfold chargeCellRead at hA ⊢
    dsimp only at hA ⊢
    rw [readFreshCell_eq] at hA ⊢
    rw [← hc.cb, ← hc.hf]
    by_cases hwin : cid + cfg.window > stA.cellsBorn
    · simp only [hwin, ↓reduceIte] at hA ⊢
      injection hA with hA; subst hA; exact ⟨stB, rfl, ⟨hc, hw, hcl⟩⟩
    · simp only [hwin, ↓reduceIte] at hA ⊢
      cases hhot : stA.hotFifo.contains (freshPage cfg cid)
      · simp only [hhot, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        by_cases hcold : cfg.coldWork ≤ stA.coldLeft
        · simp only [hcold, ↓reduceIte] at hA
          injection hA with hA; subst hA
          have hcoldB : cfg.coldWork ≤ stB.coldLeft := by omega
          simp only [hcoldB, ↓reduceIte]
          exact ⟨_, rfl, ⟨hc.cf, hc.sd, hc.ps, rfl, rfl,
                 by dsimp only; rw [hc.cc]⟩, by dsimp only; omega, by dsimp only; omega⟩
        · simp only [hcold, ↓reduceIte] at hA; nomatch hA
      · simp only [hhot, ↓reduceIte] at hA ⊢
        injection hA with hA; subst hA; exact ⟨stB, rfl, ⟨hc, hw, hcl⟩⟩

private theorem chargeWork_trim {D k uW uC : Nat} {st st' stT : EvalState}
    (h : chargeWork D k st = some st')
    (huW : uW ≤ st'.workLeft) (huC : uC ≤ st'.coldLeft)
    (hT : ShiftedBy uW uC stT st) :
    ∃ stT', chargeWork D k stT = some stT' ∧ ShiftedBy uW uC stT' st' := by
  obtain ⟨hc, hw, hcl⟩ := hT
  unfold chargeWork at h ⊢
  split at h
  · rename_i hle
    injection h with hst'
    subst hst'
    simp only at huW huC
    have hleT : k ≤ stT.workLeft := by omega
    simp only [hleT, ↓reduceIte]
    exact ⟨_, rfl, ⟨by simp [hc.cf], hc.sd, hc.ps, hc.cb, hc.hf, hc.cc⟩,
           by simp; omega, by simp; omega⟩
  · nomatch h

private theorem chargeCellRead_trim {cfg : FarConfig} {D uW uC : Nat} {orig : State.Origin}
    {st st' stT : EvalState}
    (h : chargeCellRead cfg D orig st = some st')
    (huW : uW ≤ st'.workLeft) (huC : uC ≤ st'.coldLeft)
    (hT : ShiftedBy uW uC stT st) :
    ∃ stT', chargeCellRead cfg D orig stT = some stT' ∧ ShiftedBy uW uC stT' st' := by
  cases orig with
  | kept => exact chargeWork_trim h huW huC hT
  | fresh cid =>
    obtain ⟨hc, hw, hcl⟩ := hT
    unfold chargeCellRead at h ⊢
    dsimp only at h ⊢
    rw [readFreshCell_eq] at h ⊢
    rw [hc.cb, hc.hf]
    by_cases hwin : cid + cfg.window > st.cellsBorn
    · simp only [hwin, ↓reduceIte] at h ⊢
      injection h with h; subst h; exact ⟨stT, rfl, ⟨hc, hw, hcl⟩⟩
    · simp only [hwin, ↓reduceIte] at h ⊢
      cases hhot : st.hotFifo.contains (freshPage cfg cid)
      · simp only [hhot, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hcold : cfg.coldWork ≤ st.coldLeft
        · simp only [hcold, ↓reduceIte] at h
          injection h with h; subst h
          dsimp only at huC
          have hcoldT : cfg.coldWork ≤ stT.coldLeft := by omega
          simp only [hcoldT, ↓reduceIte]
          exact ⟨_, rfl, ⟨hc.cf, hc.sd, hc.ps, rfl, rfl,
                 by dsimp only; rw [hc.cc]⟩, by dsimp only; omega, by dsimp only; omega⟩
        · simp only [hcold, ↓reduceIte] at h; nomatch h
      · simp only [hhot, ↓reduceIte] at h ⊢
        injection h with h; subst h; exact ⟨stT, rfl, ⟨hc, hw, hcl⟩⟩

mutual

/-- Upward budget transfer: adding `(dw, dc)` to `(workLeft, coldLeft)` preserves every
non-`outOfWork` evaluation result and shifts remaining `(workLeft, coldLeft)` by `(dw, dc)`. -/
theorem evalExpAux_upward (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp)
      {dw dc : Nat} {stA stB : EvalState},
      ShiftedBy dw dc stA stB →
      (evalExpAux cfg order defs fuel env isTail e stA).1 ≠ .outOfWork →
      let (resA, envA, stA') := evalExpAux cfg order defs fuel env isTail e stA
      let (resB, envB, stB') := evalExpAux cfg order defs fuel env isTail e stB
      resB = resA ∧ envB = envA ∧ ShiftedBy dw dc stA' stB'
  | 0, _, _, _, _, _, _, _, hsh, _ => ⟨rfl, rfl, hsh⟩
  | fuel + 1, env, isTail, e, dw, dc, stA, stB, hsh, hno => by
    cases e with
    | one => exact ⟨rfl, rfl, hsh⟩
    | num n =>
      simp only [evalExpAux] at hno ⊢
      cases hcw : chargeWork defs.size 1 stA with
      | none => simp [hcw] at hno
      | some stA1 =>
        obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
        rw [hcwB]; exact ⟨rfl, rfl, hsh1⟩
    | var i =>
      simp only [evalExpAux] at hno ⊢
      cases henv_i : env[i]? with
      | none => exact ⟨rfl, rfl, hsh⟩
      | some entry =>
        simp only [henv_i] at hno ⊢
        cases huse : entry.use with
        | never => exact ⟨rfl, rfl, hsh⟩
        | once => cases entry.used <;> exact ⟨rfl, rfl, hsh⟩
        | many =>
          simp only [huse] at hno ⊢
          cases hused : entry.used
          · exact ⟨rfl, rfl, hsh⟩
          · simp only [hused, ↓reduceIte] at hno ⊢
            cases hcw : chargeWork defs.size 1 stA with
            | none => simp [hcw] at hno
            | some stA1 =>
              obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
              rw [hcwB]; exact ⟨rfl, rfl, hsh1⟩
    | inj side sub =>
      simp only [evalExpAux] at hno ⊢
      rcases hA1 : evalExpAux cfg order defs fuel env false sub stA with ⟨rA, envA1, stA1⟩
      simp only [hA1] at hno
      have hno_sub : (evalExpAux cfg order defs fuel env false sub stA).1 ≠ .outOfWork := by
        rw [hA1]; intro ho; subst ho; exact hno rfl
      have ih := evalExpAux_upward cfg order defs fuel env false sub hsh hno_sub
      rcases hB1 : evalExpAux cfg order defs fuel env false sub stB with ⟨rB, envB1, stB1⟩
      simp only [hA1, hB1] at ih ⊢
      obtain ⟨rfl, rfl, hsh1⟩ := And.intro ih.1.symm (And.intro ih.2.1.symm ih.2.2)
      cases rA with
      | val pv =>
        dsimp only at hno ⊢
        cases hcw : chargeWork defs.size 1 stA1 with
        | none => simp [hcw] at hno
        | some stA2 =>
          obtain ⟨stB2, hcwB, hsh2⟩ := chargeWork_upward hsh1 hcw
          rw [hcwB]; dsimp only; unfold allocInj
          cases injHasCell pv
          · exact ⟨rfl, rfl, hsh2⟩
          · exact ⟨by rw [hsh2.1.cb]; rfl, rfl, ⟨hsh2.1.cf, hsh2.1.sd, hsh2.1.ps,
              by rw [hsh2.1.cb]; rfl, hsh2.1.hf, hsh2.1.cc⟩, hsh2.2.1, hsh2.2.2⟩
      | _ => exact ⟨rfl, rfl, hsh1⟩
    | tup a b =>
      simp only [evalExpAux] at hno ⊢
      cases order with
      | leftToRight =>
        rcases hAa : evalExpAux cfg .leftToRight defs fuel env false a stA with ⟨raA, env1, stA1⟩
        simp only [hAa] at hno
        have hno_a : (evalExpAux cfg .leftToRight defs fuel env false a stA).1 ≠ .outOfWork := by
          rw [hAa]; intro ho; subst ho; exact hno rfl
        have iha := evalExpAux_upward cfg .leftToRight defs fuel env false a hsh hno_a
        rcases hBa : evalExpAux cfg .leftToRight defs fuel env false a stB with ⟨raB, envB1, stB1⟩
        simp only [hAa, hBa] at iha ⊢
        obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
        cases raA with
        | val pva =>
          dsimp only at hno ⊢
          rcases hAb : evalExpAux cfg .leftToRight defs fuel env1 false b stA1 with ⟨rbA, env2, stA2⟩
          simp only [hAb] at hno
          have hno_b : (evalExpAux cfg .leftToRight defs fuel env1 false b stA1).1 ≠ .outOfWork := by
            rw [hAb]; intro ho; subst ho; exact hno rfl
          have ihb := evalExpAux_upward cfg .leftToRight defs fuel env1 false b hsh1 hno_b
          rcases hBb : evalExpAux cfg .leftToRight defs fuel env1 false b stB1 with ⟨rbB, envB2, stB2⟩
          simp only [hAb, hBb] at ihb ⊢
          obtain ⟨rfl, rfl, hsh2⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
          cases rbA with
          | val pvb =>
            dsimp only at hno ⊢
            cases hcw : chargeWork defs.size 1 stA2 with
            | none => simp [hcw] at hno
            | some stA3 =>
              obtain ⟨stB3, hcwB, hsh3⟩ := chargeWork_upward hsh2 hcw
              rw [hcwB]; dsimp only; unfold allocTup; dsimp only
              exact ⟨by rw [hsh3.1.cb], rfl, ⟨hsh3.1.cf, hsh3.1.sd, hsh3.1.ps,
                by dsimp only; rw [hsh3.1.cb], hsh3.1.hf, hsh3.1.cc⟩, hsh3.2.1, hsh3.2.2⟩
          | _ => exact ⟨rfl, rfl, hsh2⟩
        | _ => exact ⟨rfl, rfl, hsh1⟩
      | rightToLeft =>
        rcases hAb : evalExpAux cfg .rightToLeft defs fuel env false b stA with ⟨rbA, env1, stA1⟩
        simp only [hAb] at hno
        have hno_b : (evalExpAux cfg .rightToLeft defs fuel env false b stA).1 ≠ .outOfWork := by
          rw [hAb]; intro ho; subst ho; exact hno rfl
        have ihb := evalExpAux_upward cfg .rightToLeft defs fuel env false b hsh hno_b
        rcases hBb : evalExpAux cfg .rightToLeft defs fuel env false b stB with ⟨rbB, envB1, stB1⟩
        simp only [hAb, hBb] at ihb ⊢
        obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
        cases rbA with
        | val pvb =>
          dsimp only at hno ⊢
          rcases hAa : evalExpAux cfg .rightToLeft defs fuel env1 false a stA1 with ⟨raA, env2, stA2⟩
          simp only [hAa] at hno
          have hno_a : (evalExpAux cfg .rightToLeft defs fuel env1 false a stA1).1 ≠ .outOfWork := by
            rw [hAa]; intro ho; subst ho; exact hno rfl
          have iha := evalExpAux_upward cfg .rightToLeft defs fuel env1 false a hsh1 hno_a
          rcases hBa : evalExpAux cfg .rightToLeft defs fuel env1 false a stB1 with ⟨raB, envB2, stB2⟩
          simp only [hAa, hBa] at iha ⊢
          obtain ⟨rfl, rfl, hsh2⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
          cases raA with
          | val pva =>
            dsimp only at hno ⊢
            cases hcw : chargeWork defs.size 1 stA2 with
            | none => simp [hcw] at hno
            | some stA3 =>
              obtain ⟨stB3, hcwB, hsh3⟩ := chargeWork_upward hsh2 hcw
              rw [hcwB]; dsimp only; unfold allocTup; dsimp only
              exact ⟨by rw [hsh3.1.cb], rfl, ⟨hsh3.1.cf, hsh3.1.sd, hsh3.1.ps,
                by dsimp only; rw [hsh3.1.cb], hsh3.1.hf, hsh3.1.cc⟩, hsh3.2.1, hsh3.2.2⟩
          | _ => exact ⟨rfl, rfl, hsh2⟩
        | _ => exact ⟨rfl, rfl, hsh1⟩
    | opr op a b =>
      simp only [evalExpAux] at hno ⊢
      cases order with
      | leftToRight =>
        rcases hAa : evalExpAux cfg .leftToRight defs fuel env false a stA with ⟨raA, env1, stA1⟩
        simp only [hAa] at hno
        have hno_a : (evalExpAux cfg .leftToRight defs fuel env false a stA).1 ≠ .outOfWork := by
          rw [hAa]; intro ho; subst ho; exact hno rfl
        have iha := evalExpAux_upward cfg .leftToRight defs fuel env false a hsh hno_a
        rcases hBa : evalExpAux cfg .leftToRight defs fuel env false a stB with ⟨raB, envB1, stB1⟩
        simp only [hAa, hBa] at iha ⊢
        obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
        cases raA with
        | val pva =>
          dsimp only at hno ⊢
          rcases hAb : evalExpAux cfg .leftToRight defs fuel env1 false b stA1 with ⟨rbA, env2, stA2⟩
          simp only [hAb] at hno
          have hno_b : (evalExpAux cfg .leftToRight defs fuel env1 false b stA1).1 ≠ .outOfWork := by
            rw [hAb]; intro ho; subst ho; exact hno rfl
          have ihb := evalExpAux_upward cfg .leftToRight defs fuel env1 false b hsh1 hno_b
          rcases hBb : evalExpAux cfg .leftToRight defs fuel env1 false b stB1 with ⟨rbB, envB2, stB2⟩
          simp only [hAb, hBb] at ihb ⊢
          obtain ⟨rfl, rfl, hsh2⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
          cases rbA with
          | val pvb =>
            dsimp only at hno ⊢
            cases hcw : chargeWork defs.size 1 stA2 with
            | none => simp [hcw] at hno
            | some stA3 =>
              obtain ⟨stB3, hcwB, hsh3⟩ := chargeWork_upward hsh2 hcw
              rw [hcwB]; dsimp only
              cases pva <;> cases pvb <;> exact ⟨rfl, rfl, hsh3⟩
          | _ => exact ⟨rfl, rfl, hsh2⟩
        | _ => exact ⟨rfl, rfl, hsh1⟩
      | rightToLeft =>
        rcases hAb : evalExpAux cfg .rightToLeft defs fuel env false b stA with ⟨rbA, env1, stA1⟩
        simp only [hAb] at hno
        have hno_b : (evalExpAux cfg .rightToLeft defs fuel env false b stA).1 ≠ .outOfWork := by
          rw [hAb]; intro ho; subst ho; exact hno rfl
        have ihb := evalExpAux_upward cfg .rightToLeft defs fuel env false b hsh hno_b
        rcases hBb : evalExpAux cfg .rightToLeft defs fuel env false b stB with ⟨rbB, envB1, stB1⟩
        simp only [hAb, hBb] at ihb ⊢
        obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
        cases rbA with
        | val pvb =>
          dsimp only at hno ⊢
          rcases hAa : evalExpAux cfg .rightToLeft defs fuel env1 false a stA1 with ⟨raA, env2, stA2⟩
          simp only [hAa] at hno
          have hno_a : (evalExpAux cfg .rightToLeft defs fuel env1 false a stA1).1 ≠ .outOfWork := by
            rw [hAa]; intro ho; subst ho; exact hno rfl
          have iha := evalExpAux_upward cfg .rightToLeft defs fuel env1 false a hsh1 hno_a
          rcases hBa : evalExpAux cfg .rightToLeft defs fuel env1 false a stB1 with ⟨raB, envB2, stB2⟩
          simp only [hAa, hBa] at iha ⊢
          obtain ⟨rfl, rfl, hsh2⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
          cases raA with
          | val pva =>
            dsimp only at hno ⊢
            cases hcw : chargeWork defs.size 1 stA2 with
            | none => simp [hcw] at hno
            | some stA3 =>
              obtain ⟨stB3, hcwB, hsh3⟩ := chargeWork_upward hsh2 hcw
              rw [hcwB]; dsimp only
              cases pva <;> cases pvb <;> exact ⟨rfl, rfl, hsh3⟩
          | _ => exact ⟨rfl, rfl, hsh2⟩
        | _ => exact ⟨rfl, rfl, hsh1⟩
    | call f arg =>
      simp only [evalExpAux] at hno ⊢
      rcases hAa : evalExpAux cfg order defs fuel env false arg stA with ⟨rargA, env1, stA1⟩
      simp only [hAa] at hno
      have hno_a : (evalExpAux cfg order defs fuel env false arg stA).1 ≠ .outOfWork := by
        rw [hAa]; intro ho; subst ho; exact hno rfl
      have iha := evalExpAux_upward cfg order defs fuel env false arg hsh hno_a
      rcases hBa : evalExpAux cfg order defs fuel env false arg stB with ⟨rargB, envB1, stB1⟩
      simp only [hAa, hBa] at iha ⊢
      obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
      cases rargA with
      | val pv =>
        dsimp only at hno ⊢
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte] at hno ⊢
          cases hcw : chargeWork defs.size 1 stA1 with
          | none => simp [hcw] at hno
          | some stA2 =>
            obtain ⟨stB2, hcwB, hsh2⟩ := chargeWork_upward hsh1 hcw
            simp only [hcw, hcwB] at hno ⊢
            cases hdf : defs[f]? with
            | none => exact ⟨rfl, rfl, hsh2⟩
            | some df =>
              simp only [hdf] at hno ⊢
              cases harg : df.arg.isSome
              · exact ⟨rfl, rfl, hsh2⟩
              · simp only [harg, ↓reduceIte] at hno ⊢
                let cA := { stA2 with
                  stackDepth := stA2.stackDepth + 1
                  peakStack := Nat.max stA2.peakStack (stA2.stackDepth + 1) }
                let cB := { stB2 with
                  stackDepth := stB2.stackDepth + 1
                  peakStack := Nat.max stB2.peakStack (stB2.stackDepth + 1) }
                have hshC : ShiftedBy dw dc cA cB :=
                  ⟨⟨hsh2.1.cf, by simp [cA, cB, hsh2.1.sd], by simp [cA, cB, hsh2.1.ps, hsh2.1.sd],
                    hsh2.1.cb, hsh2.1.hf, hsh2.1.cc⟩, hsh2.2.1, hsh2.2.2⟩
                have ihf := evalFnAux_upward cfg order defs fuel [] [pv] df.tree hshC hno
                rcases hAf : evalFnAux cfg order defs fuel [] [pv] df.tree cA with ⟨rfA, stA3⟩
                rcases hBf : evalFnAux cfg order defs fuel [] [pv] df.tree cB with ⟨rfB, stB3⟩
                dsimp only [cA] at hAf ihf; dsimp only [cB] at hBf ihf
                try rw [hAf] at ihf
                try rw [hBf] at ihf
                dsimp only at ihf ⊢
                obtain ⟨rfl, hsh3⟩ := And.intro ihf.1.symm ihf.2
                exact ⟨rfl, trivial, ⟨hsh3.1.cf, hsh2.1.sd, hsh3.1.ps, hsh3.1.cb, hsh3.1.hf, hsh3.1.cc⟩,
                       hsh3.2.1, hsh3.2.2⟩
        · simp only [↓reduceIte] at hno ⊢
          cases hdf : defs[f]? with
          | none => exact ⟨rfl, rfl, hsh1⟩
          | some df =>
            simp only [hdf] at hno ⊢
            cases harg : df.arg.isSome
            · exact ⟨rfl, rfl, hsh1⟩
            · simp only [harg, ↓reduceIte] at hno ⊢
              have ihf := evalFnAux_upward cfg order defs fuel [] [pv] df.tree hsh1 hno
              rcases hAf : evalFnAux cfg order defs fuel [] [pv] df.tree stA1 with ⟨rfA, stA2⟩
              rcases hBf : evalFnAux cfg order defs fuel [] [pv] df.tree stB1 with ⟨rfB, stB2⟩
              try rw [hAf] at ihf
              try rw [hBf] at ihf
              dsimp only at ihf ⊢
              obtain ⟨rfl, hsh2⟩ := And.intro ihf.1.symm ihf.2
              exact ⟨rfl, trivial, hsh2⟩
      | _ => exact ⟨rfl, rfl, hsh1⟩
    | const c =>
      simp only [evalExpAux] at hno ⊢
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte] at hno ⊢
        cases hcw : chargeWork defs.size 1 stA with
        | none => simp [hcw] at hno
        | some stA1 =>
          obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
          simp only [hcw, hcwB] at hno ⊢
          cases hdc : defs[c]? with
          | none => exact ⟨rfl, rfl, hsh1⟩
          | some d0 =>
            simp only [hdc] at hno ⊢
            cases harg : d0.arg with
            | some _ => exact ⟨rfl, rfl, hsh1⟩
            | none =>
              cases htree : d0.tree with
              | body ec =>
                simp only [harg, htree] at hno ⊢
                let cA := { stA1 with
                  stackDepth := stA1.stackDepth + 1
                  peakStack := Nat.max stA1.peakStack (stA1.stackDepth + 1) }
                let cB := { stB1 with
                  stackDepth := stB1.stackDepth + 1
                  peakStack := Nat.max stB1.peakStack (stB1.stackDepth + 1) }
                have hshC : ShiftedBy dw dc cA cB :=
                  ⟨⟨hsh1.1.cf, by simp [cA, cB, hsh1.1.sd], by simp [cA, cB, hsh1.1.ps, hsh1.1.sd],
                    hsh1.1.cb, hsh1.1.hf, hsh1.1.cc⟩, hsh1.2.1, hsh1.2.2⟩
                have ihe := evalExpAux_upward cfg order defs fuel [] true ec hshC hno
                rcases hAe : evalExpAux cfg order defs fuel [] true ec cA with ⟨rcA, _, stA2⟩
                rcases hBe : evalExpAux cfg order defs fuel [] true ec cB with ⟨rcB, _, stB2⟩
                dsimp only [cA] at hAe ihe; dsimp only [cB] at hBe ihe
                try rw [hAe] at ihe
                try rw [hBe] at ihe
                dsimp only at ihe ⊢
                obtain ⟨rfl, _, hsh2⟩ := And.intro ihe.1.symm (And.intro ihe.2.1 ihe.2.2)
                exact ⟨rfl, trivial, ⟨hsh2.1.cf, hsh1.1.sd, hsh2.1.ps, hsh2.1.cb, hsh2.1.hf, hsh2.1.cc⟩,
                       hsh2.2.1, hsh2.2.2⟩
              | _ => exact ⟨rfl, rfl, hsh1⟩
      · simp only [↓reduceIte] at hno ⊢
        cases hcf0 : (stA.constFuel == 0)
        · have hcfB0 : (stB.constFuel == 0) = false := by rw [← hsh.1.cf, hcf0]
          simp only [hcf0, hcfB0, Bool.false_eq_true, ↓reduceIte] at hno ⊢
          cases hdc : defs[c]? with
          | none => exact ⟨rfl, rfl, hsh⟩
          | some d0 =>
            simp only [hdc] at hno ⊢
            cases harg : d0.arg with
            | some _ => exact ⟨rfl, rfl, hsh⟩
            | none =>
              cases htree : d0.tree with
              | body ec =>
                simp only [harg, htree] at hno ⊢
                let sA1 := { stA with constFuel := stA.constFuel - 1 }
                let sB1 := { stB with constFuel := stB.constFuel - 1 }
                have hsh1 : ShiftedBy dw dc sA1 sB1 :=
                  ⟨⟨by simp [sA1, sB1, hsh.1.cf], hsh.1.sd, hsh.1.ps, hsh.1.cb, hsh.1.hf, hsh.1.cc⟩,
                   hsh.2.1, hsh.2.2⟩
                have ihe := evalExpAux_upward cfg order defs fuel [] true ec hsh1 hno
                rcases hAe : evalExpAux cfg order defs fuel [] true ec sA1 with ⟨rcA, _, stA2⟩
                rcases hBe : evalExpAux cfg order defs fuel [] true ec sB1 with ⟨rcB, _, stB2⟩
                dsimp only [sA1] at hAe ihe; dsimp only [sB1] at hBe ihe
                try rw [hAe] at ihe
                try rw [hBe] at ihe
                dsimp only at ihe ⊢
                obtain ⟨rfl, _, hsh2⟩ := And.intro ihe.1.symm (And.intro ihe.2.1 ihe.2.2)
                exact ⟨rfl, trivial, hsh2⟩
              | _ => exact ⟨rfl, rfl, hsh⟩
        · have hcfB0 : (stB.constFuel == 0) = true := by rw [← hsh.1.cf, hcf0]
          rw [hcfB0]
          exact ⟨rfl, rfl, hsh⟩

theorem evalFnAux_upward (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn)
      {dw dc : Nat} {stA stB : EvalState},
      ShiftedBy dw dc stA stB →
      (evalFnAux cfg order defs fuel env todo fn stA).1 ≠ .outOfWork →
      let (resA, stA') := evalFnAux cfg order defs fuel env todo fn stA
      let (resB, stB') := evalFnAux cfg order defs fuel env todo fn stB
      resB = resA ∧ ShiftedBy dw dc stA' stB'
  | 0, _, _, _, _, _, _, _, hsh, _ => ⟨rfl, hsh⟩
  | fuel + 1, env, todo, fn, dw, dc, stA, stB, hsh, hno => by
    cases fn with
    | body e =>
      simp only [evalFnAux] at hno ⊢
      cases todo with
      | nil =>
        dsimp only at hno ⊢
        have ihe := evalExpAux_upward cfg order defs fuel env true e hsh hno
        rcases hAe : evalExpAux cfg order defs fuel env true e stA with ⟨reA, _, stA1⟩
        rcases hBe : evalExpAux cfg order defs fuel env true e stB with ⟨reB, _, stB1⟩
        simp only [hAe, hBe] at ihe ⊢
        exact ⟨ihe.1, ihe.2.2⟩
      | cons _ _ => exact ⟨rfl, hsh⟩
    | lam use body =>
      simp only [evalFnAux] at hno ⊢
      cases todo with
      | nil => exact ⟨rfl, hsh⟩
      | cons pv rest =>
        dsimp only at hno ⊢
        cases hcw : chargeWork defs.size 1 stA with
        | none => simp [hcw] at hno
        | some stA1 =>
          obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
          simp only [hcw, hcwB] at hno ⊢
          exact evalFnAux_upward cfg order defs fuel _ rest body hsh1 hno
    | uni body =>
      simp only [evalFnAux] at hno ⊢
      cases todo with
      | nil => exact ⟨rfl, hsh⟩
      | cons pv rest =>
        dsimp only at hno ⊢
        cases hcw : chargeWork defs.size 1 stA with
        | none => simp [hcw] at hno
        | some stA1 =>
          obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
          simp only [hcw, hcwB] at hno ⊢
          cases pv with
          | one => exact evalFnAux_upward cfg order defs fuel env rest body hsh1 hno
          | _ => exact ⟨rfl, hsh1⟩
    | get body =>
      simp only [evalFnAux] at hno ⊢
      cases todo with
      | nil => exact ⟨rfl, hsh⟩
      | cons pv rest =>
        dsimp only at hno ⊢
        cases hcw : chargeWork defs.size 1 stA with
        | none => simp [hcw] at hno
        | some stA1 =>
          obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
          simp only [hcw, hcwB] at hno ⊢
          cases pv with
          | tup orig a b =>
            dsimp only at hno ⊢
            cases hcc : chargeCellRead cfg defs.size orig stA1 with
            | none => simp [hcc] at hno
            | some stA2 =>
              obtain ⟨stB2, hccB, hsh2⟩ := chargeCellRead_upward hsh1 hcc
              simp only [hcc, hccB] at hno ⊢
              exact evalFnAux_upward cfg order defs fuel env (a :: b :: rest) body hsh2 hno
          | _ => exact ⟨rfl, hsh1⟩
    | mat l r =>
      simp only [evalFnAux] at hno ⊢
      cases todo with
      | nil => exact ⟨rfl, hsh⟩
      | cons pv rest =>
        dsimp only at hno ⊢
        cases hcw : chargeWork defs.size 1 stA with
        | none => simp [hcw] at hno
        | some stA1 =>
          obtain ⟨stB1, hcwB, hsh1⟩ := chargeWork_upward hsh hcw
          simp only [hcw, hcwB] at hno ⊢
          cases pv with
          | inj orig side inner =>
            dsimp only at hno ⊢
            cases harm : (if side then r else l) with
            | none => exact ⟨rfl, hsh1⟩
            | some armFn =>
              simp only [harm] at hno ⊢
              cases her : (startsWithErase armFn || !(injHasCell inner))
              · simp only [her, Bool.false_eq_true, ↓reduceIte] at hno ⊢
                cases hcc : chargeCellRead cfg defs.size orig stA1 with
                | none => simp [hcc] at hno
                | some stA2 =>
                  obtain ⟨stB2, hccB, hsh2⟩ := chargeCellRead_upward hsh1 hcc
                  simp only [hcc, hccB] at hno ⊢
                  exact evalFnAux_upward cfg order defs fuel env (inner :: rest) armFn hsh2 hno
              · simp only [her, ↓reduceIte] at hno ⊢
                exact evalFnAux_upward cfg order defs fuel env (inner :: rest) armFn hsh1 hno
          | _ => exact ⟨rfl, hsh1⟩

end

mutual

/-- Tight slack trimming: subtracting unused slack `(uW, uC)` (`uW ≤ st'.workLeft`,
`uC ≤ st'.coldLeft`) from the initial state of any non-`outOfWork` evaluation preserves the
exact outcome and subtracts `(uW, uC)` from the final state. -/
theorem evalExpAux_trim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp)
      {uW uC : Nat} {stT st : EvalState},
      ShiftedBy uW uC stT st →
      (evalExpAux cfg order defs fuel env isTail e st).1 ≠ .outOfWork →
      uW ≤ (evalExpAux cfg order defs fuel env isTail e st).2.2.workLeft →
      uC ≤ (evalExpAux cfg order defs fuel env isTail e st).2.2.coldLeft →
      let (res, env', st') := evalExpAux cfg order defs fuel env isTail e st
      let (resT, envT', stT') := evalExpAux cfg order defs fuel env isTail e stT
      resT = res ∧ envT' = env' ∧ ShiftedBy uW uC stT' st'
  | 0, _, _, _, _, _, _, _, hT, _, _, _ => ⟨rfl, rfl, hT⟩
  | fuel + 1, env, isTail, e, uW, uC, stT, st, hT, hno, huW, huC => by
    cases e with
    | one => exact ⟨rfl, rfl, hT⟩
    | num n =>
      simp only [evalExpAux] at hno huW huC ⊢
      cases hcw : chargeWork defs.size 1 st with
      | none => simp [hcw] at hno
      | some st1 =>
        simp only [hcw] at huW huC ⊢
        obtain ⟨stT1, hcwT, hT1⟩ := chargeWork_trim hcw huW huC hT
        rw [hcwT]; exact ⟨rfl, rfl, hT1⟩
    | var i =>
      simp only [evalExpAux] at hno huW huC ⊢
      cases henv_i : env[i]? with
      | none => exact ⟨rfl, rfl, hT⟩
      | some entry =>
        simp only [henv_i] at hno huW huC
        dsimp only
        cases huse : entry.use with
        | never => exact ⟨rfl, rfl, hT⟩
        | once => cases entry.used <;> exact ⟨rfl, rfl, hT⟩
        | many =>
          simp only [huse] at hno huW huC
          dsimp only
          cases hused : entry.used
          · exact ⟨rfl, rfl, hT⟩
          · simp only [hused, ↓reduceIte] at hno huW huC
            cases hcw : chargeWork defs.size 1 st with
            | none => simp [hcw] at hno
            | some st1 =>
              simp only [hcw] at huW huC ⊢
              obtain ⟨stT1, hcwT, hT1⟩ := chargeWork_trim hcw huW huC hT
              rw [hcwT]; exact ⟨rfl, rfl, hT1⟩
    | inj side sub =>
      simp only [evalExpAux] at hno huW huC ⊢
      rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at hno huW huC ⊢
      have hno_sub : (evalExpAux cfg order defs fuel env false sub st).1 ≠ .outOfWork := by
        rw [h1]; intro ho; subst ho; exact hno rfl
      cases res with
      | val pv =>
        dsimp only at hno huW huC ⊢
        cases hcw : chargeWork defs.size 1 st1 with
        | none => simp [hcw] at hno
        | some st2 =>
          simp only [hcw] at huW huC ⊢
          have hw2 : st2.workLeft ≤ st1.workLeft := (chargeWork_step hcw).1.work_le
          have hc2 : st2.coldLeft ≤ st1.coldLeft := (chargeWork_step hcw).1.cold_le
          have hal_w : (allocInj side pv st2).2.workLeft = st2.workLeft := by
            unfold allocInj; cases injHasCell pv <;> rfl
          have hal_c : (allocInj side pv st2).2.coldLeft = st2.coldLeft := by
            unfold allocInj; cases injHasCell pv <;> rfl
          have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false sub st).2.2.workLeft := by
            rw [h1]; dsimp only; omega
          have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false sub st).2.2.coldLeft := by
            rw [h1]; dsimp only; omega
          have ih := evalExpAux_trim cfg order defs fuel env false sub hT hno_sub huW1 huC1
          rcases hT1 : evalExpAux cfg order defs fuel env false sub stT with ⟨resT, envT1, stT1⟩
          simp only [h1, hT1] at ih ⊢
          obtain ⟨rfl, rfl, hsh1⟩ := And.intro ih.1.symm (And.intro ih.2.1.symm ih.2.2)
          obtain ⟨stT2, hcwT, hsh2⟩ := chargeWork_trim hcw (by omega) (by omega) hsh1
          rw [hcwT]; dsimp only; unfold allocInj
          cases injHasCell pv
          · exact ⟨rfl, rfl, hsh2⟩
          · exact ⟨by rw [hsh2.1.cb]; rfl, rfl, ⟨hsh2.1.cf, hsh2.1.sd, hsh2.1.ps,
              by rw [hsh2.1.cb]; rfl, hsh2.1.hf, hsh2.1.cc⟩, hsh2.2.1, hsh2.2.2⟩
      | _ =>
        dsimp only at huW huC ⊢
        have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false sub st).2.2.workLeft := by
          rw [h1]; exact huW
        have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false sub st).2.2.coldLeft := by
          rw [h1]; exact huC
        have ih := evalExpAux_trim cfg order defs fuel env false sub hT hno_sub huW1 huC1
        rcases hT1 : evalExpAux cfg order defs fuel env false sub stT with ⟨resT, envT1, stT1⟩
        simp only [h1, hT1] at ih ⊢
        obtain ⟨rfl, rfl, hsh1⟩ := And.intro ih.1.symm (And.intro ih.2.1.symm ih.2.2)
        dsimp only
        exact ⟨rfl, rfl, hsh1⟩
    | tup a b =>
      simp only [evalExpAux] at hno huW huC ⊢
      cases order with
      | leftToRight =>
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at hno huW huC ⊢
        have hno_a : (evalExpAux cfg .leftToRight defs fuel env false a st).1 ≠ .outOfWork := by
          rw [ha]; intro ho; subst ho; exact hno rfl
        cases ra with
        | val pva =>
          dsimp only at hno huW huC ⊢
          have hsb := evalExpAux_stateStep cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at hno huW huC hsb ⊢
          have hno_b : (evalExpAux cfg .leftToRight defs fuel env1 false b st1).1 ≠ .outOfWork := by
            rw [hb]; intro ho; subst ho; exact hno rfl
          cases rb with
          | val pvb =>
            dsimp only at hno huW huC ⊢
            cases hcw : chargeWork defs.size 1 st2 with
            | none => simp [hcw] at hno
            | some st3 =>
              simp only [hcw, allocTup] at huW huC ⊢
              have hs3 := (chargeWork_step hcw).1
              have huW1 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.workLeft := by
                rw [ha]; dsimp only; have := hsb.work_le; have := hs3.work_le; omega
              have huC1 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.coldLeft := by
                rw [ha]; dsimp only; have := hsb.cold_le; have := hs3.cold_le; omega
              have iha := evalExpAux_trim cfg .leftToRight defs fuel env false a hT hno_a huW1 huC1
              rcases hTa : evalExpAux cfg .leftToRight defs fuel env false a stT with ⟨raT, envT1, stT1⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              have huW2 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.workLeft := by
                rw [hb]; dsimp only; have := hs3.work_le; omega
              have huC2 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.coldLeft := by
                rw [hb]; dsimp only; have := hs3.cold_le; omega
              have ihb := evalExpAux_trim cfg .leftToRight defs fuel env1 false b hsh1 hno_b huW2 huC2
              rcases hTb : evalExpAux cfg .leftToRight defs fuel env1 false b stT1 with ⟨rbT, envT2, stT2⟩
              simp only [hb, hTb] at ihb ⊢
              obtain ⟨rfl, rfl, hsh2⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
              obtain ⟨stT3, hcwT, hsh3⟩ := chargeWork_trim hcw huW huC hsh2
              rw [hcwT]; dsimp only
              exact ⟨by rw [hsh3.1.cb], rfl, ⟨hsh3.1.cf, hsh3.1.sd, hsh3.1.ps,
                by rw [hsh3.1.cb], hsh3.1.hf, hsh3.1.cc⟩, hsh3.2.1, hsh3.2.2⟩
          | _ =>
            dsimp only at huW huC ⊢
            have huW1 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.workLeft := by
              rw [ha]; dsimp only; have := hsb.work_le; omega
            have huC1 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.coldLeft := by
              rw [ha]; dsimp only; have := hsb.cold_le; omega
            have iha := evalExpAux_trim cfg .leftToRight defs fuel env false a hT hno_a huW1 huC1
            rcases hTa : evalExpAux cfg .leftToRight defs fuel env false a stT with ⟨raT, envT1, stT1⟩
            simp only [ha, hTa] at iha ⊢
            obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
            have huW2 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.workLeft := by
              rw [hb]; exact huW
            have huC2 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.coldLeft := by
              rw [hb]; exact huC
            have ihb := evalExpAux_trim cfg .leftToRight defs fuel env1 false b hsh1 hno_b huW2 huC2
            rcases hTb : evalExpAux cfg .leftToRight defs fuel env1 false b stT1 with ⟨rbT, envT2, stT2⟩
            simp only [hb, hTb] at ihb ⊢
            obtain ⟨rfl, rfl, hsh2⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
            dsimp only; exact ⟨rfl, rfl, hsh2⟩
        | _ =>
          dsimp only at huW huC ⊢
          have huW1 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.workLeft := by
            rw [ha]; exact huW
          have huC1 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.coldLeft := by
            rw [ha]; exact huC
          have iha := evalExpAux_trim cfg .leftToRight defs fuel env false a hT hno_a huW1 huC1
          rcases hTa : evalExpAux cfg .leftToRight defs fuel env false a stT with ⟨raT, envT1, stT1⟩
          simp only [ha, hTa] at iha ⊢
          obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
          dsimp only; exact ⟨rfl, rfl, hsh1⟩
      | rightToLeft =>
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at hno huW huC ⊢
        have hno_b : (evalExpAux cfg .rightToLeft defs fuel env false b st).1 ≠ .outOfWork := by
          rw [hb]; intro ho; subst ho; exact hno rfl
        cases rb with
        | val pvb =>
          dsimp only at hno huW huC ⊢
          have hsa := evalExpAux_stateStep cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at hno huW huC hsa ⊢
          have hno_a : (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).1 ≠ .outOfWork := by
            rw [ha]; intro ho; subst ho; exact hno rfl
          cases ra with
          | val pva =>
            dsimp only at hno huW huC ⊢
            cases hcw : chargeWork defs.size 1 st2 with
            | none => simp [hcw] at hno
            | some st3 =>
              simp only [hcw, allocTup] at huW huC ⊢
              have hs3 := (chargeWork_step hcw).1
              have huW1 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.workLeft := by
                rw [hb]; dsimp only; have := hsa.work_le; have := hs3.work_le; omega
              have huC1 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.coldLeft := by
                rw [hb]; dsimp only; have := hsa.cold_le; have := hs3.cold_le; omega
              have ihb := evalExpAux_trim cfg .rightToLeft defs fuel env false b hT hno_b huW1 huC1
              rcases hTb : evalExpAux cfg .rightToLeft defs fuel env false b stT with ⟨rbT, envT1, stT1⟩
              simp only [hb, hTb] at ihb ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
              have huW2 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.workLeft := by
                rw [ha]; dsimp only; have := hs3.work_le; omega
              have huC2 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.coldLeft := by
                rw [ha]; dsimp only; have := hs3.cold_le; omega
              have iha := evalExpAux_trim cfg .rightToLeft defs fuel env1 false a hsh1 hno_a huW2 huC2
              rcases hTa : evalExpAux cfg .rightToLeft defs fuel env1 false a stT1 with ⟨raT, envT2, stT2⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh2⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              obtain ⟨stT3, hcwT, hsh3⟩ := chargeWork_trim hcw huW huC hsh2
              rw [hcwT]; dsimp only
              exact ⟨by rw [hsh3.1.cb], rfl, ⟨hsh3.1.cf, hsh3.1.sd, hsh3.1.ps,
                by rw [hsh3.1.cb], hsh3.1.hf, hsh3.1.cc⟩, hsh3.2.1, hsh3.2.2⟩
          | _ =>
            dsimp only at huW huC ⊢
            have huW1 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.workLeft := by
              rw [hb]; dsimp only; have := hsa.work_le; omega
            have huC1 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.coldLeft := by
              rw [hb]; dsimp only; have := hsa.cold_le; omega
            have ihb := evalExpAux_trim cfg .rightToLeft defs fuel env false b hT hno_b huW1 huC1
            rcases hTb : evalExpAux cfg .rightToLeft defs fuel env false b stT with ⟨rbT, envT1, stT1⟩
            simp only [hb, hTb] at ihb ⊢
            obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
            have huW2 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.workLeft := by
              rw [ha]; exact huW
            have huC2 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.coldLeft := by
              rw [ha]; exact huC
            have iha := evalExpAux_trim cfg .rightToLeft defs fuel env1 false a hsh1 hno_a huW2 huC2
            rcases hTa : evalExpAux cfg .rightToLeft defs fuel env1 false a stT1 with ⟨raT, envT2, stT2⟩
            simp only [ha, hTa] at iha ⊢
            obtain ⟨rfl, rfl, hsh2⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
            dsimp only; exact ⟨rfl, rfl, hsh2⟩
        | _ =>
          dsimp only at huW huC ⊢
          have huW1 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.workLeft := by
            rw [hb]; exact huW
          have huC1 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.coldLeft := by
            rw [hb]; exact huC
          have ihb := evalExpAux_trim cfg .rightToLeft defs fuel env false b hT hno_b huW1 huC1
          rcases hTb : evalExpAux cfg .rightToLeft defs fuel env false b stT with ⟨rbT, envT1, stT1⟩
          simp only [hb, hTb] at ihb ⊢
          obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
          dsimp only; exact ⟨rfl, rfl, hsh1⟩
    | opr op a b =>
      simp only [evalExpAux] at hno huW huC ⊢
      cases order with
      | leftToRight =>
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at hno huW huC ⊢
        have hno_a : (evalExpAux cfg .leftToRight defs fuel env false a st).1 ≠ .outOfWork := by
          rw [ha]; intro ho; subst ho; exact hno rfl
        cases ra with
        | val pva =>
          dsimp only at hno huW huC ⊢
          have hsb := evalExpAux_stateStep cfg .leftToRight defs fuel env1 false b st1
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at hno huW huC hsb ⊢
          have hno_b : (evalExpAux cfg .leftToRight defs fuel env1 false b st1).1 ≠ .outOfWork := by
            rw [hb]; intro ho; subst ho; exact hno rfl
          cases rb with
          | val pvb =>
            dsimp only at hno huW huC ⊢
            cases hcw : chargeWork defs.size 1 st2 with
            | none => simp [hcw] at hno
            | some st3 =>
              simp only [hcw] at huW huC ⊢
              have hs3 := (chargeWork_step hcw).1
              have huW3 : uW ≤ st3.workLeft := by cases pva <;> cases pvb <;> exact huW
              have huC3 : uC ≤ st3.coldLeft := by cases pva <;> cases pvb <;> exact huC
              have huW1 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.workLeft := by
                rw [ha]; dsimp only; have := hsb.work_le; have := hs3.work_le; omega
              have huC1 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.coldLeft := by
                rw [ha]; dsimp only; have := hsb.cold_le; have := hs3.cold_le; omega
              have iha := evalExpAux_trim cfg .leftToRight defs fuel env false a hT hno_a huW1 huC1
              rcases hTa : evalExpAux cfg .leftToRight defs fuel env false a stT with ⟨raT, envT1, stT1⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              have huW2 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.workLeft := by
                rw [hb]; dsimp only; have := hs3.work_le; omega
              have huC2 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.coldLeft := by
                rw [hb]; dsimp only; have := hs3.cold_le; omega
              have ihb := evalExpAux_trim cfg .leftToRight defs fuel env1 false b hsh1 hno_b huW2 huC2
              rcases hTb : evalExpAux cfg .leftToRight defs fuel env1 false b stT1 with ⟨rbT, envT2, stT2⟩
              simp only [hb, hTb] at ihb ⊢
              obtain ⟨rfl, rfl, hsh2⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
              obtain ⟨stT3, hcwT, hsh3⟩ := chargeWork_trim hcw huW3 huC3 hsh2
              rw [hcwT]; dsimp only
              cases pva <;> cases pvb <;> exact ⟨rfl, rfl, hsh3⟩
          | _ =>
            dsimp only at huW huC ⊢
            have huW1 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.workLeft := by
              rw [ha]; dsimp only; have := hsb.work_le; omega
            have huC1 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.coldLeft := by
              rw [ha]; dsimp only; have := hsb.cold_le; omega
            have iha := evalExpAux_trim cfg .leftToRight defs fuel env false a hT hno_a huW1 huC1
            rcases hTa : evalExpAux cfg .leftToRight defs fuel env false a stT with ⟨raT, envT1, stT1⟩
            simp only [ha, hTa] at iha ⊢
            obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
            have huW2 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.workLeft := by
              rw [hb]; exact huW
            have huC2 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env1 false b st1).2.2.coldLeft := by
              rw [hb]; exact huC
            have ihb := evalExpAux_trim cfg .leftToRight defs fuel env1 false b hsh1 hno_b huW2 huC2
            rcases hTb : evalExpAux cfg .leftToRight defs fuel env1 false b stT1 with ⟨rbT, envT2, stT2⟩
            simp only [hb, hTb] at ihb ⊢
            obtain ⟨rfl, rfl, hsh2⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
            dsimp only; exact ⟨rfl, rfl, hsh2⟩
        | _ =>
          dsimp only at huW huC ⊢
          have huW1 : uW ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.workLeft := by
            rw [ha]; exact huW
          have huC1 : uC ≤ (evalExpAux cfg .leftToRight defs fuel env false a st).2.2.coldLeft := by
            rw [ha]; exact huC
          have iha := evalExpAux_trim cfg .leftToRight defs fuel env false a hT hno_a huW1 huC1
          rcases hTa : evalExpAux cfg .leftToRight defs fuel env false a stT with ⟨raT, envT1, stT1⟩
          simp only [ha, hTa] at iha ⊢
          obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
          dsimp only; exact ⟨rfl, rfl, hsh1⟩
      | rightToLeft =>
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at hno huW huC ⊢
        have hno_b : (evalExpAux cfg .rightToLeft defs fuel env false b st).1 ≠ .outOfWork := by
          rw [hb]; intro ho; subst ho; exact hno rfl
        cases rb with
        | val pvb =>
          dsimp only at hno huW huC ⊢
          have hsa := evalExpAux_stateStep cfg .rightToLeft defs fuel env1 false a st1
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at hno huW huC hsa ⊢
          have hno_a : (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).1 ≠ .outOfWork := by
            rw [ha]; intro ho; subst ho; exact hno rfl
          cases ra with
          | val pva =>
            dsimp only at hno huW huC ⊢
            cases hcw : chargeWork defs.size 1 st2 with
            | none => simp [hcw] at hno
            | some st3 =>
              simp only [hcw] at huW huC ⊢
              have hs3 := (chargeWork_step hcw).1
              have huW3 : uW ≤ st3.workLeft := by cases pva <;> cases pvb <;> exact huW
              have huC3 : uC ≤ st3.coldLeft := by cases pva <;> cases pvb <;> exact huC
              have huW1 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.workLeft := by
                rw [hb]; dsimp only; have := hsa.work_le; have := hs3.work_le; omega
              have huC1 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.coldLeft := by
                rw [hb]; dsimp only; have := hsa.cold_le; have := hs3.cold_le; omega
              have ihb := evalExpAux_trim cfg .rightToLeft defs fuel env false b hT hno_b huW1 huC1
              rcases hTb : evalExpAux cfg .rightToLeft defs fuel env false b stT with ⟨rbT, envT1, stT1⟩
              simp only [hb, hTb] at ihb ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
              have huW2 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.workLeft := by
                rw [ha]; dsimp only; have := hs3.work_le; omega
              have huC2 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.coldLeft := by
                rw [ha]; dsimp only; have := hs3.cold_le; omega
              have iha := evalExpAux_trim cfg .rightToLeft defs fuel env1 false a hsh1 hno_a huW2 huC2
              rcases hTa : evalExpAux cfg .rightToLeft defs fuel env1 false a stT1 with ⟨raT, envT2, stT2⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh2⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              obtain ⟨stT3, hcwT, hsh3⟩ := chargeWork_trim hcw huW3 huC3 hsh2
              rw [hcwT]; dsimp only
              cases pva <;> cases pvb <;> exact ⟨rfl, rfl, hsh3⟩
          | _ =>
            dsimp only at huW huC ⊢
            have huW1 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.workLeft := by
              rw [hb]; dsimp only; have := hsa.work_le; omega
            have huC1 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.coldLeft := by
              rw [hb]; dsimp only; have := hsa.cold_le; omega
            have ihb := evalExpAux_trim cfg .rightToLeft defs fuel env false b hT hno_b huW1 huC1
            rcases hTb : evalExpAux cfg .rightToLeft defs fuel env false b stT with ⟨rbT, envT1, stT1⟩
            simp only [hb, hTb] at ihb ⊢
            obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
            have huW2 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.workLeft := by
              rw [ha]; exact huW
            have huC2 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env1 false a st1).2.2.coldLeft := by
              rw [ha]; exact huC
            have iha := evalExpAux_trim cfg .rightToLeft defs fuel env1 false a hsh1 hno_a huW2 huC2
            rcases hTa : evalExpAux cfg .rightToLeft defs fuel env1 false a stT1 with ⟨raT, envT2, stT2⟩
            simp only [ha, hTa] at iha ⊢
            obtain ⟨rfl, rfl, hsh2⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
            dsimp only; exact ⟨rfl, rfl, hsh2⟩
        | _ =>
          dsimp only at huW huC ⊢
          have huW1 : uW ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.workLeft := by
            rw [hb]; exact huW
          have huC1 : uC ≤ (evalExpAux cfg .rightToLeft defs fuel env false b st).2.2.coldLeft := by
            rw [hb]; exact huC
          have ihb := evalExpAux_trim cfg .rightToLeft defs fuel env false b hT hno_b huW1 huC1
          rcases hTb : evalExpAux cfg .rightToLeft defs fuel env false b stT with ⟨rbT, envT1, stT1⟩
          simp only [hb, hTb] at ihb ⊢
          obtain ⟨rfl, rfl, hsh1⟩ := And.intro ihb.1.symm (And.intro ihb.2.1.symm ihb.2.2)
          dsimp only; exact ⟨rfl, rfl, hsh1⟩
    | call f arg =>
      simp only [evalExpAux] at hno huW huC ⊢
      rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at hno huW huC ⊢
      have hno_a : (evalExpAux cfg order defs fuel env false arg st).1 ≠ .outOfWork := by
        rw [ha]; intro ho; subst ho; exact hno rfl
      cases rarg with
      | val pv =>
        dsimp only at hno huW huC ⊢
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte] at hno huW huC ⊢
          cases hcw : chargeWork defs.size 1 st1 with
          | none => simp [hcw] at hno
          | some st2 =>
            simp only [hcw] at hno huW huC ⊢
            have hs2 := (chargeWork_step hcw).1
            cases hdf : defs[f]? with
            | none =>
              simp only [hdf] at huW huC
              have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
                rw [ha]; dsimp only; have := hs2.work_le; omega
              have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
                rw [ha]; dsimp only; have := hs2.cold_le; omega
              have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
              rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              obtain ⟨stT2, hcwT, hsh2⟩ := chargeWork_trim hcw huW huC hsh1
              rw [hcwT]; dsimp only; exact ⟨rfl, rfl, hsh2⟩
            | some df =>
              simp only [hdf] at hno huW huC
              dsimp only
              cases harg : df.arg.isSome
              · simp only [harg, Bool.false_eq_true, ↓reduceIte] at huW huC
                have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
                  rw [ha]; dsimp only; have := hs2.work_le; omega
                have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
                  rw [ha]; dsimp only; have := hs2.cold_le; omega
                have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
                rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
                simp only [ha, hTa] at iha ⊢
                obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
                obtain ⟨stT2, hcwT, hsh2⟩ := chargeWork_trim hcw huW huC hsh1
                rw [hcwT]; dsimp only; exact ⟨rfl, rfl, hsh2⟩
              · simp only [harg, ↓reduceIte] at hno huW huC
                let cS := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have hsf := evalFnAux_stateStep cfg order defs fuel [] [pv] df.tree cS
                rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree cS with ⟨rf, st3⟩
                dsimp only [cS] at hf hsf
                simp only [hf] at hno huW huC hsf ⊢
                have huW2 : uW ≤ st2.workLeft := by have := hsf.work_le; dsimp only at this; omega
                have huC2 : uC ≤ st2.coldLeft := by have := hsf.cold_le; dsimp only at this; omega
                have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
                  rw [ha]; dsimp only; have := hs2.work_le; omega
                have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
                  rw [ha]; dsimp only; have := hs2.cold_le; omega
                have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
                rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
                simp only [ha, hTa] at iha ⊢
                obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
                obtain ⟨stT2, hcwT, hsh2⟩ := chargeWork_trim hcw huW2 huC2 hsh1
                rw [hcwT]; dsimp only
                let cT := { stT2 with
                  stackDepth := stT2.stackDepth + 1
                  peakStack := Nat.max stT2.peakStack (stT2.stackDepth + 1) }
                have hshC : ShiftedBy uW uC cT cS :=
                  ⟨⟨hsh2.1.cf, by simp [cT, cS, hsh2.1.sd], by simp [cT, cS, hsh2.1.ps, hsh2.1.sd],
                    hsh2.1.cb, hsh2.1.hf, hsh2.1.cc⟩, hsh2.2.1, hsh2.2.2⟩
                have hno_f : (evalFnAux cfg order defs fuel [] [pv] df.tree cS).1 ≠ .outOfWork := by
                  dsimp only [cS]; rw [hf]; exact hno
                have huWf : uW ≤ (evalFnAux cfg order defs fuel [] [pv] df.tree cS).2.workLeft := by
                  dsimp only [cS]; rw [hf]; exact huW
                have huCf : uC ≤ (evalFnAux cfg order defs fuel [] [pv] df.tree cS).2.coldLeft := by
                  dsimp only [cS]; rw [hf]; exact huC
                have ihf := evalFnAux_trim cfg order defs fuel [] [pv] df.tree hshC hno_f huWf huCf
                rcases hTf : evalFnAux cfg order defs fuel [] [pv] df.tree cT with ⟨rfT, stT3⟩
                dsimp only [cS] at ihf; dsimp only [cT] at hTf ihf
                try rw [hf] at ihf
                try rw [hTf] at ihf
                dsimp only at ihf ⊢
                obtain ⟨rfl, hsh3⟩ := And.intro ihf.1.symm ihf.2
                exact ⟨rfl, rfl, ⟨hsh3.1.cf, hsh2.1.sd, hsh3.1.ps, hsh3.1.cb, hsh3.1.hf, hsh3.1.cc⟩,
                       hsh3.2.1, hsh3.2.2⟩
        · simp only [↓reduceIte] at hno huW huC ⊢
          cases hdf : defs[f]? with
          | none =>
            simp only [hdf] at huW huC
            have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
              rw [ha]; exact huW
            have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
              rw [ha]; exact huC
            have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
            rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
            simp only [ha, hTa] at iha ⊢
            obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
            dsimp only; exact ⟨rfl, rfl, hsh1⟩
          | some df =>
            simp only [hdf] at hno huW huC
            dsimp only
            cases harg : df.arg.isSome
            · simp only [harg, Bool.false_eq_true, ↓reduceIte] at huW huC
              have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
                rw [ha]; exact huW
              have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
                rw [ha]; exact huC
              have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
              rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              dsimp only; exact ⟨rfl, rfl, hsh1⟩
            · simp only [harg, ↓reduceIte] at hno huW huC
              have hsf := evalFnAux_stateStep cfg order defs fuel [] [pv] df.tree st1
              rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf] at hno huW huC hsf ⊢
              have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
                rw [ha]; dsimp only; have := hsf.work_le; omega
              have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
                rw [ha]; dsimp only; have := hsf.cold_le; omega
              have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
              rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
              simp only [ha, hTa] at iha ⊢
              obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
              dsimp only
              have hno_f : (evalFnAux cfg order defs fuel [] [pv] df.tree st1).1 ≠ .outOfWork := by
                rw [hf]; exact hno
              have huWf : uW ≤ (evalFnAux cfg order defs fuel [] [pv] df.tree st1).2.workLeft := by
                rw [hf]; exact huW
              have huCf : uC ≤ (evalFnAux cfg order defs fuel [] [pv] df.tree st1).2.coldLeft := by
                rw [hf]; exact huC
              have ihf := evalFnAux_trim cfg order defs fuel [] [pv] df.tree hsh1 hno_f huWf huCf
              rcases hTf : evalFnAux cfg order defs fuel [] [pv] df.tree stT1 with ⟨rfT, stT2⟩
              try rw [hf] at ihf
              try rw [hTf] at ihf
              dsimp only at ihf ⊢
              obtain ⟨rfl, hsh2⟩ := And.intro ihf.1.symm ihf.2
              exact ⟨rfl, rfl, hsh2⟩
      | _ =>
        dsimp only at huW huC ⊢
        have huW1 : uW ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.workLeft := by
          rw [ha]; exact huW
        have huC1 : uC ≤ (evalExpAux cfg order defs fuel env false arg st).2.2.coldLeft := by
          rw [ha]; exact huC
        have iha := evalExpAux_trim cfg order defs fuel env false arg hT hno_a huW1 huC1
        rcases hTa : evalExpAux cfg order defs fuel env false arg stT with ⟨rT, envT1, stT1⟩
        simp only [ha, hTa] at iha ⊢
        obtain ⟨rfl, rfl, hsh1⟩ := And.intro iha.1.symm (And.intro iha.2.1.symm iha.2.2)
        dsimp only; exact ⟨rfl, rfl, hsh1⟩
    | const c =>
      simp only [evalExpAux] at hno huW huC ⊢
      cases isTail
      · simp only [Bool.false_eq_true, ↓reduceIte] at hno huW huC ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => simp [hcw] at hno
        | some st1 =>
          simp only [hcw] at hno huW huC ⊢
          cases hdc : defs[c]? with
          | none =>
            simp only [hdc] at huW huC
            obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
            rw [hcwT]; dsimp only; exact ⟨rfl, rfl, hsh1⟩
          | some dc =>
            simp only [hdc] at hno huW huC
            dsimp only
            cases harg : dc.arg with
            | some _ =>
              simp only [harg] at huW huC
              obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
              rw [hcwT]; dsimp only; exact ⟨rfl, rfl, hsh1⟩
            | none =>
              cases htree : dc.tree with
              | body ec =>
                simp only [harg, htree] at hno huW huC
                dsimp only
                let cS := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have hse := evalExpAux_stateStep cfg order defs fuel [] true ec cS
                rcases he : evalExpAux cfg order defs fuel [] true ec cS with ⟨rc, _, st2⟩
                dsimp only [cS] at he hse
                simp only [he] at hno huW huC hse ⊢
                have huW1 : uW ≤ st1.workLeft := by have := hse.work_le; dsimp only at this; omega
                have huC1 : uC ≤ st1.coldLeft := by have := hse.cold_le; dsimp only at this; omega
                obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW1 huC1 hT
                rw [hcwT]; dsimp only
                let cT := { stT1 with
                  stackDepth := stT1.stackDepth + 1
                  peakStack := Nat.max stT1.peakStack (stT1.stackDepth + 1) }
                have hshC : ShiftedBy uW uC cT cS :=
                  ⟨⟨hsh1.1.cf, by simp [cT, cS, hsh1.1.sd], by simp [cT, cS, hsh1.1.ps, hsh1.1.sd],
                    hsh1.1.cb, hsh1.1.hf, hsh1.1.cc⟩, hsh1.2.1, hsh1.2.2⟩
                have hno_e : (evalExpAux cfg order defs fuel [] true ec cS).1 ≠ .outOfWork := by
                  dsimp only [cS]; rw [he]; exact hno
                have huWe : uW ≤ (evalExpAux cfg order defs fuel [] true ec cS).2.2.workLeft := by
                  dsimp only [cS]; rw [he]; exact huW
                have huCe : uC ≤ (evalExpAux cfg order defs fuel [] true ec cS).2.2.coldLeft := by
                  dsimp only [cS]; rw [he]; exact huC
                have ihe := evalExpAux_trim cfg order defs fuel [] true ec hshC hno_e huWe huCe
                rcases hTe : evalExpAux cfg order defs fuel [] true ec cT with ⟨rcT, _, stT2⟩
                dsimp only [cS] at ihe; dsimp only [cT] at hTe ihe
                try rw [he] at ihe
                try rw [hTe] at ihe
                dsimp only at ihe ⊢
                obtain ⟨rfl, _, hsh2⟩ := And.intro ihe.1.symm (And.intro ihe.2.1 ihe.2.2)
                exact ⟨rfl, rfl, ⟨hsh2.1.cf, hsh1.1.sd, hsh2.1.ps, hsh2.1.cb, hsh2.1.hf, hsh2.1.cc⟩,
                       hsh2.2.1, hsh2.2.2⟩
              | _ =>
                simp only [harg, htree] at huW huC
                obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
                rw [hcwT]; dsimp only; exact ⟨rfl, rfl, hsh1⟩
      · simp only [↓reduceIte] at hno huW huC ⊢
        cases hcf0 : (st.constFuel == 0)
        · have hcfT : (stT.constFuel == 0) = false := by rw [hT.1.cf, hcf0]
          simp only [hcf0, Bool.false_eq_true, ↓reduceIte] at hno huW huC
          rw [hcfT]
          cases hdc : defs[c]? with
          | none => exact ⟨rfl, rfl, hT⟩
          | some dc =>
            simp only [hdc] at hno huW huC
            dsimp only
            cases harg : dc.arg with
            | some _ => exact ⟨rfl, rfl, hT⟩
            | none =>
              cases htree : dc.tree with
              | body ec =>
                simp only [harg, htree] at hno huW huC
                dsimp only
                let s1 := { st with constFuel := st.constFuel - 1 }
                let sT1 := { stT with constFuel := stT.constFuel - 1 }
                have hsh1 : ShiftedBy uW uC sT1 s1 :=
                  ⟨⟨by simp [sT1, s1, hT.1.cf], hT.1.sd, hT.1.ps, hT.1.cb, hT.1.hf, hT.1.cc⟩,
                   hT.2.1, hT.2.2⟩
                have ihe := evalExpAux_trim cfg order defs fuel [] true ec hsh1 hno huW huC
                rcases he : evalExpAux cfg order defs fuel [] true ec s1 with ⟨rc, _, st2⟩
                rcases hTe : evalExpAux cfg order defs fuel [] true ec sT1 with ⟨rcT, _, stT2⟩
                dsimp only [s1] at he ihe; dsimp only [sT1] at hTe ihe
                try rw [he] at ihe
                try rw [hTe] at ihe
                dsimp only at ihe ⊢
                exact ⟨ihe.1, rfl, ihe.2.2⟩
              | _ => exact ⟨rfl, rfl, hT⟩
        · have hcfT : (stT.constFuel == 0) = true := by rw [hT.1.cf, hcf0]
          rw [hcfT]
          exact ⟨rfl, rfl, hT⟩

theorem evalFnAux_trim (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) :
    ∀ (fuel : Nat) (env : List EnvEntry) (todo : List State.PVal) (fn : Fn)
      {uW uC : Nat} {stT st : EvalState},
      ShiftedBy uW uC stT st →
      (evalFnAux cfg order defs fuel env todo fn st).1 ≠ .outOfWork →
      uW ≤ (evalFnAux cfg order defs fuel env todo fn st).2.workLeft →
      uC ≤ (evalFnAux cfg order defs fuel env todo fn st).2.coldLeft →
      let (res, st') := evalFnAux cfg order defs fuel env todo fn st
      let (resT, stT') := evalFnAux cfg order defs fuel env todo fn stT
      resT = res ∧ ShiftedBy uW uC stT' st'
  | 0, _, _, _, _, _, _, _, hT, _, _, _ => ⟨rfl, hT⟩
  | fuel + 1, env, todo, fn, uW, uC, stT, st, hT, hno, huW, huC => by
    cases fn with
    | body e =>
      simp only [evalFnAux] at hno huW huC ⊢
      cases todo with
      | nil =>
        dsimp only at hno huW huC ⊢
        have ihe := evalExpAux_trim cfg order defs fuel env true e hT hno huW huC
        rcases he : evalExpAux cfg order defs fuel env true e st with ⟨re, _, st1⟩
        rcases hTe : evalExpAux cfg order defs fuel env true e stT with ⟨reT, _, stT1⟩
        simp only [he, hTe] at ihe ⊢
        exact ⟨ihe.1, ihe.2.2⟩
      | cons _ _ => exact ⟨rfl, hT⟩
    | lam use body =>
      simp only [evalFnAux] at hno huW huC ⊢
      cases todo with
      | nil => exact ⟨rfl, hT⟩
      | cons pv rest =>
        dsimp only at hno huW huC ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => simp [hcw] at hno
        | some st1 =>
          simp only [hcw] at hno huW huC ⊢
          have hsf := evalFnAux_stateStep cfg order defs fuel
            ({ val := pv, use := use, used := false } :: env) rest body st1
          obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw
            (Nat.le_trans huW hsf.work_le) (Nat.le_trans huC hsf.cold_le) hT
          rw [hcwT]; dsimp only
          exact evalFnAux_trim cfg order defs fuel _ rest body hsh1 hno huW huC
    | uni body =>
      simp only [evalFnAux] at hno huW huC ⊢
      cases todo with
      | nil => exact ⟨rfl, hT⟩
      | cons pv rest =>
        dsimp only at hno huW huC ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => simp [hcw] at hno
        | some st1 =>
          simp only [hcw] at hno huW huC ⊢
          cases pv with
          | one =>
            dsimp only at hno huW huC ⊢
            have hsf := evalFnAux_stateStep cfg order defs fuel env rest body st1
            obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw
              (Nat.le_trans huW hsf.work_le) (Nat.le_trans huC hsf.cold_le) hT
            rw [hcwT]; dsimp only
            exact evalFnAux_trim cfg order defs fuel env rest body hsh1 hno huW huC
          | _ =>
            dsimp only at huW huC ⊢
            obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
            rw [hcwT]; exact ⟨rfl, hsh1⟩
    | get body =>
      simp only [evalFnAux] at hno huW huC ⊢
      cases todo with
      | nil => exact ⟨rfl, hT⟩
      | cons pv rest =>
        dsimp only at hno huW huC ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => simp [hcw] at hno
        | some st1 =>
          simp only [hcw] at hno huW huC ⊢
          cases pv with
          | tup orig a b =>
            dsimp only at hno huW huC ⊢
            cases hcc : chargeCellRead cfg defs.size orig st1 with
            | none => simp [hcc] at hno
            | some st2 =>
              simp only [hcc] at hno huW huC ⊢
              have hsf := evalFnAux_stateStep cfg order defs fuel env (a :: b :: rest) body st2
              have hsc := chargeCellRead_step hcc
              obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw
                (Nat.le_trans huW (Nat.le_trans hsf.work_le hsc.work_le))
                (Nat.le_trans huC (Nat.le_trans hsf.cold_le hsc.cold_le)) hT
              obtain ⟨stT2, hccT, hsh2⟩ := chargeCellRead_trim hcc
                (Nat.le_trans huW hsf.work_le) (Nat.le_trans huC hsf.cold_le) hsh1
              rw [hcwT]; dsimp only; rw [hccT]; dsimp only
              exact evalFnAux_trim cfg order defs fuel env (a :: b :: rest) body hsh2 hno huW huC
          | _ =>
            dsimp only at huW huC ⊢
            obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
            rw [hcwT]; exact ⟨rfl, hsh1⟩
    | mat l r =>
      simp only [evalFnAux] at hno huW huC ⊢
      cases todo with
      | nil => exact ⟨rfl, hT⟩
      | cons pv rest =>
        dsimp only at hno huW huC ⊢
        cases hcw : chargeWork defs.size 1 st with
        | none => simp [hcw] at hno
        | some st1 =>
          simp only [hcw] at hno huW huC ⊢
          cases pv with
          | inj orig side inner =>
            dsimp only at hno huW huC ⊢
            cases harm : (if side then r else l) with
            | none =>
              simp only [harm] at huW huC
              obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
              rw [hcwT]; dsimp only; exact ⟨rfl, hsh1⟩
            | some armFn =>
              simp only [harm] at hno huW huC
              dsimp only
              cases her : (startsWithErase armFn || !(injHasCell inner))
              · simp only [her, Bool.false_eq_true, ↓reduceIte] at hno huW huC
                cases hcc : chargeCellRead cfg defs.size orig st1 with
                | none => simp [hcc] at hno
                | some st2 =>
                  simp only [hcc] at hno huW huC ⊢
                  have hsf := evalFnAux_stateStep cfg order defs fuel env (inner :: rest) armFn st2
                  have hsc := chargeCellRead_step hcc
                  obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw
                    (Nat.le_trans huW (Nat.le_trans hsf.work_le hsc.work_le))
                    (Nat.le_trans huC (Nat.le_trans hsf.cold_le hsc.cold_le)) hT
                  obtain ⟨stT2, hccT, hsh2⟩ := chargeCellRead_trim hcc
                    (Nat.le_trans huW hsf.work_le) (Nat.le_trans huC hsf.cold_le) hsh1
                  rw [hcwT]; dsimp only; rw [hccT]; dsimp only
                  exact evalFnAux_trim cfg order defs fuel env (inner :: rest) armFn hsh2 hno huW huC
              · simp only [her, ↓reduceIte] at hno huW huC
                have hsf := evalFnAux_stateStep cfg order defs fuel env (inner :: rest) armFn st1
                obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw
                  (Nat.le_trans huW hsf.work_le) (Nat.le_trans huC hsf.cold_le) hT
                rw [hcwT]; dsimp only
                exact evalFnAux_trim cfg order defs fuel env (inner :: rest) armFn hsh1 hno huW huC
          | _ =>
            dsimp only at huW huC ⊢
            obtain ⟨stT1, hcwT, hsh1⟩ := chargeWork_trim hcw huW huC hT
            rw [hcwT]; exact ⟨rfl, hsh1⟩

end

/-- Entry-level raw execution helper at arbitrary `fuel` and budget `w`. -/
private def evalDefRaw (cfg : FarConfig) (order : EvalOrder) (defs : Array Def) (d : Def)
    (arg? : Option State.PVal) (fuel w : Nat) : RawOutcome × EvalState :=
  let st0 := EvalState.init defs.size w
  match d.arg, arg? with
  | some _, some pv => evalFnAux cfg order defs fuel [] [pv] d.tree st0
  | none, none =>
    match d.tree with
    | .body e =>
      let (re, _, st1) := evalExpAux cfg order defs fuel [] true e st0
      (re, st1)
    | _ => (.typeErr, st0)
  | _, _ => (.typeErr, st0)

private theorem evalDefRaw_fuel_irrel (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w fuel : Nat)
    (hfuel : initialFuel defs d.tree w ≤ fuel) :
    (evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w).1 ≠ .fuelExhausted ∧
      evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w =
        evalDefRaw cfg order defs d arg? fuel w := by
  unfold evalDefRaw
  obtain ⟨hM2, hrootM, hDefsM⟩ := rankStepBound_spec defs d.tree
  let M := rankStepBound defs d.tree
  let st0 := EvalState.init defs.size w
  have hcf0 : st0.constFuel ≤ defs.size := Nat.le_refl _
  cases d.arg <;> cases arg?
  · cases htree : d.tree
    all_goals try (dsimp only; exact ⟨RawOutcome.noConfusion, rfl⟩)
    rename_i e
    dsimp only
    have heM : expRank e + 1 ≤ M := by
      dsimp only [M]; rw [htree] at hrootM ⊢; simp only [fnRank] at hrootM; omega
    have hpot : expPotential M defs.size st0 e < initialFuel defs (.body e) w := by
      unfold expPotential initialFuel
      simp only [st0, EvalState.init]
      change M * (defs.size + 2) * w + M * defs.size + expRank e <
        rankStepBound defs (.body e) * (defs.size + 2) * w +
          rankStepBound defs (.body e) * defs.size + rankStepBound defs (.body e) + 2
      have hMeq : M = rankStepBound defs (.body e) := by dsimp only [M]; rw [htree]
      rw [← hMeq]; omega
    have hfuel' : expPotential M defs.size st0 e < fuel := by
      have : initialFuel defs (.body e) w ≤ fuel := htree ▸ hfuel
      omega
    obtain ⟨hne, heq⟩ := evalExpAux_fuel_irrel cfg order defs M hM2 hDefsM
      (initialFuel defs (.body e) w) fuel [] true e st0 hcf0 heM hpot hfuel'
    rw [← heq]
    rcases he : evalExpAux cfg order defs (initialFuel defs (.body e) w) [] true e st0 with ⟨re, _, st1⟩
    simp only [he] at hne
    exact ⟨hne, rfl⟩
  · exact ⟨RawOutcome.noConfusion, rfl⟩
  · exact ⟨RawOutcome.noConfusion, rfl⟩
  · rename_i _ pv
    dsimp only
    have hpot : fnPotential M defs.size st0 [pv] d.tree < initialFuel defs d.tree w := by
      unfold fnPotential initialFuel
      simp only [st0, EvalState.init, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      change M * (defs.size + 2) * w + M * defs.size + 1 <
        M * (defs.size + 2) * w + M * defs.size + M + 2
      omega
    have hfuel' : fnPotential M defs.size st0 [pv] d.tree < fuel := Nat.lt_of_lt_of_le hpot hfuel
    exact evalFnAux_fuel_irrel cfg order defs M hM2 hDefsM
      (initialFuel defs d.tree w) fuel [] [pv] d.tree st0 hcf0 hrootM hpot hfuel'

private theorem evalDefRaw_upward (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (fuel wA wB : Nat)
    (hle : wA ≤ wB)
    (hno : (evalDefRaw cfg order defs d arg? fuel wA).1 ≠ .outOfWork) :
    let (rA, sA) := evalDefRaw cfg order defs d arg? fuel wA
    let (rB, sB) := evalDefRaw cfg order defs d arg? fuel wB
    rB = rA ∧ ShiftedBy (wB - wA) (wB - wA) sA sB := by
  unfold evalDefRaw at hno ⊢
  have hsh0 : ShiftedBy (wB - wA) (wB - wA) (EvalState.init defs.size wA) (EvalState.init defs.size wB) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [EvalState.init]; omega, by simp [EvalState.init]; omega⟩
  cases harg : d.arg with
  | none =>
    cases arg? with
    | none =>
      cases htree : d.tree with
      | body e =>
        simp only [harg, htree] at hno ⊢
        have ihe := evalExpAux_upward cfg order defs fuel [] true e hsh0 hno
        rcases hA : evalExpAux cfg order defs fuel [] true e (EvalState.init defs.size wA) with ⟨reA, _, sA1⟩
        rcases hB : evalExpAux cfg order defs fuel [] true e (EvalState.init defs.size wB) with ⟨reB, _, sB1⟩
        try rw [hA] at ihe
        try rw [hB] at ihe
        dsimp only at ihe ⊢
        exact ⟨ihe.1, ihe.2.2⟩
      | _ => exact ⟨rfl, hsh0⟩
    | some _ => exact ⟨rfl, hsh0⟩
  | some _ =>
    cases arg? with
    | none => exact ⟨rfl, hsh0⟩
    | some pv =>
      simp only [harg] at hno ⊢
      exact evalFnAux_upward cfg order defs fuel [] [pv] d.tree hsh0 hno

private theorem evalDefRaw_trim (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (fuel w u : Nat)
    (hno : (evalDefRaw cfg order defs d arg? fuel w).1 ≠ .outOfWork)
    (huW : u ≤ (evalDefRaw cfg order defs d arg? fuel w).2.workLeft)
    (huC : u ≤ (evalDefRaw cfg order defs d arg? fuel w).2.coldLeft)
    (hu_w : u ≤ w) :
    let (r, s) := evalDefRaw cfg order defs d arg? fuel w
    let (rT, sT) := evalDefRaw cfg order defs d arg? fuel (w - u)
    rT = r ∧ ShiftedBy u u sT s := by
  unfold evalDefRaw at hno huW huC ⊢
  have hsh0 : ShiftedBy u u (EvalState.init defs.size (w - u)) (EvalState.init defs.size w) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp [EvalState.init]; omega, by simp [EvalState.init]; omega⟩
  cases harg : d.arg with
  | none =>
    cases arg? with
    | none =>
      cases htree : d.tree with
      | body e =>
        simp only [harg, htree] at hno huW huC ⊢
        have ihe := evalExpAux_trim cfg order defs fuel [] true e hsh0 hno huW huC
        rcases h : evalExpAux cfg order defs fuel [] true e (EvalState.init defs.size w) with ⟨re, _, s1⟩
        rcases hT : evalExpAux cfg order defs fuel [] true e (EvalState.init defs.size (w - u)) with ⟨reT, _, sT1⟩
        try rw [h] at ihe
        try rw [hT] at ihe
        dsimp only at ihe ⊢
        exact ⟨ihe.1, ihe.2.2⟩
      | _ => exact ⟨rfl, hsh0⟩
    | some _ => exact ⟨rfl, hsh0⟩
  | some _ =>
    cases arg? with
    | none => exact ⟨rfl, hsh0⟩
    | some pv =>
      simp only [harg] at hno huW huC ⊢
      exact evalFnAux_trim cfg order defs fuel [] [pv] d.tree hsh0 hno huW huC

private theorem evalDefWith_eq_raw (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat) :
    (evalDefWith cfg order defs d arg? w).outcome =
      (let (raw, stF) := evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w
       (raw.toStepOutcome stF).1) := rfl

/-- Unified budget-threshold theorem for `evalDefWith`: any run that does not end in `.outOfWork`
has exact threshold cost `c = w - stF.remWork ≤ w`. -/
theorem evalDefWith_budget_threshold (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (arg? : Option State.PVal) (w : Nat)
    (hno_oow : (evalDefWith cfg order defs d arg? w).outcome ≠ .outOfWork) :
    let (raw, stF) := evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w
    let left := stF.remWork
    let c := w - left
    left ≤ w ∧ c ≤ w ∧
      (∀ w' ≥ c,
        (evalDefWith cfg order defs d arg? w').outcome =
          (match raw with
           | .val pv => .done pv.toVal (w' - c)
           | .noArm => .noArm
           | .outOfWork => .outOfWork
           | .typeErr | .fuelExhausted => .typeErr)) ∧
      (∀ w' < c, (evalDefWith cfg order defs d arg? w').outcome = .outOfWork) := by
  obtain ⟨hne_w, _⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w
    (initialFuel defs d.tree w) (Nat.le_refl _)
  rcases hrun : evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hne_w ⊢
  have hraw_no : raw ≠ .outOfWork := by
    intro ho; subst ho
    rw [evalDefWith_eq_raw, hrun] at hno_oow
    exact hno_oow rfl
  have hstep_w : stF.workLeft ≤ w ∧ stF.coldLeft ≤ w := by
    unfold evalDefRaw at hrun
    cases harg : d.arg with
    | none =>
      cases arg? with
      | none =>
        cases htree : d.tree with
        | body e =>
          simp only [harg, htree] at hrun
          have hs := evalExpAux_stateStep cfg order defs (initialFuel defs (.body e) w) [] true e
            (EvalState.init defs.size w)
          rcases he : evalExpAux cfg order defs (initialFuel defs (.body e) w) [] true e
            (EvalState.init defs.size w) with ⟨re, _, s1⟩
          try rw [he] at hs
          try rw [he] at hrun
          injection hrun with _ hs1; subst hs1
          exact ⟨hs.work_le, hs.cold_le⟩
        | _ =>
          simp only [harg, htree] at hrun
          injection hrun with _ hs; subst hs; simp [EvalState.init]
      | some _ =>
        simp only [harg] at hrun; injection hrun with _ hs; subst hs; simp [EvalState.init]
    | some _ =>
      cases arg? with
      | none =>
        simp only [harg] at hrun; injection hrun with _ hs; subst hs; simp [EvalState.init]
      | some pv =>
        simp only [harg] at hrun
        have hs := evalFnAux_stateStep cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
          (EvalState.init defs.size w)
        rw [hrun] at hs
        exact ⟨hs.work_le, hs.cold_le⟩
  let left := stF.remWork
  have hleft_w : left ≤ w := Nat.le_trans (Nat.min_le_left _ _) hstep_w.1
  let c := w - left
  refine ⟨hleft_w, by omega, ?_, ?_⟩
  · intro w' hw'
    let F := Nat.max (initialFuel defs d.tree w)
      (Nat.max (initialFuel defs d.tree c) (initialFuel defs d.tree w'))
    obtain ⟨_, heq_wF⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w F (Nat.le_max_left _ _)
    obtain ⟨_, heq_w'F⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w' F
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    rw [hrun] at heq_wF
    have hrunF : evalDefRaw cfg order defs d arg? F w = (raw, stF) := heq_wF.symm
    have htrim := evalDefRaw_trim cfg order defs d arg? F w left
      (by rw [hrunF]; exact hraw_no)
      (by rw [hrunF]; exact Nat.min_le_left _ _)
      (by rw [hrunF]; exact Nat.min_le_right _ _)
      hleft_w
    rcases hrunC : evalDefRaw cfg order defs d arg? F c with ⟨rawC, stC⟩
    simp only [hrunF, show w - left = c from rfl, hrunC] at htrim
    obtain ⟨rfl, hshC⟩ := And.intro htrim.1.symm htrim.2
    have hup := evalDefRaw_upward cfg order defs d arg? F c w' hw'
      (by rw [hrunC]; exact hraw_no)
    rcases hrunW' : evalDefRaw cfg order defs d arg? F w' with ⟨rawW', stW'⟩
    simp only [hrunC, hrunW'] at hup
    obtain ⟨rfl, hshW'⟩ := And.intro hup.1.symm hup.2
    rw [evalDefWith_eq_raw, heq_w'F, hrunW']
    cases raw with
    | val pv =>
      simp only [RawOutcome.toStepOutcome, StepOutcome.done.injEq, true_and]
      simp only [EvalState.remWork]
      have hwC := hshC.2.1; have hcC := hshC.2.2
      have hwW' := hshW'.2.1; have hcW' := hshW'.2.2
      have hmin : left = Nat.min stF.workLeft stF.coldLeft := rfl
      have := nat_min_spec stF.workLeft stF.coldLeft
      have := nat_min_spec stW'.workLeft stW'.coldLeft
      omega
    | noArm => rfl
    | outOfWork => exact absurd rfl hraw_no
    | typeErr => rfl
    | fuelExhausted => exact absurd rfl hne_w
  · intro w' hw'_lt
    by_cases h_oow : (evalDefWith cfg order defs d arg? w').outcome = .outOfWork
    · exact h_oow
    · exfalso
      let F := Nat.max (initialFuel defs d.tree w)
        (Nat.max (initialFuel defs d.tree c) (initialFuel defs d.tree w'))
      obtain ⟨_, heq_wF⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w F (Nat.le_max_left _ _)
      obtain ⟨_, heq_w'F⟩ := evalDefRaw_fuel_irrel cfg order defs d arg? w' F
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      rw [hrun] at heq_wF
      have hrunF : evalDefRaw cfg order defs d arg? F w = (raw, stF) := heq_wF.symm
      have htrim := evalDefRaw_trim cfg order defs d arg? F w left
        (by rw [hrunF]; exact hraw_no)
        (by rw [hrunF]; exact Nat.min_le_left _ _)
        (by rw [hrunF]; exact Nat.min_le_right _ _)
        hleft_w
      rcases hrunC : evalDefRaw cfg order defs d arg? F c with ⟨rawC, stC⟩
      simp only [hrunF, show w - left = c from rfl, hrunC] at htrim
      obtain ⟨rfl, hshC⟩ := And.intro htrim.1.symm htrim.2
      rcases hrunW'_init : evalDefRaw cfg order defs d arg? (initialFuel defs d.tree w') w' with ⟨rawW', stW'_i⟩
      have hrawW'_no : rawW' ≠ .outOfWork := by
        intro ho; subst ho
        rw [evalDefWith_eq_raw, hrunW'_init] at h_oow
        exact h_oow rfl
      rw [hrunW'_init] at heq_w'F
      have hrunW' : evalDefRaw cfg order defs d arg? F w' = (rawW', stW'_i) := heq_w'F.symm
      have hup := evalDefRaw_upward cfg order defs d arg? F w' c (by omega)
        (by rw [hrunW']; exact hrawW'_no)
      simp only [hrunW', hrunC] at hup
      obtain ⟨_, hshWC⟩ := hup
      have hwC := hshC.2.1; have hcC := hshC.2.2
      have hwWC := hshWC.2.1; have hcWC := hshWC.2.2
      have hmin : left = Nat.min stF.workLeft stF.coldLeft := rfl
      have := nat_min_spec stF.workLeft stF.coldLeft
      omega

/-- **Crown Jewel #2a (`oneCost`)**: Exact cost determinism on `.done v' left`. -/
theorem oneCost (defs : Array Def) (d : Def) (v : Val) (w : Nat) {v' : Val} {left : Nat}
    (hdone : (eval defs d v w).outcome = .done v' left) :
    left ≤ w ∧
      (∀ w' ≥ w - left, (eval defs d v w').outcome = .done v' (w' - (w - left))) ∧
      (∀ w' < w - left, (eval defs d v w').outcome = .outOfWork) := by
  have hno : (eval defs d v w).outcome ≠ .outOfWork := by rw [hdone]; exact StepOutcome.noConfusion
  have hth := evalDefWith_budget_threshold FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w hno
  obtain ⟨hne_w, _⟩ := evalDefRaw_fuel_irrel FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w (initialFuel defs d.tree w) (Nat.le_refl _)
  rcases hrun : evalDefRaw FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v))
    (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hth hne_w
  have hout := evalDefWith_eq_raw FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v)) w
  change (eval defs d v w).outcome = _ at hout
  rw [hdone, hrun] at hout
  cases raw with
  | val pv =>
    simp only [RawOutcome.toStepOutcome, StepOutcome.done.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    exact ⟨hth.1, hth.2.2.1, hth.2.2.2⟩
  | noArm | outOfWork | typeErr => nomatch hout
  | fuelExhausted => exact absurd rfl hne_w

/-- **Crown Jewel #2b (`oneArm`)**: Exact cost determinism on `.noArm`. -/
theorem oneArm (defs : Array Def) (d : Def) (v : Val) (w : Nat)
    (hnoArm : (eval defs d v w).outcome = .noArm) :
    ∃ c ≤ w,
      (∀ w' ≥ c, (eval defs d v w').outcome = .noArm) ∧
      (∀ w' < c, (eval defs d v w').outcome = .outOfWork) := by
  have hno : (eval defs d v w).outcome ≠ .outOfWork := by rw [hnoArm]; exact StepOutcome.noConfusion
  have hth := evalDefWith_budget_threshold FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w hno
  obtain ⟨hne_w, _⟩ := evalDefRaw_fuel_irrel FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w (initialFuel defs d.tree w) (Nat.le_refl _)
  rcases hrun : evalDefRaw FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v))
    (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hth hne_w
  have hout := evalDefWith_eq_raw FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v)) w
  change (eval defs d v w).outcome = _ at hout
  rw [hnoArm, hrun] at hout
  cases raw with
  | noArm => exact ⟨w - stF.remWork, hth.2.1, hth.2.2.1, hth.2.2.2⟩
  | val _ | outOfWork | typeErr => nomatch hout
  | fuelExhausted => exact absurd rfl hne_w

/-- **Crown Jewel #2c (`oneTypeErr`)**: Exact cost determinism on `.typeErr` (for untyped ASTs). -/
theorem oneTypeErr (defs : Array Def) (d : Def) (v : Val) (w : Nat)
    (hterr : (eval defs d v w).outcome = .typeErr) :
    ∃ c ≤ w,
      (∀ w' ≥ c, (eval defs d v w').outcome = .typeErr) ∧
      (∀ w' < c, (eval defs d v w').outcome = .outOfWork) := by
  have hno : (eval defs d v w).outcome ≠ .outOfWork := by rw [hterr]; exact StepOutcome.noConfusion
  have hth := evalDefWith_budget_threshold FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w hno
  obtain ⟨hne_w, _⟩ := evalDefRaw_fuel_irrel FarConfig.default .leftToRight defs d
    (some (State.PVal.ofKept v)) w (initialFuel defs d.tree w) (Nat.le_refl _)
  rcases hrun : evalDefRaw FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v))
    (initialFuel defs d.tree w) w with ⟨raw, stF⟩
  simp only [hrun] at hth hne_w
  have hout := evalDefWith_eq_raw FarConfig.default .leftToRight defs d (some (State.PVal.ofKept v)) w
  change (eval defs d v w).outcome = _ at hout
  rw [hterr, hrun] at hout
  cases raw with
  | typeErr => exact ⟨w - stF.remWork, hth.2.1, hth.2.2.1, hth.2.2.2⟩
  | val _ | noArm | outOfWork => nomatch hout
  | fuelExhausted => exact absurd rfl hne_w

/-! ## Section 3: Progress & Type Preservation (`typed_never_typeErr` & `preservation`) -/

/-- Well-typed + provenance-closed runtime value invariant. -/
def ValOk (tbl : TyTable) (pv : State.PVal) (T : Ty) : Prop :=
  HasTy tbl pv.toVal T ∧ State.PVal.KeptClosed pv

private theorem valOk_of_tyEq (tbl : TyTable) {pv : State.PVal} {T1 T2 : Ty}
    (heq : tyEq tbl T1 T2 = true) (hv : ValOk tbl pv T1) : ValOk tbl pv T2 :=
  ⟨hasTy_of_tyEq tbl heq hv.1, hv.2⟩

private theorem keptClosed_tup_parts {orig : State.Origin} {a b : State.PVal}
    (h : State.PVal.KeptClosed (.tup orig a b)) :
    State.PVal.KeptClosed a ∧ State.PVal.KeptClosed b := by
  cases orig with
  | kept => exact ⟨h.1.keptClosed, h.2.keptClosed⟩
  | fresh _ => exact h

private theorem keptClosed_inj_inner {orig : State.Origin} {side : Bool} {a : State.PVal}
    (h : State.PVal.KeptClosed (.inj orig side a)) : State.PVal.KeptClosed a := by
  cases orig with
  | kept => exact h.keptClosed
  | fresh _ => exact h

private theorem keptClosed_allocInj (side : Bool) {a : State.PVal} (st : EvalState)
    (ha : State.PVal.KeptClosed a) : State.PVal.KeptClosed (allocInj side a st).1 := by
  unfold allocInj
  cases injHasCell a <;> exact ha

private theorem toVal_allocInj (side : Bool) (a : State.PVal) (st : EvalState) :
    (allocInj side a st).1.toVal = .inj side a.toVal := by
  unfold allocInj
  cases injHasCell a <;> rfl

/-- Environment typing invariant without expression-specific linearity counts (used in `Fn` nodes,
where every bound entry starts with `used = false`). -/
structure EnvFreshOk (tbl : TyTable) (ctx : List (Ty × Use)) (env : List EnvEntry) : Prop where
  len_eq : env.length = ctx.length
  entry_ok : ∀ i (hi : i < env.length),
    let ct := ctx[i]'(by omega)
    (env[i]'hi).use = ct.2 ∧ (env[i]'hi).used = false ∧ ValOk tbl (env[i]'hi).val ct.1

/-- Expression-scoped environment typing + remaining linear capability budget. -/
structure EnvExpOk (tbl : TyTable) (ctx : List (Ty × Use)) (env : List EnvEntry) (e : Exp) : Prop where
  len_eq : env.length = ctx.length
  entry_ok : ∀ i (hi : i < env.length),
    let ct := ctx[i]'(by omega)
    (env[i]'hi).use = ct.2 ∧
      ValOk tbl (env[i]'hi).val ct.1 ∧
      (ct.2 = .never → countVar i e = 0) ∧
      (ct.2 = .once → countVar i e ≤ (if (env[i]'hi).used then 0 else 1))

/-- Postcondition relating `env` to `env'` across successful evaluation of `e`. -/
structure EnvPreserved (env env' : List EnvEntry) (e : Exp) : Prop where
  len_eq : env'.length = env.length
  entry_ok : ∀ i (hi : i < env.length),
    (env'[i]'(by omega)).val = (env[i]'hi).val ∧
    (env'[i]'(by omega)).use = (env[i]'hi).use ∧
    (countVar i e = 0 → (env'[i]'(by omega)).used = (env[i]'hi).used)

private theorem envExpOk_of_fresh (tbl : TyTable) {ctx : List (Ty × Use)} {env : List EnvEntry}
    {e : Exp} (hf : EnvFreshOk tbl ctx env) (hlin : checkLinear ctx e = true) :
    EnvExpOk tbl ctx env e := by
  have hiff := (checkLinear_iff ctx e).mp hlin
  refine ⟨hf.1, fun i hi => ?_⟩
  have hfi := hf.2 i hi
  have hi_ctx : i < ctx.length := by have := hf.1; omega
  have hli := hiff i hi_ctx
  refine ⟨hfi.1, hfi.2.2, ?_, ?_⟩
  · intro hnev
    rw [hnev] at hli
    simpa [Use.allows] using hli
  · intro honce
    rw [honce] at hli
    have hc1 : countVar i e = 1 := by simpa [Use.allows] using hli
    rw [hfi.2.1, hc1]
    decide

private theorem envExpOk_split {tbl : TyTable} {ctx : List (Ty × Use)} {env : List EnvEntry}
    {e1 e2 e : Exp}
    (h12 : ∀ i, countVar i e1 + countVar i e2 = countVar i e)
    (hok : EnvExpOk tbl ctx env e) :
    EnvExpOk tbl ctx env e1 ∧
      (∀ {env1}, EnvPreserved env env1 e1 → EnvExpOk tbl ctx env1 e2) := by
  refine ⟨⟨hok.1, fun i hi => ?_⟩, fun hp => ⟨hp.1.trans hok.1, fun i hi1 => ?_⟩⟩
  · obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi
    have hc := h12 i
    exact ⟨hu, hv, fun hn => by have := hnev hn; omega, fun ho => by have := honce ho; omega⟩
  · have hi : i < env.length := by have := hp.1; omega
    obtain ⟨hu, hv, hnev, honce⟩ := hok.2 i hi
    obtain ⟨hval_eq, huse_eq, hunused⟩ := hp.2 i hi
    have hc : countVar i e1 + countVar i e2 = countVar i e := h12 i
    refine ⟨huse_eq.trans hu, hval_eq ▸ hv, fun hn => by have := hnev hn; omega, fun ho => ?_⟩
    have hob := honce ho
    by_cases hc2 : countVar i e2 = 0
    · omega
    · have hc1_0 : countVar i e1 = 0 := by
        cases h_u : (env[i]'hi).used <;> simp only [h_u, Bool.false_eq_true, ↓reduceIte] at hob <;> omega
      have hused_eq := hunused hc1_0
      rw [hused_eq]
      omega

private theorem envPreserved_pair {env env1 env2 : List EnvEntry} {a b : Exp}
    (hp1 : EnvPreserved env env1 a) (hp2 : EnvPreserved env1 env2 b)
    (hsum : ∀ i, countVar i a + countVar i b = 0 → countVar i a = 0 ∧ countVar i b = 0) :
    EnvPreserved env env2 (.tup a b) := by
  refine ⟨hp2.1.trans hp1.1, fun i hi => ?_⟩
  have hi1 : i < env1.length := by have := hp1.1; omega
  obtain ⟨v1, u1, z1⟩ := hp1.2 i hi
  obtain ⟨v2, u2, z2⟩ := hp2.2 i hi1
  refine ⟨v2.trans v1, u2.trans u1, fun hz => ?_⟩
  simp only [countVar] at hz
  obtain ⟨za, zb⟩ := hsum i hz
  exact (z2 zb).trans (z1 za)

private theorem pval_u64_is_num {tbl : TyTable} {pv : State.PVal}
    (h : HasTy tbl pv.toVal .u64) : ∃ x : UInt64, pv = .num x := by
  cases pv with
  | num x => exact ⟨x, rfl⟩
  | one => simp [State.PVal.toVal, HasTy] at h
  | tup _ _ _ => obtain ⟨_, _, hs, _⟩ := h; simp at hs
  | inj _ side _ => cases side <;> (obtain ⟨_, _, hs, _⟩ := h; simp at hs)

private inductive ValListOk (tbl : TyTable) : List State.PVal → List Ty → Prop where
  | nil : ValListOk tbl [] []
  | cons {v T vs Ts} : ValOk tbl v T → ValListOk tbl vs Ts → ValListOk tbl (v :: vs) (T :: Ts)

mutual

/-- Structural type safety (`res ≠ .typeErr` and `ValOk` preservation) for `evalExpAux`. -/
theorem evalExpAux_type_sound (tbl : TyTable) (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (hdefs : checkDefs tbl defs = true) :
    ∀ (fuel : Nat) (constBound : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
      (isTail : Bool) (e : Exp) (expected : Ty) (st : EvalState),
      constBound ≤ defs.size →
      (isTail = true → constBound ≤ st.constFuel) →
      checkExp tbl defs constBound ctx e expected = true →
      EnvExpOk tbl ctx env e →
      let (res, env', _) := evalExpAux cfg order defs fuel env isTail e st
      res ≠ .typeErr ∧
        (∀ pv, res = .val pv → ValOk tbl pv expected ∧ EnvPreserved env env' e)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
  | fuel + 1, cb, ctx, env, isTail, e, expected, st, hcb, htail_cf, hchk, henv => by
    cases e with
    | one =>
      simp only [checkExp, beq_iff_eq] at hchk
      simp only [evalExpAux]
      refine ⟨RawOutcome.noConfusion, fun pv hpv => ?_⟩
      injection hpv with hpv; subst hpv
      exact ⟨⟨hchk, trivial⟩, ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
    | num n =>
      simp only [checkExp, beq_iff_eq] at hchk
      simp only [evalExpAux]
      cases chargeWork defs.size 1 st with
      | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
      | some st' =>
        dsimp only
        refine ⟨RawOutcome.noConfusion, fun pv hpv => ?_⟩
        injection hpv with hpv; subst hpv
        exact ⟨⟨hchk, trivial⟩, ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
    | var i =>
      simp only [checkExp] at hchk
      cases hci : ctx[i]? with
      | none => simp [hci] at hchk
      | some pair =>
        rcases pair with ⟨varTy, u⟩
        simp only [hci] at hchk
        have hi_ctx : i < ctx.length := by
          by_cases hlt : i < ctx.length
          · exact hlt
          · have := List.getElem?_eq_none (Nat.le_of_not_lt hlt); rw [hci] at this; nomatch this
        have hi_env : i < env.length := by have := henv.1; omega
        have hct_eq : ctx[i]'hi_ctx = (varTy, u) := by
          have := List.getElem?_eq_getElem hi_ctx
          rw [hci] at this; injection this with h; exact h.symm
        obtain ⟨huse, hvalOk, hnev, honce⟩ := henv.2 i hi_env
        simp only [hct_eq] at huse hvalOk hnev honce
        have hvalExp : ValOk tbl (env[i]'hi_env).val expected := valOk_of_tyEq tbl hchk hvalOk
        simp only [evalExpAux, List.getElem?_eq_getElem hi_env, huse]
        have hset_pres : ∀ eNew : EnvEntry,
            eNew.val = (env[i]'hi_env).val → eNew.use = (env[i]'hi_env).use →
            EnvPreserved env (env.set i eNew) (.var i) := by
          intro eNew hv hu
          refine ⟨by simp, fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self, hv, hu, true_and]
            intro hc0; simp [countVar] at hc0
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact ⟨rfl, rfl, fun _ => rfl⟩
        cases u with
        | never =>
          exfalso; have := hnev rfl; simp [countVar] at this
        | once =>
          have hc1 := honce rfl
          simp only [countVar, beq_self_eq_true, ↓reduceIte] at hc1
          cases hused : (env[i]'hi_env).used
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨RawOutcome.noConfusion, fun pv hpv => ?_⟩
            injection hpv with hpv; subst hpv
            exact ⟨hvalExp, hset_pres _ rfl huse.symm⟩
          · rw [hused] at hc1; simp at hc1
        | many =>
          cases hused : (env[i]'hi_env).used
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨RawOutcome.noConfusion, fun pv hpv => ?_⟩
            injection hpv with hpv; subst hpv
            exact ⟨hvalExp, hset_pres _ rfl huse.symm⟩
          · simp only [↓reduceIte]
            cases chargeWork defs.size 1 st with
            | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | some st' =>
              dsimp only
              refine ⟨RawOutcome.noConfusion, fun pv hpv => ?_⟩
              injection hpv with hpv; subst hpv
              exact ⟨hvalExp, ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩⟩
    | inj side sub =>
      simp only [checkExp] at hchk
      cases hs : shapeForm tbl expected with
      | none => simp [hs] at hchk
      | some u =>
        cases u with
        | bot | top | u64 | ref _ | and _ _ => simp [hs] at hchk
        | sum A B =>
          simp only [hs] at hchk
          have henv_sub : EnvExpOk tbl ctx env sub := ⟨henv.1, fun i hi => henv.2 i hi⟩
          have ih := evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx env false sub
            (if side then B else A) st hcb (fun h => nomatch h) hchk henv_sub
          simp only [evalExpAux]
          rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
          simp only [h1] at ih
          cases res with
          | val pv =>
            obtain ⟨hv_sub, hp_sub⟩ := ih.2 pv rfl
            dsimp only
            cases chargeWork defs.size 1 st1 with
            | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | some st2 =>
              dsimp only
              refine ⟨RawOutcome.noConfusion, fun pv' hpv' => ?_⟩
              injection hpv' with hpv'; subst hpv'
              have hkc' : State.PVal.KeptClosed (allocInj side pv st2).1 :=
                keptClosed_allocInj side st2 hv_sub.2
              have hty' : HasTy tbl (allocInj side pv st2).1.toVal expected := by
                rw [toVal_allocInj]
                cases side
                · exact ⟨A, B, hs, hv_sub.1⟩
                · exact ⟨A, B, hs, hv_sub.1⟩
              exact ⟨⟨hty', hkc'⟩, ⟨hp_sub.1, hp_sub.2⟩⟩
          | typeErr => exact absurd rfl ih.1
          | noArm | outOfWork | fuelExhausted =>
            exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
    | tup a b =>
      simp only [checkExp] at hchk
      cases hs : shapeForm tbl expected with
      | none => simp [hs] at hchk
      | some u =>
        cases u with
        | bot | top | u64 | ref _ | sum _ _ => simp [hs] at hchk
        | and A B =>
          simp only [hs, Bool.and_eq_true] at hchk
          obtain ⟨hchkA, hchkB⟩ := hchk
          simp only [evalExpAux]
          cases order with
          | leftToRight =>
            obtain ⟨henvA, hnextB⟩ := envExpOk_split (fun _ => rfl) henv
            have iha := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs fuel cb ctx env
              false a A st hcb (fun h => nomatch h) hchkA henvA
            rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
            simp only [ha] at iha
            cases ra with
            | val pva =>
              obtain ⟨hva, hpa⟩ := iha.2 pva rfl
              dsimp only
              have ihb := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs fuel cb ctx env1
                false b B st1 hcb (fun h => nomatch h) hchkB (hnextB hpa)
              rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
              simp only [hb] at ihb
              cases rb with
              | val pvb =>
                obtain ⟨hvb, hpb⟩ := ihb.2 pvb rfl
                dsimp only
                cases chargeWork defs.size 1 st2 with
                | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
                | some st3 =>
                  dsimp only
                  refine ⟨RawOutcome.noConfusion, fun pvt hpvt => ?_⟩
                  injection hpvt with hpvt; subst hpvt
                  exact ⟨⟨⟨A, B, hs, hva.1, hvb.1⟩, ⟨hva.2, hvb.2⟩⟩,
                         envPreserved_pair hpa hpb (fun _ hz => ⟨by omega, by omega⟩)⟩
              | typeErr => exact absurd rfl ihb.1
              | noArm | outOfWork | fuelExhausted =>
                exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | typeErr => exact absurd rfl iha.1
            | noArm | outOfWork | fuelExhausted =>
              exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
          | rightToLeft =>
            obtain ⟨henvB, hnextA⟩ := envExpOk_split (e1 := b) (e2 := a)
              (fun i => by simp [countVar]; omega) henv
            have ihb := evalExpAux_type_sound tbl cfg .rightToLeft defs hdefs fuel cb ctx env
              false b B st hcb (fun h => nomatch h) hchkB henvB
            rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
            simp only [hb] at ihb
            cases rb with
            | val pvb =>
              obtain ⟨hvb, hpb⟩ := ihb.2 pvb rfl
              dsimp only
              have iha := evalExpAux_type_sound tbl cfg .rightToLeft defs hdefs fuel cb ctx env1
                false a A st1 hcb (fun h => nomatch h) hchkA (hnextA hpb)
              rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
              simp only [ha] at iha
              cases ra with
              | val pva =>
                obtain ⟨hva, hpa⟩ := iha.2 pva rfl
                dsimp only
                cases chargeWork defs.size 1 st2 with
                | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
                | some st3 =>
                  dsimp only
                  refine ⟨RawOutcome.noConfusion, fun pvt hpvt => ?_⟩
                  injection hpvt with hpvt; subst hpvt
                  have hpres : EnvPreserved env env2 (.tup a b) := by
                    have hp_ba := envPreserved_pair hpb hpa (fun _ hz => ⟨by omega, by omega⟩)
                    refine ⟨hp_ba.1, fun i hi => ?_⟩
                    obtain ⟨v, u, z⟩ := hp_ba.2 i hi
                    exact ⟨v, u, fun hz => z (by simp [countVar] at hz ⊢; omega)⟩
                  exact ⟨⟨⟨A, B, hs, hva.1, hvb.1⟩, ⟨hva.2, hvb.2⟩⟩, hpres⟩
              | typeErr => exact absurd rfl iha.1
              | noArm | outOfWork | fuelExhausted =>
                exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | typeErr => exact absurd rfl ihb.1
            | noArm | outOfWork | fuelExhausted =>
              exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
    | opr op a b =>
      simp only [checkExp, Bool.and_eq_true] at hchk
      obtain ⟨⟨hresOk, hchkA⟩, hchkB⟩ := hchk
      have hop_res : ∀ (x y : UInt64), ValOk tbl (opValToPVal (op.apply x y)) expected := by
        intro x y
        refine ⟨?_, keptClosed_opValToPVal _⟩
        rw [toVal_opValToPVal]
        rcases Op.apply_shape op x y with ⟨hcmp, bval, hbval⟩ | ⟨hncmp, nval, hnval⟩
        · rw [hbval]
          simp only [hcmp, ↓reduceIte] at hresOk
          cases hs : shapeForm tbl expected with
          | none => simp [hs] at hresOk
          | some u =>
            cases u with
            | bot | top | u64 | ref _ | and _ _ => simp [hs] at hresOk
            | sum A B =>
              simp only [hs, Bool.and_eq_true, beq_iff_eq] at hresOk
              exact hasTy_ofBool tbl bval hs hresOk.1 hresOk.2
        · rw [hnval]
          simp only [hncmp, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hresOk
          exact hresOk
      have henv_tup : EnvExpOk tbl ctx env (.tup a b) := ⟨henv.1, fun i hi => henv.2 i hi⟩
      simp only [evalExpAux]
      cases order with
      | leftToRight =>
        obtain ⟨henvA, hnextB⟩ := envExpOk_split (fun _ => rfl) henv_tup
        have iha := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs fuel cb ctx env
          false a .u64 st hcb (fun h => nomatch h) hchkA henvA
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha
        cases ra with
        | val pva =>
          obtain ⟨hva, hpa⟩ := iha.2 pva rfl
          obtain ⟨xa, rfl⟩ := pval_u64_is_num hva.1
          dsimp only
          have ihb := evalExpAux_type_sound tbl cfg .leftToRight defs hdefs fuel cb ctx env1
            false b .u64 st1 hcb (fun h => nomatch h) hchkB (hnextB hpa)
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb
          cases rb with
          | val pvb =>
            obtain ⟨hvb, hpb⟩ := ihb.2 pvb rfl
            obtain ⟨xb, rfl⟩ := pval_u64_is_num hvb.1
            dsimp only
            cases chargeWork defs.size 1 st2 with
            | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | some st3 =>
              dsimp only
              refine ⟨RawOutcome.noConfusion, fun pvr hpvr => ?_⟩
              injection hpvr with hpvr; subst hpvr
              have hp_ab := envPreserved_pair hpa hpb (fun _ hz => ⟨by omega, by omega⟩)
              exact ⟨hop_res xa xb, ⟨hp_ab.1, fun i hi => hp_ab.2 i hi⟩⟩
          | typeErr => exact absurd rfl ihb.1
          | noArm | outOfWork | fuelExhausted =>
            exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
        | typeErr => exact absurd rfl iha.1
        | noArm | outOfWork | fuelExhausted =>
          exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
      | rightToLeft =>
        obtain ⟨henvB, hnextA⟩ := envExpOk_split (e1 := b) (e2 := a)
          (fun i => by simp [countVar]; omega) henv_tup
        have ihb := evalExpAux_type_sound tbl cfg .rightToLeft defs hdefs fuel cb ctx env
          false b .u64 st hcb (fun h => nomatch h) hchkB henvB
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb
        cases rb with
        | val pvb =>
          obtain ⟨hvb, hpb⟩ := ihb.2 pvb rfl
          obtain ⟨xb, rfl⟩ := pval_u64_is_num hvb.1
          dsimp only
          have iha := evalExpAux_type_sound tbl cfg .rightToLeft defs hdefs fuel cb ctx env1
            false a .u64 st1 hcb (fun h => nomatch h) hchkA (hnextA hpb)
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha
          cases ra with
          | val pva =>
            obtain ⟨hva, hpa⟩ := iha.2 pva rfl
            obtain ⟨xa, rfl⟩ := pval_u64_is_num hva.1
            dsimp only
            cases chargeWork defs.size 1 st2 with
            | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | some st3 =>
              dsimp only
              refine ⟨RawOutcome.noConfusion, fun pvr hpvr => ?_⟩
              injection hpvr with hpvr; subst hpvr
              have hp_ba := envPreserved_pair hpb hpa (fun _ hz => ⟨by omega, by omega⟩)
              have hpres : EnvPreserved env env2 (.opr op a b) := by
                refine ⟨hp_ba.1, fun i hi => ?_⟩
                obtain ⟨v, u, z⟩ := hp_ba.2 i hi
                exact ⟨v, u, fun hz => z (by simp [countVar] at hz ⊢; omega)⟩
              exact ⟨hop_res xa xb, hpres⟩
          | typeErr => exact absurd rfl iha.1
          | noArm | outOfWork | fuelExhausted =>
            exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
        | typeErr => exact absurd rfl ihb.1
        | noArm | outOfWork | fuelExhausted =>
          exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
    | call f arg =>
      simp only [checkExp] at hchk
      cases hdf : defs[f]? with
      | none => simp [hdf] at hchk
      | some df =>
        simp only [hdf] at hchk
        cases hargTy : df.arg with
        | none => simp [hargTy] at hchk
        | some argTy =>
          simp only [hargTy, Bool.and_eq_true] at hchk
          obtain ⟨hretEq, hchkArg⟩ := hchk
          have hf_lt : f < defs.size := by
            by_cases hlt : f < defs.size
            · exact hlt
            · have := Array.getElem?_eq_none (Nat.le_of_not_lt hlt); rw [hdf] at this; nomatch this
          have hdf_eq : defs[f]'hf_lt = df := by
            have := Array.getElem?_eq_getElem hf_lt
            rw [hdf] at this; injection this with h; exact h.symm
          have hdf_chk : checkFn tbl defs defs.size [] [argTy] df.ret df.tree = true := by
            have hd := (checkDefs_iff tbl defs).mp hdefs f hf_lt
            rw [hdf_eq] at hd
            simpa [checkDefAt, hargTy] using hd
          have henv_arg : EnvExpOk tbl ctx env arg := ⟨henv.1, fun i hi => henv.2 i hi⟩
          have iha := evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
            false arg argTy st hcb (fun h => nomatch h) hchkArg henv_arg
          simp only [evalExpAux]
          rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
          simp only [ha] at iha
          cases rarg with
          | val pv =>
            obtain ⟨hvpv, hpa⟩ := iha.2 pv rfl
            have hfresh0 : EnvFreshOk tbl [] [] := ⟨rfl, fun _ h => nomatch h⟩
            have htodo1 : ValListOk tbl [pv] [argTy] := .cons hvpv .nil
            dsimp only
            cases isTail
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases chargeWork defs.size 1 st1 with
              | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
              | some st2 =>
                simp only [hdf, hargTy, Option.isSome_some, ↓reduceIte]
                let stCall := { st2 with
                  stackDepth := st2.stackDepth + 1
                  peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have ihf := evalFnAux_type_sound tbl cfg order defs hdefs fuel defs.size
                  [] [] [pv] [argTy] df.ret df.tree stCall (Nat.le_refl _) (fun h => nomatch h)
                  hdf_chk hfresh0 htodo1
                rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree stCall with ⟨rf, st3⟩
                simp only [hf] at ihf
                exact ⟨ihf.1, fun pvr hpvr => ⟨valOk_of_tyEq tbl hretEq (ihf.2 pvr hpvr), ⟨hpa.1, hpa.2⟩⟩⟩
            · simp only [↓reduceIte, hdf, hargTy, Option.isSome_some]
              have ihf := evalFnAux_type_sound tbl cfg order defs hdefs fuel defs.size
                [] [] [pv] [argTy] df.ret df.tree st1 (Nat.le_refl _) (fun h => nomatch h)
                hdf_chk hfresh0 htodo1
              rcases hf : evalFnAux cfg order defs fuel [] [pv] df.tree st1 with ⟨rf, st2⟩
              simp only [hf] at ihf
              exact ⟨ihf.1, fun pvr hpvr => ⟨valOk_of_tyEq tbl hretEq (ihf.2 pvr hpvr), ⟨hpa.1, hpa.2⟩⟩⟩
          | typeErr => exact absurd rfl iha.1
          | noArm | outOfWork | fuelExhausted =>
            exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
    | const c =>
      simp only [checkExp, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hc_lt_cb, hchk_dc⟩ := hchk
      cases hdc : defs[c]? with
      | none => simp [hdc] at hchk_dc
      | some dc =>
        simp only [hdc] at hchk_dc
        have hc_lt : c < defs.size := Nat.lt_of_lt_of_le hc_lt_cb hcb
        have hdc_eq : defs[c]'hc_lt = dc := by
          have := Array.getElem?_eq_getElem hc_lt
          rw [hdc] at this; injection this with h; exact h.symm
        have hdc_def := (checkDefs_iff tbl defs).mp hdefs c hc_lt
        rw [hdc_eq] at hdc_def
        rcases dc with ⟨arg, ret, tree⟩
        cases arg with
        | some _ => simp at hchk_dc
        | none =>
          simp only at hchk_dc
          simp only [checkDefAt] at hdc_def
          cases tree with
          | lam _ _ | uni _ | get _ | mat _ _ => simp at hdc_def
          | body ec =>
            have henv_empty : EnvExpOk tbl [] [] ec := ⟨rfl, fun _ h => nomatch h⟩
            have hpres_id : EnvPreserved env env (.const c) :=
              ⟨rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
            simp only [evalExpAux]
            cases isTail
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hcw : chargeWork defs.size 1 st with
              | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
              | some st1 =>
                obtain ⟨_, _, hcf1_eq⟩ := chargeWork_step hcw
                simp only [hdc]
                let stCall := { st1 with
                  stackDepth := st1.stackDepth + 1
                  peakStack := Nat.max st1.peakStack (st1.stackDepth + 1) }
                have hcf_c : c ≤ stCall.constFuel := by
                  simp [stCall, hcf1_eq (by decide)]; omega
                have ihe := evalExpAux_type_sound tbl cfg order defs hdefs fuel c [] []
                  true ec ret stCall (by omega) (fun _ => hcf_c) hdc_def henv_empty
                rcases he : evalExpAux cfg order defs fuel [] true ec stCall with ⟨rc, _, st2⟩
                simp only [he] at ihe
                exact ⟨ihe.1, fun pvr hpvr => ⟨valOk_of_tyEq tbl hchk_dc (ihe.2 pvr hpvr).1, hpres_id⟩⟩
            · simp only [↓reduceIte]
              have hcb_cf := htail_cf rfl
              have hcf_pos : st.constFuel ≠ 0 := by omega
              have hcf_beq : (st.constFuel == 0) = false := beq_eq_false_iff_ne.mpr hcf_pos
              simp only [hcf_beq, Bool.false_eq_true, ↓reduceIte, hdc]
              let st1 := { st with constFuel := st.constFuel - 1 }
              have hcf_c : c ≤ st1.constFuel := by simp [st1]; omega
              have ihe := evalExpAux_type_sound tbl cfg order defs hdefs fuel c [] []
                true ec ret st1 (by omega) (fun _ => hcf_c) hdc_def henv_empty
              rcases he : evalExpAux cfg order defs fuel [] true ec st1 with ⟨rc, _, st2⟩
              simp only [he] at ihe
              exact ⟨ihe.1, fun pvr hpvr => ⟨valOk_of_tyEq tbl hchk_dc (ihe.2 pvr hpvr).1, hpres_id⟩⟩

/-- Structural type safety (`res ≠ .typeErr` and `ValOk` preservation) for `evalFnAux`. -/
theorem evalFnAux_type_sound (tbl : TyTable) (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (hdefs : checkDefs tbl defs = true) :
    ∀ (fuel : Nat) (constBound : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
      (todo : List State.PVal) (todoTys : List Ty) (retTy : Ty) (fn : Fn) (st : EvalState),
      constBound ≤ defs.size →
      (todo = [] → constBound ≤ st.constFuel) →
      checkFn tbl defs constBound ctx todoTys retTy fn = true →
      EnvFreshOk tbl ctx env →
      ValListOk tbl todo todoTys →
      let (res, _) := evalFnAux cfg order defs fuel env todo fn st
      res ≠ .typeErr ∧ (∀ pv, res = .val pv → ValOk tbl pv retTy)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
  | fuel + 1, cb, ctx, env, todo, todoTys, retTy, fn, st, hcb, hcf_empty, hchk, henv, htodo => by
    cases fn with
    | body e =>
      simp only [checkFn, Bool.and_eq_true] at hchk
      obtain ⟨⟨hemp, hchkE⟩, hlin⟩ := hchk
      cases htodo with
      | cons _ _ => simp at hemp
      | nil =>
        simp only [evalFnAux]
        have ihe := evalExpAux_type_sound tbl cfg order defs hdefs fuel cb ctx env true e retTy st
          hcb (fun _ => hcf_empty rfl) hchkE (envExpOk_of_fresh tbl henv hlin)
        rcases he : evalExpAux cfg order defs fuel env true e st with ⟨re, _, st1⟩
        simp only [he] at ihe
        exact ⟨ihe.1, fun pv hpv => (ihe.2 pv hpv).1⟩
    | lam use body =>
      cases htodo with
      | nil => simp [checkFn] at hchk
      | cons hv hrest =>
        rename_i pv T rest restTys
        simp only [checkFn] at hchk
        simp only [evalFnAux]
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
        | some st1 =>
          obtain ⟨_, _, hcf1_eq⟩ := chargeWork_step hcw
          have henv' : EnvFreshOk tbl ((T, use) :: ctx)
              ({ val := pv, use := use, used := false } :: env) := by
            refine ⟨by simp [henv.1], fun i hi => ?_⟩
            cases i with
            | zero => exact ⟨rfl, rfl, hv⟩
            | succ j =>
              have hj : j < env.length := by simp at hi; omega
              exact henv.2 j hj
          exact evalFnAux_type_sound tbl cfg order defs hdefs fuel cb
            ((T, use) :: ctx) _ rest restTys retTy body st1 hcb
            (fun _ => by rw [hcf1_eq (by decide)]; exact hcb) hchk henv' hrest
    | uni body =>
      cases htodo with
      | nil => simp [checkFn] at hchk
      | cons hv hrest =>
        rename_i pv T rest restTys
        simp only [checkFn, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨hsTop, hchkB⟩ := hchk
        simp only [evalFnAux]
        cases hcw : chargeWork defs.size 1 st with
        | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
        | some st1 =>
          obtain ⟨_, _, hcf1_eq⟩ := chargeWork_step hcw
          dsimp only
          cases pv with
          | one =>
            exact evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env rest restTys
              retTy body st1 hcb (fun _ => by rw [hcf1_eq (by decide)]; exact hcb) hchkB henv hrest
          | num _ =>
            have := hv.1; simp [State.PVal.toVal, HasTy] at this
            rw [hsTop] at this; nomatch this
          | tup _ _ _ =>
            obtain ⟨_, _, hs, _⟩ := hv.1; rw [hsTop] at hs; nomatch hs
          | inj _ side _ =>
            cases side <;> (obtain ⟨_, _, hs, _⟩ := hv.1; rw [hsTop] at hs; nomatch hs)
    | get body =>
      cases htodo with
      | nil => simp [checkFn] at hchk
      | cons hv hrest =>
        rename_i pv T rest restTys
        simp only [checkFn] at hchk
        cases hs : shapeForm tbl T with
        | none => simp [hs] at hchk
        | some u =>
          cases u with
          | bot | top | u64 | ref _ | sum _ _ => simp [hs] at hchk
          | and A B =>
            simp only [hs] at hchk
            simp only [evalFnAux]
            cases chargeWork defs.size 1 st with
            | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | some st1 =>
              dsimp only
              cases pv with
              | one =>
                have := hv.1; simp [State.PVal.toVal, HasTy] at this
                rw [hs] at this; nomatch this
              | num _ =>
                have := hv.1; simp [State.PVal.toVal, HasTy] at this
                rw [hs] at this; nomatch this
              | inj _ side _ =>
                cases side <;> (obtain ⟨_, _, hs', _⟩ := hv.1; rw [hs] at hs'; nomatch hs')
              | tup orig a b =>
                obtain ⟨A', B', hs', haT, hbT⟩ := hv.1
                rw [hs] at hs'
                injection hs' with hpair
                injection hpair with hA hB
                subst hA hB
                obtain ⟨hka, hkb⟩ := keptClosed_tup_parts hv.2
                dsimp only
                cases chargeCellRead cfg defs.size orig st1 with
                | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
                | some st2 =>
                  exact evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
                    (a :: b :: rest) (A :: B :: restTys) retTy body st2 hcb
                    (fun h => nomatch h) hchk henv (.cons ⟨haT, hka⟩ (.cons ⟨hbT, hkb⟩ hrest))
    | mat l r =>
      cases htodo with
      | nil => simp [checkFn] at hchk
      | cons hv hrest =>
        rename_i pv T rest restTys
        simp only [checkFn] at hchk
        cases hs : shapeForm tbl T with
        | none => simp [hs] at hchk
        | some u =>
          cases u with
          | bot | top | u64 | ref _ | and _ _ => simp [hs] at hchk
          | sum A B =>
            simp only [hs, Bool.and_eq_true] at hchk
            obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
            simp only [evalFnAux]
            cases chargeWork defs.size 1 st with
            | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
            | some st1 =>
              dsimp only
              cases pv with
              | one =>
                have := hv.1; simp [State.PVal.toVal, HasTy] at this
                rw [hs] at this; nomatch this
              | num _ =>
                have := hv.1; simp [State.PVal.toVal, HasTy] at this
                rw [hs] at this; nomatch this
              | tup _ _ _ =>
                obtain ⟨_, _, hs', _⟩ := hv.1; rw [hs] at hs'; nomatch hs'
              | inj orig side inner =>
                have hk_in := keptClosed_inj_inner hv.2
                have hv_in : ValOk tbl inner (if side then B else A) := by
                  cases side
                  · obtain ⟨A', B', hs', hin⟩ := hv.1
                    rw [hs] at hs'; injection hs' with hp; injection hp with hA _
                    subst hA; exact ⟨hin, hk_in⟩
                  · obtain ⟨A', B', hs', hin⟩ := hv.1
                    rw [hs] at hs'; injection hs' with hp; injection hp with _ hB
                    subst hB; exact ⟨hin, hk_in⟩
                dsimp only
                cases harm : (if side then r else l) with
                | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
                | some armFn =>
                  have hchkArm : checkFn tbl defs cb ctx ((if side then B else A) :: restTys) retTy armFn = true := by
                    cases side
                    · simp only [Bool.false_eq_true, ↓reduceIte] at harm ⊢
                      simpa [harm] using hchkL
                    · simp only [↓reduceIte] at harm ⊢
                      simpa [harm] using hchkR
                  dsimp only
                  cases startsWithErase armFn || !(injHasCell inner)
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    cases chargeCellRead cfg defs.size orig st1 with
                    | none => exact ⟨RawOutcome.noConfusion, fun _ h => nomatch h⟩
                    | some st2 =>
                      exact evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
                        (inner :: rest) ((if side then B else A) :: restTys) retTy armFn st2
                        hcb (fun h => nomatch h) hchkArm henv (.cons hv_in hrest)
                  · simp only [↓reduceIte]
                    exact evalFnAux_type_sound tbl cfg order defs hdefs fuel cb ctx env
                      (inner :: rest) ((if side then B else A) :: restTys) retTy armFn st1
                      hcb (fun h => nomatch h) hchkArm henv (.cons hv_in hrest)

end

/-- Unified Progress & Preservation for `evalWith` (arbitrary `FarConfig`, `EvalOrder`, and
`State.PVal.KeptClosed` input). -/
theorem evalWith_type_sound (tbl : TyTable) (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) {argTy : Ty} (pv : State.PVal) (w : Nat)
    (hdefs : checkDefs tbl defs = true)
    (hd : checkDef tbl defs d = true)
    (harg : d.arg = some argTy)
    (hpv : ValOk tbl pv argTy) :
    (evalWith cfg order defs d pv w).outcome ≠ .typeErr ∧
      (∀ v' left, (evalWith cfg order defs d pv w).outcome = .done v' left →
        HasTy tbl v' d.ret) ∧
      (∀ pv', (evalWith cfg order defs d pv w).pval = some pv' →
        ValOk tbl pv' d.ret) := by
  unfold evalWith
  obtain ⟨hne_fuel, _⟩ := evalDefRaw_fuel_irrel cfg order defs d (some pv) w
    (initialFuel defs d.tree w) (Nat.le_refl _)
  have hchkFn : checkFn tbl defs defs.size [] [argTy] d.ret d.tree = true := by
    simpa [checkDef, checkDefAt, harg] using hd
  have hts := evalFnAux_type_sound tbl cfg order defs hdefs (initialFuel defs d.tree w)
    defs.size [] [] [pv] [argTy] d.ret d.tree (EvalState.init defs.size w)
    (Nat.le_refl _) (fun h => nomatch h) hchkFn ⟨rfl, fun _ h => nomatch h⟩ (.cons hpv .nil)
  unfold evalDefRaw at hne_fuel
  simp only [harg] at hne_fuel
  unfold evalDefWith
  simp only [harg]
  rcases hrun : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
    (EvalState.init defs.size w) with ⟨raw, stF⟩
  simp only [hrun] at hne_fuel hts ⊢
  cases raw with
  | val pvr =>
    have hvr := hts.2 pvr rfl
    simp only [RawOutcome.toStepOutcome]
    refine ⟨StepOutcome.noConfusion, fun v' left hd_eq => ?_, fun pv' hp_eq => ?_⟩
    · injection hd_eq with hv_eq _; rw [← hv_eq]; exact hvr.1
    · injection hp_eq with hp_eq; rw [← hp_eq]; exact hvr
  | noArm =>
    simp [RawOutcome.toStepOutcome]
  | outOfWork =>
    simp [RawOutcome.toStepOutcome]
  | typeErr => exact absurd rfl hts.1
  | fuelExhausted => exact absurd rfl hne_fuel

/-- **Crown Jewel #1a (`typed_never_typeErr`)**:
A well-typed `Def` applied to a well-typed `Val` NEVER returns `.typeErr`. -/
theorem typed_never_typeErr (tbl : TyTable) (defs : Array Def) (d : Def)
    {argTy : Ty} (v : Val) (w : Nat)
    (hdefs : checkDefs tbl defs = true)
    (hd : checkDef tbl defs d = true)
    (harg : d.arg = some argTy)
    (hv : HasTy tbl v argTy) :
    (eval defs d v w).outcome ≠ .typeErr := by
  have hpv : ValOk tbl (State.PVal.ofKept v) argTy :=
    ⟨by simpa using hv, State.PVal.keptClosed_ofKept v⟩
  exact (evalWith_type_sound tbl FarConfig.default .leftToRight defs d _ w hdefs hd harg hpv).1

/-- **Crown Jewel #1b (`preservation`)**:
Whenever a well-typed `Def` applied to a well-typed `Val` returns `.done v' left`,
`HasTy tbl v' d.ret` holds. -/
theorem preservation (tbl : TyTable) (defs : Array Def) (d : Def)
    {argTy : Ty} (v : Val) (w : Nat) {v' : Val} {left : Nat}
    (hdefs : checkDefs tbl defs = true)
    (hd : checkDef tbl defs d = true)
    (harg : d.arg = some argTy)
    (hv : HasTy tbl v argTy)
    (hdone : (eval defs d v w).outcome = .done v' left) :
    HasTy tbl v' d.ret := by
  have hpv : ValOk tbl (State.PVal.ofKept v) argTy :=
    ⟨by simpa using hv, State.PVal.keptClosed_ofKept v⟩
  exact (evalWith_type_sound tbl FarConfig.default .leftToRight defs d _ w hdefs hd harg hpv).2.1
    v' left hdone

/-! ### Mutation-Sensitivity & Inhabitedness Witnesses (`#tooth`) -/

/-- Witness 1: `.typeErr` IS inhabited on ill-typed ASTs (adding `$` and `1`), while `checkDef`
rejects the AST (`false`), confirming `typed_never_typeErr` is non-vacuous. -/
def illTypedAddDef : Def :=
  { arg := some .top
    ret := .u64
    tree := .uni (.body (.opr .add .one (.num 1))) }

theorem illTyped_rejected_and_returns_typeErr :
    checkDef #[] #[] illTypedAddDef = false ∧
      (eval #[] illTypedAddDef .one 100).outcome = .typeErr := by
  decide +kernel

/-- Witness 2: Partial `Fn.mat` (`λ{ -: $ }`) passes `checkDef = true` (`SPEC.md` §6 allows
omitting one arm), succeeds on `-$`, and returns `.noArm` (NOT `.typeErr`) on `+$`. -/
def partialMatDef : Def :=
  { arg := some (.sum .top .top)
    ret := .top
    tree := .mat (some (.uni (.body .one))) none }

theorem missingArm_returns_noArm :
    checkDef #[] #[] partialMatDef = true ∧
      (eval #[] partialMatDef (.inj false .one) 100).outcome = .done .one 98 ∧
      (eval #[] partialMatDef (.inj true .one) 100).outcome = .noArm := by
  decide +kernel

/-! ## Section 4: Linear Handle Conservation (`linear_use_conserved`) -/

/-- Parameterized additive resource valuation on `Val` leaves (`UInt64 → Nat`). -/
def valMass (weight : UInt64 → Nat) : Val → Nat
  | .one => 0
  | .num n => weight n
  | .inj _ a => valMass weight a
  | .tup a b => valMass weight a + valMass weight b

/-- Canonical resource mass counting every scalar handle (`UInt64`) with weight `1`. -/
def linearMass (v : Val) : Nat :=
  valMass (fun _ => 1) v

@[simp] theorem linearMass_one : linearMass .one = 0 := rfl
@[simp] theorem linearMass_num (n : UInt64) : linearMass (.num n) = 1 := rfl
@[simp] theorem linearMass_inj (s : Bool) (a : Val) : linearMass (.inj s a) = linearMass a := rfl
@[simp] theorem linearMass_tup (a b : Val) : linearMass (.tup a b) = linearMass a + linearMass b := rfl

/-- Syntactic predicate for a pure linear handle expression: rearranges bound variables, `$`,
signs, pairs, and calls to pure linear definitions without minting/destroying raw `U64` literals. -/
def IsPureLinearExp : Exp → Bool
  | .var _ => true
  | .one => true
  | .inj _ e => IsPureLinearExp e
  | .tup a b => IsPureLinearExp a && IsPureLinearExp b
  | .call _ e => IsPureLinearExp e
  | .num _ | .opr _ _ _ | .const _ => false

/-- Syntactic predicate for a `λ+`-free, `λ-`-free pure linear `Fn` tree (`Use.once` only). -/
def IsPureLinearFn : Fn → Bool
  | .body e => IsPureLinearExp e
  | .lam .once b => IsPureLinearFn b
  | .lam _ _ => false
  | .uni b => IsPureLinearFn b
  | .get b => IsPureLinearFn b
  | .mat l r =>
    (match l with | some fl => IsPureLinearFn fl | none => true) &&
    (match r with | some fr => IsPureLinearFn fr | none => true)

/-- A 1-argument `Def` whose `Fn` tree is `λ+`-free, `λ-`-free, and pure linear. -/
def IsPureLinearDef (d : Def) : Bool :=
  d.arg.isSome && IsPureLinearFn d.tree

/-- All definitions in `defs` are pure linear. -/
def IsPureLinearDefs (defs : Array Def) : Bool :=
  (List.range defs.size).all fun i =>
    match defs[i]? with
    | some d => IsPureLinearDef d
    | none => true

private def weightedEnvMass (w : UInt64 → Nat) (e : Exp) (base : Nat) : List EnvEntry → Nat
  | [] => 0
  | entry :: rest =>
    countVar base e * valMass w entry.val.toVal + weightedEnvMass w e (base + 1) rest

private def listMass (w : UInt64 → Nat) : List State.PVal → Nat
  | [] => 0
  | pv :: rest => valMass w pv.toVal + listMass w rest

private def envTotalMass (w : UInt64 → Nat) : List EnvEntry → Nat
  | [] => 0
  | entry :: rest => valMass w entry.val.toVal + envTotalMass w rest

private theorem weightedEnvMass_val_preserved (w : UInt64 → Nat) (e : Exp) :
    ∀ (base : Nat) (env1 env2 : List EnvEntry),
      env1.map EnvEntry.val = env2.map EnvEntry.val →
      weightedEnvMass w e base env1 = weightedEnvMass w e base env2
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => nomatch h
  | _, _ :: _, [], h => nomatch h
  | base, x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := weightedEnvMass_val_preserved w e (base + 1) xs ys h.2
    simp [weightedEnvMass, h.1, ih]

private theorem map_val_set :
    ∀ (env : List EnvEntry) (i : Nat) (entry eNew : EnvEntry),
      env[i]? = some entry → eNew.val = entry.val →
      (env.set i eNew).map EnvEntry.val = env.map EnvEntry.val
  | [], _, _, _, h, _ => nomatch h
  | _ :: _, 0, _, _, h, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [List.set, hv]
  | _ :: xs, i + 1, entry, eNew, h, hv => by
    simp only [List.getElem?_cons_succ] at h
    simp [List.set, map_val_set xs i entry eNew h hv]

private theorem weightedEnvMass_zero_of_const (w : UInt64 → Nat) :
    ∀ (base : Nat) (env : List EnvEntry), weightedEnvMass w .one base env = 0
  | _, [] => rfl
  | base, _ :: rest => by simp [weightedEnvMass, countVar, weightedEnvMass_zero_of_const w (base + 1) rest]

private theorem weightedEnvMass_var (w : UInt64 → Nat) (k : Nat) :
    ∀ (base : Nat) (env : List EnvEntry),
      weightedEnvMass w (.var k) base env =
        if h : base ≤ k ∧ k < base + env.length then
          valMass w (env[k - base]'(by omega)).val.toVal
        else 0
  | _, [] => by simp [weightedEnvMass]; omega
  | base, x :: rest => by
    simp only [weightedEnvMass, countVar, weightedEnvMass_var w k (base + 1) rest, List.length_cons]
    by_cases hkb : k = base
    · subst hkb
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
      have hok : k ≤ k ∧ k < k + (rest.length + 1) := by omega
      simp [hnot, hok]
    · have hbeq : (k == base) = false := beq_eq_false_iff_ne.mpr hkb
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      by_cases hrange : base + 1 ≤ k ∧ k < base + 1 + rest.length
      · have hrange2 : base ≤ k ∧ k < base + (rest.length + 1) := by omega
        simp only [hrange, hrange2]
        have hidx : k - base = (k - (base + 1)) + 1 := by omega
        simp [hidx]
      · have hrange2 : ¬ (base ≤ k ∧ k < base + (rest.length + 1)) := by omega
        simp [hrange, hrange2]

private theorem weightedEnvMass_inj (w : UInt64 → Nat) (side : Bool) (sub : Exp) :
    ∀ (base : Nat) (env : List EnvEntry),
      weightedEnvMass w (.inj side sub) base env = weightedEnvMass w sub base env
  | _, [] => rfl
  | base, _ :: rest => by simp [weightedEnvMass, countVar, weightedEnvMass_inj w side sub (base + 1) rest]

private theorem weightedEnvMass_call (w : UInt64 → Nat) (f : Nat) (arg : Exp) :
    ∀ (base : Nat) (env : List EnvEntry),
      weightedEnvMass w (.call f arg) base env = weightedEnvMass w arg base env
  | _, [] => rfl
  | base, _ :: rest => by simp [weightedEnvMass, countVar, weightedEnvMass_call w f arg (base + 1) rest]

private theorem weightedEnvMass_tup (w : UInt64 → Nat) (a b : Exp) :
    ∀ (base : Nat) (env : List EnvEntry),
      weightedEnvMass w (.tup a b) base env =
        weightedEnvMass w a base env + weightedEnvMass w b base env
  | _, [] => rfl
  | base, entry :: rest => by
    simp only [weightedEnvMass, countVar, Nat.add_mul, weightedEnvMass_tup w a b (base + 1) rest]
    omega

private theorem weightedEnvMass_eq_total_of_all_once (w : UInt64 → Nat) (e : Exp) :
    ∀ (base : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry),
      env.length = ctx.length →
      (∀ p ∈ ctx, p.2 = .once) →
      checkLinearAux e base ctx = true →
      weightedEnvMass w e base env = envTotalMass w env
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, hlen, _, _ => nomatch hlen
  | _, _ :: _, [], hlen, _, _ => nomatch hlen
  | base, (T, u) :: cRest, entry :: eRest, hlen, honce, hlin => by
    have hu : u = .once := honce (T, u) (.head _)
    subst hu
    simp only [checkLinearAux, Use.allows, Bool.and_eq_true, beq_iff_eq] at hlin
    have ih := weightedEnvMass_eq_total_of_all_once w e (base + 1) cRest eRest
      (by simp at hlen; exact hlen) (fun p hp => honce p (.tail _ hp)) hlin.2
    simp [weightedEnvMass, envTotalMass, hlin.1, ih]

private theorem isPureLinearDefs_get {defs : Array Def} (h : IsPureLinearDefs defs = true)
    {i : Nat} (hi : i < defs.size) : IsPureLinearDef defs[i] = true := by
  unfold IsPureLinearDefs at h
  rw [List.all_eq_true] at h
  have hm := h i (List.mem_range.mpr hi)
  simpa [Array.getElem?_eq_getElem hi] using hm

mutual

/-- Structural mass conservation for `evalExpAux` on pure linear expressions. -/
theorem evalExpAux_mass_conserved (w : UInt64 → Nat) (tbl : TyTable) (cfg : FarConfig)
    (order : EvalOrder) (defs : Array Def)
    (hdefs_ty : checkDefs tbl defs = true)
    (hdefs_lin : IsPureLinearDefs defs = true) :
    ∀ (fuel : Nat) (env : List EnvEntry) (isTail : Bool) (e : Exp) (st : EvalState),
      IsPureLinearExp e = true →
      let (res, env', _) := evalExpAux cfg order defs fuel env isTail e st
      ∀ pv, res = .val pv →
        valMass w pv.toVal = weightedEnvMass w e 0 env ∧
          env'.map EnvEntry.val = env.map EnvEntry.val
  | 0, _, _, _, _, _ => fun _ h => nomatch h
  | fuel + 1, env, isTail, e, st, hlin => by
    cases e with
    | num _ | opr _ _ _ | const _ => simp [IsPureLinearExp] at hlin
    | one =>
      dsimp only [evalExpAux]
      intro pv hpv; injection hpv with hpv; subst hpv
      exact ⟨(weightedEnvMass_zero_of_const w 0 env).symm, rfl⟩
    | var i =>
      dsimp only [evalExpAux]
      cases hget : env[i]? with
      | none => intro _ h; nomatch h
      | some entry =>
        have hi : i < env.length := by
          by_cases hlt : i < env.length
          · exact hlt
          · have := List.getElem?_eq_none (Nat.le_of_not_lt hlt); rw [hget] at this; nomatch this
        have hent_eq : env[i]'hi = entry := by
          have := List.getElem?_eq_getElem hi; rw [hget] at this; injection this with h; exact h.symm
        have hw_var : weightedEnvMass w (.var i) 0 env = valMass w entry.val.toVal := by
          rw [weightedEnvMass_var w i 0 env]
          split
          · simpa using congrArg (fun e : EnvEntry => valMass w e.val.toVal) hent_eq
          · exfalso; omega
        dsimp only
        cases entry.use with
        | never => intro _ h; nomatch h
        | once =>
          cases entry.used
          · simp only [Bool.false_eq_true, ↓reduceIte]
            intro pv hpv; injection hpv with hpv; subst hpv
            exact ⟨hw_var.symm, map_val_set env i entry _ hget rfl⟩
          · intro _ h; nomatch h
        | many =>
          cases entry.used
          · simp only [Bool.false_eq_true, ↓reduceIte]
            intro pv hpv; injection hpv with hpv; subst hpv
            exact ⟨hw_var.symm, map_val_set env i entry _ hget rfl⟩
          · simp only [↓reduceIte]
            cases chargeWork defs.size 1 st with
            | none => intro _ h; nomatch h
            | some st' =>
              dsimp only
              intro pv hpv; injection hpv with hpv; subst hpv
              exact ⟨hw_var.symm, rfl⟩
    | inj side sub =>
      simp only [IsPureLinearExp] at hlin
      simp only [evalExpAux]
      have ih := evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
        fuel env false sub st hlin
      rcases h1 : evalExpAux cfg order defs fuel env false sub st with ⟨res, env1, st1⟩
      simp only [h1] at ih
      cases res with
      | val pv0 =>
        obtain ⟨hm0, hvals1⟩ := ih pv0 rfl
        dsimp only
        cases chargeWork defs.size 1 st1 with
        | none => intro _ h; nomatch h
        | some st2 =>
          dsimp only
          intro pv hpv; injection hpv with hpv; subst hpv
          rw [toVal_allocInj, valMass, hm0, weightedEnvMass_inj]
          exact ⟨rfl, hvals1⟩
      | _ => intro _ h; nomatch h
    | tup a b =>
      simp only [IsPureLinearExp, Bool.and_eq_true] at hlin
      obtain ⟨hlina, hlinb⟩ := hlin
      simp only [evalExpAux]
      cases order with
      | leftToRight =>
        have iha := evalExpAux_mass_conserved w tbl cfg .leftToRight defs hdefs_ty hdefs_lin
          fuel env false a st hlina
        rcases ha : evalExpAux cfg .leftToRight defs fuel env false a st with ⟨ra, env1, st1⟩
        simp only [ha] at iha
        cases ra with
        | val pva =>
          obtain ⟨hma, hvals1⟩ := iha pva rfl
          dsimp only
          have ihb := evalExpAux_mass_conserved w tbl cfg .leftToRight defs hdefs_ty hdefs_lin
            fuel env1 false b st1 hlinb
          rcases hb : evalExpAux cfg .leftToRight defs fuel env1 false b st1 with ⟨rb, env2, st2⟩
          simp only [hb] at ihb
          cases rb with
          | val pvb =>
            obtain ⟨hmb, hvals2⟩ := ihb pvb rfl
            dsimp only
            cases chargeWork defs.size 1 st2 with
            | none => intro _ h; nomatch h
            | some st3 =>
              dsimp only
              intro pvt hpvt; injection hpvt with hpvt; subst hpvt
              have hmb_env : weightedEnvMass w b 0 env1 = weightedEnvMass w b 0 env :=
                weightedEnvMass_val_preserved w b 0 env1 env hvals1
              dsimp only [allocTup, State.PVal.toVal, valMass]
              rw [weightedEnvMass_tup]
              refine ⟨by omega, hvals2.trans hvals1⟩
          | _ => intro _ h; nomatch h
        | _ => intro _ h; nomatch h
      | rightToLeft =>
        have ihb := evalExpAux_mass_conserved w tbl cfg .rightToLeft defs hdefs_ty hdefs_lin
          fuel env false b st hlinb
        rcases hb : evalExpAux cfg .rightToLeft defs fuel env false b st with ⟨rb, env1, st1⟩
        simp only [hb] at ihb
        cases rb with
        | val pvb =>
          obtain ⟨hmb, hvals1⟩ := ihb pvb rfl
          dsimp only
          have iha := evalExpAux_mass_conserved w tbl cfg .rightToLeft defs hdefs_ty hdefs_lin
            fuel env1 false a st1 hlina
          rcases ha : evalExpAux cfg .rightToLeft defs fuel env1 false a st1 with ⟨ra, env2, st2⟩
          simp only [ha] at iha
          cases ra with
          | val pva =>
            obtain ⟨hma, hvals2⟩ := iha pva rfl
            dsimp only
            cases chargeWork defs.size 1 st2 with
            | none => intro _ h; nomatch h
            | some st3 =>
              dsimp only
              intro pvt hpvt; injection hpvt with hpvt; subst hpvt
              have hma_env : weightedEnvMass w a 0 env1 = weightedEnvMass w a 0 env :=
                weightedEnvMass_val_preserved w a 0 env1 env hvals1
              dsimp only [allocTup, State.PVal.toVal, valMass]
              rw [weightedEnvMass_tup]
              refine ⟨by omega, hvals2.trans hvals1⟩
          | _ => intro _ h; nomatch h
        | _ => intro _ h; nomatch h
    | call f arg =>
      simp only [IsPureLinearExp] at hlin
      simp only [evalExpAux]
      have iha := evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
        fuel env false arg st hlin
      rcases ha : evalExpAux cfg order defs fuel env false arg st with ⟨rarg, env1, st1⟩
      simp only [ha] at iha
      cases rarg with
      | val pv =>
        obtain ⟨hma, hvals1⟩ := iha pv rfl
        dsimp only
        have hcall_fn : ∀ (stC : EvalState),
            ∀ pvr, (match defs[f]? with
              | some df =>
                if df.arg.isSome then (evalFnAux cfg order defs fuel [] [pv] df.tree stC).1
                else .typeErr
              | none => .typeErr) = .val pvr →
              valMass w pvr.toVal = valMass w pv.toVal := by
          intro stC pvr hres
          cases hdf : defs[f]? with
          | none => simp [hdf] at hres
          | some df =>
            simp only [hdf] at hres
            have hf_lt : f < defs.size := by
              by_cases hlt : f < defs.size
              · exact hlt
              · have := Array.getElem?_eq_none (Nat.le_of_not_lt hlt); rw [hdf] at this; nomatch this
            have hdf_eq : defs[f]'hf_lt = df := by
              have := Array.getElem?_eq_getElem hf_lt
              rw [hdf] at this; injection this with h; exact h.symm
            have hdf_lin := hdf_eq ▸ isPureLinearDefs_get hdefs_lin hf_lt
            have hdf_chk := hdf_eq ▸ (checkDefs_iff tbl defs).mp hdefs_ty f hf_lt
            cases hargTy : df.arg with
            | none => simp [hargTy] at hres
            | some argTy =>
              simp only [hargTy, Option.isSome_some, ↓reduceIte] at hres hdf_lin
              simp only [IsPureLinearDef, hargTy, Option.isSome_some, Bool.true_and] at hdf_lin
              simp only [checkDefAt, hargTy] at hdf_chk
              have ihf := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                fuel defs.size [] [] [pv] [argTy] df.ret df.tree stC
                hdf_lin hdf_chk rfl (fun _ h => nomatch h) (by simp)
              have hm := ihf pvr hres
              simpa [listMass, envTotalMass] using hm
        cases isTail
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chargeWork defs.size 1 st1 with
          | none => intro _ h; nomatch h
          | some st2 =>
            cases hdf : defs[f]? with
            | none => dsimp only; intro _ h; nomatch h
            | some df =>
              dsimp only
              cases hsome : df.arg.isSome
              · simp only [Bool.false_eq_true, ↓reduceIte]; intro _ h; nomatch h
              · simp only [↓reduceIte]
                let stCall : EvalState :=
                  { st2 with stackDepth := st2.stackDepth + 1
                             peakStack := Nat.max st2.peakStack (st2.stackDepth + 1) }
                have hm_call := hcall_fn stCall
                simp only [hdf, hsome, ↓reduceIte] at hm_call
                intro pvr hpvr
                have hm_eq := hm_call pvr hpvr
                rw [hm_eq, hma, weightedEnvMass_call]
                exact ⟨rfl, hvals1⟩
        · simp only [↓reduceIte]
          cases hdf : defs[f]? with
          | none => dsimp only; intro _ h; nomatch h
          | some df =>
            dsimp only
            cases hsome : df.arg.isSome
            · simp only [Bool.false_eq_true, ↓reduceIte]; intro _ h; nomatch h
            · simp only [↓reduceIte]
              have hm_call := hcall_fn st1
              simp only [hdf, hsome, ↓reduceIte] at hm_call
              intro pvr hpvr
              have hm_eq := hm_call pvr hpvr
              rw [hm_eq, hma, weightedEnvMass_call]
              exact ⟨rfl, hvals1⟩
      | _ => intro _ h; nomatch h

/-- Structural mass conservation for `evalFnAux` on `λ+`-free, `λ-`-free checked `Fn` trees. -/
theorem evalFnAux_mass_conserved (w : UInt64 → Nat) (tbl : TyTable) (cfg : FarConfig)
    (order : EvalOrder) (defs : Array Def)
    (hdefs_ty : checkDefs tbl defs = true)
    (hdefs_lin : IsPureLinearDefs defs = true) :
    ∀ (fuel : Nat) (cb : Nat) (ctx : List (Ty × Use)) (env : List EnvEntry)
      (todo : List State.PVal) (todoTys : List Ty) (retTy : Ty) (fn : Fn) (st : EvalState),
      IsPureLinearFn fn = true →
      checkFn tbl defs cb ctx todoTys retTy fn = true →
      env.length = ctx.length →
      (∀ p ∈ ctx, p.2 = .once) →
      todo.length = todoTys.length →
      ∀ pvr, (evalFnAux cfg order defs fuel env todo fn st).1 = .val pvr →
        valMass w pvr.toVal = envTotalMass w env + listMass w todo
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => fun _ h => nomatch h
  | fuel + 1, cb, ctx, env, todo, todoTys, retTy, fn, st, hfn_lin, hchk, hlen, honce, htodo_len => by
    cases fn with
    | body e =>
      simp only [IsPureLinearFn] at hfn_lin
      simp only [checkFn, Bool.and_eq_true] at hchk
      obtain ⟨⟨hemp, _⟩, hlin⟩ := hchk
      cases todoTys with
      | cons _ _ => simp at hemp
      | nil =>
        cases todo with
        | cons _ _ => nomatch htodo_len
        | nil =>
          simp only [evalFnAux, listMass, Nat.add_zero]
          intro pvr hpvr
          have ihe := evalExpAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
            fuel env true e st hfn_lin
          rcases he : evalExpAux cfg order defs fuel env true e st with ⟨re, env1, st1⟩
          simp only [he] at ihe hpvr
          have hm := (ihe pvr hpvr).1
          rw [hm]
          exact weightedEnvMass_eq_total_of_all_once w e 0 ctx env hlen honce hlin
    | lam use body =>
      cases use with
      | never | many => simp [IsPureLinearFn] at hfn_lin
      | once =>
        simp only [IsPureLinearFn] at hfn_lin
        cases todoTys with
        | nil => simp [checkFn] at hchk
        | cons T restTys =>
          cases todo with
          | nil => nomatch htodo_len
          | cons pv rest =>
            simp only [checkFn] at hchk
            simp only [evalFnAux]
            cases chargeWork defs.size 1 st with
            | none => intro _ h; nomatch h
            | some st1 =>
              dsimp only
              intro pvr hpvr
              have ih := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                fuel cb ((T, .once) :: ctx) ({ val := pv, use := .once, used := false } :: env)
                rest restTys retTy body st1 hfn_lin hchk
                (by simp [hlen])
                (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; rfl; exact honce p hp')
                (by simp at htodo_len; exact htodo_len) pvr hpvr
              simpa [envTotalMass, listMass, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
    | uni body =>
      simp only [IsPureLinearFn] at hfn_lin
      cases todoTys with
      | nil => simp [checkFn] at hchk
      | cons T restTys =>
        cases todo with
        | nil => nomatch htodo_len
        | cons pv rest =>
          simp only [checkFn, Bool.and_eq_true] at hchk
          simp only [evalFnAux]
          cases chargeWork defs.size 1 st with
          | none => intro _ h; nomatch h
          | some st1 =>
            dsimp only
            cases pv with
            | one =>
              intro pvr hpvr
              have ih := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                fuel cb ctx env rest restTys retTy body st1 hfn_lin hchk.2 hlen honce
                (by simp at htodo_len; exact htodo_len) pvr hpvr
              simpa [listMass, State.PVal.toVal, valMass] using ih
            | _ => intro _ h; nomatch h
    | get body =>
      simp only [IsPureLinearFn] at hfn_lin
      cases todoTys with
      | nil => simp [checkFn] at hchk
      | cons T restTys =>
        cases todo with
        | nil => nomatch htodo_len
        | cons pv rest =>
          simp only [checkFn] at hchk
          cases hs : shapeForm tbl T with
          | none => simp [hs] at hchk
          | some u =>
            cases u with
            | bot | top | u64 | ref _ | sum _ _ => simp [hs] at hchk
            | and A B =>
              simp only [hs] at hchk
              simp only [evalFnAux]
              cases chargeWork defs.size 1 st with
              | none => intro _ h; nomatch h
              | some st1 =>
                dsimp only
                cases pv with
                | tup orig a b =>
                  dsimp only
                  cases chargeCellRead cfg defs.size orig st1 with
                  | none => intro _ h; nomatch h
                  | some st2 =>
                    dsimp only
                    intro pvr hpvr
                    have ih := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                      fuel cb ctx env (a :: b :: rest) (A :: B :: restTys) retTy body st2
                      hfn_lin hchk hlen honce (by simp at htodo_len ⊢; omega) pvr hpvr
                    simpa [listMass, State.PVal.toVal, valMass, Nat.add_assoc] using ih
                | _ => intro _ h; nomatch h
    | mat l r =>
      unfold IsPureLinearFn at hfn_lin
      simp only [Bool.and_eq_true] at hfn_lin
      cases todoTys with
      | nil => simp [checkFn] at hchk
      | cons T restTys =>
        cases todo with
        | nil => nomatch htodo_len
        | cons pv rest =>
          simp only [checkFn] at hchk
          cases hs : shapeForm tbl T with
          | none => simp [hs] at hchk
          | some u =>
            cases u with
            | bot | top | u64 | ref _ | and _ _ => simp [hs] at hchk
            | sum A B =>
              simp only [hs, Bool.and_eq_true] at hchk
              obtain ⟨⟨_, hchkL⟩, hchkR⟩ := hchk
              simp only [evalFnAux]
              cases chargeWork defs.size 1 st with
              | none => intro _ h; nomatch h
              | some st1 =>
                dsimp only
                cases pv with
                | inj orig side inner =>
                  dsimp only
                  cases harm : (if side then r else l) with
                  | none => intro _ h; nomatch h
                  | some armFn =>
                    have harm_lin : IsPureLinearFn armFn = true := by
                      cases side
                      · simp only [Bool.false_eq_true, ↓reduceIte] at harm
                        simpa [harm] using hfn_lin.1
                      · simp only [↓reduceIte] at harm
                        simpa [harm] using hfn_lin.2
                    have harm_chk : checkFn tbl defs cb ctx ((if side then B else A) :: restTys) retTy armFn = true := by
                      cases side
                      · simp only [Bool.false_eq_true, ↓reduceIte] at harm ⊢
                        simpa [harm] using hchkL
                      · simp only [↓reduceIte] at harm ⊢
                        simpa [harm] using hchkR
                    dsimp only
                    cases startsWithErase armFn || !(injHasCell inner)
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      cases chargeCellRead cfg defs.size orig st1 with
                      | none => intro _ h; nomatch h
                      | some st2 =>
                        dsimp only
                        intro pvr hpvr
                        have ih := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                          fuel cb ctx env (inner :: rest) ((if side then B else A) :: restTys)
                          retTy armFn st2 harm_lin harm_chk hlen honce
                          (by simp at htodo_len ⊢; exact htodo_len) pvr hpvr
                        simpa [listMass, State.PVal.toVal, valMass] using ih
                    · simp only [↓reduceIte]
                      intro pvr hpvr
                      have ih := evalFnAux_mass_conserved w tbl cfg order defs hdefs_ty hdefs_lin
                        fuel cb ctx env (inner :: rest) ((if side then B else A) :: restTys)
                        retTy armFn st1 harm_lin harm_chk hlen honce
                        (by simp at htodo_len ⊢; exact htodo_len) pvr hpvr
                      simpa [listMass, State.PVal.toVal, valMass] using ih
                | _ => intro _ h; nomatch h

end

/-- Parameterized resource-mass conservation across any pure linear `Def` (`evalWith` form). -/
theorem valMass_conserved (weight : UInt64 → Nat) (tbl : TyTable) (cfg : FarConfig)
    (order : EvalOrder) (defs : Array Def) (d : Def) (pv : State.PVal) (w : Nat)
    {v' : Val} {left : Nat}
    (hdefs_ty : checkDefs tbl defs = true)
    (hdefs_lin : IsPureLinearDefs defs = true)
    (hd_ty : checkDef tbl defs d = true)
    (hd_lin : IsPureLinearDef d = true)
    (hdone : (evalWith cfg order defs d pv w).outcome = .done v' left) :
    valMass weight v' = valMass weight pv.toVal := by
  simp only [IsPureLinearDef, Bool.and_eq_true] at hd_lin
  cases harg : d.arg with
  | none => simp [harg] at hd_lin
  | some argTy =>
    have hchkFn : checkFn tbl defs defs.size [] [argTy] d.ret d.tree = true := by
      simpa [checkDef, checkDefAt, harg] using hd_ty
    unfold evalWith evalDefWith at hdone
    simp only [harg] at hdone
    have hm := evalFnAux_mass_conserved weight tbl cfg order defs hdefs_ty hdefs_lin
      (initialFuel defs d.tree w) defs.size [] [] [pv] [argTy] d.ret d.tree
      (EvalState.init defs.size w) hd_lin.2 hchkFn rfl (fun _ h => nomatch h) rfl
    rcases hrun : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.init defs.size w) with ⟨raw, stF⟩
    simp only [hrun] at hm hdone
    cases raw <;> simp [RawOutcome.toStepOutcome] at hdone
    rename_i pvr
    obtain ⟨rfl, _⟩ := hdone
    simpa [envTotalMass, listMass] using hm pvr rfl

/-- **Crown Jewel #4 (`linear_use_conserved`)**:
On every `λ+`-free, `λ-`-free pure linear `Def` (checked by `checkDef`), `linearMass` of the
output equals `linearMass` of the input. -/
theorem linear_use_conserved (tbl : TyTable) (defs : Array Def) (d : Def) (v : Val) (w : Nat)
    {v' : Val} {left : Nat}
    (hdefs_ty : checkDefs tbl defs = true)
    (hdefs_lin : IsPureLinearDefs defs = true)
    (hd_ty : checkDef tbl defs d = true)
    (hd_lin : IsPureLinearDef d = true)
    (hdone : (eval defs d v w).outcome = .done v' left) :
    linearMass v' = linearMass v := by
  have hm := valMass_conserved (fun _ => 1) tbl FarConfig.default .leftToRight defs d
    (State.PVal.ofKept v) w hdefs_ty hdefs_lin hd_ty hd_lin hdone
  simpa [linearMass] using hm

/-! ## Section 5: Order-Dependence of Birth-Order `Far`-Read Pricing (`birthOrder_refutes_orderIndependence`) -/

/-! ### Part 5a: Small-Window Kernel-Reduced Witness (`window = 2`) -/

/-- `openPair : (⊤ & ⊤) → ⊤` (`λ! λ$ λ$ $`). -/
def openPairDef : Def :=
  { arg := some (.and .top .top)
    ret := .top
    tree := .get (.uni (.uni (.body .one))) }

/-- Concrete pair expression `(openPair(x), ($, $))` witnessing evaluation-order sensitivity. -/
def smallOrderPairExp : Exp :=
  .tup (.call 0 (.var 0)) (.tup .one .one)

/-- `pairBodySmall : (⊤ & ⊤) → (⊤ & (⊤ & ⊤))` (`λx. (openPair(x), ($, $))`). -/
def pairBodySmallDef : Def :=
  { arg := some (.and .top .top)
    ret := .and .top (.and .top .top)
    tree := .lam .once (.body smallOrderPairExp) }

def smallOrderDefs : Array Def :=
  #[openPairDef, pairBodySmallDef]

/-- `driverSmall : ⊤ → (⊤ & (⊤ & ⊤))` (`λ$ pairBodySmall(($, $))`). -/
def driverSmallDef : Def :=
  { arg := some .top
    ret := .and .top (.and .top .top)
    tree := .uni (.body (.call 1 (.tup .one .one))) }

def smallFarCfg : FarConfig :=
  { window := 2, pageCells := 4, hotPages := 2, coldWork := 256, keptReadWork := 128 }

/-- Kernel-checked small-window witness: `smallOrderDefs` and `driverSmallDef` are well-typed and
path-linear; on budget `300`, `.leftToRight` and `.rightToLeft` BOTH succeed with the same value
`($, ($, $))`, yet `.leftToRight` incurs `0` cold charges (`left = 291`) while `.rightToLeft`
incurs `256` cold charges (`left = 44`), and on budget `100`, `.leftToRight` succeeds while
`.rightToLeft` fails with `.outOfWork`. -/
theorem birthOrder_refutes_orderIndependence_small :
    checkDefs #[] smallOrderDefs = true ∧
    checkDef #[] smallOrderDefs driverSmallDef = true ∧
    (evalWith smallFarCfg .leftToRight smallOrderDefs driverSmallDef .one 300).outcome =
      .done (.tup .one (.tup .one .one)) 291 ∧
    (evalWith smallFarCfg .leftToRight smallOrderDefs driverSmallDef .one 300).coldCharges = 0 ∧
    (evalWith smallFarCfg .rightToLeft smallOrderDefs driverSmallDef .one 300).outcome =
      .done (.tup .one (.tup .one .one)) 44 ∧
    (evalWith smallFarCfg .rightToLeft smallOrderDefs driverSmallDef .one 300).coldCharges = 256 ∧
    (evalWith smallFarCfg .leftToRight smallOrderDefs driverSmallDef .one 100).outcome =
      .done (.tup .one (.tup .one .one)) 91 ∧
    (evalWith smallFarCfg .rightToLeft smallOrderDefs driverSmallDef .one 100).outcome =
      .outOfWork := by
  decide +kernel

/-! ### Part 5b: Full `FarConfig.default` (`window = 2^18`) Symbolic Proof -/

/-- `allocPairs : U64 → ⊤` (`defs[1]`): `λ+n. stepAlloc(([n == 0], n))`.
Allocates `1` fresh pair cell per iteration and tail-recurses `n` times via `stepAlloc`. -/
def allocPairsDef : Def :=
  { arg := some .u64
    ret := .top
    tree := .lam .many (.body (.call 2 (.tup (.opr .eq (.var 0) (.num 0)) (.var 0)))) }

/-- `stepAlloc : ((⊤ | ⊤) & U64) → ⊤` (`defs[2]`):
`λ! λ{ -: λ$ λn. allocPairs([n - 1]); +: λ$ λ-n. $ }`. -/
def stepAllocDef : Def :=
  { arg := some (.and (.sum .top .top) .u64)
    ret := .top
    tree := .get (.mat
      (some (.uni (.lam .once (.body (.call 1 (.opr .sub (.var 0) (.num 1)))))))
      (some (.uni (.lam .never (.body .one))))) }

/-- Normative pair expression `(openPair(x), allocPairs(2^18))` witnessing `Far` order dependence
under `FarConfig.default` (`window = 2^18`). -/
def defaultOrderPairExp : Exp :=
  .tup (.call 0 (.var 0)) (.call 1 (.num (2 ^ 18)))

/-- `pairBodyDefault : (⊤ & ⊤) → (⊤ & ⊤)` (`defs[3]`): `λx. (openPair(x), allocPairs(2^18))`. -/
def pairBodyDefaultDef : Def :=
  { arg := some (.and .top .top)
    ret := .and .top .top
    tree := .lam .once (.body defaultOrderPairExp) }

def defaultOrderDefs : Array Def :=
  #[openPairDef, allocPairsDef, stepAllocDef, pairBodyDefaultDef]

/-- `driverDefault : ⊤ → (⊤ & ⊤)`: `λ$ pairBodyDefault(($, $))`. -/
def driverDefaultDef : Def :=
  { arg := some .top
    ret := .and .top .top
    tree := .uni (.body (.call 3 (.tup .one .one))) }

theorem defaultOrderDefs_wellTyped :
    checkDefs #[] defaultOrderDefs = true ∧
      checkDef #[] defaultOrderDefs driverDefaultDef = true := by
  decide +kernel

private theorem eval_sub_one (cfg : FarConfig) (order : EvalOrder) (fR : Nat) (hf : 2 ≤ fR)
    (m : Nat) (hm : m + 1 < 2 ^ 64) (st : EvalState) (hw : 2 ≤ st.workLeft) :
    evalExpAux cfg order defaultOrderDefs fR
        [{ val := .num (UInt64.ofNat (m + 1)), use := .once, used := false }] false
        (.opr .sub (.var 0) (.num 1)) st =
      (.val (.num (UInt64.ofNat m)),
        [{ val := .num (UInt64.ofNat (m + 1)), use := .once, used := true }],
        { st with
          workLeft := st.workLeft - 1 - 1
          constFuel := defaultOrderDefs.size }) := by
  obtain ⟨f0, rfl⟩ : ∃ f0, fR = f0 + 2 := ⟨fR - 2, by omega⟩
  have hsub1 : UInt64.ofNat (m + 1) - 1 = UInt64.ofNat m := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
  have hgt0 : (1 > 0) := by decide
  cases order <;> simp only [evalExpAux, List.getElem?_cons_zero, List.set,
    Bool.false_eq_true, ↓reduceIte, chargeWork, hgt0,
    show 1 ≤ st.workLeft from by omega, show 1 ≤ st.workLeft - 1 from by omega,
    Op.apply, hsub1, opValToPVal]

/-- Exact symbolic execution of `allocPairs(k)` under any `EvalOrder` when `2 ≤ cfg.window`:
for `k < 2^64`, `allocPairs(k)` spends `11 * k + 9` step work, births `k + 1` fresh cells,
performs `0` cold reads, and leaves `hotFifo` untouched. -/
private theorem allocPairs_symbolic (cfg : FarConfig) (order : EvalOrder) (hwin : 2 ≤ cfg.window) :
    ∀ (k : Nat) (_hk : k < 2 ^ 64) (fuel : Nat) (st : EvalState),
      11 * k + 9 ≤ st.workLeft →
      12 * k + 12 ≤ fuel →
      evalFnAux cfg order defaultOrderDefs fuel [] [.num (UInt64.ofNat k)] allocPairsDef.tree st =
        (.val .one,
          { st with
            workLeft := st.workLeft - (11 * k + 9)
            constFuel := defaultOrderDefs.size
            cellsBorn := st.cellsBorn + (k + 1) }) := by
  intro k
  induction k with
  | zero =>
    intro _ fuel st hw hfuel
    obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 12 := ⟨fuel - 12, by omega⟩
    have hd1 : defaultOrderDefs[2]? = some stepAllocDef := rfl
    have hz0 : (UInt64.ofNat 0 == 0) = true := rfl
    have hwin_free : st.cellsBorn + cfg.window > st.cellsBorn + 1 := by omega
    cases order
    · simp only [allocPairsDef, evalFnAux, evalExpAux, chargeWork,
        show 1 ≤ st.workLeft from by omega,
        show 1 ≤ st.workLeft - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero, List.set,
        Op.apply, hz0, Val.ofBool, opValToPVal,
        allocTup, hd1, stepAllocDef, Option.isSome_some,
        chargeCellRead, readFreshCell, hwin_free,
        startsWithErase]
      congr 2 <;> omega
    · simp only [allocPairsDef, evalFnAux, evalExpAux, chargeWork,
        show 1 ≤ st.workLeft from by omega,
        show 1 ≤ st.workLeft - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero, List.set,
        Op.apply, hz0, Val.ofBool, opValToPVal,
        allocTup, hd1, stepAllocDef, Option.isSome_some,
        chargeCellRead, readFreshCell, hwin_free,
        startsWithErase]
      congr 2 <;> omega
  | succ m ih =>
    intro hm fuel st hw hfuel
    obtain ⟨fR, rfl⟩ : ∃ fR, fuel = fR + 9 := ⟨fuel - 9, by omega⟩
    have hd1 : defaultOrderDefs[1]? = some allocPairsDef := rfl
    have hd2 : defaultOrderDefs[2]? = some stepAllocDef := rfl
    have hd1_arg : allocPairsDef.arg = some .u64 := rfl
    have hinj : (false || !injHasCell State.PVal.one) = true := rfl
    have hgt0 : (1 > 0) := by decide
    have hne0 : (UInt64.ofNat (m + 1) == 0) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro h0
      have h1 := congrArg UInt64.toNat h0
      simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm] at h1
    have hwin_free : st.cellsBorn + cfg.window > st.cellsBorn + 1 := by omega
    let stNext : EvalState :=
      { st with
        workLeft := st.workLeft - 11
        constFuel := defaultOrderDefs.size
        cellsBorn := st.cellsBorn + 1 }
    have ihm := ih (by omega) fR stNext (by simp [stNext]; omega) (by omega)
    cases order
    · rw [allocPairsDef]
      simp only [evalFnAux, evalExpAux, chargeWork, hgt0,
        show 1 ≤ st.workLeft from by omega,
        show 1 ≤ st.workLeft - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero, List.set,
        Op.apply, hne0, Val.ofBool, opValToPVal,
        allocTup, hd2, stepAllocDef, Option.isSome_some,
        chargeCellRead, readFreshCell, hwin_free,
        startsWithErase, hinj]
      rw [eval_sub_one cfg .leftToRight fR (by omega) m hm _ (by dsimp only; omega)]
      dsimp only
      simp only [hd1, hd1_arg, Option.isSome_some, ↓reduceIte]
      have hst_eq : { st with
          workLeft := st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1
          constFuel := defaultOrderDefs.size
          cellsBorn := st.cellsBorn + 1 } = stNext := by
        simp only [stNext]; congr 1 <;> omega
      rw [hst_eq, ihm]
      simp only [stNext]
      congr 2 <;> omega
    · rw [allocPairsDef]
      simp only [evalFnAux, evalExpAux, chargeWork, hgt0,
        show 1 ≤ st.workLeft from by omega,
        show 1 ≤ st.workLeft - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        show 1 ≤ st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 from by omega,
        ↓reduceIte, Bool.false_eq_true, List.getElem?_cons_zero, List.set,
        Op.apply, hne0, Val.ofBool, opValToPVal,
        allocTup, hd2, stepAllocDef, Option.isSome_some,
        chargeCellRead, readFreshCell, hwin_free,
        startsWithErase, hinj]
      rw [eval_sub_one cfg .rightToLeft fR (by omega) m hm _ (by dsimp only; omega)]
      dsimp only
      simp only [hd1, hd1_arg, Option.isSome_some, ↓reduceIte]
      have hst_eq : { st with
          workLeft := st.workLeft - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1 - 1
          constFuel := defaultOrderDefs.size
          cellsBorn := st.cellsBorn + 1 } = stNext := by
        simp only [stNext]; congr 1 <;> omega
      rw [hst_eq, ihm]
      simp only [stNext]
      congr 2 <;> omega

private theorem eval_tup_ones (cfg : FarConfig) (order : EvalOrder) (defs : Array Def)
    (f : Nat) (env : List EnvEntry) (st : EvalState) (hw : 1 ≤ st.workLeft) :
    evalExpAux cfg order defs (f + 2) env false (.tup .one .one) st =
      (.val (.tup (.fresh st.cellsBorn) .one .one), env,
        { st with workLeft := st.workLeft - 1, constFuel := defs.size, cellsBorn := st.cellsBorn + 1 }) := by
  cases order <;> simp [evalExpAux, chargeWork, hw, allocTup]

private theorem eval_driver_enter (order : EvalOrder) (f w : Nat) (hw : 3 ≤ w) :
    evalFnAux FarConfig.default order defaultOrderDefs (f + 6) [] [.one]
      driverDefaultDef.tree (EvalState.init defaultOrderDefs.size w) =
      (let (res, _, stF) := evalExpAux FarConfig.default order defaultOrderDefs (f + 1)
         [{ val := .tup (.fresh 0) .one .one, use := .once, used := false }] true
         defaultOrderPairExp
         { workLeft := w - 3, coldLeft := w, constFuel := 4, stackDepth := 1, peakStack := 1,
           cellsBorn := 1, hotFifo := [], coldCharges := 0 }
       (res, stF)) := by
  have hd3 : defaultOrderDefs[3]? = some pairBodyDefaultDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [driverDefaultDef, evalFnAux]
  simp only [chargeWork, EvalState.init, hsz, show 1 ≤ w from by omega, ↓reduceIte]
  rw [evalFnAux, evalExpAux, eval_tup_ones _ _ _ (f + 1) [] _ (by dsimp only; omega)]
  dsimp only
  simp only [hd3, pairBodyDefaultDef, Option.isSome_some, ↓reduceIte]
  rw [evalFnAux]
  simp only [chargeWork, hsz, show 1 ≤ w - 1 - 1 from by omega, ↓reduceIte]
  rw [evalFnAux]
  have hw3 : w - 1 - 1 - 1 = w - 3 := by omega
  rw [hw3]; rfl

private theorem eval_call_alloc (order : EvalOrder) (f : Nat)
    (env : List EnvEntry) (k : Nat) (hk_val : (2 ^ 18 : UInt64) = UInt64.ofNat k)
    (st : EvalState) (hw : 2 ≤ st.workLeft) :
    evalExpAux FarConfig.default order defaultOrderDefs (f + 2) env false (.call 1 (.num (2 ^ 18))) st =
      (let stCall := { st with
         workLeft := st.workLeft - 2
         constFuel := 4
         stackDepth := st.stackDepth + 1
         peakStack := Nat.max st.peakStack (st.stackDepth + 1) }
       let (rf, st3) := evalFnAux FarConfig.default order defaultOrderDefs (f + 1) []
         [.num (UInt64.ofNat k)] allocPairsDef.tree stCall
       (rf, env, { st3 with stackDepth := st.stackDepth })) := by
  have hd1 : defaultOrderDefs[1]? = some allocPairsDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [evalExpAux, evalExpAux]
  simp only [chargeWork, hsz, show 1 ≤ st.workLeft from by omega, show 1 ≤ st.workLeft - 1 from by omega,
    ↓reduceIte, Bool.false_eq_true, hd1, allocPairsDef, Option.isSome_some, hk_val]
  have hw2 : st.workLeft - 1 - 1 = st.workLeft - 2 := by omega
  rw [hw2]; rfl

private theorem eval_call_openPair_free (order : EvalOrder) (f : Nat) (st : EvalState)
    (hw : 4 ≤ st.workLeft) (hborn : st.cellsBorn < FarConfig.default.window) :
    evalExpAux FarConfig.default order defaultOrderDefs (f + 6)
        [{ val := .tup (.fresh 0) .one .one, use := .once, used := false }] false (.call 0 (.var 0)) st =
      (.val .one, [{ val := .tup (.fresh 0) .one .one, use := .once, used := true }],
        { st with
          workLeft := st.workLeft - 4
          constFuel := 4
          peakStack := Nat.max st.peakStack (st.stackDepth + 1) }) := by
  have hd0 : defaultOrderDefs[0]? = some openPairDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [evalExpAux, evalExpAux]
  simp only [List.getElem?_cons_zero, List.set, Bool.false_eq_true, ↓reduceIte,
    chargeWork, hsz,
    show 1 ≤ st.workLeft from by omega,
    show 1 ≤ st.workLeft - 1 from by omega,
    show 1 ≤ st.workLeft - 1 - 1 from by omega,
    show 1 ≤ st.workLeft - 1 - 1 - 1 from by omega,
    hd0, openPairDef, Option.isSome_some, evalFnAux, evalExpAux,
    chargeCellRead, readFreshCell, show 0 + FarConfig.default.window > st.cellsBorn from by omega]
  have hw4 : st.workLeft - 1 - 1 - 1 - 1 = st.workLeft - 4 := by omega
  rw [hw4]; rfl

private theorem eval_call_openPair_cold (order : EvalOrder) (f : Nat) (st : EvalState)
    (hw : 4 ≤ st.workLeft) (hcold : 256 ≤ st.coldLeft)
    (hfar : ¬ (0 + FarConfig.default.window > st.cellsBorn)) (hhot : st.hotFifo = [])
    (hcc : st.coldCharges = 0) :
    evalExpAux FarConfig.default order defaultOrderDefs (f + 6)
        [{ val := .tup (.fresh 0) .one .one, use := .once, used := false }] false (.call 0 (.var 0)) st =
      (.val .one, [{ val := .tup (.fresh 0) .one .one, use := .once, used := true }],
        { st with
          workLeft := st.workLeft - 4
          coldLeft := st.coldLeft - 256
          constFuel := 4
          peakStack := Nat.max st.peakStack (st.stackDepth + 1)
          hotFifo := [0]
          coldCharges := 256 }) := by
  have hd0 : defaultOrderDefs[0]? = some openPairDef := rfl
  have hsz : defaultOrderDefs.size = 4 := rfl
  rw [evalExpAux, evalExpAux]
  simp only [List.getElem?_cons_zero, List.set, Bool.false_eq_true, ↓reduceIte,
    chargeWork, hsz,
    show 1 ≤ st.workLeft from by omega,
    show 1 ≤ st.workLeft - 1 from by omega,
    show 1 ≤ st.workLeft - 1 - 1 from by omega,
    show 1 ≤ st.workLeft - 1 - 1 - 1 from by omega,
    hd0, openPairDef, Option.isSome_some, evalFnAux, evalExpAux,
    chargeCellRead, readFreshCell, hfar, hhot, hcc,
    show ([] : List Nat).contains (if FarConfig.default.pageCells == 0 then 0 else 0 / FarConfig.default.pageCells) = false from rfl,
    show FarConfig.default.coldWork ≤ st.coldLeft from by simp [FarConfig.default]; omega,
    fifoPush]
  have hw4 : st.workLeft - 1 - 1 - 1 - 1 = st.workLeft - 4 := by omega
  rw [hw4]; rfl

private theorem evalWith_of_arg_some (cfg : FarConfig) (order : EvalOrder)
    (defs : Array Def) (d : Def) (argTy : Ty) (harg : d.arg = some argTy)
    (pv : State.PVal) (w : Nat) {raw : RawOutcome} {stF : EvalState}
    (heval : evalFnAux cfg order defs (initialFuel defs d.tree w) [] [pv] d.tree
      (EvalState.init defs.size w) = (raw, stF)) :
    evalWith cfg order defs d pv w =
      { outcome := (raw.toStepOutcome stF).1
        pval := (raw.toStepOutcome stF).2
        peakStack := stF.peakStack
        cellsBorn := stF.cellsBorn
        coldCharges := stF.coldCharges } := by
  unfold evalWith evalDefWith
  rw [harg]
  dsimp only
  rw [heval]

/-- **Crown Jewel #5 (`birthOrder_refutes_orderIndependence`)**:
Under `SPEC.md` §6's `FarConfig.default` (`window = 2^18`, `pageCells = 2^10`, `hotPages = 2^8`,
`coldWork = 2^8`), the well-typed linear program `driverDefaultDef` (`defaultOrderPairExp =
(openPair(x), allocPairs(2^18))`) succeeds with `.done (.tup .one .one) _` under BOTH
`EvalOrder.leftToRight` and `EvalOrder.rightToLeft` at budget `w = 4000000`, yet incurs
`coldCharges = 0` under `leftToRight` and `coldCharges = 256` under `rightToLeft` — refuting
evaluation-order independence of birth-order `Far` pricing and justifying `kindliad`'s normative
`leftToRight` evaluation order. -/
theorem birthOrder_refutes_orderIndependence :
    let w := 4000000
    let rLR := evalWith FarConfig.default .leftToRight defaultOrderDefs driverDefaultDef .one w
    let rRL := evalWith FarConfig.default .rightToLeft defaultOrderDefs driverDefaultDef .one w
    checkDefs #[] defaultOrderDefs = true ∧
      checkDef #[] defaultOrderDefs driverDefaultDef = true ∧
      (∃ leftLR, rLR.outcome = .done (.tup .one .one) leftLR) ∧
      (∃ leftRL, rRL.outcome = .done (.tup .one .one) leftRL) ∧
      rLR.coldCharges = 0 ∧
      rRL.coldCharges = 256 ∧
      rLR.coldCharges ≠ rRL.coldCharges := by
  intro w0 rLR rRL
  have hwt := defaultOrderDefs_wellTyped
  have hwin : 2 ≤ FarConfig.default.window := by decide
  have hsz : defaultOrderDefs.size = 4 := rfl
  have hgen : ∀ (w k : Nat) (hk_val : (2 ^ 18 : UInt64) = UInt64.ofNat k)
      (hk_eq : k = 262144) (hw : 3000000 ≤ w),
      let F := initialFuel defaultOrderDefs driverDefaultDef.tree w
      evalFnAux FarConfig.default .leftToRight defaultOrderDefs F [] [.one]
          driverDefaultDef.tree (EvalState.init defaultOrderDefs.size w) =
        (.val (.tup (.fresh (1 + (k + 1))) .one .one),
          { workLeft := w - (9 + (11 * k + 9) + 1)
            coldLeft := w
            constFuel := 4
            stackDepth := 1
            peakStack := 2
            cellsBorn := 1 + (k + 1) + 1
            hotFifo := []
            coldCharges := 0 }) ∧
      evalFnAux FarConfig.default .rightToLeft defaultOrderDefs F [] [.one]
          driverDefaultDef.tree (EvalState.init defaultOrderDefs.size w) =
        (.val (.tup (.fresh (1 + (k + 1))) .one .one),
          { workLeft := w - (5 + (11 * k + 9) + 5)
            coldLeft := w - 256
            constFuel := 4
            stackDepth := 1
            peakStack := 2
            cellsBorn := 1 + (k + 1) + 1
            hotFifo := [0]
            coldCharges := 256 }) := by
    intro w k hk_val hk_eq hw F
    have hk_lt : k < 2 ^ 64 := by omega
    have hF_big : 12 * k + 30 ≤ F := by
      dsimp only [F, initialFuel]
      have hr : 2 ≤ rankStepBound defaultOrderDefs driverDefaultDef.tree :=
        (rankStepBound_spec defaultOrderDefs driverDefaultDef.tree).1
      rw [hsz]
      have hmul : 2 * 6 * 3000000 ≤ rankStepBound defaultOrderDefs driverDefaultDef.tree * (4 + 2) * w :=
        Nat.mul_le_mul (Nat.mul_le_mul_right 6 hr) hw
      omega
    obtain ⟨f0, hf0⟩ : ∃ f0, F = (f0 + 12) + 6 := ⟨F - 18, by omega⟩
    have hf0_k : 12 * k + 12 ≤ f0 + 11 := by omega
    constructor
    · rw [hf0, eval_driver_enter .leftToRight (f0 + 12) w (by omega)]
      rw [defaultOrderPairExp, evalExpAux]
      dsimp only
      rw [show f0 + 12 = (f0 + 6) + 6 from by omega]
      rw [eval_call_openPair_free .leftToRight (f0 + 6) _ (by dsimp only; omega)
        (by dsimp only [FarConfig.default]; omega)]
      dsimp only
      rw [show (f0 + 6) + 6 = (f0 + 10) + 2 from by omega]
      rw [eval_call_alloc .leftToRight (f0 + 10) _ k hk_val _ (by dsimp only; omega)]
      dsimp only
      rw [show f0 + 10 + 1 = f0 + 11 from by omega]
      rw [allocPairs_symbolic FarConfig.default .leftToRight hwin k hk_lt (f0 + 11) _
        (by dsimp only; omega) hf0_k]
      dsimp only [chargeWork, allocTup]
      simp only [hsz, show 1 ≤ w - 3 - 4 - 2 - (11 * k + 9) from by omega, ↓reduceIte]
      have hw_fin : w - 3 - 4 - 2 - (11 * k + 9) - 1 = w - (9 + (11 * k + 9) + 1) := by omega
      rw [hw_fin]; rfl
    · rw [hf0, eval_driver_enter .rightToLeft (f0 + 12) w (by omega)]
      rw [defaultOrderPairExp, evalExpAux]
      dsimp only
      rw [show f0 + 12 = (f0 + 10) + 2 from by omega]
      rw [eval_call_alloc .rightToLeft (f0 + 10) _ k hk_val _ (by dsimp only; omega)]
      dsimp only
      rw [show f0 + 10 + 1 = f0 + 11 from by omega]
      rw [allocPairs_symbolic FarConfig.default .rightToLeft hwin k hk_lt (f0 + 11) _
        (by dsimp only; omega) hf0_k]
      dsimp only
      rw [show (f0 + 10) + 2 = (f0 + 6) + 6 from by omega]
      rw [eval_call_openPair_cold .rightToLeft (f0 + 6) _
        (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only [FarConfig.default]; omega) rfl rfl]
      dsimp only [chargeWork, allocTup]
      simp only [hsz, show 1 ≤ w - 3 - 2 - (11 * k + 9) - 4 from by omega, ↓reduceIte]
      have hw_fin : w - 3 - 2 - (11 * k + 9) - 4 - 1 = w - (5 + (11 * k + 9) + 5) := by omega
      rw [hw_fin]; rfl
  obtain ⟨hLR, hRL⟩ := hgen w0 262144 rfl rfl (by omega)
  have eLR : rLR = _ := evalWith_of_arg_some _ _ _ _ .top rfl _ w0 hLR
  have eRL : rRL = _ := evalWith_of_arg_some _ _ _ _ .top rfl _ w0 hRL
  refine ⟨hwt.1, hwt.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eLR]; exact ⟨_, rfl⟩
  · rw [eRL]; exact ⟨_, rfl⟩
  · rw [eLR]
  · rw [eRL]
  · rw [eLR, eRL]; decide

end Kindliad.NanoBend
