import Kindliad.Machine.SpineUnbox

/-!
# Modular `CmpBranch` Peephole Fusion (`tryFuseCmpBranch` & `fuseCmpBranchFile_refines`)

Mechanizes dead-slot `[Opr{RR,RI,IR}(eq|lt, dst := s, ...), MatBranch(s, side, lbl)]` to
`CmpBranch{RR,RI,IR}` fusion (`tryFuseAt`, `tryFuseCmpBranch`, `fuseCmpBranchFile`), cross-function
transition counting (`irTransCount`, `forwardOnly_terminates_within_trans`), and exact `evalIrSteps`
refinement (`tryFuseCmpBranch_refines`, `fuseCmpBranchFile_refines`).
-/

namespace Kindliad.Machine

open Kindliad.NanoBend

/-! ## 3. Modular `CmpBranch` Peephole Fusion (`tryFuseCmpBranch` & `tryFuseCmpBranch_refines`) -/

/-- Attempt a single `[Opr{RR,RI,IR}(cmp, dst := s, ...), MatBranch(s, side, lbl)] → [CmpBranch(...)]`
peephole fusion at `idx` when `s` is dead from `idx + 2` onward! -/
def tryFuseAt (ops : Array IrOp) (idx : Nat) : Option (Array IrOp) :=
  match ops[idx]?, ops[idx + 1]? with
  | some (.oprRR op dst lhs rhs), some (.matBranch slot side lbl) =>
    if op.isCmp && slot == dst && slotDeadFrom ops (idx + 2) dst then
      some (ops.extract 0 idx ++ #[.cmpBranchRR op lhs rhs side lbl] ++ ops.extract (idx + 2) ops.size)
    else none
  | some (.oprRI op dst lhs imm), some (.matBranch slot side lbl) =>
    if op.isCmp && slot == dst && slotDeadFrom ops (idx + 2) dst then
      some (ops.extract 0 idx ++ #[.cmpBranchRI op lhs imm side lbl] ++ ops.extract (idx + 2) ops.size)
    else none
  | some (.oprIR op dst imm rhs), some (.matBranch slot side lbl) =>
    if op.isCmp && slot == dst && slotDeadFrom ops (idx + 2) dst then
      some (ops.extract 0 idx ++ #[.cmpBranchIR op imm rhs side lbl] ++ ops.extract (idx + 2) ops.size)
    else none
  | _, _ => none

/-- Backward sweep applying `tryFuseAt` at every index `idx ≥ unboxedIdx` without shifting earlier
indices. -/
def tryFuseCmpBranchAux (unboxedIdx : Nat) : Nat → Array IrOp → Array IrOp
  | 0, ops => ops
  | k + 1, ops =>
    let ops1 :=
      if unboxedIdx ≤ k then
        match tryFuseAt ops k with
        | some ops' => ops'
        | none => ops
      else ops
    tryFuseCmpBranchAux unboxedIdx k ops1

/-- Modular `CmpBranch` peephole fusion pass on a single `IrFun`. -/
def tryFuseCmpBranch (f : IrFun) : IrFun :=
  { f with ops := tryFuseCmpBranchAux f.unboxedOpIdx f.ops.size f.ops }

/-- Apply `tryFuseCmpBranch` across every function in an `IrFile`. -/
def fuseCmpBranchFile (file : IrFile) : IrFile :=
  { funs := file.funs.map tryFuseCmpBranch }

theorem tryFuseAt_size {ops ops' : Array IrOp} {idx : Nat}
    (h : tryFuseAt ops idx = some ops') :
    idx + 1 < ops.size ∧ ops'.size = ops.size - 1 := by
  unfold tryFuseAt at h
  cases h0 : ops[idx]? with
  | none => simp [h0] at h
  | some op0 =>
    cases h1 : ops[idx + 1]? with
    | none => simp [h0, h1] at h
    | some op1 =>
      have hlt1 : idx + 1 < ops.size := (Array.getElem?_eq_some_iff.mp h1).1
      simp only [h0, h1] at h
      cases op0 <;> cases op1 <;> simp at h
      all_goals
        obtain ⟨_, rfl⟩ := h
        refine ⟨hlt1, ?_⟩
        simp only [Array.size_append, Array.size_extract, Array.size_push, Nat.min_self]
        omega

theorem tryFuseCmpBranchAux_size_le (u : Nat) : ∀ k ops,
    (tryFuseCmpBranchAux u k ops).size ≤ ops.size
  | 0, _ => Nat.le_refl _
  | k + 1, ops => by
    simp only [tryFuseCmpBranchAux]
    split
    · cases hf : tryFuseAt ops k with
      | none => exact tryFuseCmpBranchAux_size_le u k ops
      | some ops' =>
        have hsz := (tryFuseAt_size hf).2
        exact Nat.le_trans (tryFuseCmpBranchAux_size_le u k ops') (by omega)
    · exact tryFuseCmpBranchAux_size_le u k ops

theorem tryFuseCmpBranch_size_le (f : IrFun) : (tryFuseCmpBranch f).ops.size ≤ f.ops.size :=
  tryFuseCmpBranchAux_size_le f.unboxedOpIdx f.ops.size f.ops

/-- PC remapping across a single `tryFuseAt ops idx = some ops'` rewrite:
indices `≤ idx` stay unchanged, indices `> idx` shift left by `1`. -/
def fuseMapPc (idx pc : Nat) : Nat :=
  if pc ≤ idx then pc else pc - 1

/-- Check whether `ops'` is the result of fusing `[Opr(cmp, dst:=s, ...), MatBranch(s, side, lbl)]`
at `idx` into `[CmpBranch(...)]`, extracting the exact fused components. -/
private theorem tryFuseAt_spec {ops ops' : Array IrOp} {idx : Nat}
    (h : tryFuseAt ops idx = some ops') :
    idx + 1 < ops.size ∧
    ops'.size = ops.size - 1 ∧
    ∃ (cmp : Op) (s : Slot) (side : Bool) (lbl : LabelId) (op0 cmpOp : IrOp),
      ops[idx]? = some op0 ∧
      ops[idx + 1]? = some (.matBranch s side lbl) ∧
      cmp.isCmp = true ∧
      slotDeadFrom ops (idx + 2) s = true ∧
      ops' = ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size ∧
      ((∃ lhs rhs, op0 = .oprRR cmp s lhs rhs ∧ cmpOp = .cmpBranchRR cmp lhs rhs side lbl) ∨
       (∃ lhs imm, op0 = .oprRI cmp s lhs imm ∧ cmpOp = .cmpBranchRI cmp lhs imm side lbl) ∨
       (∃ imm rhs, op0 = .oprIR cmp s imm rhs ∧ cmpOp = .cmpBranchIR cmp imm rhs side lbl)) := by
  unfold tryFuseAt at h
  cases h0 : ops[idx]? with
  | none => simp [h0] at h
  | some op0 =>
    cases h1 : ops[idx + 1]? with
    | none => simp [h0, h1] at h
    | some op1 =>
      have hlt1 : idx + 1 < ops.size := (Array.getElem?_eq_some_iff.mp h1).1
      simp only [h0, h1] at h
      cases op0 with
      | oprRR op dst lhs rhs =>
        cases op1 with
        | matBranch slot side lbl =>
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨hcmp, hsd⟩, hdead⟩ := hc
            subst hsd
            injection h with hops'
            subst hops'
            refine ⟨hlt1, by simp [Array.size_append, Array.size_extract, Array.size_push]; omega,
              op, slot, side, lbl, .oprRR op slot lhs rhs, .cmpBranchRR op lhs rhs side lbl,
              rfl, rfl, hcmp, hdead, rfl, Or.inl ⟨lhs, rhs, rfl, rfl⟩⟩
          · nomatch h
        | _ => nomatch h
      | oprRI op dst lhs imm =>
        cases op1 with
        | matBranch slot side lbl =>
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨hcmp, hsd⟩, hdead⟩ := hc
            subst hsd
            injection h with hops'
            subst hops'
            refine ⟨hlt1, by simp [Array.size_append, Array.size_extract, Array.size_push]; omega,
              op, slot, side, lbl, .oprRI op slot lhs imm, .cmpBranchRI op lhs imm side lbl,
              rfl, rfl, hcmp, hdead, rfl, Or.inr (Or.inl ⟨lhs, imm, rfl, rfl⟩)⟩
          · nomatch h
        | _ => nomatch h
      | oprIR op dst imm rhs =>
        cases op1 with
        | matBranch slot side lbl =>
          dsimp only at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨hcmp, hsd⟩, hdead⟩ := hc
            subst hsd
            injection h with hops'
            subst hops'
            refine ⟨hlt1, by simp [Array.size_append, Array.size_extract, Array.size_push]; omega,
              op, slot, side, lbl, .oprIR op slot imm rhs, .cmpBranchIR op imm rhs side lbl,
              rfl, rfl, hcmp, hdead, rfl, Or.inr (Or.inr ⟨imm, rhs, rfl, rfl⟩)⟩
          · nomatch h
        | _ => nomatch h
      | _ => nomatch h

private theorem ops_fused_getElem_lt {ops : Array IrOp} {idx : Nat} {cmpOp : IrOp}
    (hlt1 : idx + 1 < ops.size) {pc : Nat} (hpc : pc < idx) :
    (ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size)[pc]? = ops[pc]? := by
  have hl1 : (ops.extract 0 idx).size = idx := by simp; omega
  have hl2 : (ops.extract 0 idx ++ #[cmpOp]).size = idx + 1 := by simp [hl1]
  have htot : (ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size).size = ops.size - 1 := by
    simp only [Array.size_append, Array.size_extract, hl2, Nat.min_self]; omega
  rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
  rw [Array.getElem_append_left (by omega), Array.getElem_append_left (by omega)]
  simp

private theorem ops_fused_getElem_eq {ops : Array IrOp} {idx : Nat} {cmpOp : IrOp}
    (hlt1 : idx + 1 < ops.size) :
    (ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size)[idx]? = some cmpOp := by
  have hl1 : (ops.extract 0 idx).size = idx := by simp; omega
  have hl2 : (ops.extract 0 idx ++ #[cmpOp]).size = idx + 1 := by simp [hl1]
  have htot : (ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size).size = ops.size - 1 := by
    simp only [Array.size_append, Array.size_extract, hl2, Nat.min_self]; omega
  rw [Array.getElem?_eq_getElem (by omega)]
  rw [Array.getElem_append_left (by omega), Array.getElem_append_right (by omega)]
  simp [hl1]

private theorem ops_fused_getElem_gt {ops : Array IrOp} {idx : Nat} {cmpOp : IrOp}
    (hlt1 : idx + 1 < ops.size) {pc : Nat} (hpc : idx + 2 ≤ pc) :
    (ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size)[pc - 1]? = ops[pc]? := by
  have hl1 : (ops.extract 0 idx).size = idx := by simp; omega
  have hl2 : (ops.extract 0 idx ++ #[cmpOp]).size = idx + 1 := by simp [hl1]
  have htot : (ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size).size = ops.size - 1 := by
    simp only [Array.size_append, Array.size_extract, hl2, Nat.min_self]; omega
  by_cases hin : pc < ops.size
  · rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hin]
    rw [Array.getElem_append_right (by omega)]
    simp only [Array.getElem_extract]
    congr 1
    congr 1
    omega
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

private theorem findIdx?_eq_of_fused {ops ops' : Array IrOp} {idx : Nat} {cmpOp op0 : IrOp}
    {s : Slot} {side : Bool} {lbl0 : LabelId}
    (hlt1 : idx + 1 < ops.size)
    (h0 : ops[idx]? = some op0) (h1 : ops[idx + 1]? = some (.matBranch s side lbl0))
    (hnotLbl0 : ∀ l, op0 ≠ .label l) (hnotLblC : ∀ l, cmpOp ≠ .label l)
    (hops' : ops' = ops.extract 0 idx ++ #[cmpOp] ++ ops.extract (idx + 2) ops.size)
    (lbl : LabelId) :
    (ops'.findIdx? fun | .label l => l == lbl | _ => false) =
      (ops.findIdx? fun | .label l => l == lbl | _ => false).map (fuseMapPc idx) := by
  let pred : IrOp → Bool := fun | .label l => l == lbl | _ => false
  have hp_op0 : pred op0 = false := by
    cases op0 with
    | label l => exact absurd rfl (hnotLbl0 l)
    | _ => rfl
  have hp_cmp : pred cmpOp = false := by
    cases cmpOp with
    | label l => exact absurd rfl (hnotLblC l)
    | _ => rfl
  have hsz' : ops'.size = ops.size - 1 := by rw [hops']; simp [Array.size_append, Array.size_extract]; omega
  have hget_lt : ∀ j, j < idx → ops'[j]? = ops[j]? := fun j hj => by
    rw [hops']; exact ops_fused_getElem_lt hlt1 hj
  have hget_eq : ops'[idx]? = some cmpOp := by
    rw [hops']; exact ops_fused_getElem_eq hlt1
  have hget_gt : ∀ j, idx + 2 ≤ j → ops'[j - 1]? = ops[j]? := fun j hj => by
    rw [hops']; exact ops_fused_getElem_gt hlt1 hj
  cases hf : ops.findIdx? pred with
  | none =>
    simp only [Option.map_none]
    rw [Array.findIdx?_eq_none_iff] at hf ⊢
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
    by_cases hlt : j < idx
    · have hj_ops : j < ops.size := by omega
      have heq : ops'[j]? = ops[j]? := hget_lt j hlt
      rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj_ops] at heq
      injection heq with heq; rw [heq]
      exact hf ops[j] (Array.getElem_mem hj_ops)
    · by_cases heq : j = idx
      · subst heq
        have hge : ops'[j]? = some cmpOp := hget_eq
        rw [Array.getElem?_eq_getElem hj] at hge
        injection hge with hge; rw [hge]; exact hp_cmp
      · have hj1 : idx + 2 ≤ j + 1 := by omega
        have hj1_lt : j + 1 < ops.size := by omega
        have heq' : ops'[j]? = ops[j + 1]? := by simpa using hget_gt (j + 1) hj1
        rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj1_lt] at heq'
        injection heq' with heq'; rw [heq']
        exact hf ops[j + 1] (Array.getElem_mem hj1_lt)
  | some p =>
    simp only [Option.map_some]
    obtain ⟨hp_lt, hp_true, hp_min⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    have hp_ne_idx : p ≠ idx := by
      intro heq; subst heq
      have hg : ops[p]? = some op0 := h0
      rw [Array.getElem?_eq_getElem hp_lt] at hg
      injection hg with hg; rw [hg, hp_op0] at hp_true; simp at hp_true
    have hp_ne_idx1 : p ≠ idx + 1 := by
      intro heq; subst heq
      have hg : ops[idx + 1]? = some (.matBranch s side lbl0) := h1
      rw [Array.getElem?_eq_getElem hp_lt] at hg
      injection hg with hg; rw [hg] at hp_true; simp [pred] at hp_true
    rw [Array.findIdx?_eq_some_iff_getElem]
    by_cases hplt : p < idx
    · have hmp : fuseMapPc idx p = p := by simp [fuseMapPc, show p ≤ idx by omega]
      rw [hmp]
      refine ⟨by omega, ?_, ?_⟩
      · have heq := hget_lt p hplt
        rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hp_lt] at heq
        injection heq with heq; rw [heq]; exact hp_true
      · intro j hj
        have heq := hget_lt j (by omega)
        rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at heq
        injection heq with heq; rw [heq]; exact hp_min j hj
    · have hp_ge2 : idx + 2 ≤ p := by omega
      have hmp : fuseMapPc idx p = p - 1 := by simp [fuseMapPc, show ¬ p ≤ idx by omega]
      rw [hmp]
      refine ⟨by omega, ?_, ?_⟩
      · have heq := hget_gt p hp_ge2
        rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hp_lt] at heq
        injection heq with heq; rw [heq]; exact hp_true
      · intro j hj
        by_cases hjlt : j < idx
        · have heq := hget_lt j hjlt
          rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at heq
          injection heq with heq; rw [heq]; exact hp_min j (by omega)
        · by_cases hjeq : j = idx
          · subst hjeq
            have heq := hget_eq
            rw [Array.getElem?_eq_getElem (by omega)] at heq
            injection heq with heq
            change ¬ pred ops'[j] = true
            rw [heq, hp_cmp]; decide
          · have heq : ops'[j]? = ops[j + 1]? := by simpa using hget_gt (j + 1) (by omega)
            rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at heq
            injection heq with heq; rw [heq]; exact hp_min (j + 1) (by omega)

/-- `tryFuseAt` preserves `ForwardOnlyFun`! -/
theorem tryFuseAt_forwardOnly {f : IrFun} {ops' : Array IrOp} {idx : Nat}
    (hfwd : ForwardOnlyFun f) (hfuse : tryFuseAt f.ops idx = some ops') :
    ForwardOnlyFun { f with ops := ops' } := by
  obtain ⟨hlt1, hsz', cmp, s, side, lbl0, op0, cmpOp, h0, h1, hcmp, _, hops', hcases⟩ :=
    tryFuseAt_spec hfuse
  have hnot0 : ∀ l, op0 ≠ .label l := by
    rcases hcases with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> intro _ h <;> nomatch h
  have hnotC : ∀ l, cmpOp ≠ .label l := by
    rcases hcases with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro _ h <;> nomatch h
  have hlbl_eq : ∀ lbl, ({ f with ops := ops' } : IrFun).labelPc? lbl =
      (f.labelPc? lbl).map (fuseMapPc idx) := fun lbl =>
    findIdx?_eq_of_fused hlt1 h0 h1 hnot0 hnotC hops' lbl
  dsimp only [ForwardOnlyFun]
  intro pc op hop
  have hpc_lt : pc < ops'.size := (Array.getElem?_eq_some_iff.mp hop).1
  by_cases hlt : pc < idx
  · have heq : f.ops[pc]? = some op := by
      have := ops_fused_getElem_lt (cmpOp := cmpOp) hlt1 hlt
      rw [← hops', hop] at this; exact this.symm
    have hf0 := hfwd pc op heq
    cases op <;> try trivial
    all_goals
      obtain ⟨lp, hlp, hgt, hlplt⟩ := hf0
      refine ⟨fuseMapPc idx lp, by rw [hlbl_eq, hlp]; rfl, ?_, ?_⟩
      · simp only [fuseMapPc]; split <;> omega
      · simp only [fuseMapPc]; split <;> omega
  · by_cases heq : pc = idx
    · subst heq
      have heqc : op = cmpOp := by
        have := ops_fused_getElem_eq (cmpOp := cmpOp) hlt1
        rw [← hops', hop] at this; injection this
      subst heqc
      have hf1 := hfwd (pc + 1) (.matBranch s side lbl0) h1
      obtain ⟨lp, hlp, hgt, hlplt⟩ := hf1
      rcases hcases with ⟨lhs, rhs, _, rfl⟩ | ⟨lhs, imm, _, rfl⟩ | ⟨imm, rhs, _, rfl⟩
      all_goals
        refine ⟨fuseMapPc pc lp, by rw [hlbl_eq, hlp]; rfl, ?_, ?_⟩
        · simp only [fuseMapPc]; split <;> omega
        · simp only [fuseMapPc]; split <;> omega
    · have hge : idx + 2 ≤ pc + 1 := by omega
      have heq0 : f.ops[pc + 1]? = some op := by
        have := ops_fused_getElem_gt (cmpOp := cmpOp) hlt1 hge
        simp only [Nat.add_sub_cancel] at this
        rw [← hops', hop] at this; exact this.symm
      have hf0 := hfwd (pc + 1) op heq0
      cases op <;> try trivial
      all_goals
        obtain ⟨lp, hlp, hgt, hlplt⟩ := hf0
        refine ⟨fuseMapPc idx lp, by rw [hlbl_eq, hlp]; rfl, ?_, ?_⟩
        · simp only [fuseMapPc]; split <;> omega
        · simp only [fuseMapPc]; split <;> omega

/-- **Core Soundness Theorem 2 (`tryFuseCmpBranch_refines`):**
Fusing `[Opr{RR,RI,IR}(eq|lt, dst := s, ...), MatBranch(s, side, lbl)]` at `idx ≥ f.unboxedOpIdx`
into `[CmpBranch{RR,RI,IR}(...)]` when `s` is dead after `MatBranch` preserves `evalIrSteps`
**identically** (same `RawOutcome`, `PVal`, `workLeft`, `coldLeft`, `cellsBorn`, `hotFifo`, and
`peakStack`, taking ≤ the original number of steps)! -/
private def FuseFrameRel (targetFun idx : Nat) (s : Slot) : List IrFrame → List IrFrame → Prop
  | [], [] => True
  | fr1 :: rs1, fr2 :: rs2 =>
    fr1.funIdx = fr2.funIdx ∧
    fr2.pc = (if fr1.funIdx == targetFun then fuseMapPc idx fr1.pc else fr1.pc) ∧
    (fr1.funIdx = targetFun → fr1.pc ≠ idx + 1) ∧
    fr1.retSlot = fr2.retSlot ∧
    fr1.savedDepth = fr2.savedDepth ∧
    (if fr1.funIdx == targetFun ∧ idx + 2 ≤ fr1.pc then
      SlotsAgreeOff (· = s) fr1.slots fr2.slots
     else fr1.slots = fr2.slots) ∧
    FuseFrameRel targetFun idx s rs1 rs2
  | _, _ => False

/-- Cross-function transition counter (`Call`, `TailCall`, or non-top-level `Ret`/`RetOne`) along an
IR execution trace. Used to show `ForwardOnlyFile` executions always finish inside `irInitialFuel`
even after `tryFuseCmpBranch` shrinks `f.ops.size`. -/
def irTransCount (cfg : FarConfig) (file : IrFile) :
    Nat → Nat → Nat → SlotEnv → IrState → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, funIdx, pc, σ, st =>
    match stepIr cfg file funIdx pc σ st with
    | .halt _ _ => 0
    | .cont fi' pc' σ' st' =>
      let isCross :=
        match file.funs[funIdx]? with
        | some f =>
          match f.ops[pc]? with
          | some (.call ..) | some (.tailCall ..) | some (.ret ..) | some (.retOne ..) => 1
          | _ => 0
        | none => 0
      isCross + irTransCount cfg file fuel fi' pc' σ' st'

/-- Helper: `file.funs.foldl (fun acc f => Nat.max acc f.ops.size) 0` bounds every `f.ops.size`. -/
theorem foldl_max_ops_ge (funs : Array IrFun) :
    ∀ (init : Nat),
      init ≤ funs.foldl (fun acc f => Nat.max acc f.ops.size) init ∧
      ∀ fi (hfi : fi < funs.size),
        funs[fi].ops.size ≤ funs.foldl (fun acc f => Nat.max acc f.ops.size) init := by
  have hlist : ∀ (l : List IrFun) (init : Nat),
      init ≤ l.foldl (fun acc f => Nat.max acc f.ops.size) init ∧
      ∀ f ∈ l, f.ops.size ≤ l.foldl (fun acc f => Nat.max acc f.ops.size) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons hd tl ih =>
      intro init
      obtain ⟨h1, h2⟩ := ih (Nat.max init hd.ops.size)
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 f hf'
  intro init
  rw [← Array.foldl_toList]
  obtain ⟨h1, h2⟩ := hlist funs.toList init
  exact ⟨h1, fun fi hfi => h2 funs[fi] (Array.mem_toList_iff.mpr (Array.getElem_mem hfi))⟩

/-- In any `ForwardOnlyFile`, any terminating execution with `T = irTransCount ...` cross-function
transitions already finishes within `maxOps * (T + 1)` steps (with `maxOps = max f.ops.size + 2`). -/
theorem forwardOnly_terminates_within_trans {cfg : FarConfig} {file : IrFile}
    (hfwd : ForwardOnlyFile file) :
    let maxOps := file.funs.foldl (fun acc f => Nat.max acc f.ops.size) 0 + 2
    ∀ (fuel funIdx pc : Nat) (σ : SlotEnv) (st : IrState),
      (evalIrSteps cfg file fuel funIdx pc σ st).1 ≠ .fuelExhausted →
      let T := irTransCount cfg file fuel funIdx pc σ st
      let fSize := match file.funs[funIdx]? with | some f => f.ops.size | none => 0
      let budget := maxOps * T + (fSize - pc) + 1
      evalIrSteps cfg file budget funIdx pc σ st = evalIrSteps cfg file fuel funIdx pc σ st := by
  dsimp only
  let maxOps := file.funs.foldl (fun acc f => Nat.max acc f.ops.size) 0 + 2
  have hmax : ∀ (fi : Nat) (f : IrFun), file.funs[fi]? = some f → f.ops.size + 2 ≤ maxOps := by
    intro fi f hf
    obtain ⟨hfi, rfl⟩ := Array.getElem?_eq_some_iff.mp hf
    have := (foldl_max_ops_ge file.funs 0).2 fi hfi
    dsimp only [maxOps]; omega
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ hne; exact absurd rfl hne
  | succ f ih =>
    intro funIdx pc σ st hne
    have hstep_budget : ∀ (fi' pc' : Nat) (σ' : SlotEnv) (st' : IrState),
        stepIr cfg file funIdx pc σ st = .cont fi' pc' σ' st' →
        let T := irTransCount cfg file (f + 1) funIdx pc σ st
        let T' := irTransCount cfg file f fi' pc' σ' st'
        let fSize := match file.funs[funIdx]? with | some fn => fn.ops.size | none => 0
        let fSize' := match file.funs[fi']? with | some fn => fn.ops.size | none => 0
        maxOps * T' + (fSize' - pc') + 1 ≤ maxOps * T + (fSize - pc) := by
      intro fi' pc' σ' st' hst
      simp only [irTransCount, hst]
      cases hfn : file.funs[funIdx]? with
      | none => simp [stepIr, hfn] at hst
      | some fn =>
        have hfn_fwd := hfwd funIdx fn hfn
        cases hop : fn.ops[pc]? with
        | none => simp [stepIr, hfn, hop] at hst
        | some op =>
          have hpc_lt : pc < fn.ops.size := (Array.getElem?_eq_some_iff.mp hop).1
          simp only [hop]
          cases op with
          | call _ _ _ _ | tailCall _ _ _ | ret _ _ | retOne _ _ =>
            -- Cross-function transition (`isCross = 1`), so `T = 1 + T'`!
            have hbound' : (match file.funs[fi']? with | some fn' => fn'.ops.size | none => 0) + 2 ≤ maxOps := by
              cases hfn' : file.funs[fi']? with
              | none => dsimp only [maxOps]; omega
              | some fn' => exact hmax fi' fn' hfn'
            have hmul : maxOps * (1 + irTransCount cfg file f fi' pc' σ' st') =
                maxOps + maxOps * irTransCount cfg file f fi' pc' σ' st' := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [hmul]
            omega
          | matBranch slot side lbl =>
            simp only [stepIr, hfn, hop] at hst
            cases hs : σ slot with
            | none => simp [hs] at hst
            | some pv =>
              cases pv with
              | inj _ sd _ =>
                simp only [hs] at hst
                by_cases hb : sd == side
                · simp only [hb, ↓reduceIte] at hst
                  obtain ⟨lp, hlp, hgt, hlplt⟩ := hfn_fwd pc _ hop
                  simp only [hlp, IrStepResult.cont.injEq] at hst
                  obtain ⟨rfl, rfl, _, _⟩ := hst
                  simp only [hfn, Nat.zero_add]; omega
                · simp only [hb, Bool.false_eq_true, ↓reduceIte, IrStepResult.cont.injEq] at hst
                  obtain ⟨rfl, rfl, _, _⟩ := hst
                  simp only [hfn, Nat.zero_add]; omega
              | one | num _ | tup _ _ _ => simp [hs] at hst
          | cmpBranchRR cmp lhs rhs bT lbl =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ lhs with
            | none => simp [h1] at hst
            | some pv1 =>
              cases pv1 with
              | one | tup _ _ _ | inj _ _ _ => simp [h1] at hst
              | num x =>
                cases h2 : σ rhs with
                | none => simp [h1, h2] at hst
                | some pv2 =>
                  cases pv2 with
                  | one | tup _ _ _ | inj _ _ _ => simp [h1, h2] at hst
                  | num y =>
                    simp only [h1, h2] at hst
                    cases hc : evalCmpBool? cmp x y with
                    | none => simp [hc] at hst
                    | some b =>
                      simp only [hc] at hst
                      by_cases hb : b == bT
                      · simp only [hb, ↓reduceIte] at hst
                        obtain ⟨lp, hlp, hgt, _⟩ := hfn_fwd pc _ hop
                        simp only [hlp, IrStepResult.cont.injEq] at hst
                        obtain ⟨rfl, rfl, _, _⟩ := hst
                        simp only [hfn, Nat.zero_add]; omega
                      · simp only [hb, Bool.false_eq_true, ↓reduceIte, IrStepResult.cont.injEq] at hst
                        obtain ⟨rfl, rfl, _, _⟩ := hst
                        simp only [hfn, Nat.zero_add]; omega
          | cmpBranchRI cmp lhs imm bT lbl =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ lhs with
            | none => simp [h1] at hst
            | some pv1 =>
              cases pv1 with
              | one | tup _ _ _ | inj _ _ _ => simp [h1] at hst
              | num x =>
                simp only [h1] at hst
                cases hc : evalCmpBool? cmp x imm with
                | none => simp [hc] at hst
                | some b =>
                  simp only [hc] at hst
                  by_cases hb : b == bT
                  · simp only [hb, ↓reduceIte] at hst
                    obtain ⟨lp, hlp, hgt, _⟩ := hfn_fwd pc _ hop
                    simp only [hlp, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst
                    simp only [hfn, Nat.zero_add]; omega
                  · simp only [hb, Bool.false_eq_true, ↓reduceIte, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst
                    simp only [hfn, Nat.zero_add]; omega
          | cmpBranchIR cmp imm rhs bT lbl =>
            simp only [stepIr, hfn, hop] at hst
            cases h2 : σ rhs with
            | none => simp [h2] at hst
            | some pv2 =>
              cases pv2 with
              | one | tup _ _ _ | inj _ _ _ => simp [h2] at hst
              | num y =>
                simp only [h2] at hst
                cases hc : evalCmpBool? cmp imm y with
                | none => simp [hc] at hst
                | some b =>
                  simp only [hc] at hst
                  by_cases hb : b == bT
                  · simp only [hb, ↓reduceIte] at hst
                    obtain ⟨lp, hlp, hgt, _⟩ := hfn_fwd pc _ hop
                    simp only [hlp, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst
                    simp only [hfn, Nat.zero_add]; omega
                  · simp only [hb, Bool.false_eq_true, ↓reduceIte, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst
                    simp only [hfn, Nat.zero_add]; omega
          | label _ | one _ _ | lit _ _ | bumpCells _ =>
            simp only [stepIr, hfn, hop, IrStepResult.cont.injEq] at hst
            obtain ⟨rfl, rfl, _, _⟩ := hst
            simp only [hfn, Nat.zero_add]; omega
          | matPeel slot cb =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ slot with
            | none => simp [h1] at hst
            | some pv =>
              cases pv with
              | one | num _ | tup _ _ _ => simp [h1] at hst
              | inj orig _ inner =>
                simp only [h1] at hst
                split at hst
                · cases hc : chargeCellReadIr cfg file.funs.size orig st with
                  | none => simp [hc] at hst
                  | some st1 =>
                    simp only [hc, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
                · simp only [IrStepResult.cont.injEq] at hst
                  obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | matOpenU64 slot =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ slot with
            | none => simp [h1] at hst
            | some pv =>
              cases pv with
              | one | num _ | tup _ _ _ => simp [h1] at hst
              | inj orig _ inner =>
                cases inner with
                | one | tup _ _ _ | inj _ _ _ => simp [h1] at hst
                | num n =>
                  simp only [h1] at hst
                  cases hc : chargeCellReadIr cfg file.funs.size orig st with
                  | none => simp [hc] at hst
                  | some st1 =>
                    simp only [hc, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | get src _ _ =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ src with
            | none => simp [h1] at hst
            | some pv =>
              cases pv with
              | one | num _ | inj _ _ _ => simp [h1] at hst
              | tup orig a b =>
                simp only [h1] at hst
                cases hc : chargeCellReadIr cfg file.funs.size orig st with
                | none => simp [hc] at hst
                | some st1 =>
                  simp only [hc, IrStepResult.cont.injEq] at hst
                  obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | inj slot _ _ | mov _ slot =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ slot with
            | none => simp [h1] at hst
            | some _ =>
              simp only [h1, IrStepResult.cont.injEq] at hst
              obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | tup lhs rhs _ =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ lhs with
            | none => simp [h1] at hst
            | some _ =>
              cases h2 : σ rhs with
              | none => simp [h1, h2] at hst
              | some _ =>
                simp only [h1, h2, IrStepResult.cont.injEq] at hst
                obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | oprRR _ _ lhs rhs =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ lhs with
            | none => simp [h1] at hst
            | some pv1 =>
              cases pv1 with
              | one | tup _ _ _ | inj _ _ _ => simp [h1] at hst
              | num _ =>
                cases h2 : σ rhs with
                | none => simp [h1, h2] at hst
                | some pv2 =>
                  cases pv2 with
                  | one | tup _ _ _ | inj _ _ _ => simp [h1, h2] at hst
                  | num _ =>
                    simp only [h1, h2, IrStepResult.cont.injEq] at hst
                    obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | oprRI _ _ lhs _ =>
            simp only [stepIr, hfn, hop] at hst
            cases h1 : σ lhs with
            | none => simp [h1] at hst
            | some pv1 =>
              cases pv1 with
              | one | tup _ _ _ | inj _ _ _ => simp [h1] at hst
              | num _ =>
                simp only [h1, IrStepResult.cont.injEq] at hst
                obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | oprIR _ _ _ rhs =>
            simp only [stepIr, hfn, hop] at hst
            cases h2 : σ rhs with
            | none => simp [h2] at hst
            | some pv2 =>
              cases pv2 with
              | one | tup _ _ _ | inj _ _ _ => simp [h2] at hst
              | num _ =>
                simp only [h2, IrStepResult.cont.injEq] at hst
                obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | pay work =>
            simp only [stepIr, hfn, hop] at hst
            cases hc : chargeWorkIr file.funs.size work st with
            | none => simp [hc] at hst
            | some _ =>
              simp only [hc, IrStepResult.cont.injEq] at hst
              obtain ⟨rfl, rfl, _, _⟩ := hst; simp only [hfn, Nat.zero_add]; omega
          | halt _ _ work =>
            simp only [stepIr, hfn, hop] at hst
            cases hc : chargeWorkIr file.funs.size work st <;> simp [hc] at hst
    cases hst : stepIr cfg file funIdx pc σ st with
    | halt out st' =>
      simp only [evalIrSteps, hst]
    | cont fi' pc' σ' st' =>
      have hne' : (evalIrSteps cfg file f fi' pc' σ' st').1 ≠ .fuelExhausted := by
        simpa [evalIrSteps, hst] using hne
      have hih := ih fi' pc' σ' st' hne'
      have hbud := hstep_budget fi' pc' σ' st' hst
      simp only [evalIrSteps, hst]
      exact evalIrSteps_fuel_mono hih hne' hbud

private theorem tryFuseAt_steps_sim {cfg : FarConfig} {file : IrFile}
    {targetFun idx : Nat} {ft : IrFun} {ops' : Array IrOp}
    (hft : file.funs[targetFun]? = some ft)
    (hfwd : ForwardOnlyFun ft)
    (hunboxed : ft.unboxedOpIdx ≤ idx)
    (hfuse : tryFuseAt ft.ops idx = some ops') :
    let ft' : IrFun := { ft with ops := ops' }
    let file' : IrFile := { funs := file.funs.setIfInBounds targetFun ft' }
    let s : Slot := match ft.ops[idx + 1]? with | some (.matBranch sl _ _) => sl | _ => 0
    ∀ (fuel funIdx pc : Nat) (σ1 σ2 : SlotEnv) (est : EvalState) (fs1 fs2 : List IrFrame),
      (funIdx = targetFun → pc ≠ idx + 1) →
      (if funIdx == targetFun ∧ idx + 2 ≤ pc then SlotsAgreeOff (· = s) σ1 σ2 else σ1 = σ2) →
      FuseFrameRel targetFun idx s fs1 fs2 →
      (evalIrSteps cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1)).1 ≠ .fuelExhausted →
      let pc' := if funIdx == targetFun then fuseMapPc idx pc else pc
      let r1 := evalIrSteps cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1)
      let r2 := evalIrSteps cfg file' fuel funIdx pc' σ2 (IrState.ofEvalState est fs2)
      r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
      irTransCount cfg file' fuel funIdx pc' σ2 (IrState.ofEvalState est fs2) =
        irTransCount cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1) := by
  obtain ⟨hlt1, hsz', cmp, s0, side, lbl0, op0, cmpOp, h0, h1, hcmp, hdead, hops', hcases⟩ :=
    tryFuseAt_spec hfuse
  have hs_eq : (match ft.ops[idx + 1]? with | some (.matBranch sl _ _) => sl | _ => 0) = s0 := by
    rw [h1]
  have hnot0 : ∀ l, op0 ≠ .label l := by
    rcases hcases with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> intro _ h <;> nomatch h
  have hnotC : ∀ l, cmpOp ≠ .label l := by
    rcases hcases with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> intro _ h <;> nomatch h
  have htarget_lt : targetFun < file.funs.size := (Array.getElem?_eq_some_iff.mp hft).1
  let ft' : IrFun := { ft with ops := ops' }
  let file' : IrFile := { funs := file.funs.setIfInBounds targetFun ft' }
  have hfile'_size : file'.funs.size = file.funs.size := by
    simp [file', Array.size_setIfInBounds]
  have hfile'_target : file'.funs[targetFun]? = some ft' := by
    have hset : file.funs.setIfInBounds targetFun ft' = file.funs.set targetFun ft' htarget_lt := by
      simp [Array.setIfInBounds, htarget_lt]
    change (file.funs.setIfInBounds targetFun ft')[targetFun]? = some ft'
    rw [hset, Array.getElem?_eq_getElem (by rw [Array.size_set]; exact htarget_lt), Array.getElem_set_self]
  have hfile'_other : ∀ fi, fi ≠ targetFun → file'.funs[fi]? = file.funs[fi]? := by
    intro fi hne
    have hset : file.funs.setIfInBounds targetFun ft' = file.funs.set targetFun ft' htarget_lt := by
      simp [Array.setIfInBounds, htarget_lt]
    simp only [file', hset]
    by_cases hlt : fi < file.funs.size
    · rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hlt),
          Array.getElem?_eq_getElem hlt, Array.getElem_set_ne htarget_lt hlt (Ne.symm hne)]
    · rw [Array.getElem?_eq_none (by rw [Array.size_set]; omega), Array.getElem?_eq_none (by omega)]
  have hlbl_eq : ∀ lbl, ft'.labelPc? lbl = (ft.labelPc? lbl).map (fuseMapPc idx) := fun lbl =>
    findIdx?_eq_of_fused hlt1 h0 h1 hnot0 hnotC hops' lbl
  have hdead_iff := (slotDeadFrom_iff ft.ops (idx + 2) s0).mp hdead
  have hmap_zero : fuseMapPc idx 0 = 0 := by simp [fuseMapPc]
  have hmap_unboxed : fuseMapPc idx ft.unboxedOpIdx = ft.unboxedOpIdx := by
    simp [fuseMapPc, hunboxed]
  have htrans_mono : ∀ (fuel1 fuel2 fi pc : Nat) (σ : SlotEnv) (st : IrState),
      (evalIrSteps cfg file' fuel1 fi pc σ st).1 ≠ .fuelExhausted →
      fuel1 ≤ fuel2 →
      irTransCount cfg file' fuel2 fi pc σ st = irTransCount cfg file' fuel1 fi pc σ st := by
    intro fuel1
    induction fuel1 with
    | zero => intro _ _ _ _ _ hne _; exact absurd rfl hne
    | succ f1 ih1 =>
      intro fuel2 fi pc σ st hne hle
      cases fuel2 with
      | zero => omega
      | succ f2 =>
        cases hs : stepIr cfg file' fi pc σ st with
        | halt _ _ => simp only [irTransCount, hs]
        | cont fi' pc' σ' st' =>
          simp only [irTransCount, hs]
          have hne' : (evalIrSteps cfg file' f1 fi' pc' σ' st').1 ≠ .fuelExhausted := by
            simpa [evalIrSteps, hs] using hne
          rw [ih1 f2 fi' pc' σ' st' hne' (by omega)]
  -- Strong induction on `bound ≥ fuel`
  have hstrong : ∀ (bound fuel funIdx pc : Nat) (σ1 σ2 : SlotEnv) (est : EvalState) (fs1 fs2 : List IrFrame),
      fuel ≤ bound →
      (funIdx = targetFun → pc ≠ idx + 1) →
      (if funIdx == targetFun ∧ idx + 2 ≤ pc then SlotsAgreeOff (· = s0) σ1 σ2 else σ1 = σ2) →
      FuseFrameRel targetFun idx s0 fs1 fs2 →
      (evalIrSteps cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1)).1 ≠ .fuelExhausted →
      let pc' := if funIdx == targetFun then fuseMapPc idx pc else pc
      let r1 := evalIrSteps cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1)
      let r2 := evalIrSteps cfg file' fuel funIdx pc' σ2 (IrState.ofEvalState est fs2)
      r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
      irTransCount cfg file' fuel funIdx pc' σ2 (IrState.ofEvalState est fs2) =
        irTransCount cfg file fuel funIdx pc σ1 (IrState.ofEvalState est fs1) := by
    intro bound
    induction bound with
    | zero =>
      intro fuel _ _ _ _ _ _ _ hle _ _ _ hne
      have h0f : fuel = 0 := by omega
      subst h0f; exact absurd rfl hne
    | succ b ih =>
      intro fuel funIdx pc σ1 σ2 est fs1 fs2 hle hne_mid hσ hfs hne_fuel
      cases fuel with
      | zero => exact absurd rfl hne_fuel
      | succ f =>
        -- Helper for `returnVal`
        have hret : ∀ pv est',
            (match returnVal pv (IrState.ofEvalState est' fs1) with
              | .cont fi' pc' σ' st' => evalIrSteps cfg file f fi' pc' σ' st'
              | .halt out st' => (out, st')).1 ≠ .fuelExhausted →
            let r1 := match returnVal pv (IrState.ofEvalState est' fs1) with
              | .cont fi' pc' σ' st' => evalIrSteps cfg file f fi' pc' σ' st'
              | .halt out st' => (out, st')
            let r2 := match returnVal pv (IrState.ofEvalState est' fs2) with
              | .cont fi' pc' σ' st' => evalIrSteps cfg file' f fi' pc' σ' st'
              | .halt out st' => (out, st')
            r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
            (match returnVal pv (IrState.ofEvalState est' fs2) with
             | .halt _ _ => 0
             | .cont fi' pc' σ' st' => 1 + irTransCount cfg file' f fi' pc' σ' st') =
            (match returnVal pv (IrState.ofEvalState est' fs1) with
             | .halt _ _ => 0
             | .cont fi' pc' σ' st' => 1 + irTransCount cfg file f fi' pc' σ' st') := by
          intro pv est' hr1_ne
          cases fs1 with
          | nil =>
            cases fs2 with
            | nil => exact ⟨rfl, rfl, rfl⟩
            | cons _ _ => exact False.elim hfs
          | cons fr1 rs1 =>
            cases fs2 with
            | nil => exact False.elim hfs
            | cons fr2 rs2 =>
              obtain ⟨hfi, hpc2, hne1, hrs, hsd, hsl, hrest⟩ := hfs
              simp only [returnVal, IrState.ofEvalState, ← hfi, hpc2, ← hrs, ← hsd] at hr1_ne ⊢
              obtain ⟨h1', h2', h3'⟩ := ih f fr1.funIdx fr1.pc
                (fr1.slots.set fr1.retSlot pv) (fr2.slots.set fr1.retSlot pv)
                { est' with stackDepth := fr1.savedDepth } rs1 rs2 (by omega) hne1
                (by
                  by_cases hc : fr1.funIdx == targetFun ∧ idx + 2 ≤ fr1.pc
                  · simp only [hc] at hsl ⊢
                    exact slotsAgreeOff_set hsl fr1.retSlot pv
                  · simp only [hc, ↓reduceIte] at hsl ⊢; rw [hsl])
                hrest hr1_ne
              exact ⟨h1', h2', congrArg (1 + ·) h3'⟩
        -- Main split: at fused pair `(targetFun, idx)` vs everywhere else!
        by_cases hAtFuse : funIdx = targetFun ∧ pc = idx
        · obtain ⟨hfi_at, hpc_at⟩ := hAtFuse
          subst funIdx; subst pc
          have hσeq : σ1 = σ2 := by
            have hnot : ¬ (idx + 2 ≤ idx) := by omega
            simp only [beq_self_eq_true, true_and, hnot, ↓reduceIte] at hσ
            exact hσ
          subst hσeq
          have hpc'_eq : (if targetFun == targetFun then fuseMapPc idx idx else idx) = idx := by
            simp [fuseMapPc]
          dsimp only at hne_fuel ⊢
          rw [hpc'_eq]
          have hop'_idx : ft'.ops[idx]? = some cmpOp := by
            change ops'[idx]? = some cmpOp; rw [hops']; exact ops_fused_getElem_eq hlt1
          obtain ⟨lblPc, hlblPc, hlbl_gt, hlbl_lt⟩ := hfwd (idx + 1) (.matBranch s0 side lbl0) h1
          have hlblPc' : ft'.labelPc? lbl0 = some (fuseMapPc idx lblPc) := by
            rw [hlbl_eq, hlblPc]; rfl
          have hstep_branch : ∀ (b : Bool),
              (evalIrSteps cfg file f targetFun (idx + 1)
                (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1)).1 ≠ .fuelExhausted →
              let r1 := evalIrSteps cfg file f targetFun (idx + 1)
                          (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1)
              let nextPc' := if b == side then fuseMapPc idx lblPc else idx + 1
              let r2 := evalIrSteps cfg file' f targetFun nextPc' σ1 (IrState.ofEvalState est fs2)
              r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
              irTransCount cfg file' f targetFun nextPc' σ1 (IrState.ofEvalState est fs2) =
                irTransCount cfg file f targetFun (idx + 1)
                  (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1) := by
            intro b hr1_ne
            cases f with
            | zero => exact absurd rfl hr1_ne
            | succ f' =>
              have hstep_mat :
                  stepIr cfg file targetFun (idx + 1) (σ1.set s0 (.inj (.fresh 0) b .one))
                    (IrState.ofEvalState est fs1) =
                  .cont targetFun (if b == side then lblPc else idx + 2)
                    (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1) := by
                cases hb : (b == side) <;> simp [stepIr, hft, h1, hlblPc, hb]
              have hr1_eq :
                  evalIrSteps cfg file (f' + 1) targetFun (idx + 1)
                    (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1) =
                  evalIrSteps cfg file f' targetFun (if b == side then lblPc else idx + 2)
                    (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1) := by
                simp [evalIrSteps, hstep_mat]
              have htr1_eq :
                  irTransCount cfg file (f' + 1) targetFun (idx + 1)
                    (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1) =
                  irTransCount cfg file f' targetFun (if b == side then lblPc else idx + 2)
                    (σ1.set s0 (.inj (.fresh 0) b .one)) (IrState.ofEvalState est fs1) := by
                simp [irTransCount, hstep_mat, hft, h1]
              rw [hr1_eq] at hr1_ne ⊢
              rw [htr1_eq]
              let nextPc := if b == side then lblPc else idx + 2
              have hnext_ge : idx + 2 ≤ nextPc := by
                dsimp only [nextPc]; cases b == side <;> simp <;> omega
              have hnext_map : fuseMapPc idx nextPc = (if b == side then fuseMapPc idx lblPc else idx + 1) := by
                dsimp only [nextPc]; cases b == side <;> simp [fuseMapPc]
              have hag_s0 : SlotsAgreeOff (· = s0) (σ1.set s0 (.inj (.fresh 0) b .one)) σ1 := by
                intro k hk; simp [SlotEnv.set_ne _ _ hk]
              obtain ⟨h1', h2', h3'⟩ := ih f' targetFun nextPc
                (σ1.set s0 (.inj (.fresh 0) b .one)) σ1 est fs1 fs2 (by omega)
                (fun _ => by omega)
                (by simp only [beq_self_eq_true, true_and, hnext_ge, ↓reduceIte]; exact hag_s0)
                hfs hr1_ne
              simp only [beq_self_eq_true, ↓reduceIte, hnext_map] at h1' h2' h3'
              have hne2 : (evalIrSteps cfg file' f' targetFun (if b == side then fuseMapPc idx lblPc else idx + 1)
                  σ1 (IrState.ofEvalState est fs2)).1 ≠ .fuelExhausted := by
                rw [h1']; exact hr1_ne
              have hmono := evalIrSteps_fuel_mono (fuel1 := f') (fuel2 := f' + 1) rfl hne2 (by omega)
              have htmono := htrans_mono f' (f' + 1) targetFun
                (if b == side then fuseMapPc idx lblPc else idx + 1) σ1 (IrState.ofEvalState est fs2)
                hne2 (by omega)
              dsimp only
              rw [hmono, htmono]
              exact ⟨h1', h2', h3'⟩
          rcases hcases with ⟨lhs, rhs, rfl, rfl⟩ | ⟨lhs, imm, rfl, rfl⟩ | ⟨imm, rhs, rfl, rfl⟩
          · simp only [evalIrSteps, irTransCount, stepIr, hft, h0, hfile'_target, hop'_idx] at hne_fuel ⊢
            cases hvl : σ1 lhs with
            | none => simp
            | some pvl =>
              cases pvl with
              | num x =>
                cases hvr : σ1 rhs with
                | none => simp
                | some pvr =>
                  cases pvr with
                  | num y =>
                    obtain ⟨b, hcb, happ⟩ := evalCmpBool?_of_isCmp hcmp x y
                    simp only [hvl, hvr, happ, hcb, hlblPc', Nat.zero_add] at hne_fuel ⊢
                    cases hb : (b == side) <;> simpa [hb] using hstep_branch b hne_fuel
                  | one | tup _ _ _ | inj _ _ _ => simp
              | one | tup _ _ _ | inj _ _ _ => simp
          · simp only [evalIrSteps, irTransCount, stepIr, hft, h0, hfile'_target, hop'_idx] at hne_fuel ⊢
            cases hvl : σ1 lhs with
            | none => simp
            | some pvl =>
              cases pvl with
              | num x =>
                obtain ⟨b, hcb, happ⟩ := evalCmpBool?_of_isCmp hcmp x imm
                simp only [hvl, happ, hcb, hlblPc', Nat.zero_add] at hne_fuel ⊢
                cases hb : (b == side) <;> simpa [hb] using hstep_branch b hne_fuel
              | one | tup _ _ _ | inj _ _ _ => simp
          · simp only [evalIrSteps, irTransCount, stepIr, hft, h0, hfile'_target, hop'_idx] at hne_fuel ⊢
            cases hvr : σ1 rhs with
            | none => simp
            | some pvr =>
              cases pvr with
              | num y =>
                obtain ⟨b, hcb, happ⟩ := evalCmpBool?_of_isCmp hcmp imm y
                simp only [hvr, happ, hcb, hlblPc', Nat.zero_add] at hne_fuel ⊢
                cases hb : (b == side) <;> simpa [hb] using hstep_branch b hne_fuel
              | one | tup _ _ _ | inj _ _ _ => simp
        · -- Lockstep case: `(funIdx, pc)` is NOT `(targetFun, idx)` and NOT `(targetFun, idx + 1)`!
          let pc' := if funIdx == targetFun then fuseMapPc idx pc else pc
          -- Check if `file.funs[funIdx]? = some fn`:
          cases hfn : file.funs[funIdx]? with
          | none =>
            have hfn' : file'.funs[funIdx]? = none := by
              have hne_fi : funIdx ≠ targetFun := by intro heq; rw [heq, hft] at hfn; nomatch hfn
              rw [hfile'_other funIdx hne_fi, hfn]
            simp [evalIrSteps, irTransCount, stepIr, hfn, hfn']
          | some fn =>
            have hfn'_ex : ∃ fn', file'.funs[funIdx]? = some fn' ∧
                fn'.ops[pc']? = fn.ops[pc]? ∧
                (∀ lbl, fn'.labelPc? lbl = (fn.labelPc? lbl).map (if funIdx == targetFun then fuseMapPc idx else id)) := by
              by_cases hfi : funIdx = targetFun
              · subst hfi
                rw [hft] at hfn; injection hfn with hfn; subst hfn
                refine ⟨ft', hfile'_target, ?_, ?_⟩
                · have hne0 : pc ≠ idx := fun h => hAtFuse ⟨rfl, h⟩
                  have hne1 : pc ≠ idx + 1 := hne_mid rfl
                  by_cases hlt : pc < idx
                  · have hpc' : pc' = pc := by simp [pc', fuseMapPc, show pc ≤ idx by omega]
                    rw [hpc']; change ops'[pc]? = ft.ops[pc]?
                    rw [hops']; exact ops_fused_getElem_lt hlt1 hlt
                  · have hge : idx + 2 ≤ pc := by omega
                    have hpc' : pc' = pc - 1 := by simp [pc', fuseMapPc, show ¬ pc ≤ idx by omega]
                    rw [hpc']; change ops'[pc - 1]? = ft.ops[pc]?
                    rw [hops']; exact ops_fused_getElem_gt hlt1 hge
                · intro lbl; simp [hlbl_eq lbl]
              · refine ⟨fn, by rw [hfile'_other funIdx hfi, hfn], ?_, ?_⟩
                · have hpc' : pc' = pc := by simp [pc', beq_eq_false_iff_ne.mpr hfi]
                  rw [hpc']
                · intro lbl; simp [beq_eq_false_iff_ne.mpr hfi]
            obtain ⟨fn', hfn', hop_eq, hlbl_fn⟩ := hfn'_ex
            dsimp only [pc'] at hop_eq
            cases hop : fn.ops[pc]? with
            | none =>
              rw [hop] at hop_eq
              simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq]
              exact ⟨trivial, rfl, trivial⟩
            | some op =>
              rw [hop] at hop_eq
              -- `σ1` and `σ2` agree on every slot read by `op`!
              have hslotEq : ∀ k, opReadsSlot op k = true → σ1 k = σ2 k := by
                intro k hk
                by_cases hin : funIdx == targetFun ∧ idx + 2 ≤ pc
                · simp only [hin] at hσ
                  apply hσ k
                  intro hks; subst hks
                  have hfi : funIdx = targetFun := beq_iff_eq.mp hin.1
                  subst hfi; rw [hft] at hfn; injection hfn with hfn; subst hfn
                  have := hdead_iff pc op hin.2 hop
                  simp [hk] at this
                · simp only [hin, ↓reduceIte] at hσ; rw [hσ]
              -- Helper for advancing to `pc + 1` in the same function:
              have hnext_ok : (funIdx = targetFun → pc + 1 ≠ idx + 1) ∧
                  pc' + 1 = (if funIdx == targetFun then fuseMapPc idx (pc + 1) else pc + 1) := by
                by_cases hfi : funIdx = targetFun
                · subst hfi
                  have hne0 : pc ≠ idx := fun h => hAtFuse ⟨rfl, h⟩
                  have hne1 : pc ≠ idx + 1 := hne_mid rfl
                  refine ⟨fun _ => by omega, ?_⟩
                  simp only [pc', beq_self_eq_true, ↓reduceIte, fuseMapPc]
                  by_cases hlt : pc < idx
                  · split <;> split <;> omega
                  · split <;> split <;> omega
                · simp [pc', hfi, beq_eq_false_iff_ne.mpr hfi]
              have hcont_next : ∀ σ1' σ2' est',
                  (if funIdx == targetFun ∧ idx + 2 ≤ pc + 1 then SlotsAgreeOff (· = s0) σ1' σ2' else σ1' = σ2') →
                  (evalIrSteps cfg file f funIdx (pc + 1) σ1' (IrState.ofEvalState est' fs1)).1 ≠ .fuelExhausted →
                  let r1 := evalIrSteps cfg file f funIdx (pc + 1) σ1' (IrState.ofEvalState est' fs1)
                  let r2 := evalIrSteps cfg file' f funIdx ((if funIdx == targetFun then fuseMapPc idx pc else pc) + 1) σ2' (IrState.ofEvalState est' fs2)
                  r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
                  irTransCount cfg file' f funIdx ((if funIdx == targetFun then fuseMapPc idx pc else pc) + 1) σ2' (IrState.ofEvalState est' fs2) =
                    irTransCount cfg file f funIdx (pc + 1) σ1' (IrState.ofEvalState est' fs1) := by
                intro σ1' σ2' est' hσ' hr1_ne
                dsimp only [pc'] at hnext_ok
                rw [hnext_ok.2]
                exact ih f funIdx (pc + 1) σ1' σ2' est' fs1 fs2 (by omega) hnext_ok.1 hσ' hfs hr1_ne
              have hσ_succ : (if funIdx == targetFun ∧ idx + 2 ≤ pc + 1 then SlotsAgreeOff (· = s0) σ1 σ2 else σ1 = σ2) := by
                by_cases hfi : funIdx = targetFun
                · subst hfi
                  have hne0 : pc ≠ idx := fun h => hAtFuse ⟨rfl, h⟩
                  have hne1 : pc ≠ idx + 1 := hne_mid rfl
                  by_cases hge : idx + 2 ≤ pc
                  · have hge1 : idx + 2 ≤ pc + 1 := by omega
                    simp only [beq_self_eq_true, true_and, hge, hge1, ↓reduceIte] at hσ ⊢
                    exact hσ
                  · have hlt1 : ¬ (idx + 2 ≤ pc + 1) := by omega
                    simp only [beq_self_eq_true, true_and, hge, hlt1, ↓reduceIte] at hσ ⊢
                    exact hσ
                · simp only [beq_eq_false_iff_ne.mpr hfi, Bool.false_eq_true] at hσ ⊢
                  exact hσ
              have hσ_succ_set : ∀ dst v,
                  (if funIdx == targetFun ∧ idx + 2 ≤ pc + 1 then SlotsAgreeOff (· = s0) (σ1.set dst v) (σ2.set dst v)
                   else σ1.set dst v = σ2.set dst v) := by
                intro dst v
                by_cases hc : funIdx == targetFun ∧ idx + 2 ≤ pc + 1
                · simp only [hc] at hσ_succ ⊢
                  exact slotsAgreeOff_set hσ_succ dst v
                · simp only [hc, ↓reduceIte] at hσ_succ ⊢
                  rw [hσ_succ]
              have hcont_lbl : ∀ lbl,
                  (funIdx = targetFun → ∀ lp, fn.labelPc? lbl = some lp → pc < lp ∧ lp ≠ idx + 1) →
                  (match
                    (match fn.labelPc? lbl with
                     | some lp => IrStepResult.cont funIdx lp σ1 (IrState.ofEvalState est fs1)
                     | none => IrStepResult.halt .typeErr (IrState.ofEvalState est fs1)) with
                    | .cont fi' pc1 σ' st' => evalIrSteps cfg file f fi' pc1 σ' st'
                    | .halt out st' => (out, st')).1 ≠ .fuelExhausted →
                  let r1 := match
                    (match fn.labelPc? lbl with
                     | some lp => IrStepResult.cont funIdx lp σ1 (IrState.ofEvalState est fs1)
                     | none => IrStepResult.halt .typeErr (IrState.ofEvalState est fs1)) with
                    | .cont fi' pc1 σ' st' => evalIrSteps cfg file f fi' pc1 σ' st'
                    | .halt out st' => (out, st')
                  let r2 := match
                    (match fn'.labelPc? lbl with
                     | some lp' => IrStepResult.cont funIdx lp' σ2 (IrState.ofEvalState est fs2)
                     | none => IrStepResult.halt .typeErr (IrState.ofEvalState est fs2)) with
                    | .cont fi' pc1 σ' st' => evalIrSteps cfg file' f fi' pc1 σ' st'
                    | .halt out st' => (out, st')
                  r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
                  (match
                    (match fn'.labelPc? lbl with
                     | some lp' => IrStepResult.cont funIdx lp' σ2 (IrState.ofEvalState est fs2)
                     | none => IrStepResult.halt .typeErr (IrState.ofEvalState est fs2)) with
                   | .halt _ _ => 0
                   | .cont fi' pc1 σ' st' => irTransCount cfg file' f fi' pc1 σ' st') =
                  (match
                    (match fn.labelPc? lbl with
                     | some lp => IrStepResult.cont funIdx lp σ1 (IrState.ofEvalState est fs1)
                     | none => IrStepResult.halt .typeErr (IrState.ofEvalState est fs1)) with
                   | .halt _ _ => 0
                   | .cont fi' pc1 σ' st' => irTransCount cfg file f fi' pc1 σ' st') := by
                intro lbl hlbl_prop hr1_ne
                rw [hlbl_fn lbl]
                cases hlp : fn.labelPc? lbl with
                | none => exact ⟨rfl, rfl, rfl⟩
                | some lp =>
                  simp only [hlp, Option.map_some] at hr1_ne ⊢
                  have hlp_map : (if funIdx == targetFun then fuseMapPc idx else id) lp =
                      (if funIdx == targetFun then fuseMapPc idx lp else lp) := by
                    cases funIdx == targetFun <;> rfl
                  rw [hlp_map]
                  have hσ_lp : (if funIdx == targetFun ∧ idx + 2 ≤ lp then SlotsAgreeOff (· = s0) σ1 σ2 else σ1 = σ2) := by
                    by_cases hfi : funIdx = targetFun
                    · subst hfi
                      have hne0 : pc ≠ idx := fun h => hAtFuse ⟨rfl, h⟩
                      have hne1 : pc ≠ idx + 1 := hne_mid rfl
                      have hgt := (hlbl_prop rfl lp hlp).1
                      by_cases hge : idx + 2 ≤ pc
                      · have hge' : idx + 2 ≤ lp := by omega
                        simp only [beq_self_eq_true, true_and, hge, hge', ↓reduceIte] at hσ ⊢
                        exact hσ
                      · have hσeq : σ1 = σ2 := by
                          simp only [beq_self_eq_true, true_and, hge, ↓reduceIte] at hσ; exact hσ
                        rw [hσeq]; exact slotsAgreeOff_refl_ite _
                    · simp only [beq_eq_false_iff_ne.mpr hfi, Bool.false_eq_true] at hσ ⊢
                      exact hσ
                  exact ih f funIdx lp σ1 σ2 est fs1 fs2 (by omega)
                    (fun hfi => (hlbl_prop hfi lp hlp).2) hσ_lp hfs hr1_ne
              have hlbl_not_idx1 : ∀ op_br lbl,
                  fn.ops[pc]? = some op_br →
                  (funIdx = targetFun → ∃ lp0, ft.labelPc? lbl = some lp0 ∧ pc < lp0 ∧ lp0 < ft.ops.size) →
                  (funIdx = targetFun → ∀ lp, fn.labelPc? lbl = some lp → pc < lp ∧ lp ≠ idx + 1) := by
                intro _ lbl _ hfwd_br hfi lp hlp
                subst hfi
                rw [hft] at hfn; injection hfn with hfn; subst hfn
                obtain ⟨lp0, hlp0, hgt, _⟩ := hfwd_br rfl
                rw [hlp0] at hlp; injection hlp with hlp; subst hlp
                refine ⟨hgt, fun heq => ?_⟩
                subst heq
                have hspec := Array.findIdx?_eq_some_iff_getElem.mp hlp0
                have hget : ft.ops[idx + 1]? = some (.matBranch s0 side lbl0) := h1
                rw [Array.getElem?_eq_getElem hspec.1] at hget
                injection hget with hget
                have htrue := hspec.2.1
                rw [hget] at htrue
                simp at htrue
              -- Dispatch on `op`!
              cases op with
              | label _ =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, Nat.zero_add] at hne_fuel ⊢
                exact hcont_next σ1 σ2 est hσ_succ hne_fuel
              | matBranch slot sd lbl =>
                have hs := hslotEq slot (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, Nat.zero_add] at hne_fuel ⊢
                cases hv : σ2 slot with
                | none => simp
                | some pv =>
                  cases pv with
                  | inj _ sv _ =>
                    simp only [hv] at hne_fuel ⊢
                    by_cases hb : sv == sd
                    · simp only [hb, ↓reduceIte] at hne_fuel ⊢
                      exact hcont_lbl lbl (hlbl_not_idx1 _ lbl hop fun hfi => by
                        subst hfi; rw [hft] at hfn; injection hfn with hfn; subst hfn; exact hfwd pc _ hop) hne_fuel
                    · simp only [hb] at hne_fuel ⊢
                      exact hcont_next σ1 σ2 est hσ_succ hne_fuel
                  | one | num _ | tup _ _ _ => simp
              | cmpBranchRR cmp1 lhs rhs bT lbl =>
                have h1s := hslotEq lhs (by simp [opReadsSlot])
                have h2s := hslotEq rhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h1s, h2s, Nat.zero_add] at hne_fuel ⊢
                cases hv1 : σ2 lhs with
                | none => simp
                | some pv1 =>
                  cases pv1 with
                  | num x =>
                    cases hv2 : σ2 rhs with
                    | none => simp
                    | some pv2 =>
                      cases pv2 with
                      | num y =>
                        simp only [hv1, hv2] at hne_fuel ⊢
                        cases hc : evalCmpBool? cmp1 x y with
                        | none => simp
                        | some b =>
                          simp only [hc] at hne_fuel ⊢
                          by_cases hb : b == bT
                          · simp only [hb, ↓reduceIte] at hne_fuel ⊢
                            exact hcont_lbl lbl (hlbl_not_idx1 _ lbl hop fun hfi => by
                              subst hfi; rw [hft] at hfn; injection hfn with hfn; subst hfn; exact hfwd pc _ hop) hne_fuel
                          · simp only [hb] at hne_fuel ⊢
                            exact hcont_next σ1 σ2 est hσ_succ hne_fuel
                      | one | tup _ _ _ | inj _ _ _ => simp
                  | one | tup _ _ _ | inj _ _ _ => simp
              | cmpBranchRI cmp1 lhs imm bT lbl =>
                have h1s := hslotEq lhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h1s, Nat.zero_add] at hne_fuel ⊢
                cases hv1 : σ2 lhs with
                | none => simp
                | some pv1 =>
                  cases pv1 with
                  | num x =>
                    simp only [hv1] at hne_fuel ⊢
                    cases hc : evalCmpBool? cmp1 x imm with
                    | none => simp
                    | some b =>
                      simp only [hc] at hne_fuel ⊢
                      by_cases hb : b == bT
                      · simp only [hb, ↓reduceIte] at hne_fuel ⊢
                        exact hcont_lbl lbl (hlbl_not_idx1 _ lbl hop fun hfi => by
                          subst hfi; rw [hft] at hfn; injection hfn with hfn; subst hfn; exact hfwd pc _ hop) hne_fuel
                      · simp only [hb] at hne_fuel ⊢
                        exact hcont_next σ1 σ2 est hσ_succ hne_fuel
                  | one | tup _ _ _ | inj _ _ _ => simp
              | cmpBranchIR cmp1 imm rhs bT lbl =>
                have h2s := hslotEq rhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h2s, Nat.zero_add] at hne_fuel ⊢
                cases hv2 : σ2 rhs with
                | none => simp
                | some pv2 =>
                  cases pv2 with
                  | num y =>
                    simp only [hv2] at hne_fuel ⊢
                    cases hc : evalCmpBool? cmp1 imm y with
                    | none => simp
                    | some b =>
                      simp only [hc] at hne_fuel ⊢
                      by_cases hb : b == bT
                      · simp only [hb, ↓reduceIte] at hne_fuel ⊢
                        exact hcont_lbl lbl (hlbl_not_idx1 _ lbl hop fun hfi => by
                          subst hfi; rw [hft] at hfn; injection hfn with hfn; subst hfn; exact hfwd pc _ hop) hne_fuel
                      · simp only [hb] at hne_fuel ⊢
                        exact hcont_next σ1 σ2 est hσ_succ hne_fuel
                  | one | tup _ _ _ | inj _ _ _ => simp
              | matPeel slot cb =>
                have hs := hslotEq slot (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, hfile'_size, Nat.zero_add] at hne_fuel ⊢
                cases hv : σ2 slot with
                | none => simp
                | some pv =>
                  cases pv with
                  | inj orig _ inner =>
                    simp only [hv] at hne_fuel ⊢
                    by_cases hcb : cb && injHasCell inner
                    · simp only [hcb, ↓reduceIte, chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                      cases hcr : chargeCellRead cfg file.funs.size orig est with
                      | none => simp
                      | some est1 =>
                        simp only [hcr] at hne_fuel ⊢
                        exact hcont_next (σ1.set slot inner) (σ2.set slot inner) est1 (hσ_succ_set slot inner) hne_fuel
                    · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hne_fuel ⊢
                      exact hcont_next (σ1.set slot inner) (σ2.set slot inner) est (hσ_succ_set slot inner) hne_fuel
                  | one | num _ | tup _ _ _ => simp
              | matOpenU64 slot =>
                have hs := hslotEq slot (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, hfile'_size, Nat.zero_add] at hne_fuel ⊢
                cases hv : σ2 slot with
                | none => simp
                | some pv =>
                  cases pv with
                  | inj orig _ inner =>
                    cases inner with
                    | num n =>
                      simp only [hv, chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                      cases hcr : chargeCellRead cfg file.funs.size orig est with
                      | none => simp
                      | some est1 =>
                        simp only [hcr] at hne_fuel ⊢
                        exact hcont_next (σ1.set slot (.num n)) (σ2.set slot (.num n)) est1 (hσ_succ_set slot (.num n)) hne_fuel
                    | one | tup _ _ _ | inj _ _ _ => simp
                  | one | num _ | tup _ _ _ => simp
              | get src dstA dstB =>
                have hs := hslotEq src (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, hfile'_size, Nat.zero_add] at hne_fuel ⊢
                cases hv : σ2 src with
                | none => simp
                | some pv =>
                  cases pv with
                  | tup orig a b =>
                    simp only [hv, chargeCellReadIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                    cases hcr : chargeCellRead cfg file.funs.size orig est with
                    | none => simp
                    | some est1 =>
                      simp only [hcr] at hne_fuel ⊢
                      have hσ_ab : (if funIdx == targetFun ∧ idx + 2 ≤ pc + 1 then
                          SlotsAgreeOff (· = s0) ((σ1.set dstA a).set dstB b) ((σ2.set dstA a).set dstB b)
                        else (σ1.set dstA a).set dstB b = (σ2.set dstA a).set dstB b) := by
                        by_cases hc : funIdx == targetFun ∧ idx + 2 ≤ pc + 1
                        · simp only [hc] at hσ_succ ⊢
                          exact slotsAgreeOff_set (slotsAgreeOff_set hσ_succ dstA a) dstB b
                        · simp only [hc, ↓reduceIte] at hσ_succ ⊢; rw [hσ_succ]
                      exact hcont_next ((σ1.set dstA a).set dstB b) ((σ2.set dstA a).set dstB b) est1 hσ_ab hne_fuel
                  | one | num _ | inj _ _ _ => simp
              | one dst signs =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, allocSigns,
                  IrState.toEvalState_ofEvalState, IrState.withEvalState, Nat.zero_add] at hne_fuel ⊢
                rcases hase : allocSignsEval signs .one est with ⟨pv, est1⟩
                simp only [hase] at hne_fuel ⊢
                exact hcont_next (σ1.set dst pv) (σ2.set dst pv) est1 (hσ_succ_set dst pv) hne_fuel
              | inj slot signs _ =>
                have hs := hslotEq slot (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, Nat.zero_add] at hne_fuel ⊢
                cases hv : σ2 slot with
                | none => simp
                | some pv =>
                  simp only [hv, allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                  rcases hase : allocSignsEval signs pv est with ⟨pv', est1⟩
                  simp only [hase] at hne_fuel ⊢
                  exact hcont_next (σ1.set slot pv') (σ2.set slot pv') est1 (hσ_succ_set slot pv') hne_fuel
              | tup lhs rhs signs =>
                have h1s := hslotEq lhs (by simp [opReadsSlot])
                have h2s := hslotEq rhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h1s, h2s, Nat.zero_add] at hne_fuel ⊢
                cases hv1 : σ2 lhs with
                | none => simp
                | some pva =>
                  cases hv2 : σ2 rhs with
                  | none => simp
                  | some pvb =>
                    simp only [hv1, hv2, allocTupIr, allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                    rcases hat : allocTup pva pvb est with ⟨pvt, est1⟩
                    simp only [hat] at hne_fuel ⊢
                    rcases hase : allocSignsEval signs pvt est1 with ⟨pv', est2⟩
                    simp only [hase] at hne_fuel ⊢
                    exact hcont_next (σ1.set lhs pv') (σ2.set lhs pv') est2 (hσ_succ_set lhs pv') hne_fuel
              | mov dst src =>
                have hs := hslotEq src (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, Nat.zero_add] at hne_fuel ⊢
                cases hv : σ2 src with
                | none => simp
                | some pv =>
                  simp only [hv] at hne_fuel ⊢
                  exact hcont_next (σ1.set dst pv) (σ2.set dst pv) est (hσ_succ_set dst pv) hne_fuel
              | lit dst val =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, Nat.zero_add] at hne_fuel ⊢
                exact hcont_next (σ1.set dst (.num val)) (σ2.set dst (.num val)) est (hσ_succ_set dst (.num val)) hne_fuel
              | oprRR arith dst lhs rhs =>
                have h1s := hslotEq lhs (by simp [opReadsSlot])
                have h2s := hslotEq rhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h1s, h2s, Nat.zero_add] at hne_fuel ⊢
                cases hv1 : σ2 lhs with
                | none => simp
                | some pv1 =>
                  cases pv1 with
                  | num x =>
                    cases hv2 : σ2 rhs with
                    | none => simp
                    | some pv2 =>
                      cases pv2 with
                      | num y =>
                        simp only [hv1, hv2] at hne_fuel ⊢
                        exact hcont_next (σ1.set dst _) (σ2.set dst _) est (hσ_succ_set dst _) hne_fuel
                      | one | tup _ _ _ | inj _ _ _ => simp
                  | one | tup _ _ _ | inj _ _ _ => simp
              | oprRI arith dst lhs imm =>
                have h1s := hslotEq lhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h1s, Nat.zero_add] at hne_fuel ⊢
                cases hv1 : σ2 lhs with
                | none => simp
                | some pv1 =>
                  cases pv1 with
                  | num x =>
                    simp only [hv1] at hne_fuel ⊢
                    exact hcont_next (σ1.set dst _) (σ2.set dst _) est (hσ_succ_set dst _) hne_fuel
                  | one | tup _ _ _ | inj _ _ _ => simp
              | oprIR arith dst imm rhs =>
                have h2s := hslotEq rhs (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, h2s, Nat.zero_add] at hne_fuel ⊢
                cases hv2 : σ2 rhs with
                | none => simp
                | some pv2 =>
                  cases pv2 with
                  | num y =>
                    simp only [hv2] at hne_fuel ⊢
                    exact hcont_next (σ1.set dst _) (σ2.set dst _) est (hσ_succ_set dst _) hne_fuel
                  | one | tup _ _ _ | inj _ _ _ => simp
              | pay work =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hfile'_size,
                  chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState, Nat.zero_add] at hne_fuel ⊢
                cases hcw : chargeWork file.funs.size work est with
                | none => simp
                | some est1 =>
                  simp only [hcw] at hne_fuel ⊢
                  exact hcont_next σ1 σ2 est1 hσ_succ hne_fuel
              | bumpCells cells =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, Nat.zero_add] at hne_fuel ⊢
                exact hcont_next σ1 σ2 { est with cellsBorn := est.cellsBorn + cells } hσ_succ hne_fuel
              | call target up arity retSlot =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq] at hne_fuel ⊢
                cases target with
                | book _ => simp
                | localFun calleeIdx unboxed =>
                  cases hcal : file.funs[calleeIdx]? with
                  | none =>
                    have hcal' : file'.funs[calleeIdx]? = none := by
                      have hne_c : calleeIdx ≠ targetFun := by intro heq; rw [heq, hft] at hcal; nomatch hcal
                      rw [hfile'_other calleeIdx hne_c, hcal]
                    simp [hcal, hcal']
                  | some callee =>
                    have hslice : σ1.sliceArgs up arity = σ2.sliceArgs up arity := by
                      funext (k : Nat)
                      by_cases hk : 1 ≤ k ∧ k ≤ arity
                      · simp only [SlotEnv.sliceArgs_in σ1 hk.1 hk.2, SlotEnv.sliceArgs_in σ2 hk.1 hk.2]
                        exact hslotEq (up + k) (by simp only [opReadsSlot, decide_eq_true_eq]; exact ⟨Nat.add_le_add_left hk.1 up, Nat.add_le_add_left hk.2 up⟩)
                      · simp [SlotEnv.sliceArgs_out σ1 hk, SlotEnv.sliceArgs_out σ2 hk]
                    rw [hslice]
                    have hcal'_ex : ∃ callee', file'.funs[calleeIdx]? = some callee' ∧
                        (if unboxed then callee'.unboxedOpIdx else 0) =
                          (if calleeIdx == targetFun then fuseMapPc idx (if unboxed then callee.unboxedOpIdx else 0)
                           else (if unboxed then callee.unboxedOpIdx else 0)) ∧
                        (calleeIdx = targetFun → (if unboxed then callee.unboxedOpIdx else 0) ≠ idx + 1) := by
                      by_cases hct : calleeIdx = targetFun
                      · subst hct
                        rw [hft] at hcal; injection hcal with hcal; subst hcal
                        exact ⟨ft', hfile'_target, by cases unboxed <;> simp [ft', hmap_zero, hmap_unboxed],
                          fun _ => by cases unboxed <;> simp <;> omega⟩
                      · exact ⟨callee, by rw [hfile'_other calleeIdx hct, hcal],
                          by simp [beq_eq_false_iff_ne.mpr hct], fun h => absurd h hct⟩
                    obtain ⟨callee', hcal', hentry', hne_entry⟩ := hcal'_ex
                    simp only [hcal, hcal', hentry', hslice] at hne_fuel ⊢
                    let fr1 : IrFrame := ⟨funIdx, pc + 1, retSlot, est.stackDepth, σ1⟩
                    let fr2 : IrFrame := ⟨funIdx, pc' + 1, retSlot, est.stackDepth, σ2⟩
                    have hfs' : FuseFrameRel targetFun idx s0 (fr1 :: fs1) (fr2 :: fs2) :=
                      ⟨rfl, hnext_ok.2, hnext_ok.1, rfl, rfl, hσ_succ, hfs⟩
                    let estCall := { est with stackDepth := est.stackDepth + 1, peakStack := Nat.max est.peakStack (est.stackDepth + 1) }
                    obtain ⟨h1', h2', h3'⟩ := ih f calleeIdx (if unboxed then callee.unboxedOpIdx else 0)
                      (σ2.sliceArgs up arity) (σ2.sliceArgs up arity) estCall (fr1 :: fs1) (fr2 :: fs2)
                      (by omega) hne_entry (slotsAgreeOff_refl_ite _) hfs' hne_fuel
                    exact ⟨h1', h2', congrArg (1 + ·) h3'⟩
              | tailCall target work arity =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hfile'_size,
                  chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                cases hcw : chargeWork file.funs.size work est with
                | none => simp
                | some est1 =>
                  simp only [hcw] at hne_fuel ⊢
                  cases target with
                  | book _ => simp
                  | localFun calleeIdx unboxed =>
                    cases hcal : file.funs[calleeIdx]? with
                    | none =>
                      have hcal' : file'.funs[calleeIdx]? = none := by
                        have hne_c : calleeIdx ≠ targetFun := by intro heq; rw [heq, hft] at hcal; nomatch hcal
                        rw [hfile'_other calleeIdx hne_c, hcal]
                      simp [hcal, hcal']
                    | some callee =>
                      have hslice : σ1.sliceArgs 0 arity = σ2.sliceArgs 0 arity := by
                        funext (k : Nat)
                        by_cases hk : 1 ≤ k ∧ k ≤ arity
                        · simp only [SlotEnv.sliceArgs_in σ1 hk.1 hk.2, SlotEnv.sliceArgs_in σ2 hk.1 hk.2, Nat.zero_add]
                          exact hslotEq k (by simp only [opReadsSlot, decide_eq_true_eq]; exact hk)
                        · simp [SlotEnv.sliceArgs_out σ1 hk, SlotEnv.sliceArgs_out σ2 hk]
                      rw [hslice]
                      have hcal'_ex : ∃ callee', file'.funs[calleeIdx]? = some callee' ∧
                          callee'.isConst = callee.isConst ∧
                          (if unboxed then callee'.unboxedOpIdx else 0) =
                            (if calleeIdx == targetFun then fuseMapPc idx (if unboxed then callee.unboxedOpIdx else 0)
                             else (if unboxed then callee.unboxedOpIdx else 0)) ∧
                          (calleeIdx = targetFun → (if unboxed then callee.unboxedOpIdx else 0) ≠ idx + 1) := by
                        by_cases hct : calleeIdx = targetFun
                        · subst hct
                          rw [hft] at hcal; injection hcal with hcal; subst hcal
                          exact ⟨ft', hfile'_target, rfl, by cases unboxed <;> simp [ft', hmap_zero, hmap_unboxed],
                            fun _ => by cases unboxed <;> simp <;> omega⟩
                        · exact ⟨callee, by rw [hfile'_other calleeIdx hct, hcal], rfl,
                            by simp [beq_eq_false_iff_ne.mpr hct], fun h => absurd h hct⟩
                      obtain ⟨callee', hcal', hconst', hentry', hne_entry⟩ := hcal'_ex
                      simp only [hcal, hcal', hconst', hentry', hslice] at hne_fuel ⊢
                      cases hco : callee.isConst
                      · simp only [hco, Bool.false_eq_true, ↓reduceIte] at hne_fuel ⊢
                        obtain ⟨h1', h2', h3'⟩ := ih f calleeIdx (if unboxed then callee.unboxedOpIdx else 0)
                          (σ2.sliceArgs 0 arity) (σ2.sliceArgs 0 arity) est1 fs1 fs2 (by omega)
                          hne_entry (slotsAgreeOff_refl_ite _) hfs hne_fuel
                        exact ⟨h1', h2', congrArg (1 + ·) h3'⟩
                      · simp only [hco, ↓reduceIte] at hne_fuel ⊢
                        dsimp only [IrState.ofEvalState] at hne_fuel ⊢
                        by_cases hcf : est1.constFuel == 0
                        · simp [hcf, IrState.toEvalState]
                        · simp only [hcf] at hne_fuel ⊢
                          obtain ⟨h1', h2', h3'⟩ := ih f calleeIdx (if unboxed then callee.unboxedOpIdx else 0)
                            (σ2.sliceArgs 0 arity) (σ2.sliceArgs 0 arity) { est1 with constFuel := est1.constFuel - 1 }
                            fs1 fs2 (by omega) hne_entry (slotsAgreeOff_refl_ite _) hfs hne_fuel
                          exact ⟨h1', h2', congrArg (1 + ·) h3'⟩
              | ret slot work =>
                have hs := hslotEq slot (by simp [opReadsSlot])
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hs, hfile'_size,
                  chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                cases hcw : chargeWork file.funs.size work est with
                | none => simp
                | some est1 =>
                  simp only [hcw] at hne_fuel ⊢
                  cases hv : σ2 slot with
                  | none => simp
                  | some pv =>
                    simp only [hv] at hne_fuel ⊢
                    exact hret pv est1 hne_fuel
              | retOne signs work =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hfile'_size,
                  chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                cases hcw : chargeWork file.funs.size work est with
                | none => simp
                | some est1 =>
                  simp only [hcw, allocSigns, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                  rcases hase : allocSignsEval signs .one est1 with ⟨pv, est2⟩
                  simp only [hase] at hne_fuel ⊢
                  exact hret pv est2 hne_fuel
              | halt _ _ work =>
                simp only [evalIrSteps, irTransCount, stepIr, hfn, hfn', hop, hop_eq, hfile'_size,
                  chargeWorkIr, IrState.toEvalState_ofEvalState, IrState.withEvalState] at hne_fuel ⊢
                cases hcw : chargeWork file.funs.size work est with
                | none => simp
                | some _ => simp
  dsimp only
  intro fuel funIdx pc σ1 σ2 est fs1 fs2 hne_mid hσ hfs hne_fuel
  rw [hs_eq] at hσ hfs
  exact hstrong fuel fuel funIdx pc σ1 σ2 est fs1 fs2 (Nat.le_refl _) hne_mid hσ hfs hne_fuel

/-- **Core Soundness Theorem 2 (`tryFuseCmpBranch_refines`):**
Fusing `[Opr(Eql|Lth, dst := s, ...), MatBranch(s, side, lbl)]` into `[CmpBranch(...)]` via
`tryFuseCmpBranch` on any function `targetFun` in a `ForwardOnlyFile` preserves `evalIrSteps` and
`irTransCount` identically (and preserves `ForwardOnlyFile`!). -/
theorem tryFuseCmpBranch_refines {cfg : FarConfig} {file : IrFile}
    {targetFun : Nat} {ft : IrFun}
    (hft : file.funs[targetFun]? = some ft)
    (hfwd : ForwardOnlyFile file) :
    let file' : IrFile := { funs := file.funs.setIfInBounds targetFun (tryFuseCmpBranch ft) }
    ForwardOnlyFile file' ∧
    ∀ (fuel funIdx : Nat) (σ : SlotEnv) (est : EvalState),
      (evalIrSteps cfg file fuel funIdx 0 σ (IrState.ofEvalState est [])).1 ≠ .fuelExhausted →
      let r1 := evalIrSteps cfg file fuel funIdx 0 σ (IrState.ofEvalState est [])
      let r2 := evalIrSteps cfg file' fuel funIdx 0 σ (IrState.ofEvalState est [])
      r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
      irTransCount cfg file' fuel funIdx 0 σ (IrState.ofEvalState est []) =
        irTransCount cfg file fuel funIdx 0 σ (IrState.ofEvalState est []) := by
  have htarget_lt : targetFun < file.funs.size := (Array.getElem?_eq_some_iff.mp hft).1
  have haux : ∀ (k : Nat) (curFile : IrFile) (curFt : IrFun),
      curFile.funs.size = file.funs.size →
      curFile.funs[targetFun]? = some curFt →
      ForwardOnlyFile curFile →
      let nextFt : IrFun := { curFt with ops := tryFuseCmpBranchAux curFt.unboxedOpIdx k curFt.ops }
      let nextFile : IrFile := { funs := curFile.funs.setIfInBounds targetFun nextFt }
      ForwardOnlyFile nextFile ∧
      ∀ (fuel funIdx : Nat) (σ : SlotEnv) (est : EvalState),
        (evalIrSteps cfg curFile fuel funIdx 0 σ (IrState.ofEvalState est [])).1 ≠ .fuelExhausted →
        let r1 := evalIrSteps cfg curFile fuel funIdx 0 σ (IrState.ofEvalState est [])
        let r2 := evalIrSteps cfg nextFile fuel funIdx 0 σ (IrState.ofEvalState est [])
        r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
        irTransCount cfg nextFile fuel funIdx 0 σ (IrState.ofEvalState est []) =
          irTransCount cfg curFile fuel funIdx 0 σ (IrState.ofEvalState est []) := by
    intro k
    induction k with
    | zero =>
      intro curFile curFt hsz hcf hfwd_cur
      have heq : curFile.funs.setIfInBounds targetFun curFt = curFile.funs := by
        have ht_lt : targetFun < curFile.funs.size := by omega
        have hset : curFile.funs.setIfInBounds targetFun curFt = curFile.funs.set targetFun curFt ht_lt := by
          simp [Array.setIfInBounds, ht_lt]
        rw [hset]
        apply Array.ext
        · simp [Array.size_set]
        · intro i hi1 hi2
          by_cases hit : i = targetFun
          · subst hit
            rw [Array.getElem_set_self]
            rw [Array.getElem?_eq_getElem hi2] at hcf; injection hcf with hcf; exact hcf.symm
          · rw [Array.getElem_set_ne ht_lt hi2 (Ne.symm hit)]
      have hfeq : ({ funs := curFile.funs.setIfInBounds targetFun curFt } : IrFile) = curFile := by
        cases curFile; simp [heq]
      dsimp only [tryFuseCmpBranchAux]
      rw [hfeq]
      exact ⟨hfwd_cur, fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | succ k' ih =>
      intro curFile curFt hsz hcf hfwd_cur
      by_cases hge : curFt.unboxedOpIdx ≤ k'
      · cases hf : tryFuseAt curFt.ops k' with
        | none =>
          dsimp only [tryFuseCmpBranchAux]
          simp only [hge, ↓reduceIte, hf]
          exact ih curFile curFt hsz hcf hfwd_cur
        | some ops1 =>
          let ft1 : IrFun := { curFt with ops := ops1 }
          let file1 : IrFile := { funs := curFile.funs.setIfInBounds targetFun ft1 }
          have hsz1 : file1.funs.size = file.funs.size := by simp [file1, Array.size_setIfInBounds, hsz]
          have hcf1 : file1.funs[targetFun]? = some ft1 := by
            have ht_lt : targetFun < curFile.funs.size := by omega
            have hset : curFile.funs.setIfInBounds targetFun ft1 = curFile.funs.set targetFun ft1 ht_lt := by
              simp [Array.setIfInBounds, ht_lt]
            change (curFile.funs.setIfInBounds targetFun ft1)[targetFun]? = some ft1
            rw [hset, Array.getElem?_eq_getElem (by rw [Array.size_set]; exact ht_lt), Array.getElem_set_self]
          have hfwd1 : ForwardOnlyFile file1 := by
            dsimp only [ForwardOnlyFile]
            intro fi fn hfn
            have ht_lt : targetFun < curFile.funs.size := by omega
            have hset : curFile.funs.setIfInBounds targetFun ft1 = curFile.funs.set targetFun ft1 ht_lt := by
              simp [Array.setIfInBounds, ht_lt]
            simp only [file1, hset] at hfn
            by_cases hit : fi = targetFun
            · subst hit
              rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact ht_lt), Array.getElem_set_self] at hfn
              injection hfn with hfn; subst hfn
              exact tryFuseAt_forwardOnly (hfwd_cur fi curFt hcf) hf
            · have hlt_fi : fi < curFile.funs.size := by
                have := (Array.getElem?_eq_some_iff.mp hfn).1; rw [Array.size_set] at this; exact this
              rw [Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hlt_fi),
                  Array.getElem_set_ne ht_lt hlt_fi (Ne.symm hit)] at hfn
              exact hfwd_cur fi fn (by rw [Array.getElem?_eq_getElem hlt_fi]; exact hfn)
          have hstep_sim := tryFuseAt_steps_sim (cfg := cfg) hcf (hfwd_cur targetFun curFt hcf) hge hf
          obtain ⟨hfwd2, hsim2⟩ := ih file1 ft1 hsz1 hcf1 hfwd1
          have hset_idem :
              file1.funs.setIfInBounds targetFun { ft1 with ops := tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops } =
              curFile.funs.setIfInBounds targetFun { curFt with ops := tryFuseCmpBranchAux curFt.unboxedOpIdx (k' + 1) curFt.ops } := by
            have hops_eq : tryFuseCmpBranchAux curFt.unboxedOpIdx (k' + 1) curFt.ops =
                tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops := by
              simp [tryFuseCmpBranchAux, hge, hf, ft1]
            rw [hops_eq]
            have ht_lt : targetFun < curFile.funs.size := by omega
            have h1s : curFile.funs.setIfInBounds targetFun ft1 = curFile.funs.set targetFun ft1 ht_lt := by
              simp [Array.setIfInBounds, ht_lt]
            have h2s : (curFile.funs.set targetFun ft1 ht_lt).setIfInBounds targetFun
                { ft1 with ops := tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops } =
                (curFile.funs.set targetFun ft1 ht_lt).set targetFun
                { ft1 with ops := tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops } (by rw [Array.size_set]; exact ht_lt) := by
              simp [Array.setIfInBounds, Array.size_set, ht_lt]
            have h3s : curFile.funs.setIfInBounds targetFun
                { curFt with ops := tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops } =
                curFile.funs.set targetFun
                { curFt with ops := tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops } ht_lt := by
              simp [Array.setIfInBounds, ht_lt]
            dsimp only [file1]
            rw [h1s, h2s, h3s]
            apply Array.ext
            · simp [Array.size_set]
            · intro i hi1 hi2
              by_cases hit : i = targetFun
              · subst hit; simp [ft1]
              · have hilt : i < curFile.funs.size := by rw [Array.size_set] at hi2; exact hi2
                rw [Array.getElem_set_ne (by rw [Array.size_set]; exact ht_lt) (by rw [Array.size_set]; exact hilt) (Ne.symm hit),
                    Array.getElem_set_ne ht_lt hilt (Ne.symm hit),
                    Array.getElem_set_ne ht_lt hilt (Ne.symm hit)]
          have hfeq : IrFile.mk (curFile.funs.setIfInBounds targetFun
                { curFt with ops := tryFuseCmpBranchAux curFt.unboxedOpIdx (k' + 1) curFt.ops }) =
              IrFile.mk (file1.funs.setIfInBounds targetFun
                { ft1 with ops := tryFuseCmpBranchAux ft1.unboxedOpIdx k' ft1.ops }) := by
            congr 1; exact hset_idem.symm
          dsimp only
          rw [hfeq]
          refine ⟨hfwd2, fun fuel funIdx σ est hne1 => ?_⟩
          have hpc0 : (if funIdx == targetFun then fuseMapPc k' 0 else 0) = 0 := by
            cases funIdx == targetFun <;> simp [fuseMapPc]
          have h1s := hstep_sim fuel funIdx 0 σ σ est [] []
            (fun _ => by omega)
            (slotsAgreeOff_refl_ite _)
            trivial hne1
          rw [hpc0] at h1s
          have hne1' : (evalIrSteps cfg file1 fuel funIdx 0 σ (IrState.ofEvalState est [])).1 ≠ .fuelExhausted := by
            rw [h1s.1]; exact hne1
          have h2s := hsim2 fuel funIdx σ est hne1'
          exact ⟨h2s.1.trans h1s.1, h2s.2.1.trans h1s.2.1, h2s.2.2.trans h1s.2.2⟩
      · dsimp only [tryFuseCmpBranchAux]
        simp only [hge, ↓reduceIte]
        exact ih curFile curFt hsz hcf hfwd_cur
  exact haux ft.ops.size file ft rfl hft hfwd

/-- Applying `fuseCmpBranchFile` across the entire `IrFile` preserves `ForwardOnlyFile`, `evalIrSteps`,
`irTransCount`, and (when transition count fits in `irInitialFuel`) `evalIrFar` **identically**! -/
theorem fuseCmpBranchFile_refines {cfg : FarConfig} {file : IrFile}
    (hfwd : ForwardOnlyFile file) :
    ForwardOnlyFile (fuseCmpBranchFile file) ∧
    ∀ (fuel funIdx : Nat) (σ : SlotEnv) (est : EvalState),
      (evalIrSteps cfg file fuel funIdx 0 σ (IrState.ofEvalState est [])).1 ≠ .fuelExhausted →
      let r1 := evalIrSteps cfg file fuel funIdx 0 σ (IrState.ofEvalState est [])
      let r2 := evalIrSteps cfg (fuseCmpBranchFile file) fuel funIdx 0 σ (IrState.ofEvalState est [])
      r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
      irTransCount cfg (fuseCmpBranchFile file) fuel funIdx 0 σ (IrState.ofEvalState est []) =
        irTransCount cfg file fuel funIdx 0 σ (IrState.ofEvalState est []) := by
  let prefixFile (k : Nat) : IrFile :=
    { funs := Array.ofFn (n := file.funs.size) fun i =>
        if i.val < k then tryFuseCmpBranch file.funs[i.val] else file.funs[i.val] }
  have hstep : ∀ k (hk : k ≤ file.funs.size),
      ForwardOnlyFile (prefixFile k) ∧
      ∀ (fuel funIdx : Nat) (σ : SlotEnv) (est : EvalState),
        (evalIrSteps cfg file fuel funIdx 0 σ (IrState.ofEvalState est [])).1 ≠ .fuelExhausted →
        let r1 := evalIrSteps cfg file fuel funIdx 0 σ (IrState.ofEvalState est [])
        let r2 := evalIrSteps cfg (prefixFile k) fuel funIdx 0 σ (IrState.ofEvalState est [])
        r2.1 = r1.1 ∧ r2.2.toEvalState = r1.2.toEvalState ∧
        irTransCount cfg (prefixFile k) fuel funIdx 0 σ (IrState.ofEvalState est []) =
          irTransCount cfg file fuel funIdx 0 σ (IrState.ofEvalState est []) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : prefixFile 0 = file := by
        cases file with | mk funs =>
        dsimp only [prefixFile]; congr 1; apply Array.ext <;> simp
      rw [h0]
      exact ⟨hfwd, fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨hfwd_m, hsim_m⟩ := ih (by omega)
      have hmlt : m < file.funs.size := by omega
      have hget_m : (prefixFile m).funs[m]? = some file.funs[m] := by
        dsimp only [prefixFile]
        rw [Array.getElem?_eq_getElem (by simp [hmlt])]
        simp
      obtain ⟨hfwd_s, hsim_s⟩ := tryFuseCmpBranch_refines (cfg := cfg) hget_m hfwd_m
      have heq_next : prefixFile (m + 1) =
          { funs := (prefixFile m).funs.setIfInBounds m (tryFuseCmpBranch file.funs[m]) } := by
        have hset : (prefixFile m).funs.setIfInBounds m (tryFuseCmpBranch file.funs[m]) =
            (prefixFile m).funs.set m (tryFuseCmpBranch file.funs[m]) (by simp [prefixFile, hmlt]) := by
          simp [Array.setIfInBounds, prefixFile, hmlt]
        rw [hset]
        dsimp only [prefixFile]
        congr 1
        apply Array.ext
        · simp [Array.size_set]
        · intro i hi1 hi2
          by_cases him : i = m
          · subst him; simp
          · have hilt : i < file.funs.size := by simp at hi1; exact hi1
            rw [Array.getElem_set_ne (by simp [hmlt]) (by simp [hilt]) (Ne.symm him)]
            simp only [Array.getElem_ofFn]
            by_cases hlt : i < m
            · have hlt1 : i < m + 1 := by omega
              simp [hlt, hlt1]
            · have hge1 : ¬ i < m + 1 := by omega
              simp [hlt, hge1]
      rw [heq_next]
      refine ⟨hfwd_s, fun fuel funIdx σ est hne1 => ?_⟩
      have hm1 := hsim_m fuel funIdx σ est hne1
      have hne_m : (evalIrSteps cfg (prefixFile m) fuel funIdx 0 σ (IrState.ofEvalState est [])).1 ≠ .fuelExhausted := by
        rw [hm1.1]; exact hne1
      have hm2 := hsim_s fuel funIdx σ est hne_m
      exact ⟨hm2.1.trans hm1.1, hm2.2.1.trans hm1.2.1, hm2.2.2.trans hm1.2.2⟩
  have hfull : prefixFile file.funs.size = fuseCmpBranchFile file := by
    unfold fuseCmpBranchFile
    dsimp only [prefixFile]
    congr 1
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hilt : i < file.funs.size := by simp at hi1; exact hi1
      simp
  rw [← hfull]
  exact hstep file.funs.size (Nat.le_refl _)


end Kindliad.Machine
