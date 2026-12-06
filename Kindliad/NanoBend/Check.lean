import Kindliad.NanoBend.TypeEq

/-!
# NanoBend Bidirectional Typechecker, Path Linearity, and Value Typing

Implements NanoBend's static semantics (`SPEC.md` §6, `clang/nanobend.c:1376-1556`):
- Value typing `HasTy : TyTable → Val → Ty → Prop` (with `HasTy tbl v .bot ↔ False`, and
  invariance under `ShapeEquiv` and `tyEq`).
- Variable occurrence counting (`countVar`) and path linearity (`checkLinear`), enforcing
  `SPEC.md` §6 "The law": on every path from root `Fn` to `Fn.body e`, `Use.once` (`λx.`) occurs
  exactly `1` time, `Use.never` (`λ-x.`) `0` times, and `Use.many` (`λ+x.`) any number of times.
- Bidirectional expression/function/definition/module checking (`checkExp`, `checkFn`, `checkDef`,
  `checkDefs`), including strict forward- free acyclic constant references (`c < constBound`).
-/

namespace Kindliad.NanoBend

/-! ## Value Typing (`HasTy`) -/

/-- Structural value typing against expected type `T` under `tbl` (`SPEC.md` §6). -/
def HasTy (tbl : TyTable) : Val → Ty → Prop
  | .one, T => shapeForm tbl T = some .top
  | .num _, T => shapeForm tbl T = some .u64
  | .tup a b, T =>
    ∃ A B, shapeForm tbl T = some (.and A B) ∧ HasTy tbl a A ∧ HasTy tbl b B
  | .inj false a, T =>
    ∃ A B, shapeForm tbl T = some (.sum A B) ∧ HasTy tbl a A
  | .inj true b, T =>
    ∃ A B, shapeForm tbl T = some (.sum A B) ∧ HasTy tbl b B

/-- `⊥` is uninhabited (`HasTy tbl v .bot ↔ False`). -/
@[simp] theorem hasTy_bot_iff (tbl : TyTable) (v : Val) : HasTy tbl v .bot ↔ False := by
  constructor
  · intro h
    cases v with
    | one => simp [HasTy] at h
    | num _ => simp [HasTy] at h
    | tup _ _ => obtain ⟨_, _, hs, _⟩ := h; simp at hs
    | inj side _ => cases side <;> (obtain ⟨_, _, hs, _⟩ := h; simp at hs)
  · intro h; exact False.elim h

theorem not_hasTy_bot (tbl : TyTable) (v : Val) : ¬ HasTy tbl v .bot :=
  (hasTy_bot_iff tbl v).mp

/-- `ShapeEquiv` preserves `HasTy` for all values. -/
theorem hasTy_of_shapeEquiv (tbl : TyTable) :
    ∀ {v : Val} {T1 T2 : Ty}, ShapeEquiv tbl T1 T2 → HasTy tbl v T1 → HasTy tbl v T2
  | .one, T1, T2, hsh, hv => by
    have h1 := hsh 1
    simp only [HasTy] at hv ⊢
    simp only [obsShape, hv] at h1
    cases hs2 : shapeForm tbl T2 <;> simp [hs2] at h1
    rename_i u; cases u <;> simp at h1; rfl
  | .num _, T1, T2, hsh, hv => by
    have h1 := hsh 1
    simp only [HasTy] at hv ⊢
    simp only [obsShape, hv] at h1
    cases hs2 : shapeForm tbl T2 <;> simp [hs2] at h1
    rename_i u; cases u <;> simp at h1; rfl
  | .tup a b, T1, T2, hsh, ⟨A1, B1, hs1, ha, hb⟩ => by
    have h1 := hsh 1
    rw [obsShape, hs1] at h1
    cases hs2 : shapeForm tbl T2 with
    | none => simp [obsShape, hs2] at h1
    | some u =>
      rw [obsShape, hs2] at h1
      cases u <;> simp at h1
      rename_i A2 B2
      have hshA : ShapeEquiv tbl A1 A2 := fun n => by
        have hn := hsh (n + 1)
        simp only [obsShape, hs1, hs2, ObsTree.and.injEq] at hn
        exact hn.1
      have hshB : ShapeEquiv tbl B1 B2 := fun n => by
        have hn := hsh (n + 1)
        simp only [obsShape, hs1, hs2, ObsTree.and.injEq] at hn
        exact hn.2
      exact ⟨A2, B2, hs2, hasTy_of_shapeEquiv tbl hshA ha, hasTy_of_shapeEquiv tbl hshB hb⟩
  | .inj false a, T1, T2, hsh, ⟨A1, B1, hs1, ha⟩ => by
    have h1 := hsh 1
    rw [obsShape, hs1] at h1
    cases hs2 : shapeForm tbl T2 with
    | none => simp [obsShape, hs2] at h1
    | some u =>
      rw [obsShape, hs2] at h1
      cases u <;> simp at h1
      rename_i A2 B2
      have hshA : ShapeEquiv tbl A1 A2 := fun n => by
        have hn := hsh (n + 1)
        simp only [obsShape, hs1, hs2, ObsTree.sum.injEq] at hn
        exact hn.1
      exact ⟨A2, B2, hs2, hasTy_of_shapeEquiv tbl hshA ha⟩
  | .inj true b, T1, T2, hsh, ⟨A1, B1, hs1, hb⟩ => by
    have h1 := hsh 1
    rw [obsShape, hs1] at h1
    cases hs2 : shapeForm tbl T2 with
    | none => simp [obsShape, hs2] at h1
    | some u =>
      rw [obsShape, hs2] at h1
      cases u <;> simp at h1
      rename_i A2 B2
      have hshB : ShapeEquiv tbl B1 B2 := fun n => by
        have hn := hsh (n + 1)
        simp only [obsShape, hs1, hs2, ObsTree.sum.injEq] at hn
        exact hn.2
      exact ⟨A2, B2, hs2, hasTy_of_shapeEquiv tbl hshB hb⟩

/-- `tyEq tbl T1 T2 = true` transports `HasTy` unconditionally (`0` extra table premises). -/
theorem hasTy_of_tyEq (tbl : TyTable) {v : Val} {T1 T2 : Ty}
    (heq : tyEq tbl T1 T2 = true) (hv : HasTy tbl v T1) : HasTy tbl v T2 :=
  hasTy_of_shapeEquiv tbl (tyEq_implies_shapeEquiv tbl heq) hv

theorem hasTy_ofBool (tbl : TyTable) (b : Bool) {T A B : Ty}
    (hs : shapeForm tbl T = some (.sum A B))
    (ha : shapeForm tbl A = some .top)
    (hb : shapeForm tbl B = some .top) :
    HasTy tbl (Val.ofBool b) T := by
  cases b
  · exact ⟨A, B, hs, ha⟩
  · exact ⟨A, B, hs, hb⟩

/-! ## Path Linearity ("The law", `SPEC.md` §6 L244-246) -/

/-- Syntactic occurrence count of de Bruijn variable `idx` in expression `e`. -/
def countVar (idx : Nat) : Exp → Nat
  | .var j => if j == idx then 1 else 0
  | .one => 0
  | .num _ => 0
  | .const _ => 0
  | .inj _ e => countVar idx e
  | .call _ e => countVar idx e
  | .tup a b => countVar idx a + countVar idx b
  | .opr _ a b => countVar idx a + countVar idx b

/-- Whether `Use` permits `count` syntactic occurrences in a `Fn.body`. -/
def Use.allows : Use → Nat → Bool
  | .once, c => c == 1
  | .never, c => c == 0
  | .many, _ => true

/-- Check "The law" on `e` against scope `ctx` (`ctx[0]` is innermost `Fn.lam`). -/
def checkLinearAux (e : Exp) : Nat → List (Ty × Use) → Bool
  | _, [] => true
  | idx, (_, u) :: rest => u.allows (countVar idx e) && checkLinearAux e (idx + 1) rest

def checkLinear (ctx : List (Ty × Use)) (e : Exp) : Bool :=
  checkLinearAux e 0 ctx

theorem checkLinearAux_iff (e : Exp) :
    ∀ (base : Nat) (ctx : List (Ty × Use)),
      checkLinearAux e base ctx = true ↔
        ∀ i (hi : i < ctx.length), (ctx[i]'hi).2.allows (countVar (base + i) e) = true
  | _, [] => by simp [checkLinearAux]
  | base, (T, u) :: rest => by
    simp only [checkLinearAux, Bool.and_eq_true, checkLinearAux_iff e (base + 1) rest]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hj : j < rest.length := by simp at hi; omega
        have := hrest j hj
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · intro hall
      have h0 := hall 0 (by simp)
      refine ⟨by simpa using h0, fun j hj => ?_⟩
      have := hall (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

theorem checkLinear_iff (ctx : List (Ty × Use)) (e : Exp) :
    checkLinear ctx e = true ↔
      ∀ i (hi : i < ctx.length), (ctx[i]).2.allows (countVar i e) = true := by
  simpa [checkLinear] using checkLinearAux_iff e 0 ctx

/-! ## Bidirectional Typechecker (`checkExp`, `checkFn`, `checkDef`, `checkDefs`) -/

/-- Bidirectional expression checker against expected type `expected` (`clang/nanobend.c:1398-1474`).
`constBound` bounds constant indices `c < constBound` (`SPEC.md` §6: "a constant defined above it,
so no constant is part of itself"). -/
def checkExp (tbl : TyTable) (defs : Array Def) (constBound : Nat)
    (ctx : List (Ty × Use)) : Exp → Ty → Bool
  | .var i, expected =>
    match ctx[i]? with
    | some (varTy, _) => tyEq tbl varTy expected
    | none => false
  | .one, expected =>
    shapeForm tbl expected == some .top
  | .num _, expected =>
    shapeForm tbl expected == some .u64
  | .inj side sub, expected =>
    match shapeForm tbl expected with
    | some (.sum A B) => checkExp tbl defs constBound ctx sub (if side then B else A)
    | _ => false
  | .tup a b, expected =>
    match shapeForm tbl expected with
    | some (.and A B) =>
      checkExp tbl defs constBound ctx a A && checkExp tbl defs constBound ctx b B
    | _ => false
  | .call f arg, expected =>
    match defs[f]? with
    | some df =>
      match df.arg with
      | some argTy => tyEq tbl df.ret expected && checkExp tbl defs constBound ctx arg argTy
      | none => false
    | none => false
  | .const c, expected =>
    decide (c < constBound) &&
    match defs[c]? with
    | some dc =>
      match dc.arg with
      | none => tyEq tbl dc.ret expected
      | some _ => false
    | none => false
  | .opr op a b, expected =>
    let resOk :=
      if op.isCmp then
        match shapeForm tbl expected with
        | some (.sum A B) => shapeForm tbl A == some .top && shapeForm tbl B == some .top
        | _ => false
      else
        shapeForm tbl expected == some .u64
    resOk && checkExp tbl defs constBound ctx a .u64 && checkExp tbl defs constBound ctx b .u64

/-- Check a `Fn` tree against remaining value types `todo` and result type `retTy`
(`clang/nanobend.c:1481-1547`). -/
def checkFn (tbl : TyTable) (defs : Array Def) (constBound : Nat)
    (ctx : List (Ty × Use)) (todo : List Ty) (retTy : Ty) : Fn → Bool
  | .body e =>
    todo.isEmpty && checkExp tbl defs constBound ctx e retTy && checkLinear ctx e
  | .lam use body =>
    match todo with
    | T :: rest => checkFn tbl defs constBound ((T, use) :: ctx) rest retTy body
    | [] => false
  | .uni body =>
    match todo with
    | T :: rest =>
      (shapeForm tbl T == some .top) && checkFn tbl defs constBound ctx rest retTy body
    | [] => false
  | .get body =>
    match todo with
    | T :: rest =>
      match shapeForm tbl T with
      | some (.and A B) => checkFn tbl defs constBound ctx (A :: B :: rest) retTy body
      | _ => false
    | [] => false
  | .mat l r =>
    match todo with
    | T :: rest =>
      match shapeForm tbl T with
      | some (.sum A B) =>
        (l.isSome || r.isSome) &&
        (match l with
         | some fl => checkFn tbl defs constBound ctx (A :: rest) retTy fl
         | none => true) &&
        (match r with
         | some fr => checkFn tbl defs constBound ctx (B :: rest) retTy fr
         | none => true)
      | _ => false
    | [] => false

/-- Check definition `d` at table index `defIdx` (`d` may mention constants `< defIdx` when `d` is
a constant, or any defined constant `< defs.size` inside a function `d.arg.isSome`; using `defIdx`
when `d.arg.isNone` and `defs.size` when `d.arg.isSome` matches `SPEC.md` §6 L226-228!). -/
def checkDefAt (tbl : TyTable) (defs : Array Def) (defIdx : Nat) (d : Def) : Bool :=
  match d.arg with
  | some A => checkFn tbl defs defs.size [] [A] d.ret d.tree
  | none =>
    match d.tree with
    | .body e => checkExp tbl defs defIdx [] e d.ret
    | _ => false

/-- Check a standalone `Def` against already-checked `defs`. -/
def checkDef (tbl : TyTable) (defs : Array Def) (d : Def) : Bool :=
  checkDefAt tbl defs defs.size d

/-- Check an entire table of definitions `defs` under `tbl`. -/
def checkDefs (tbl : TyTable) (defs : Array Def) : Bool :=
  (List.range defs.size).all fun i =>
    match defs[i]? with
    | some d => checkDefAt tbl defs i d
    | none => true

theorem checkDefs_iff (tbl : TyTable) (defs : Array Def) :
    checkDefs tbl defs = true ↔
      ∀ i (hi : i < defs.size), checkDefAt tbl defs i defs[i] = true := by
  unfold checkDefs
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hm := h i (List.mem_range.mpr hi)
    simpa [Array.getElem?_eq_getElem hi] using hm
  · intro h i hi
    have hlt := List.mem_range.mp hi
    simpa [Array.getElem?_eq_getElem hlt] using h i hlt

end Kindliad.NanoBend
