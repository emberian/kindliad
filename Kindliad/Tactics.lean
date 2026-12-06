/-!
# Proof-Engineering Toolkit (`Kindliad.Tactics`)

Reusable, zero-dependency tactics, scoped `simp` normalizers, and algebraic `BitVec` / `GF(2)`
lemmas shared across `Kindliad` (importing only `Init`, so native executables like `kindliad-eval`
link cleanly without `Lean.Meta` interpreter symbols):

1. **Tuple-Unpacking Tactic (`unpack_fn`)**:
   - Unpacks any `n`-tuple-returning function call (`(a, b)`, `(a, b, c)`, `(a, b, c, d)`, ...) in
     goals or hypotheses in a single line (`unpack_fn h : f x => a, b` or anonymous
     `unpack_fn _ : f x => a, b, c at hyp`).
2. **Scoped Sequence `set` / `map` / `range` Normalizers (`Kindliad.Tactics.SeqSimps`)**:
   - `getElem_set_eq_ite`, `getElem?_set_eq_ite`, `array_getElem_set_eq_ite`, `map_map_comp`,
     `array_map_map_comp`, `range_map_take_of_le`, `range_map_zero_add`, and `range_map_comp_succ`,
     activated on demand via `open scoped Kindliad.Tactics.SeqSimps` without global `simp` pollution.
3. **Sub-Second `BitVec` / `UInt64` Bit-Extensionality (`bv_bit_ext` & `BvBitSimps`)**:
   - Reduces `BitVec w` or `UInt64` equalities pointwise via `BitVec.eq_of_getLsbD_eq`, pushes
     bitwise operations (`^^^`, `&&&`, `|||`, `~~~`, `setWidth`, `<<<`, `>>>`) to `Bool`, applies
     `GF(2)` XOR cancellation/AC normalization (`ac_rfl`), and discharges index bounds via `omega`.
-/

namespace Kindliad.Tactics

/-! ## §1. Generalized Tuple-Unpacking Macro (`unpack_fn`) -/

/-- Unpack an `n`-tuple call `t` into `⟨p₁, p₂, ...⟩` under equation hypothesis `h` and simplify `t`
in the goal. -/
macro "unpack_fn " h:ident " : " t:term " => "
    pats:Lean.Parser.Tactic.rcasesPatLo,+ : tactic =>
  `(tactic| (rcases $h:ident : $t with ⟨$[$pats],*⟩; simp only [$h:ident]))

/-- Unpack an `n`-tuple call `t` into `⟨p₁, p₂, ...⟩` under `h` and simplify `t` at `locs` and `⊢`. -/
macro "unpack_fn " h:ident " : " t:term " => "
    pats:Lean.Parser.Tactic.rcasesPatLo,+ " at" locs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| (rcases $h:ident : $t with ⟨$[$pats],*⟩; simp only [$h:ident] at $[$locs:ident]* ⊢))

/-- Anonymous `unpack_fn` variant clearing the intermediate equation hypothesis automatically. -/
macro "unpack_fn " "_" " : " t:term " => "
    pats:Lean.Parser.Tactic.rcasesPatLo,+ : tactic =>
  `(tactic| (rcases hUnpack : $t with ⟨$[$pats],*⟩; simp only [hUnpack]; try clear hUnpack))

/-- Anonymous `unpack_fn` variant at hypotheses `locs` and `⊢`. -/
macro "unpack_fn " "_" " : " t:term " => "
    pats:Lean.Parser.Tactic.rcasesPatLo,+ " at" locs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| (rcases hUnpack : $t with ⟨$[$pats],*⟩; simp only [hUnpack] at $[$locs:ident]* ⊢; try clear hUnpack))

/-! ## §2. List, Array, and `List.range` Normalizers (`SeqSimps`) -/

theorem getElem_set_eq_ite {α : Type u} (xs : List α) (i : Nat) (v : α)
    (j : Nat) (hj : j < (xs.set i v).length) :
    (xs.set i v)[j]'hj = if i = j then v else xs[j]'(by simpa using hj) := by
  simp [List.getElem_set]

theorem getElem?_set_eq_ite {α : Type u} (xs : List α) (i : Nat) (v : α) (j : Nat) :
    (xs.set i v)[j]? = if i = j then (if i < xs.length then some v else none) else xs[j]? := by
  by_cases hij : i = j
  · subst hij
    by_cases hi : i < xs.length <;> simp [hi]
  · simp [hij]

theorem array_getElem_set_eq_ite {α : Type u} (xs : Array α) (i : Nat) (v : α)
    (hi : i < xs.size) (j : Nat) (hj : j < (xs.set i v hi).size) :
    (xs.set i v hi)[j]'hj = if i = j then v else xs[j]'(by simpa using hj) := by
  simp [Array.getElem_set]

theorem map_map_comp {α : Type u} {β : Type v} {γ : Type w}
    (xs : List α) (f : α → β) (g : β → γ) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  rw [List.map_map]; rfl

theorem array_map_map_comp {α : Type u} {β : Type v} {γ : Type w}
    (xs : Array α) (f : α → β) (g : β → γ) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  ext i hi1 hi2 <;> simp

theorem range_map_take_of_le {α : Type u} (f : Nat → α) {n m : Nat} (hm : m ≤ n) :
    ((List.range n).map f).take m = (List.range m).map f := by
  apply List.ext_getElem (by simp; omega) (fun _ _ _ => by simp)

theorem range_map_zero_add {α : Type u} (f : Nat → α) (n : Nat) :
    (List.range n).map (fun d => f (0 + d)) = (List.range n).map f := by
  apply List.map_congr_left
  intro d _; simp

theorem range_map_comp_succ {α : Type u} (f : Nat → α) (n start : Nat) :
    List.map ((fun d => f (start + d)) ∘ (· + 1)) (List.range n) =
      (List.range n).map (fun d => f ((start + 1) + d)) := by
  apply List.map_congr_left
  intro d _
  dsimp only [Function.comp]
  congr 1
  omega

namespace SeqSimps
attribute [scoped simp]
  getElem_set_eq_ite
  array_getElem_set_eq_ite
  map_map_comp
  array_map_map_comp
  range_map_zero_add
  range_map_comp_succ
end SeqSimps

/-! ## §3. Conditional `ite`, `Bool` `GF(2)` Algebra, and `BitVec` / `UInt64` Helpers -/

theorem ite_pos {α : Type u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg {α : Type u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

instance : Std.Associative bne := ⟨Bool.xor_assoc⟩
instance : Std.Commutative bne := ⟨Bool.xor_comm⟩

theorem bool_xor_cancel_right (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_cancel_right' (a b : Bool) : xor (xor b a) b = a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_cancel_left (a b : Bool) : xor b (xor b a) = a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_cancel_left' (a b : Bool) : xor b (xor a b) = a := by
  cases a <;> cases b <;> rfl

theorem bool_xor_four (x y s : Bool) : xor (xor x s) (xor y s) = xor x y := by
  cases x <;> cases y <;> cases s <;> rfl

theorem bool_xor_four' (x y s : Bool) : xor (xor s x) (xor s y) = xor x y := by
  cases x <;> cases y <;> cases s <;> rfl

theorem bool_xor_interleave (p1 p2 s1 s2 : Bool) :
    xor (xor p1 p2) (xor s1 s2) = xor (xor p1 s1) (xor p2 s2) := by
  ac_rfl

namespace BvBitSimps
attribute [scoped simp]
  bool_xor_cancel_right
  bool_xor_cancel_right'
  bool_xor_cancel_left
  bool_xor_cancel_left'
  bool_xor_four
  bool_xor_four'
end BvBitSimps

theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (h : w ≤ i) :
    x.getLsbD i = false :=
  BitVec.getLsbD_of_ge x i h

theorem bv_getLsbD_shl {w : Nat} (x : BitVec w) (n k : Nat) (hk : k < w) :
    (x <<< n).getLsbD k = if n ≤ k then x.getLsbD (k - n) else false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hnk : n ≤ k
  · have hnot : ¬ (k < n) := by omega
    simp [hk, hnk, hnot]
  · have hlt : k < n := by omega
    simp [hk, hnk, hlt]

theorem bv_getLsbD_setWidth {w v : Nat} (x : BitVec w) (k : Nat) (hk : k < v) :
    (x.setWidth v).getLsbD k = x.getLsbD k := by
  simp [hk]

theorem u64_toBitVec_shl_nat (x : UInt64) (s : Nat) (hs : s < 64) :
    (x <<< s.toUInt64).toBitVec = x.toBitVec <<< s := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
  congr 1
  simp [Nat.toUInt64, BitVec.toNat_umod, Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
    Nat.mod_eq_of_lt hs]

theorem u64_toBitVec_shr_nat (x : UInt64) (s : Nat) (hs : s < 64) :
    (x >>> s.toUInt64).toBitVec = x.toBitVec >>> s := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  congr 1
  simp [Nat.toUInt64, BitVec.toNat_umod, Nat.mod_eq_of_lt (by omega : s < 2 ^ 64),
    Nat.mod_eq_of_lt hs]

theorem bv_xor_comm_assoc {w : Nat} (x y z : BitVec w) :
    (x ^^^ y) ^^^ z = (x ^^^ z) ^^^ y := by
  rw [BitVec.xor_assoc, BitVec.xor_comm y z, ← BitVec.xor_assoc]

theorem bv_xor_four {w : Nat} (x y s : BitVec w) :
    (x ^^^ s) ^^^ (y ^^^ s) = x ^^^ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, bool_xor_four]

theorem bv_xor_interleave {w : Nat} (p1 p2 s1 s2 : BitVec w) :
    (p1 ^^^ p2) ^^^ (s1 ^^^ s2) = (p1 ^^^ s1) ^^^ (p2 ^^^ s2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, bool_xor_interleave]

theorem bv_eq_of_xor_eq_zero {w : Nat} {x y : BitVec w} (h : x ^^^ y = 0#w) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hb := congrArg (fun v : BitVec w => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp [hx, hy] at hb ⊢

theorem bv_xor_eq_iff {w : Nat} {a b c d : BitVec w}
    (h : a ^^^ b = c ^^^ d) : a ^^^ c = b ^^^ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hb := congrArg (fun v : BitVec w => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor] at hb ⊢
  cases ha : a.getLsbD i <;> cases hbi : b.getLsbD i <;>
  cases hc : c.getLsbD i <;> cases hd : d.getLsbD i <;>
  simp [ha, hbi, hc, hd] at hb ⊢

/-! ## §4. Pointwise `BitVec` / `UInt64` Extensionality Tactic (`bv_bit_ext`) -/

/-- Core bit-projection normalizer over `j : Nat` with bound `hj : j < w`. -/
macro "bv_bit_simp_at " hj:ident : tactic =>
  `(tactic|
    simp only [
      UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or,
      UInt64.toBitVec_not, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_zero,
      UInt64.toBitVec_one,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.getLsbD_one,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Bool.false_xor, Bool.xor_false, Bool.true_xor, Bool.xor_true, Bool.xor_self,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
      Bool.not_true, Bool.not_false,
      bool_xor_cancel_right, bool_xor_cancel_right',
      bool_xor_cancel_left, bool_xor_cancel_left',
      bool_xor_four, bool_xor_four',
      decide_true, decide_false, $hj:ident])

macro "bv_bit_simp_at " hj:ident "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    simp only [
      UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or,
      UInt64.toBitVec_not, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_zero,
      UInt64.toBitVec_one,
      BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, BitVec.getLsbD_one,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Bool.false_xor, Bool.xor_false, Bool.true_xor, Bool.xor_true, Bool.xor_self,
      Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
      Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
      Bool.not_true, Bool.not_false,
      bool_xor_cancel_right, bool_xor_cancel_right',
      bool_xor_cancel_left, bool_xor_cancel_left',
      bool_xor_four, bool_xor_four',
      decide_true, decide_false, $hj:ident, $[$extra],*])

/-- Pointwise bit-extensionality for `BitVec w` and `UInt64` equalities: introduces bit index `j`
and bound `hj`, pushes bitwise operations to `Bool`, simplifies `GF(2)` algebra, and tries `ac_rfl`
and `omega`. -/
macro "bv_bit_ext" : tactic =>
  `(tactic| (
    try apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    bv_bit_simp_at hj
    try ac_rfl
    try omega))

/-- `bv_bit_ext` with caller-named bit index `j` and bound hypothesis `hj`. -/
macro "bv_bit_ext" ppSpace colGt j:ident ppSpace colGt hj:ident : tactic =>
  `(tactic| (
    try apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro $j:ident $hj:ident
    bv_bit_simp_at $hj:ident
    try ac_rfl
    try omega))

/-- `bv_bit_ext` with extra `simp` lemmas `[lem₁, lem₂, ...]`. -/
macro "bv_bit_ext" ppSpace colGt "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    bv_bit_simp_at hj [$[$extra],*]
    try ac_rfl
    try omega))

/-- `bv_bit_ext` with caller-named `j`, `hj`, and extra `simp` lemmas `[lem₁, lem₂, ...]`. -/
macro "bv_bit_ext" ppSpace colGt j:ident ppSpace colGt hj:ident ppSpace colGt "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro $j:ident $hj:ident
    bv_bit_simp_at $hj:ident [$[$extra],*]
    try ac_rfl
    try omega))

end Kindliad.Tactics
