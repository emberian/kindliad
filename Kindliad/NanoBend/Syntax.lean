/-!
# NanoBend: syntax

Types, operators, expressions and functions of NanoBend, as Kindelia's SPEC.md section 6 gives them.

This is the checked abstract syntax: names are resolved, so a variable is a de Bruijn index into the
values a function has taken, and a call names an entry of a table of definitions. The concrete text
and its loader come separately and are proved to produce exactly these trees.
-/

namespace Kindliad.NanoBend

/-- A type. `ref n` is entry `n` of a table of type definitions, which is how a recursive type
`μX. T` and a named type appear: equality of types is decided over the table. -/
inductive Ty where
  | bot
  | top
  | u64
  | sum (a b : Ty)
  | and (a b : Ty)
  | ref (n : Nat)
  deriving DecidableEq, Repr, Inhabited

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

abbrev TyEntry := TyDef
abbrev TyTable := Array TyDef

/-- The thirteen operations on numbers. -/
inductive Op where
  | add | sub | mulHi | mul | div | mod | band | bor | bxor | shl | shr | eq | lt
  deriving DecidableEq, Repr, Inhabited

/-- Whether an operation gives a choice `⊤ | ⊤` and not a number. -/
def Op.isCmp : Op → Bool
  | .eq | .lt => true
  | _ => false

/-- How often a body may use a variable: `λx.` once, `λ-x.` never, `λ+x.` any number of times. -/
inductive Use where
  | once
  | never
  | many
  deriving DecidableEq, Repr, Inhabited

/-- An expression: the body of a function, once no value is left to take. -/
inductive Exp where
  /-- A variable, by its position among those in scope (0 is the innermost). -/
  | var (i : Nat)
  /-- `$` -/
  | one
  /-- `-e` (`side = false`) or `+e` (`side = true`) -/
  | inj (side : Bool) (e : Exp)
  /-- `(a, b)` -/
  | tup (a b : Exp)
  /-- `f(e)`: a call of definition `f`. -/
  | call (f : Nat) (e : Exp)
  /-- A constant's mention: definition `c`, which takes no argument. -/
  | const (c : Nat)
  /-- A number. -/
  | num (n : UInt64)
  /-- `[a op b]` -/
  | opr (op : Op) (a b : Exp)
  deriving Repr, Inhabited

/-- A function: a tree of λs over the values still to take, ending in bodies. -/
inductive Fn where
  /-- `λx.`, `λ-x.` or `λ+x.`: names the next value. -/
  | lam (use : Use) (body : Fn)
  /-- `λ$`: the next value is `$`. -/
  | uni (body : Fn)
  /-- `λ!`: the next value is a pair; its first part comes next, then its second. -/
  | get (body : Fn)
  /-- `λ{ -: l; +: r }`: the next value is a choice; an arm left out is `none`. -/
  | mat (l r : Option Fn)
  /-- The body, where no value is left. -/
  | body (e : Exp)
  deriving Repr, Inhabited

/-- A definition: a function `f : arg → ret`, or a constant `c : ret` (`arg = none`), whose tree is
then a body alone. -/
structure Def where
  arg : Option Ty
  ret : Ty
  tree : Fn
  deriving Repr, Inhabited

/-- A value. -/
inductive Val where
  | one
  | num (n : UInt64)
  | tup (a b : Val)
  | inj (side : Bool) (a : Val)
  deriving DecidableEq, Repr, Inhabited

/-- The answer of a comparison: `+$` if it holds, `-$` if not. -/
def Val.ofBool (b : Bool) : Val := .inj b .one

/-- An operation applied. Numbers are unsigned, modulo 2^64, and total: `/` and `%` by 0 give 0,
`<<` and `>>` by 64 or more give 0, and `*^` is the high 64 bits of the 128-bit product. -/
def Op.apply (op : Op) (x y : UInt64) : Val :=
  match op with
  | .add => .num (x + y)
  | .sub => .num (x - y)
  | .mul => .num (x * y)
  | .mulHi => .num (UInt64.ofNat (x.toNat * y.toNat / 2 ^ 64))
  | .div => .num (if y = 0 then 0 else x / y)
  | .mod => .num (if y = 0 then 0 else x % y)
  | .band => .num (x &&& y)
  | .bor => .num (x ||| y)
  | .bxor => .num (x ^^^ y)
  | .shl => .num (if y ≥ 64 then 0 else x <<< y)
  | .shr => .num (if y ≥ 64 then 0 else x >>> y)
  | .eq => .ofBool (x == y)
  | .lt => .ofBool (x < y)

/-- A comparison gives a choice, and every other operation a number. -/
theorem Op.apply_shape (op : Op) (x y : UInt64) :
    (op.isCmp = true ∧ ∃ b, op.apply x y = .ofBool b) ∨
    (op.isCmp = false ∧ ∃ n, op.apply x y = .num n) := by
  cases op <;> first | exact .inl ⟨rfl, _, rfl⟩ | exact .inr ⟨rfl, _, rfl⟩

example : Op.apply .div 7 0 = .num 0 := by decide
example : Op.apply .shl 1 64 = .num 0 := by decide
example : Op.apply .shl 1 63 = .num 0x8000000000000000 := by decide
example : Op.apply .mulHi 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF = .num 0xFFFFFFFFFFFFFFFE := by decide
example : Op.apply .sub 0 1 = .num 0xFFFFFFFFFFFFFFFF := by decide
example : Op.apply .lt 1 2 = .inj true .one := by decide

end Kindliad.NanoBend
