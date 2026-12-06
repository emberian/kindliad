import Kindliad.Bytes
import Kindliad.State.Value
import Kindliad.State.Book
import Kindliad.NanoBend.Syntax
import Kindliad.NanoBend.TypeEq
import Kindliad.NanoBend.Check
import Kindliad.Ledger.Action

/-!
# NanoBend UTF-8 Source Lexer, Recursive-Descent Parser, and Loader Soundness

First-class, fuel-total UTF-8 lexer, recursive-descent parser, and module/body typechecking loader
for NanoBend (`SPEC.md` §6, `clang/nanobend.c`), together with:
- `bookDefs` and `bookTyTable` projections from `State.Book` (mapping nominal `.ty` entries to the
  well-typed, uncallable `⊥`-domain placeholder `tyPlaceholderDef`),
- `parseTxBodyBytes`, `loadDefnBytes`, and `loadEvalCase`,
- Soundness theorems `parseTxBodyBytes_typed`, `parseTxBodyBytes_genesis_checkDefs`, and
  `loadDefnBytes_appends` discharging `Spec.WellFormedFrontend`,
- Concrete UTF-8 transfer transaction generator `mkTransferSource` (`195` bytes `≤ 256`, null-free)
  and machine-checked parser + typechecker theorem `parseTxBodyBytes_mkTransferSource` over every
  `b : State.Book` satisfying `b.HasGenesis`.
-/

namespace Kindliad.NanoBend

/-! ## §1. `State.Book` Projections (`bookDefs`, `bookTyTable`) -/

/-- Well-typed, uncallable placeholder `Def` (`λ-x : ⊥. $ : ⊤`) occupying `.ty` indices in `bookDefs`:
`checkDefAt tbl defs i tyPlaceholderDef = true` holds by `rfl` for all `tbl`, `defs`, `i`, while
`HasTy tbl v .bot` is `False`. -/
def tyPlaceholderDef : Def where
  arg  := some .bot
  ret  := .top
  tree := .lam .never (.body .one)

@[simp] theorem checkDefAt_tyPlaceholderDef (tbl : TyTable) (defs : Array Def) (i : Nat) :
    checkDefAt tbl defs i tyPlaceholderDef = true := rfl

@[simp] theorem checkDef_tyPlaceholderDef (tbl : TyTable) (defs : Array Def) :
    checkDef tbl defs tyPlaceholderDef = true := rfl

/-- Extract the callable `Array Def` table from a `State.Book`. -/
def bookDefs (b : State.Book) : Array Def :=
  b.entries.map fun
    | .fn d _ => d
    | .ty _ _ => tyPlaceholderDef

@[simp] theorem size_bookDefs (b : State.Book) : (bookDefs b).size = b.entries.size := by
  simp [bookDefs]

/-- Extract the `TyTable` view of `b : State.Book` for `shapeForm` and `tyEq` checks. -/
def bookTyTable (b : State.Book) : TyTable :=
  b.tyPool

@[simp] theorem size_bookTyTable (b : State.Book) : (bookTyTable b).size = b.tyPool.size := rfl

theorem bookTyTable_hasGenesis {b : State.Book} (hb : b.HasGenesis) :
    (bookTyTable b)[0]? = some (.bookDef 0 State.genesisHashTy) ∧
    (bookTyTable b)[1]? = some (.bookDef 1 State.genesisDataTy) ∧
    (bookTyTable b)[2]? = some (.bookDef 2 State.genesisActnTy) :=
  ⟨hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩

/-- Reconstruct file `fIdx`'s intra-file `TyTable` view over `b.tyPool`, unsealing slots
`[bf.firstTySlot, bf.firstTySlot + bf.tySlotCount)` back to `.localDef` (`type_own` in
`clang/nanobend.c:1341` and `check.rs:49-55`; Genesis file `0` stays nominal). -/
def bookTyTableForFile (b : State.Book) (fIdx : Nat) : TyTable :=
  if fIdx == 0 then b.tyPool
  else
    match b.files[fIdx]? with
    | none => b.tyPool
    | some bf =>
      b.tyPool.mapIdx fun j entry =>
        if bf.firstTySlot ≤ j && j < bf.firstTySlot + bf.tySlotCount then
          .localDef entry.body
        else
          entry

/-- Seal newly allocated file-local type slots `j ≥ poolBase` into cross-file nominal `.bookDef j`
entries after intra-file checking completes (`L.types_from` advance in `clang/nanobend.c`). -/
def sealPoolFrom (poolBase : Nat) (tbl : TyTable) : TyTable :=
  tbl.mapIdx fun j entry =>
    if j < poolBase then entry
    else match entry with
      | .localDef body => .bookDef j body
      | .bookDef bid body => .bookDef bid body

@[simp] theorem size_sealPoolFrom (poolBase : Nat) (tbl : TyTable) :
    (sealPoolFrom poolBase tbl).size = tbl.size := by
  simp [sealPoolFrom]

private theorem getElem?_sealPoolFrom_body (poolBase : Nat) (tbl : TyTable) (i : Nat) :
    ((sealPoolFrom poolBase tbl)[i]?).map TyDef.body = (tbl[i]?).map TyDef.body := by
  by_cases hi : i < tbl.size
  · have hi' : i < (sealPoolFrom poolBase tbl).size := by simpa using hi
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi']
    simp only [sealPoolFrom, Array.getElem_mapIdx, Option.map_some]
    split
    · rfl
    · cases tbl[i] <;> rfl
  · have hi' : ¬ i < (sealPoolFrom poolBase tbl).size := by simpa using hi
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi),
        Array.getElem?_eq_none (Nat.le_of_not_lt hi')]

private theorem chaseShape_sealPoolFrom (poolBase : Nat) (tbl : TyTable) :
    ∀ (k : Nat) (t : Ty), chaseShape (sealPoolFrom poolBase tbl) k t = chaseShape tbl k t
  | 0, _ => rfl
  | _ + 1, .bot | _ + 1, .top | _ + 1, .u64 | _ + 1, .sum _ _ | _ + 1, .and _ _ => rfl
  | k + 1, .ref i => by
    simp only [chaseShape]
    have hb := getElem?_sealPoolFrom_body poolBase tbl i
    cases hs : (sealPoolFrom poolBase tbl)[i]? with
    | none =>
      cases ht : tbl[i]? with
      | none => rfl
      | some _ => rw [hs, ht] at hb; cases hb
    | some d1 =>
      cases ht : tbl[i]? with
      | none => rw [hs, ht] at hb; cases hb
      | some d2 =>
        rw [hs, ht] at hb
        injection hb with hb_eq
        dsimp only
        rw [hb_eq]
        exact chaseShape_sealPoolFrom poolBase tbl k _

theorem shapeForm_sealPoolFrom (poolBase : Nat) (tbl : TyTable) (t : Ty) :
    shapeForm (sealPoolFrom poolBase tbl) t = shapeForm tbl t := by
  unfold shapeForm
  rw [size_sealPoolFrom]
  exact chaseShape_sealPoolFrom poolBase tbl (tbl.size + 1) t

/-! ## §2. Exact NanoBend UTF-8 Stream Lexer (`SPEC.md` §6) -/

private def isWsByte (b : UInt8) : Bool :=
  b == 32 || (b >= 9 && b <= 13)

private def isIdentContinue (b : UInt8) : Bool :=
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 95

private def isAsciiDigit (b : UInt8) : Bool :=
  b >= 48 && b <= 57

def hexVal? (b : UInt8) : Option Nat :=
  if b >= 48 && b <= 57 then some (b.toNat - 48)
  else if b >= 65 && b <= 70 then some (b.toNat - 65 + 10)
  else if b >= 97 && b <= 102 then some (b.toNat - 97 + 10)
  else none

private def skipComment : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if b == 10 then rest else skipComment rest

private def skipWs : Nat → List UInt8 → List UInt8
  | 0, s => s
  | _ + 1, [] => []
  | fuel + 1, b :: rest =>
    if isWsByte b then
      skipWs fuel rest
    else
      match rest with
      | 47 :: rest2 =>
        if b == 47 then skipWs fuel (skipComment rest2) else b :: rest
      | _ => b :: rest

/-- Skip leading ASCII whitespace and `// ... \n` line comments. -/
private def skip : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    bif isWsByte b then
      skipWs (rest.length + 1) rest
    else bif b == 47 then
      match rest with
      | 47 :: rest2 => skipWs (rest2.length + 1) (skipComment rest2)
      | _ => b :: rest
    else
      b :: rest

private def stripBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], s => some s
  | p :: ps, b :: bs => bif b == p then stripBytes ps bs else none
  | _ :: _, [] => none

private def takeBytes (s : List UInt8) (pat : List UInt8) : Option (List UInt8) :=
  stripBytes pat (skip s)

private def scanIdentChars : List UInt8 → List Char × List UInt8
  | [] => ([], [])
  | b :: rest =>
    bif isIdentContinue b then
      let (cs, rem) := scanIdentChars rest
      (Char.ofNat b.toNat :: cs, rem)
    else
      ([], b :: rest)

private def parseName (s : List UInt8) : Option (String × List UInt8) :=
  match skip s with
  | [] => none
  | b :: rest =>
    bif isAsciiDigit b || !isIdentContinue b then
      none
    else
      let (cs, rem) := scanIdentChars rest
      some (String.ofList (Char.ofNat b.toNat :: cs), rem)

private def scanDecDigits : List UInt8 → Nat → Nat × List UInt8
  | [], acc => (acc, [])
  | b :: rest, acc =>
    if isAsciiDigit b then
      scanDecDigits rest (acc * 10 + (b.toNat - 48))
    else
      (acc, b :: rest)

private def scanHexDigits : List UInt8 → Nat → Nat × List UInt8
  | [], acc => (acc, [])
  | b :: rest, acc =>
    match hexVal? b with
    | some d => scanHexDigits rest (acc * 16 + d)
    | none => (acc, b :: rest)

/-- Parse `@<digits>` immediately after `@` (no whitespace allowed between `@` and digits). -/
private def parseBookRef (s : List UInt8) (bookLimit : Nat) : Option (Nat × List UInt8) :=
  match s with
  | b :: rest =>
    if isAsciiDigit b then
      let (n, rem) := scanDecDigits rest (b.toNat - 48)
      if n < bookLimit then some (n, rem) else none
    else
      none
  | [] => none

private def parseNum (s : List UInt8) : Option (UInt64 × List UInt8) :=
  match skip s with
  | 48 :: 120 :: rest => -- "0x"
    match rest with
    | [] => none
    | b0 :: rest0 =>
      match hexVal? b0 with
      | none => none
      | some d0 =>
        let (v, rem) := scanHexDigits rest0 d0
        if v < UInt64.size then some (UInt64.ofNat v, rem) else none
  | b :: rest =>
    if isAsciiDigit b then
      let (v, rem) := scanDecDigits rest (b.toNat - 48)
      if v < UInt64.size then some (UInt64.ofNat v, rem) else none
    else
      none
  | [] => none

/-! ## §3. Recursive-Descent AST Parser & Name Resolver (`SPEC.md` §6) -/

private def tokTop   : List UInt8 := [226, 138, 164] -- "⊤"
private def tokBot   : List UInt8 := [226, 138, 165] -- "⊥"
private def tokMu    : List UInt8 := [206, 188]      -- "μ"
private def tokArrow : List UInt8 := [226, 134, 146] -- "→"
private def tokLam   : List UInt8 := [206, 187]      -- "λ"

private inductive RawTarget where
  | book (idx : Nat)
  | localFun (fid : Nat)
  deriving Repr, Inhabited

private inductive RawExp where
  | var (i : Nat)
  | one
  | inj (side : Bool) (e : RawExp)
  | tup (a b : RawExp)
  | call (t : RawTarget) (e : RawExp)
  | const (t : RawTarget)
  | num (n : UInt64)
  | opr (op : Op) (a b : RawExp)
  deriving Repr, Inhabited

private inductive RawFn where
  | lam (use : Use) (body : RawFn)
  | uni (body : RawFn)
  | get (body : RawFn)
  | mat (l r : Option RawFn)
  | body (e : RawExp)
  deriving Repr, Inhabited

private structure LocalFunSlot where
  name    : String
  defined : Bool
  arg     : Option Ty
  ret     : Ty
  tree    : RawFn
  stmtIdx : Nat
  deriving Repr, Inhabited

private structure BookEntryDesc where
  ty?      : Option Ty
  fnConst? : Option Bool
  deriving Repr, Inhabited

private structure ParseState where
  tbl       : TyTable
  typeMarks : Nat
  aliases   : List (String × Ty)
  funs      : Array LocalFunSlot
  bookDeps  : List Nat
  deriving Repr, Inhabited

private def lookupAlias? (aliases : List (String × Ty)) (name : String) : Option Ty :=
  match aliases.find? (fun p => p.1 == name) with
  | some (_, ty) => some ty
  | none => none

private def findLocalFunAux (funs : List LocalFunSlot) (name : String) : Nat → Option Nat
  | _ =>
    let rec go : Nat → List LocalFunSlot → Option Nat
      | _, [] => none
      | idx, f :: rest => bif f.name == name then some idx else go (idx + 1) rest
    go 0 funs

private def findLocalFun? (funs : Array LocalFunSlot) (name : String) : Option Nat :=
  findLocalFunAux funs.toList name 0

private def getOrReserveFun (st : ParseState) (name : String) : Nat × ParseState :=
  match findLocalFun? st.funs name with
  | some idx => (idx, st)
  | none =>
    let idx := st.funs.size
    let slot : LocalFunSlot := {
      name := name, defined := false, arg := none, ret := .bot, tree := .body .one, stmtIdx := 0
    }
    (idx, { st with funs := st.funs.push slot })

private def recordBookDep (st : ParseState) (idx : Nat) : ParseState :=
  if idx ∈ st.bookDeps then st else { st with bookDeps := st.bookDeps ++ [idx] }

private def opTokens : List (List UInt8 × Op) :=
  [([42, 94], .mulHi), ([60, 60], .shl), ([62, 62], .shr), ([61, 61], .eq),
   ([43], .add), ([45], .sub), ([42], .mul), ([47], .div), ([37], .mod),
   ([38], .band), ([124], .bor), ([94], .bxor), ([60], .lt)]

private def takeOp (s : List UInt8) : Option (Op × List UInt8) :=
  let rec go : List (List UInt8 × Op) → Option (Op × List UInt8)
    | [] => none
    | (pat, op) :: rest =>
      match takeBytes s pat with
      | some s' => some (op, s')
      | none => go rest
  go opTokens

mutual

private def parseTypeAtom : Nat → Array BookEntryDesc → ParseState → List UInt8 →
    Option (Ty × ParseState × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, bookDescs, st, b0 :: rest0 =>
    let s := b0 :: rest0
    if let some s' := takeBytes s tokTop then
      some (.top, { st with typeMarks := st.typeMarks + 1 }, s')
    else if let some s' := takeBytes s tokBot then
      some (.bot, { st with typeMarks := st.typeMarks + 1 }, s')
    else if let some s1 := takeBytes s [40] then do -- '('
      let (t, st1, s2) ← parseType fuel bookDescs st s1
      let s3 ← takeBytes s2 [41] -- ')'
      some (t, st1, s3)
    else if let some s1 := takeBytes s tokMu then do
      let (name, s2) ← parseName s1
      let s3 ← takeBytes s2 [46] -- '.'
      let slot := st.tbl.size
      let st1 : ParseState := { st with
        tbl := st.tbl.push (.localDef (.ref slot))
        typeMarks := st.typeMarks + 1
        aliases := (name, .ref slot) :: st.aliases
      }
      let (body, st2, s4) ← parseType fuel bookDescs st1 s3
      let tbl' := st2.tbl.modify slot (fun _ => .localDef body)
      bif (shapeForm tbl' (.ref slot)).isNone then
        none
      else
        some (.ref slot, { st2 with tbl := tbl', aliases := st.aliases }, s4)
    else if let some s1 := takeBytes s [64] then do -- '@'
      let (idx, s2) ← parseBookRef s1 bookDescs.size
      let desc ← bookDescs[idx]?
      let ty ← desc.ty?
      some (ty, st, s2)
    else do
      let (name, s1) ← parseName s
      if let some ty := lookupAlias? st.aliases name then
        some (ty, st, s1)
      else bif name == "U64" then
        some (.u64, st, s1)
      else
        none

private def parseTypeAnd : Nat → Array BookEntryDesc → ParseState → List UInt8 →
    Option (Ty × ParseState × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, bookDescs, st, b0 :: rest0 => do
    let (a, st1, s1) ← parseTypeAtom fuel bookDescs st (b0 :: rest0)
    match takeBytes s1 [38] with -- '&'
    | some s2 =>
      let st2 := { st1 with typeMarks := st1.typeMarks + 1 }
      let (b, st3, s3) ← parseTypeAnd fuel bookDescs st2 s2
      some (.and a b, st3, s3)
    | none =>
      some (a, st1, s1)

private def parseType : Nat → Array BookEntryDesc → ParseState → List UInt8 →
    Option (Ty × ParseState × List UInt8)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | fuel + 1, bookDescs, st, b0 :: rest0 => do
    let (a, st1, s1) ← parseTypeAnd fuel bookDescs st (b0 :: rest0)
    match takeBytes s1 [124] with -- '|'
    | some s2 =>
      let st2 := { st1 with typeMarks := st1.typeMarks + 1 }
      let (b, st3, s3) ← parseType fuel bookDescs st2 s2
      some (.sum a b, st3, s3)
    | none =>
      some (a, st1, s1)

end

private def findVarIdx? (vars : List String) (name : String) : Option Nat :=
  let rec go : Nat → List String → Option Nat
    | _, [] => none
    | idx, v :: rest => bif v == name then some idx else go (idx + 1) rest
  go 0 vars

mutual

private def parseExpTup : Nat → Array BookEntryDesc → List String →
    ParseState → List UInt8 → Option (RawExp × ParseState × List UInt8)
  | 0, _, _, _, _ => none
  | _, _, _, _, [] => none
  | fuel + 1, bookDescs, vars, st, b0 :: rest0 => do
    let (a, st1, s1) ← parseExp fuel bookDescs vars st (b0 :: rest0)
    if let some s2 := takeBytes s1 [41] then -- ')'
      some (a, st1, s2)
    else do
      let s2 ← takeBytes s1 [44] -- ','
      let (b, st2, s3) ← parseExpTup fuel bookDescs vars st1 s2
      some (.tup a b, st2, s3)

private def parseExp : Nat → Array BookEntryDesc → List String →
    ParseState → List UInt8 → Option (RawExp × ParseState × List UInt8)
  | 0, _, _, _, _ => none
  | _, _, _, _, [] => none
  | fuel + 1, bookDescs, vars, st, b0 :: rest0 =>
    match skip (b0 :: rest0) with
    | [] => none
    | c :: rest =>
      bif c == 36 then -- '$'
        some (.one, st, rest)
      else bif c == 91 then do -- '['
        let (a, st1, s1) ← parseExp fuel bookDescs vars st rest
        let (op, s2) ← takeOp s1
        let (b, st2, s3) ← parseExp fuel bookDescs vars st1 s2
        let s4 ← takeBytes s3 [93] -- ']'
        some (.opr op a b, st2, s4)
      else bif c == 43 || c == 45 then do -- '+' or '-'
        let side := c == 43
        let (sub, st1, s1) ← parseExp fuel bookDescs vars st rest
        some (.inj side sub, st1, s1)
      else bif c == 40 then -- '('
        parseExpTup fuel bookDescs vars st rest
      else bif c == 64 then do -- '@'
        let (idx, s1) ← parseBookRef rest bookDescs.size
        let desc ← bookDescs[idx]?
        if let some s2 := takeBytes s1 [40] then -- '('
          let (arg, st1, s3) ← parseExpTup fuel bookDescs vars st s2
          bif desc.fnConst?.isSome then
            let st2 := recordBookDep st1 idx
            some (.call (.book idx) arg, st2, s3)
          else
            none
        else
          match desc.fnConst? with
          | some true =>
            let st1 := recordBookDep st idx
            some (.const (.book idx), st1, s1)
          | _ => none
      else bif isAsciiDigit c then do
        let (n, s1) ← parseNum (c :: rest)
        some (.num n, st, s1)
      else do
        let (name, s1) ← parseName (c :: rest)
        if let some vIdx := findVarIdx? vars name then
          some (.var vIdx, st, s1)
        else if let some s2 := takeBytes s1 [40] then -- '('
          let (arg, st1, s3) ← parseExpTup fuel bookDescs vars st s2
          let (fid, st2) := getOrReserveFun st1 name
          some (.call (.localFun fid) arg, st2, s3)
        else
          match findLocalFun? st.funs name with
          | some fid =>
            match st.funs[fid]? with
            | some slot =>
              bif slot.defined && slot.arg.isNone then
                some (.const (.localFun fid), st, s1)
              else
                none
            | none => none
          | none => none

end

mutual

private def parseArm : Nat → Array BookEntryDesc → List String →
    ParseState → List UInt8 → List UInt8 → Option (Option RawFn × ParseState × List UInt8)
  | 0, _, _, _, _, _ => none
  | fuel + 1, bookDescs, vars, st, s, signPat =>
    match takeBytes s signPat with
    | none => some (none, st, s)
    | some s1 => do
      let (body, st1, s2) ← parseTree fuel bookDescs vars st s1
      if let some s3 := takeBytes s2 [59] then -- ';'
        some (some body, st1, s3)
      else
        match skip s2 with
        | 125 :: rest => some (some body, st1, 125 :: rest) -- '}'
        | _ => none

private def parseTree : Nat → Array BookEntryDesc → List String →
    ParseState → List UInt8 → Option (RawFn × ParseState × List UInt8)
  | 0, _, _, _, _ => none
  | _, _, _, _, [] => none
  | fuel + 1, bookDescs, vars, st, b0 :: rest0 =>
    let s := b0 :: rest0
    match takeBytes s tokLam with
    | none => do
      let (e, st1, s1) ← parseExp fuel bookDescs vars st s
      some (.body e, st1, s1)
    | some s1 =>
      match skip s1 with
      | [] => none
      | c :: rest =>
        bif c == 33 then do -- '!'
          let (body, st1, s2) ← parseTree fuel bookDescs vars st rest
          some (.get body, st1, s2)
        else bif c == 36 then do -- '$'
          let (body, st1, s2) ← parseTree fuel bookDescs vars st rest
          some (.uni body, st1, s2)
        else bif c == 123 then do -- '{'
          let (neg?, st1, s2) ← parseArm fuel bookDescs vars st rest [45, 58] -- "-:"
          let (pos?, st2, s3) ← parseArm fuel bookDescs vars st1 s2 [43, 58]  -- "+:"
          let s4 ← takeBytes s3 [125] -- '}'
          bif neg?.isNone && pos?.isNone then
            none
          else
            some (.mat neg? pos?, st2, s4)
        else
          let (use, sName) :=
            bif c == 45 then (Use.never, rest)
            else bif c == 43 then (Use.many, rest)
            else (Use.once, c :: rest)
          do
            let (name, s2) ← parseName sName
            bif (findVarIdx? vars name).isSome then
              none
            else do
              let s3 ← takeBytes s2 [46] -- '.'
              let (body, st1, s4) ← parseTree fuel bookDescs (name :: vars) st s3
              some (.lam use body, st1, s4)

end

private inductive TopItem where
  | tyAlias (name : String) (slot : Nat) (body : Ty)
  | funDef (name : String) (fid : Nat)
  deriving Repr, Inhabited

private def parseItemsLoop : Nat → Nat → Bool → Array BookEntryDesc →
    List TopItem → Option Nat → ParseState → List UInt8 →
    Option (List TopItem × Option Nat × ParseState)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, subFuel, alignBookSlots, bookDescs, acc, lastFun?, st, s =>
    match skip s with
    | [] => some (acc.reverse, lastFun?, st)
    | s' => do
      let (name, s1) ← parseName s'
      let stmtIdx := acc.length
      if let some s2 := takeBytes s1 [61] then -- '='
        bif (lookupAlias? st.aliases name).isSome then
          none
        else do
          let (ty, st1, s3) ← parseType subFuel bookDescs st s2
          let s4 ← takeBytes s3 [59] -- ';'
          bif alignBookSlots then
            match ty with
            | .ref j =>
              let st2 : ParseState := { st1 with
                aliases := (name, .ref j) :: st1.aliases
              }
              parseItemsLoop fuel subFuel alignBookSlots bookDescs
                (.tyAlias name j (.ref j) :: acc) lastFun? st2 s4
            | _ =>
              let slot := st1.tbl.size
              let st2 : ParseState := { st1 with
                tbl := st1.tbl.push (.localDef ty)
                aliases := (name, .ref slot) :: st1.aliases
              }
              parseItemsLoop fuel subFuel alignBookSlots bookDescs
                (.tyAlias name slot (.ref slot) :: acc) lastFun? st2 s4
          else
            let slot := st1.tbl.size
            let st2 : ParseState := { st1 with
              tbl := st1.tbl.push (.localDef ty)
              aliases := (name, .ref slot) :: st1.aliases
            }
            parseItemsLoop fuel subFuel alignBookSlots bookDescs
              (.tyAlias name slot ty :: acc) lastFun? st2 s4
      else do
        let s2 ← takeBytes s1 [58] -- ':'
        let (fid, st0) := getOrReserveFun st name
        let slot0 ← st0.funs[fid]?
        bif slot0.defined then
          none
        else do
          let (t1, st1, s3) ← parseType subFuel bookDescs st0 s2
          let (arg?, retTy, st2, s4) ←
            match takeBytes s3 tokArrow with
            | some sArr => do
              let (t2, stR, sR) ← parseType subFuel bookDescs st1 sArr
              some (some t1, t2, stR, sR)
            | none =>
              some (none, t1, st1, s3)
          let s5 ← takeBytes s4 [61] -- '='
          let (tree, st3, s6) ← parseTree subFuel bookDescs [] st2 s5
          let s7 ← takeBytes s6 [59] -- ';'
          let funs' := st3.funs.modify fid fun slot => { slot with
            defined := true, arg := arg?, ret := retTy, tree := tree, stmtIdx := stmtIdx
          }
          let st4 : ParseState := { st3 with tbl := st3.tbl, funs := funs' }
          parseItemsLoop fuel subFuel alignBookSlots bookDescs
            (.funDef name fid :: acc) (some fid) st4 s7

private def resolveExp (resolveTarget : RawTarget → Option Nat) : RawExp → Option Exp
  | .var i => some (.var i)
  | .one => some .one
  | .num n => some (.num n)
  | .inj side e => do
    let e' ← resolveExp resolveTarget e
    some (.inj side e')
  | .tup a b => do
    let a' ← resolveExp resolveTarget a
    let b' ← resolveExp resolveTarget b
    some (.tup a' b')
  | .opr op a b => do
    let a' ← resolveExp resolveTarget a
    let b' ← resolveExp resolveTarget b
    some (.opr op a' b')
  | .call t e => do
    let idx ← resolveTarget t
    let e' ← resolveExp resolveTarget e
    some (.call idx e')
  | .const t => do
    let idx ← resolveTarget t
    some (.const idx)

private def resolveFn (resolveTarget : RawTarget → Option Nat) : RawFn → Option Fn
  | .body e => do
    let e' ← resolveExp resolveTarget e
    some (.body e')
  | .lam u b => do
    let b' ← resolveFn resolveTarget b
    some (.lam u b')
  | .uni b => do
    let b' ← resolveFn resolveTarget b
    some (.uni b')
  | .get b => do
    let b' ← resolveFn resolveTarget b
    some (.get b')
  | .mat l r => do
    let l' ← match l with | none => some none | some fl => some <$> resolveFn resolveTarget fl
    let r' ← match r with | none => some none | some fr => some <$> resolveFn resolveTarget fr
    some (.mat l' r')

private def resolveLocalDefs (resolveTarget : RawTarget → Option Nat) :
    List LocalFunSlot → Option (List Def)
  | [] => some []
  | f :: rest => do
    let tree ← resolveFn resolveTarget f.tree
    let ds ← resolveLocalDefs resolveTarget rest
    some ({ arg := f.arg, ret := f.ret, tree := tree } :: ds)

private def buildBookEntries (resolvedFuns : Array Def) :
    List TopItem → Option (List (Sum Ty Def))
  | [] => some []
  | .tyAlias _ _ body :: rest => do
    let tl ← buildBookEntries resolvedFuns rest
    some (.inl body :: tl)
  | .funDef _ fid :: rest => do
    let d ← resolvedFuns[fid]?
    let tl ← buildBookEntries resolvedFuns rest
    some (.inr d :: tl)

/-! ## §4. Transaction Body, `Defn` File, and Standalone `EVAL` Loaders -/

private def bookDescsOf (b : State.Book) : Array BookEntryDesc :=
  b.entries.map fun
    | .ty aliasTy _ => { ty? := some aliasTy, fnConst? := none }
    | .fn d _ => { ty? := none, fnConst? := some d.arg.isNone }

@[simp] private theorem size_bookDescsOf (b : State.Book) :
    (bookDescsOf b).size = b.entries.size := by
  simp [bookDescsOf]

private theorem bookDescsOf_hasGenesis {b : State.Book} (hb : b.HasGenesis) :
    (bookDescsOf b)[0]? = some { ty? := some (.ref 0), fnConst? := none } ∧
    (bookDescsOf b)[1]? = some { ty? := some (.ref 1), fnConst? := none } ∧
    (bookDescsOf b)[2]? = some { ty? := some (.ref 2), fnConst? := none } := by
  obtain ⟨h0, h1, h2, _, _, _⟩ := hb
  simp [bookDescsOf, h0, h1, h2]

/-- Check `main` signature `S & (@0 & (U64 & (U64 & @1))) → (S & @1) | (@2 & S)` and `type_body`
(`S = ⊤ | K`) for a transaction body's `last_fun` (`SPEC.md` §8, `state.rs:77-139`, `exec.rs:584-598`). -/
def checkTxBodyMainSig (tbl : TyTable) (d : Def) : Bool :=
  match d.arg with
  | none => false
  | some argTy =>
    match shapeForm tbl argTy with
    | some (.and statTy _) =>
      let bodyOk :=
        match shapeForm tbl statTy with
        | some (.sum leftArm _) => shapeForm tbl leftArm == some .top
        | _ => false
      let hashTy := Ty.ref State.bookIdxHash
      let dataTy := Ty.ref State.bookIdxData
      let actnTy := Ty.ref State.bookIdxActn
      let expectedArg := Ty.and statTy (.and hashTy (.and .u64 (.and .u64 dataTy)))
      let expectedRet := Ty.sum (.and statTy dataTy) (.and actnTy statTy)
      bodyOk && tyEq tbl argTy expectedArg && tyEq tbl d.ret expectedRet
    | _ => false

/-- Parse, resolve, and typecheck a NanoBend transaction body (`tx.body`) against `book`. -/
def parseTxBodyBytes (book : State.Book) (rawSrc : ByteArray) :
    Option (Array Def × Def × List Nat) :=
  let clean := State.bytesUpToZero rawSrc
  if clean.size > Ledger.txBodyMax then
    none
  else
    let stInit : ParseState := {
      tbl := bookTyTable book, typeMarks := 0, aliases := [], funs := #[], bookDeps := []
    }
    match parseItemsLoop (clean.size + 4) (clean.size * 4 + 32) false
        (bookDescsOf book) [] none stInit clean.data.toList with
    | none => none
    | some (_, none, _) => none
    | some (_, some lastFid, stDone) =>
      if !(stDone.funs.toList.all LocalFunSlot.defined) then
        none
      else
        let bookBase := book.size
        let resolveTarget : RawTarget → Option Nat
          | .book idx => if idx < bookBase then some idx else none
          | .localFun fid => some (bookBase + fid)
        match resolveLocalDefs resolveTarget stDone.funs.toList with
        | none => none
        | some localList =>
          let localDefs := localList.toArray
          let fullDefs := bookDefs book ++ localDefs
          match localDefs[lastFid]? with
          | none => none
          | some mainDef =>
            let localsTyped := (List.range localDefs.size).all fun i =>
              match localDefs[i]? with
              | some d => checkDefAt stDone.tbl fullDefs (bookBase + i) d
              | none => true
            if localsTyped && checkDef stDone.tbl fullDefs mainDef &&
                checkTxBodyMainSig stDone.tbl mainDef then
              some (fullDefs, mainDef, stDone.bookDeps)
            else
              none

/-- Parse, resolve, typecheck, and append a `Defn(code)` source file into `book`. -/
def loadDefnBytes (book : State.Book) (rawSrc : ByteArray) :
    Option (State.Book × Nat × Nat × Nat) :=
  let clean := State.bytesUpToZero rawSrc
  if clean.size > Ledger.txBodyMax then
    none
  else
    let bookBase := book.size
    let poolBase := book.tyPool.size
    let stInit : ParseState := {
      tbl := bookTyTable book, typeMarks := 0, aliases := [], funs := #[], bookDeps := []
    }
    match parseItemsLoop (clean.size + 4) (clean.size * 4 + 32) true
        (bookDescsOf book) [] none stInit clean.data.toList with
    | none => none
    | some (items, _, stDone) =>
      if !(stDone.funs.toList.all LocalFunSlot.defined) then
        none
      else
        let resolveTarget : RawTarget → Option Nat
          | .book idx => if idx < bookBase then some idx else none
          | .localFun fid =>
            match stDone.funs[fid]? with
            | some slot => some (bookBase + slot.stmtIdx)
            | none => none
        match resolveLocalDefs resolveTarget stDone.funs.toList with
        | none => none
        | some resolvedList =>
          let resolvedFuns := resolvedList.toArray
          match buildBookEntries resolvedFuns items with
          | none => none
          | some newEntries =>
            let sealedPool := sealPoolFrom poolBase stDone.tbl
            let newPoolEntries := sealedPool.extract poolBase sealedPool.size
            let book' := book.appendFile clean.size stDone.typeMarks stDone.bookDeps
              newPoolEntries newEntries
            let fullDefs := bookDefs book'
            let poolOk := newEntries.isEmpty || (book'.tyPool == sealedPool)
            let fnsOk := (List.range newEntries.length).all fun k =>
              let bIdx := bookBase + k
              match fullDefs[bIdx]? with
              | some d => checkDefAt stDone.tbl fullDefs bIdx d
              | none => false
            if poolOk && fnsOk then
              some (book', (clean.size + 7) / 8, newEntries.length, stDone.typeMarks)
            else
              none

/-- Parse `<book_src>` (if any, after Genesis `@0..@2`) + `<body_src>` into a dense
`(TyTable, Array Def, Def)` for standalone `EVAL` test vectors. -/
def loadEvalCase (bookSrc? : Option String) (bodySrc : String) :
    Option (TyTable × Array Def × Def) := do
  let mut tbl := bookTyTable State.Book.genesis
  let mut bookDescs := bookDescsOf State.Book.genesis
  let mut denseDefs : Array Def := #[]
  let mut bookFnDense : Array (Option Nat) := #[none, none, none]

  if let some bStr := bookSrc? then
    let bBytes := bStr.toUTF8
    if bBytes.size > Ledger.txBodyMax then none
    let poolBase := tbl.size
    let stInit : ParseState := {
      tbl := tbl, typeMarks := 0, aliases := [], funs := #[], bookDeps := []
    }
    let (items, _, stDone) ←
      parseItemsLoop (bBytes.size + 4) (bBytes.size * 4 + 32) true bookDescs [] none stInit
        bBytes.data.toList
    if !(stDone.funs.toList.all LocalFunSlot.defined) then none
    let baseDense := denseDefs.size
    let resolveBook : RawTarget → Option Nat
      | .book idx => bookFnDense[idx]?.join
      | .localFun fid => some (baseDense + fid)
    let localList ← resolveLocalDefs resolveBook stDone.funs.toList
    let defsAfterBook := denseDefs ++ localList.toArray
    if !checkDefs stDone.tbl defsAfterBook then none
    let tblSealed := sealPoolFrom poolBase stDone.tbl
    for item in items do
      match item with
      | .tyAlias _ _ aliasTy =>
        bookDescs := bookDescs.push { ty? := some aliasTy, fnConst? := none }
        bookFnDense := bookFnDense.push none
      | .funDef _ fid =>
        let isConst := (stDone.funs[fid]?.map fun s => s.arg.isNone).getD false
        bookDescs := bookDescs.push { ty? := none, fnConst? := some isConst }
        bookFnDense := bookFnDense.push (some (baseDense + fid))
    tbl := tblSealed
    denseDefs := defsAfterBook

  let src := bodySrc.toUTF8
  if src.size > Ledger.txBodyMax then none
  let stBodyInit : ParseState := {
    tbl := tbl, typeMarks := 0, aliases := [], funs := #[], bookDeps := []
  }
  let (_, lastFid?, stBody) ←
    parseItemsLoop (src.size + 4) (src.size * 4 + 32) false bookDescs [] none stBodyInit
      src.data.toList
  let lastFid ← lastFid?
  if !(stBody.funs.toList.all LocalFunSlot.defined) then none
  let bodyBase := denseDefs.size
  let resolveBody : RawTarget → Option Nat
    | .book idx => bookFnDense[idx]?.join
    | .localFun fid => some (bodyBase + fid)
  let bodyList ← resolveLocalDefs resolveBody stBody.funs.toList
  let bodyDefs := bodyList.toArray
  let allDefs := denseDefs ++ bodyDefs
  let mainDef ← bodyDefs[lastFid]?
  some (stBody.tbl, allDefs, mainDef)

/-! ## §5. Loader Soundness Theorems (`parseTxBodyBytes_typed`, `loadDefnBytes_appends`) -/

theorem parseTxBodyBytes_typed {b : State.Book} {src : ByteArray}
    {defs : Array Def} {mainDef : Def} {deps : List Nat}
    (h : parseTxBodyBytes b src = some (defs, mainDef, deps)) :
    b.size ≤ defs.size ∧
    (∃ localDefs, defs = bookDefs b ++ localDefs) ∧
    ∃ tbl,
      checkDef tbl defs mainDef = true ∧
      checkTxBodyMainSig tbl mainDef = true ∧
      (∀ i (hi : i < defs.size), b.size ≤ i → checkDefAt tbl defs i defs[i] = true) := by
  unfold parseTxBodyBytes at h
  dsimp only at h
  split at h; · cases h
  cases hp : parseItemsLoop _ _ _ _ _ _ _ _ with
  | none => rw [hp] at h; cases h
  | some res =>
    rcases res with ⟨items, lastFid?, stDone⟩
    rw [hp] at h
    cases lastFid? with
    | none => cases h
    | some lastFid =>
      dsimp only at h
      split at h; · cases h
      cases hres : resolveLocalDefs _ stDone.funs.toList with
      | none => rw [hres] at h; cases h
      | some localList =>
        rw [hres] at h; dsimp only at h
        cases hmain : localList.toArray[lastFid]? with
        | none => rw [hmain] at h; cases h
        | some md =>
          rw [hmain] at h; dsimp only at h
          split at h
          · rename_i hchecks
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [Bool.and_eq_true] at hchecks
            obtain ⟨⟨hloc, hmd⟩, hsig⟩ := hchecks
            have hszB : (bookDefs b).size = b.size := size_bookDefs b
            refine ⟨by rw [Array.size_append, hszB]; omega,
              ⟨localList.toArray, rfl⟩, stDone.tbl, hmd, hsig, ?_⟩
            intro i hi hge
            let k := i - b.size
            have hk : k < localList.toArray.size := by
              rw [Array.size_append, hszB] at hi
              omega
            have hik : i = b.size + k := by omega
            have hall := List.all_eq_true.mp hloc k (List.mem_range.mpr hk)
            rw [Array.getElem?_eq_getElem hk] at hall
            dsimp only at hall
            have hget : (bookDefs b ++ localList.toArray)[i]'hi = localList.toArray[k]'hk := by
              rw [Array.getElem_append_right (by rw [hszB]; exact hge)]
              congr 1; rw [hszB]
            rw [hget, hik]
            exact hall
          · cases h

private theorem bookDefs_genesis :
    bookDefs State.Book.genesis = #[tyPlaceholderDef, tyPlaceholderDef, tyPlaceholderDef] := by
  simp [bookDefs, State.Book.genesis]

/-- Every transaction body accepted against `State.Book.genesis` produces a globally well-typed
`Array Def` table (`checkDefs tbl defs = true ∧ checkDef tbl defs mainDef = true`). -/
theorem parseTxBodyBytes_genesis_checkDefs {src : ByteArray}
    {defs : Array Def} {mainDef : Def} {deps : List Nat}
    (h : parseTxBodyBytes State.Book.genesis src = some (defs, mainDef, deps)) :
    ∃ tbl, checkDefs tbl defs = true ∧ checkDef tbl defs mainDef = true := by
  obtain ⟨_, ⟨localDefs, rfl⟩, tbl, hmain, _, hlocals⟩ := parseTxBodyBytes_typed h
  refine ⟨tbl, (checkDefs_iff tbl _).mpr fun i hi => ?_, hmain⟩
  by_cases hlt : i < State.Book.genesis.size
  · have hlt' : i < (bookDefs State.Book.genesis).size := by
      rw [size_bookDefs]; exact hlt
    rw [Array.getElem_append_left hlt']
    have hlt3 : i < 3 := hlt
    have hdef : (bookDefs State.Book.genesis)[i]'hlt' = tyPlaceholderDef := by
      simp only [bookDefs_genesis]
      rcases i with _ | _ | _ | i <;> try omega
      all_goals rfl
    rw [hdef]; rfl
  · exact hlocals i hi (Nat.le_of_not_lt hlt)

theorem loadDefnBytes_appends {b b' : State.Book} {src : ByteArray}
    {numCount fnAdded tyMarks : Nat}
    (h : loadDefnBytes b src = some (b', numCount, fnAdded, tyMarks)) :
    ∃ deps newPoolEntries newEntries,
      b' = b.appendFile (State.bytesUpToZero src).size tyMarks deps newPoolEntries newEntries ∧
      fnAdded = newEntries.length ∧
      b.entries.size ≤ b'.entries.size ∧
      ∃ stTbl,
        (∀ t, shapeForm (bookTyTable b') t = shapeForm stTbl t) ∧
        (∀ i (hi : i < (bookDefs b').size), b.size ≤ i →
          checkDefAt stTbl (bookDefs b') i (bookDefs b')[i] = true) := by
  unfold loadDefnBytes at h
  dsimp only at h
  split at h; · cases h
  cases hp : parseItemsLoop _ _ _ _ _ _ _ _ with
  | none => rw [hp] at h; cases h
  | some res =>
    rcases res with ⟨items, _, stDone⟩
    rw [hp] at h; dsimp only at h
    split at h; · cases h
    cases hres : resolveLocalDefs _ stDone.funs.toList with
    | none => rw [hres] at h; cases h
    | some resolvedList =>
      rw [hres] at h; dsimp only at h
      cases hbe : buildBookEntries resolvedList.toArray items with
      | none => rw [hbe] at h; cases h
      | some newEntries =>
        rw [hbe] at h; dsimp only at h
        split at h
        · rename_i hchecks
          simp only [Bool.and_eq_true] at hchecks
          obtain ⟨hpool, hfns⟩ := hchecks
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _, rfl, rfl⟩ := h
          let sealedPool := sealPoolFrom b.tyPool.size stDone.tbl
          let newPoolEntries := sealedPool.extract b.tyPool.size sealedPool.size
          let book' := b.appendFile (State.bytesUpToZero src).size stDone.typeMarks
            stDone.bookDeps newPoolEntries newEntries
          refine ⟨stDone.bookDeps, newPoolEntries, newEntries, rfl, rfl, ?_, ?_⟩
          · unfold State.Book.appendFile
            split <;> simp
          · cases hempty : newEntries.isEmpty
            · simp only [hempty, Bool.false_or, beq_iff_eq] at hpool
              refine ⟨stDone.tbl, fun t => ?_, fun i hi hge => ?_⟩
              · change shapeForm book'.tyPool t = shapeForm stDone.tbl t
                rw [hpool]
                exact shapeForm_sealPoolFrom b.tyPool.size stDone.tbl t
              · have hlen_gen : ∀ np,
                    (b.appendFile (State.bytesUpToZero src).size stDone.typeMarks stDone.bookDeps
                      np newEntries).entries.size = b.entries.size + newEntries.length := by
                  intro np; unfold State.Book.appendFile; simp [hempty]
                have hi_raw : i < b.entries.size + newEntries.length := by
                  rw [size_bookDefs, hlen_gen] at hi
                  exact hi
                have hk : i - b.size < newEntries.length := by
                  change b.entries.size ≤ i at hge
                  change i - b.entries.size < newEntries.length
                  omega
                have hik : b.size + (i - b.size) = i := by omega
                have hall := List.all_eq_true.mp hfns (i - b.size) (List.mem_range.mpr hk)
                rw [hik, Array.getElem?_eq_getElem hi] at hall
                exact hall
            · refine ⟨bookTyTable book', fun _ => rfl, fun i hi hge => ?_⟩
              exfalso
              have hb_gen : ∀ np,
                  b.appendFile (State.bytesUpToZero src).size stDone.typeMarks stDone.bookDeps
                    np newEntries = b := by
                intro np; unfold State.Book.appendFile; simp [hempty]
              rw [size_bookDefs, hb_gen] at hi
              change b.entries.size ≤ i at hge
              omega
        · cases h

/-! ## §6. Concrete UTF-8 Transfer Source (`mkTransferSource`) & Verified Parsing -/

/-- Closed NanoBend expression synthesizing any ground `Val`. -/
def valToExp : Val → Exp
  | .one => .one
  | .num n => .num n
  | .inj side inner => .inj side (valToExp inner)
  | .tup a b => .tup (valToExp a) (valToExp b)

/-- Lowercase ASCII hex byte (`'0'..'9'` or `'a'..'f'`) for nibble `m < 16`. -/
def hexNibbleByte (m : Nat) : UInt8 :=
  if m < 10 then (m + 48).toUInt8 else (m - 10 + 97).toUInt8

theorem hexNibbleByte_spec (m : Nat) (hm : m < 16) :
    hexVal? (hexNibbleByte m) = some m ∧ hexNibbleByte m ≠ 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  any_goals omega
  all_goals decide

/-- Fixed-width 18-byte `"0x................"` hex representation of a `UInt64`. -/
def u64HexBytes (u : UInt64) : List UInt8 :=
  let n := u.toNat
  [ 48, 120,
    hexNibbleByte ((n / 16 ^ 15) % 16), hexNibbleByte ((n / 16 ^ 14) % 16),
    hexNibbleByte ((n / 16 ^ 13) % 16), hexNibbleByte ((n / 16 ^ 12) % 16),
    hexNibbleByte ((n / 16 ^ 11) % 16), hexNibbleByte ((n / 16 ^ 10) % 16),
    hexNibbleByte ((n / 16 ^ 9) % 16),  hexNibbleByte ((n / 16 ^ 8) % 16),
    hexNibbleByte ((n / 16 ^ 7) % 16),  hexNibbleByte ((n / 16 ^ 6) % 16),
    hexNibbleByte ((n / 16 ^ 5) % 16),  hexNibbleByte ((n / 16 ^ 4) % 16),
    hexNibbleByte ((n / 16 ^ 3) % 16),  hexNibbleByte ((n / 16 ^ 2) % 16),
    hexNibbleByte ((n / 16 ^ 1) % 16),  hexNibbleByte (n % 16) ]

def u64ToHex16 (u : UInt64) : ByteArray :=
  ByteArray.mk (Array.mk (u64HexBytes u))

private theorem u64HexBytes_nonzero (u : UInt64) : ∀ b ∈ u64HexBytes u, b ≠ 0 := by
  have hnz : ∀ x, hexNibbleByte (x % 16) ≠ 0 :=
    fun x => (hexNibbleByte_spec (x % 16) (Nat.mod_lt x (by decide))).2
  intro b hb
  simp only [u64HexBytes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  all_goals exact hnz _

private theorem horner_step (n k : Nat) :
    (n / 16 ^ (k + 1)) * 16 + (n / 16 ^ k) % 16 = n / 16 ^ k := by
  have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := rfl
  rw [hpow, ← Nat.div_div_eq_div_mul]
  omega

private theorem parseNum_u64HexBytes (u : UInt64) (delim : UInt8)
    (hd : hexVal? delim = none) (rest : List UInt8) :
    parseNum (u64HexBytes u ++ delim :: rest) = some (u, delim :: rest) := by
  have hmod : ∀ x, hexVal? (hexNibbleByte (x % 16)) = some (x % 16) :=
    fun x => (hexNibbleByte_spec (x % 16) (Nat.mod_lt x (by decide))).1
  have hskip : skip (u64HexBytes u ++ delim :: rest) = u64HexBytes u ++ delim :: rest := rfl
  unfold parseNum
  rw [hskip]
  simp only [u64HexBytes, List.cons_append, List.nil_append, hmod, scanHexDigits, hd]
  have hlt : u.toNat < 16 ^ 16 := by
    have := u.toNat_lt
    have hsz : UInt64.size = 16 ^ 16 := by decide
    omega
  have htop : (u.toNat / 16 ^ 15) % 16 = u.toNat / 16 ^ 15 := by
    apply Nat.mod_eq_of_lt
    have hp : 16 ^ 16 = 16 ^ 15 * 16 := rfl
    omega
  have hsum : (((((((((((((((u.toNat / 16 ^ 15) % 16 * 16 + (u.toNat / 16 ^ 14) % 16) * 16 +
      (u.toNat / 16 ^ 13) % 16) * 16 + (u.toNat / 16 ^ 12) % 16) * 16 +
      (u.toNat / 16 ^ 11) % 16) * 16 + (u.toNat / 16 ^ 10) % 16) * 16 +
      (u.toNat / 16 ^ 9) % 16) * 16 + (u.toNat / 16 ^ 8) % 16) * 16 +
      (u.toNat / 16 ^ 7) % 16) * 16 + (u.toNat / 16 ^ 6) % 16) * 16 +
      (u.toNat / 16 ^ 5) % 16) * 16 + (u.toNat / 16 ^ 4) % 16) * 16 +
      (u.toNat / 16 ^ 3) % 16) * 16 + (u.toNat / 16 ^ 2) % 16) * 16 +
      (u.toNat / 16 ^ 1) % 16) * 16 + u.toNat % 16 = u.toNat := by
    rw [htop,
        horner_step u.toNat 14, horner_step u.toNat 13, horner_step u.toNat 12,
        horner_step u.toNat 11, horner_step u.toNat 10, horner_step u.toNat 9,
        horner_step u.toNat 8,  horner_step u.toNat 7,  horner_step u.toNat 6,
        horner_step u.toNat 5,  horner_step u.toNat 4,  horner_step u.toNat 3,
        horner_step u.toNat 2,  horner_step u.toNat 1]
    simp only [Nat.pow_one]
    omega
  rw [hsum]
  simp [u.toNat_lt]

/-- Prefix `"S=⊤|⊤;main:S&@0&U64&U64&@1→S&@1|@2&S=λ!λ{-:λ-u.λ-r.+(++-(("` (`68` UTF-8 bytes). -/
private def transferPrefixBytes : List UInt8 :=
  [83, 61, 226, 138, 164, 124, 226, 138, 164, 59, 109, 97, 105, 110, 58, 83, 38, 64, 48, 38,
   85, 54, 52, 38, 85, 54, 52, 38, 64, 49, 226, 134, 146, 83, 38, 64, 49, 124, 64, 50, 38, 83,
   61, 206, 187, 33, 206, 187, 123, 45, 58, 206, 187, 45, 117, 46, 206, 187, 45, 114, 46, 43,
   40, 43, 43, 45, 40, 40]

/-- Suffix `",-$),+$);+:λ-u.λ-r.-(+$,-$);};"` (`32` UTF-8 bytes). -/
private def transferSuffixBytes : List UInt8 :=
  [44, 45, 36, 41, 44, 43, 36, 41, 59, 43, 58, 206, 187, 45, 117, 46, 206, 187, 45, 114, 46,
   45, 40, 43, 36, 44, 45, 36, 41, 59, 125, 59]

theorem transferPrefixBytes_utf8 :
    transferPrefixBytes =
      "S=⊤|⊤;main:S&@0&U64&U64&@1→S&@1|@2&S=λ!λ{-:λ-u.λ-r.+(++-((".toUTF8.data.toList := by
  decide

theorem transferSuffixBytes_utf8 :
    transferSuffixBytes = ",-$),+$);+:λ-u.λ-r.-(+$,-$);};".toUTF8.data.toList := by
  decide

private def transferTailBytes (l0 l1 l2 l3 sendAmt : UInt64) : List UInt8 :=
  u64HexBytes l0 ++ [44] ++
    u64HexBytes l1 ++ [44] ++
    u64HexBytes l2 ++ [44] ++
    u64HexBytes l3 ++ [41, 44] ++
    u64HexBytes sendAmt ++ transferSuffixBytes

private def transferSourceByteList (recipient : Hash) (sendAmt : UInt64) : List UInt8 :=
  transferPrefixBytes ++
    transferTailBytes
      (recipient.limb ⟨0, by decide⟩)
      (recipient.limb ⟨1, by decide⟩)
      (recipient.limb ⟨2, by decide⟩)
      (recipient.limb ⟨3, by decide⟩)
      sendAmt

/-- Synthesize the concrete 195-byte UTF-8 NanoBend transaction body source executing a standard
2-step coin transfer of `sendAmt` to `recipient` (`-$` -> `Send(recipient, sendAmt, [])`;
`+$` -> `Done(+$, [])`). -/
def mkTransferSource (recipient : Hash) (sendAmt : UInt64) : ByteArray :=
  ByteArray.mk (Array.mk (transferSourceByteList recipient sendAmt))

private theorem length_u64HexBytes (u : UInt64) : (u64HexBytes u).length = 18 := rfl
private theorem length_transferPrefixBytes : transferPrefixBytes.length = 68 := rfl
private theorem length_transferSuffixBytes : transferSuffixBytes.length = 32 := rfl

@[simp] theorem mkTransferSource_size (recipient : Hash) (sendAmt : UInt64) :
    (mkTransferSource recipient sendAmt).size = 195 := by
  change (transferSourceByteList recipient sendAmt).length = 195
  unfold transferSourceByteList transferTailBytes
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_transferPrefixBytes, length_transferSuffixBytes, length_u64HexBytes]

private theorem bytesUpToZero_go_eq_self (b : ByteArray)
    (hnz : ∀ x ∈ b.data.toList, x ≠ 0) :
    ∀ (rem i : Nat) (acc : ByteArray),
      b.size - i ≤ rem →
      i ≤ b.size →
      acc.data.toList ++ b.data.toList.drop i = b.data.toList →
      State.bytesUpToZero.go b i acc = b
  | 0, i, acc, hrem, hle, hinv => by
    have hi : i = b.size := by omega
    subst hi
    unfold State.bytesUpToZero.go
    have hnlt : ¬ (b.size < b.size) := Nat.lt_irrefl _
    rw [dite_eq_right_of_eq_false (eq_false hnlt)]
    have hdrop : b.data.toList.drop b.size = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
    rw [hdrop, List.append_nil] at hinv
    exact ByteArray.ext_iff.mpr (Array.ext' hinv)
  | rem + 1, i, acc, hrem, hle, hinv => by
    unfold State.bytesUpToZero.go
    by_cases hlt : i < b.size
    · rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have hbi_mem : b[i] ∈ b.data.toList := by
        have hlt' : i < b.data.toList.length := hlt
        exact List.getElem_mem hlt'
      have hne0 : (b[i] == 0) = false := beq_eq_false_iff_ne.mpr (hnz b[i] hbi_mem)
      dsimp only
      rw [hne0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply bytesUpToZero_go_eq_self b hnz rem (i + 1) (acc.push b[i]) (by omega) (by omega)
      have hpush : (acc.push b[i]).data.toList = acc.data.toList ++ [b[i]] := by
        simp [ByteArray.data_push]
      have hcons : b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hpush, List.append_assoc, List.singleton_append, ← hcons]
      exact hinv
    · rw [dite_eq_right_of_eq_false (eq_false hlt)]
      have hi : i = b.size := by omega
      subst hi
      have hdrop : b.data.toList.drop b.size = [] := List.drop_eq_nil_of_le (Nat.le_refl _)
      rw [hdrop, List.append_nil] at hinv
      exact ByteArray.ext_iff.mpr (Array.ext' hinv)

theorem bytesUpToZero_mkTransferSource (recipient : Hash) (sendAmt : UInt64) :
    State.bytesUpToZero (mkTransferSource recipient sendAmt) =
      mkTransferSource recipient sendAmt := by
  unfold State.bytesUpToZero
  apply bytesUpToZero_go_eq_self _ _ 195 0 ByteArray.empty
    (by simp [mkTransferSource_size]) (Nat.zero_le _) rfl
  intro x hx
  change x ∈ transferSourceByteList recipient sendAmt at hx
  unfold transferSourceByteList transferTailBytes at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hpfx : ∀ y ∈ transferPrefixBytes, y ≠ 0 := by decide
  have hsfx : ∀ y ∈ transferSuffixBytes, y ≠ 0 := by decide
  rcases hx with hx | (((((((((hx | rfl) | hx) | rfl) | hx) | rfl) | hx) | hpar) | hx) | hx)
  · exact hpfx x hx
  · exact u64HexBytes_nonzero _ x hx
  · decide
  · exact u64HexBytes_nonzero _ x hx
  · decide
  · exact u64HexBytes_nonzero _ x hx
  · decide
  · exact u64HexBytes_nonzero _ x hx
  · rcases hpar with rfl | rfl <;> decide
  · exact u64HexBytes_nonzero _ x hx
  · exact hsfx x hx

/-- Concrete NanoBend `Fn` body for a 2-step transfer (`-$` -> `Exec(Send(recipient, sendAmt, []), +$)`;
`+$` -> `Done(+$, [])`). -/
def transferMainFn (recipient : Hash) (sendAmt : UInt64) : Fn :=
  .get (
    .mat
      (some (.lam .never (.lam .never (.body
        (.inj true (.tup (valToExp (Ledger.encodeActn (.send recipient sendAmt [])))
                         (valToExp (.inj true .one))))))))
      (some (.lam .never (.lam .never (.body
        (.inj false (.tup (valToExp (.inj true .one))
                          (valToExp (.inj false .one))))))))
  )

/-- Concrete `Def` produced by `parseTxBodyBytes b (mkTransferSource recipient sendAmt)`
(`statSlot = b.size` is the file-local type table index of `S = ⊤ | ⊤`). -/
def transferParsedDef (statSlot : Nat) (recipient : Hash) (sendAmt : UInt64) : Def where
  arg  := some (.and (.ref statSlot)
            (.and (.ref State.bookIdxHash) (.and .u64 (.and .u64 (.ref State.bookIdxData)))))
  ret  := .sum (.and (.ref statSlot) (.ref State.bookIdxData))
            (.and (.ref State.bookIdxActn) (.ref statSlot))
  tree := transferMainFn recipient sendAmt

private theorem parseBookRef_singleDigit (d c : UInt8) (rest : List UInt8) (limit : Nat)
    (hd : isAsciiDigit d = true) (hc : isAsciiDigit c = false) (hlt : d.toNat - 48 < limit) :
    parseBookRef (d :: c :: rest) limit = some (d.toNat - 48, c :: rest) := by
  simp [parseBookRef, hd, scanDecDigits, hc, hlt]

private theorem parseExp_hexAt (fuel : Nat) (bookDescs : Array BookEntryDesc)
    (vars : List String) (st : ParseState) (u : UInt64) (delim : UInt8)
    (hd : hexVal? delim = none) (rest : List UInt8) :
    parseExp (fuel + 1) bookDescs vars st (u64HexBytes u ++ delim :: rest) =
      some (.num u, st, delim :: rest) := by
  have hcons : ∃ t, u64HexBytes u ++ delim :: rest = 48 :: 120 :: t := ⟨_, rfl⟩
  rcases hcons with ⟨t, ht⟩
  rw [ht, parseExp]
  have hsk : skip (48 :: 120 :: t) = 48 :: 120 :: t := rfl
  rw [hsk]
  dsimp only [cond, isAsciiDigit]
  rw [← ht]
  change (do let (n, s1) ← parseNum (u64HexBytes u ++ delim :: rest); some (RawExp.num n, st, s1)) =
    some (.num u, st, delim :: rest)
  rw [parseNum_u64HexBytes u delim hd rest]
  rfl

private def rawTransferMainFnLimbs (l0 l1 l2 l3 sendAmt : UInt64) : RawFn :=
  .get (
    .mat
      (some (.lam .never (.lam .never (.body
        (.inj true (.tup
          (.inj true (.inj true (.inj false
            (.tup (.tup (.num l0) (.tup (.num l1) (.tup (.num l2) (.num l3))))
                  (.tup (.num sendAmt) (.inj false .one))))))
          (.inj true .one)))))))
      (some (.lam .never (.lam .never (.body
        (.inj false (.tup (.inj true .one) (.inj false .one)))))))
  )

-- Deterministic 1-step `rfl` & `@ref` reduction lemmas for `mkTransferSource`:
private theorem takeBytes_44_41 (r : List UInt8) : takeBytes (44 :: r) [41] = none := rfl
private theorem takeBytes_44_44 (r : List UInt8) : takeBytes (44 :: r) [44] = some r := rfl
private theorem takeBytes_124_124 (r : List UInt8) : takeBytes (124 :: r) [124] = some r := rfl
private theorem takeBytes_226_124 (r : List UInt8) : takeBytes (226 :: r) [124] = none := rfl
private theorem takeBytes_61_124 (r : List UInt8) : takeBytes (61 :: r) [124] = none := rfl

private theorem parseTypeAtom_bookRef (fuel : Nat) {b : State.Book}
    (st : ParseState) (d c : UInt8) (rest : List UInt8) (idx : Nat)
    (hd : isAsciiDigit d = true) (hc : isAsciiDigit c = false)
    (href : idx = d.toNat - 48) (hlt : idx < b.entries.size)
    (hdesc : (bookDescsOf b)[idx]? = some { ty? := some (.ref idx), fnConst? := none }) :
    parseTypeAtom (fuel + 1) (bookDescsOf b) st (64 :: d :: c :: rest) =
      some (.ref idx, st, c :: rest) := by
  subst href
  rw [parseTypeAtom]
  change (do
    let (idx, s2) ← parseBookRef (d :: c :: rest) (bookDescsOf b).size
    let desc ← (bookDescsOf b)[idx]?
    let ty ← desc.ty?
    some (ty, st, s2)) = _
  rw [parseBookRef_singleDigit d c rest _ hd hc (by simp [hlt])]
  dsimp only [bind, Option.bind]
  rw [hdesc]

private theorem parseTypeAnd_bookRef_and (fuel : Nat) {b : State.Book}
    (st : ParseState) (d : UInt8) (rest : List UInt8) (idx : Nat)
    (hd : isAsciiDigit d = true) (href : idx = d.toNat - 48) (hlt : idx < b.entries.size)
    (hdesc : (bookDescsOf b)[idx]? = some { ty? := some (.ref idx), fnConst? := none }) :
    parseTypeAnd (fuel + 2) (bookDescsOf b) st (64 :: d :: 38 :: rest) =
      (do
        let (rhs, st3, s3) ←
          parseTypeAnd (fuel + 1) (bookDescsOf b) { st with typeMarks := st.typeMarks + 1 } rest
        some (.and (.ref idx) rhs, st3, s3)) := by
  rw [parseTypeAnd, parseTypeAtom_bookRef fuel st d 38 rest idx hd rfl href hlt hdesc]
  rfl

private theorem parseTypeAnd_bookRef_226 (fuel : Nat) {b : State.Book}
    (st : ParseState) (d : UInt8) (rest : List UInt8) (idx : Nat)
    (hd : isAsciiDigit d = true) (href : idx = d.toNat - 48) (hlt : idx < b.entries.size)
    (hdesc : (bookDescsOf b)[idx]? = some { ty? := some (.ref idx), fnConst? := none }) :
    parseTypeAnd (fuel + 2) (bookDescsOf b) st (64 :: d :: 226 :: rest) =
      some (.ref idx, st, 226 :: rest) := by
  rw [parseTypeAnd, parseTypeAtom_bookRef fuel st d 226 rest idx hd rfl href hlt hdesc]
  rfl

private theorem parseTypeAnd_bookRef_124 (fuel : Nat) {b : State.Book}
    (st : ParseState) (d : UInt8) (rest : List UInt8) (idx : Nat)
    (hd : isAsciiDigit d = true) (href : idx = d.toNat - 48) (hlt : idx < b.entries.size)
    (hdesc : (bookDescsOf b)[idx]? = some { ty? := some (.ref idx), fnConst? := none }) :
    parseTypeAnd (fuel + 2) (bookDescsOf b) st (64 :: d :: 124 :: rest) =
      some (.ref idx, st, 124 :: rest) := by
  rw [parseTypeAnd, parseTypeAtom_bookRef fuel st d 124 rest idx hd rfl href hlt hdesc]
  rfl

private theorem parseTypeAnd_S_and (f : Nat) (bd : Array BookEntryDesc) (tbl : TyTable)
    (tm : Nat) (tyS : Ty) (funs : Array LocalFunSlot) (deps : List Nat) (r : List UInt8) :
    parseTypeAnd (f + 2) bd
      { tbl := tbl, typeMarks := tm, aliases := [("S", tyS)], funs := funs, bookDeps := deps }
      (83 :: 38 :: r) =
      (do
        let (rhs, st3, s3) ← parseTypeAnd (f + 1) bd
          { tbl := tbl, typeMarks := tm + 1, aliases := [("S", tyS)], funs := funs, bookDeps := deps } r
        some (.and tyS rhs, st3, s3)) := rfl

private theorem parseTypeAnd_S_61 (f : Nat) (bd : Array BookEntryDesc) (tbl : TyTable)
    (tm : Nat) (tyS : Ty) (funs : Array LocalFunSlot) (deps : List Nat) (r : List UInt8) :
    parseTypeAnd (f + 2) bd
      { tbl := tbl, typeMarks := tm, aliases := [("S", tyS)], funs := funs, bookDeps := deps }
      (83 :: 61 :: r) =
      some (tyS, { tbl := tbl, typeMarks := tm, aliases := [("S", tyS)], funs := funs, bookDeps := deps },
            61 :: r) := rfl

private theorem parseTypeAnd_U64_and (f : Nat) (bd : Array BookEntryDesc) (tbl : TyTable)
    (tm : Nat) (tyS : Ty) (funs : Array LocalFunSlot) (deps : List Nat) (r : List UInt8) :
    parseTypeAnd (f + 2) bd
      { tbl := tbl, typeMarks := tm, aliases := [("S", tyS)], funs := funs, bookDeps := deps }
      (85 :: 54 :: 52 :: 38 :: r) =
      (do
        let (rhs, st3, s3) ← parseTypeAnd (f + 1) bd
          { tbl := tbl, typeMarks := tm + 1, aliases := [("S", tyS)], funs := funs, bookDeps := deps } r
        some (.and .u64 rhs, st3, s3)) := rfl

private theorem parseExpTup_hexComma (fuel : Nat) (bd : Array BookEntryDesc)
    (vars : List String) (st : ParseState) (u : UInt64) (rest : List UInt8) :
    parseExpTup (fuel + 2) bd vars st (u64HexBytes u ++ 44 :: rest) =
      (do
        let (b, st2, s3) ← parseExpTup (fuel + 1) bd vars st rest
        some (.tup (.num u) b, st2, s3)) := by
  have hc : ∃ t, u64HexBytes u ++ 44 :: rest = 48 :: t := ⟨_, rfl⟩
  rcases hc with ⟨t, ht⟩
  rw [ht, parseExpTup, ← ht, parseExp_hexAt fuel bd vars st u 44 rfl rest]
  rfl

private theorem parseExpTup_hexClose (fuel : Nat) (bd : Array BookEntryDesc)
    (vars : List String) (st : ParseState) (u : UInt64) (rest : List UInt8) :
    parseExpTup (fuel + 2) bd vars st (u64HexBytes u ++ 41 :: rest) =
      some (.num u, st, rest) := by
  have hc : ∃ t, u64HexBytes u ++ 41 :: rest = 48 :: t := ⟨_, rfl⟩
  rcases hc with ⟨t, ht⟩
  rw [ht, parseExpTup, ← ht, parseExp_hexAt fuel bd vars st u 41 rfl rest]
  rfl

private theorem parseTree_get (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseTree (f + 1) bd vs st (206 :: 187 :: 33 :: r) =
      (do let (body, st1, s2) ← parseTree f bd vs st r; some (.get body, st1, s2)) := rfl

private theorem parseTree_mat (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseTree (f + 1) bd vs st (206 :: 187 :: 123 :: r) =
      (do
        let (neg?, st1, s2) ← parseArm f bd vs st r [45, 58]
        let (pos?, st2, s3) ← parseArm f bd vs st1 s2 [43, 58]
        let s4 ← takeBytes s3 [125]
        bif neg?.isNone && pos?.isNone then none else some (.mat neg? pos?, st2, s4)) := rfl

private theorem parseArm_neg (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseArm (f + 1) bd vs st (45 :: 58 :: r) [45, 58] =
      (do
        let (body, st1, s2) ← parseTree f bd vs st r
        if let some s3 := takeBytes s2 [59] then
          some (some body, st1, s3)
        else
          match skip s2 with
          | 125 :: rest => some (some body, st1, 125 :: rest)
          | _ => none) := rfl

private theorem parseTree_lamNever_u (f : Nat) (bd : Array BookEntryDesc)
    (st : ParseState) (r : List UInt8) :
    parseTree (f + 1) bd [] st (206 :: 187 :: 45 :: 117 :: 46 :: r) =
      (do let (body, st1, s4) ← parseTree f bd ["u"] st r; some (.lam .never body, st1, s4)) := rfl

private theorem parseTree_lamNever_r (f : Nat) (bd : Array BookEntryDesc)
    (st : ParseState) (r : List UInt8) :
    parseTree (f + 1) bd ["u"] st (206 :: 187 :: 45 :: 114 :: 46 :: r) =
      (do let (body, st1, s4) ← parseTree f bd ["r", "u"] st r; some (.lam .never body, st1, s4)) := rfl

private theorem parseTree_bodyPos (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseTree (f + 1) bd vs st (43 :: r) =
      (do let (e, st1, s1) ← parseExp f bd vs st (43 :: r); some (.body e, st1, s1)) := rfl

private theorem parseExp_pos (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseExp (f + 1) bd vs st (43 :: r) =
      (do let (sub, st1, s1) ← parseExp f bd vs st r; some (.inj true sub, st1, s1)) := rfl

private theorem parseExp_neg (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseExp (f + 1) bd vs st (45 :: r) =
      (do let (sub, st1, s1) ← parseExp f bd vs st r; some (.inj false sub, st1, s1)) := rfl

private theorem parseExp_paren (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (r : List UInt8) :
    parseExp (f + 1) bd vs st (40 :: r) = parseExpTup f bd vs st r := rfl

private theorem parseExpTup_open (f : Nat) (bd : Array BookEntryDesc) (vs : List String)
    (st : ParseState) (b0 : UInt8) (r : List UInt8) :
    parseExpTup (f + 1) bd vs st (b0 :: r) =
      (do
        let (a, st1, s1) ← parseExp f bd vs st (b0 :: r)
        if let some s2 := takeBytes s1 [41] then
          some (a, st1, s2)
        else do
          let s2 ← takeBytes s1 [44]
          let (b, st2, s3) ← parseExpTup f bd vs st1 s2
          some (.tup a b, st2, s3)) := rfl

private theorem parseTransferTree_aux (bd : Array BookEntryDesc) (st : ParseState)
    (l0 l1 l2 l3 sendAmt : UInt64) :
    parseTree 812 bd [] st
      (206 :: 187 :: 33 :: 206 :: 187 :: 123 :: 45 :: 58 :: 206 :: 187 :: 45 :: 117 :: 46 ::
        206 :: 187 :: 45 :: 114 :: 46 :: 43 :: 40 :: 43 :: 43 :: 45 :: 40 :: 40 ::
        transferTailBytes l0 l1 l2 l3 sendAmt) =
    some (rawTransferMainFnLimbs l0 l1 l2 l3 sendAmt, st, [59]) := by
  unfold transferTailBytes transferSuffixBytes
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [parseTree_get, parseTree_mat, parseArm_neg, parseTree_lamNever_u, parseTree_lamNever_r,
      parseTree_bodyPos, parseExp_pos, parseExp_paren, parseExpTup_open,
      parseExp_pos, parseExp_pos, parseExp_neg, parseExp_paren, parseExpTup_open, parseExp_paren,
      parseExpTup_hexComma, parseExpTup_hexComma, parseExpTup_hexComma, parseExpTup_hexClose]
  dsimp only [bind, Option.bind]
  rw [takeBytes_44_41, takeBytes_44_44]
  dsimp only [bind, Option.bind]
  rw [parseExpTup_hexComma]
  rfl

private theorem parseItemsLoop_S (f : Nat) (bd : Array BookEntryDesc) (tbl : TyTable) (r : List UInt8) :
    parseItemsLoop (f + 1) 812 false bd [] none
      { tbl := tbl, typeMarks := 0, aliases := [], funs := #[], bookDeps := [] }
      (83 :: 61 :: 226 :: 138 :: 164 :: 124 :: 226 :: 138 :: 164 :: 59 :: r) =
    parseItemsLoop f 812 false bd [.tyAlias "S" tbl.size (.sum .top .top)] none
      { tbl := tbl.push (.localDef (.sum .top .top)),
        typeMarks := 3,
        aliases := [("S", .ref tbl.size)],
        funs := #[],
        bookDeps := [] } r := rfl

private theorem parseItemsLoop_mainHdr (f : Nat) (bd : Array BookEntryDesc) (tbl : TyTable)
    (slotS : Nat) (r : List UInt8) :
    parseItemsLoop (f + 1) 812 false bd [.tyAlias "S" slotS (.sum .top .top)] none
      { tbl := tbl, typeMarks := 3, aliases := [("S", .ref slotS)], funs := #[], bookDeps := [] }
      (109 :: 97 :: 105 :: 110 :: 58 :: 83 :: r) =
    (let st0 : ParseState :=
       { tbl := tbl, typeMarks := 3, aliases := [("S", .ref slotS)],
         funs := #[{ name := "main", defined := false, arg := none, ret := .bot, tree := .body .one, stmtIdx := 0 }],
         bookDeps := [] }
     do
       let (t1, st1, s3) ← parseType 812 bd st0 (83 :: r)
       let (arg?, retTy, st2, s4) ←
         match takeBytes s3 tokArrow with
         | some sArr => do
           let (t2, stR, sR) ← parseType 812 bd st1 sArr
           some (some t1, t2, stR, sR)
         | none =>
           some (none, t1, st1, s3)
       let s5 ← takeBytes s4 [61]
       let (tree, st3, s6) ← parseTree 812 bd [] st2 s5
       let s7 ← takeBytes s6 [59]
       let funs' := st3.funs.modify 0 fun slot => { slot with
         defined := true, arg := arg?, ret := retTy, tree := tree, stmtIdx := 1
       }
       let st4 : ParseState := { st3 with tbl := st3.tbl, funs := funs' }
       parseItemsLoop f 812 false bd
         [.funDef "main" 0, .tyAlias "S" slotS (.sum .top .top)] (some 0) st4 s7) := rfl

private theorem parseItemsLoop_nil (f sub : Nat) (align : Bool) (bd : Array BookEntryDesc)
    (acc : List TopItem) (lf : Option Nat) (st : ParseState) :
    parseItemsLoop (f + 1) sub align bd acc lf st [] = some (acc.reverse, lf, st) := rfl

private theorem parseTransferBytes_aux {b : State.Book} (hb : b.HasGenesis)
    (l0 l1 l2 l3 sendAmt : UInt64) :
    parseItemsLoop 199 812 false (bookDescsOf b) [] none
      { tbl := bookTyTable b, typeMarks := 0, aliases := [], funs := #[], bookDeps := [] }
      (transferPrefixBytes ++ transferTailBytes l0 l1 l2 l3 sendAmt) =
    some ([.tyAlias "S" b.tyPool.size (.sum .top .top), .funDef "main" 0],
          some 0,
          { tbl := (bookTyTable b).push (.localDef (.sum .top .top))
            typeMarks := 10
            aliases := [("S", .ref b.tyPool.size)]
            funs := #[{ name := "main"
                        defined := true
                        arg := some (.and (.ref b.tyPool.size)
                          (.and (.ref State.bookIdxHash) (.and .u64 (.and .u64 (.ref State.bookIdxData)))))
                        ret := .sum (.and (.ref b.tyPool.size) (.ref State.bookIdxData))
                          (.and (.ref State.bookIdxActn) (.ref b.tyPool.size))
                        tree := rawTransferMainFnLimbs l0 l1 l2 l3 sendAmt
                        stmtIdx := 1 }]
            bookDeps := [] }) := by
  have hsz3 : 3 ≤ b.entries.size := hb.size_ge_three
  obtain ⟨hd0, hd1, hd2⟩ := bookDescsOf_hasGenesis hb
  unfold transferPrefixBytes
  dsimp only [List.cons_append, List.nil_append]
  -- Item 1 (`S=⊤|⊤;`):
  rw [parseItemsLoop_S, size_bookTyTable]
  -- Item 2 (`main:`):
  rw [parseItemsLoop_mainHdr]
  dsimp only
  -- Parse `argTy` (`S&@0&U64&U64&@1`):
  rw [parseType, parseTypeAnd_S_and]
  dsimp only [bind, Option.bind]
  rw [parseTypeAnd_bookRef_and _ _ 48 _ 0 rfl rfl (by omega) hd0]
  dsimp only [bind, Option.bind]
  rw [parseTypeAnd_U64_and]
  dsimp only [bind, Option.bind]
  rw [parseTypeAnd_U64_and]
  dsimp only [bind, Option.bind]
  rw [parseTypeAnd_bookRef_226 _ _ 49 _ 1 rfl rfl (by omega) hd1]
  dsimp only [bind, Option.bind]
  rw [takeBytes_226_124]
  dsimp only [bind, Option.bind]
  have hArr : ∀ r, takeBytes (226 :: 134 :: 146 :: r) tokArrow = some r := fun _ => rfl
  rw [hArr]
  dsimp only [bind, Option.bind]
  -- Parse `retTy` (`S&@1|@2&S`):
  rw [parseType, parseTypeAnd_S_and]
  dsimp only [bind, Option.bind]
  rw [parseTypeAnd_bookRef_124 _ _ 49 _ 1 rfl rfl (by omega) hd1]
  dsimp only [bind, Option.bind]
  rw [takeBytes_124_124]
  dsimp only
  rw [parseType, parseTypeAnd_bookRef_and _ _ 50 _ 2 rfl rfl (by omega) hd2]
  dsimp only [bind, Option.bind]
  rw [parseTypeAnd_S_61]
  dsimp only [bind, Option.bind]
  rw [takeBytes_61_124]
  dsimp only [bind, Option.bind]
  have hEq : ∀ r, takeBytes (61 :: r) [61] = some r := fun _ => rfl
  rw [hEq]
  dsimp only [bind, Option.bind]
  -- Parse `tree` (`λ!λ{-:...;+:...}`):
  rw [parseTransferTree_aux]
  dsimp only [bind, Option.bind]
  have hSemi : takeBytes [59] [59] = some [] := rfl
  rw [hSemi]
  dsimp only [bind, Option.bind]
  rw [parseItemsLoop_nil]
  rfl

/-- **Main Verified Frontend Theorem (`parseTxBodyBytes_mkTransferSource`)**:
For *every* `b : State.Book` containing the three Genesis types `@0 Hash`, `@1 Data`, `@2 Actn`
(`b.HasGenesis`), *every* 32-byte `recipient : Hash`, and *every* `sendAmt : UInt64`,
`parseTxBodyBytes b (mkTransferSource recipient sendAmt)` lexes, parses, resolves, bidirectionally
typechecks, path-linearity checks, and `main`-signature checks to `transferParsedDef b.tyPool.size`
with empty Book code dependencies `[]`! -/
theorem parseTxBodyBytes_mkTransferSource {b : State.Book} (hb : b.HasGenesis)
    (recipient : Hash) (sendAmt : UInt64) :
    parseTxBodyBytes b (mkTransferSource recipient sendAmt) =
      some (bookDefs b ++ #[transferParsedDef b.tyPool.size recipient sendAmt],
            transferParsedDef b.tyPool.size recipient sendAmt,
            []) := by
  have hsz3 : 3 ≤ b.entries.size := hb.size_ge_three
  have htsz3 : 3 ≤ b.tyPool.size := hb.tyPool_size_ge_three
  obtain ⟨ht0, ht1, ht2⟩ := bookTyTable_hasGenesis hb
  unfold parseTxBodyBytes
  dsimp only
  rw [bytesUpToZero_mkTransferSource, mkTransferSource_size]
  have hnlt_max : ¬ (195 > Ledger.txBodyMax) := by decide
  simp only [hnlt_max, ↓reduceIte]
  have hdata : (mkTransferSource recipient sendAmt).data.toList =
      transferSourceByteList recipient sendAmt := rfl
  rw [hdata]
  let tblFinal : TyTable := (bookTyTable b).push (.localDef (.sum .top .top))
  have htbl0 : tblFinal[0]? = some (.bookDef 0 State.genesisHashTy) := by
    rw [Array.getElem?_push, ite_eq_right_iff.mpr (fun h => absurd h (by simp; omega))]
    exact ht0
  have htbl1 : tblFinal[1]? = some (.bookDef 1 State.genesisDataTy) := by
    rw [Array.getElem?_push, ite_eq_right_iff.mpr (fun h => absurd h (by simp; omega))]
    exact ht1
  have htbl2 : tblFinal[2]? = some (.bookDef 2 State.genesisActnTy) := by
    rw [Array.getElem?_push, ite_eq_right_iff.mpr (fun h => absurd h (by simp; omega))]
    exact ht2
  have htblS : tblFinal[b.tyPool.size]? = some (.localDef (.sum .top .top)) := by
    have hszT : (bookTyTable b).size = b.tyPool.size := size_bookTyTable b
    rw [← hszT, Array.getElem?_push_size]
  have hparse := parseTransferBytes_aux hb
    (recipient.limb ⟨0, by decide⟩)
    (recipient.limb ⟨1, by decide⟩)
    (recipient.limb ⟨2, by decide⟩)
    (recipient.limb ⟨3, by decide⟩)
    sendAmt
  change (match parseItemsLoop 199 812 false (bookDescsOf b) [] none _
      (transferSourceByteList recipient sendAmt) with
    | none => none
    | some (_, none, _) => none
    | some (_, some lastFid, stDone) => _) = _
  unfold transferSourceByteList
  rw [hparse]
  have hresFn : ∀ rt, resolveFn rt (rawTransferMainFnLimbs
      (recipient.limb ⟨0, by decide⟩)
      (recipient.limb ⟨1, by decide⟩)
      (recipient.limb ⟨2, by decide⟩)
      (recipient.limb ⟨3, by decide⟩)
      sendAmt) = some (transferMainFn recipient sendAmt) := fun _ => rfl
  dsimp only [List.all, LocalFunSlot.defined, Bool.and_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, resolveLocalDefs, bind, Option.bind]
  rw [hresFn]
  dsimp only [bind, Option.bind]
  -- Now discharge `checkDefAt`, `checkDef`, and `checkTxBodyMainSig` under `tblFinal`!
  have hsS : shapeForm tblFinal (.ref b.tyPool.size) = some (.sum .top .top) := by
    rw [shapeForm_ref tblFinal htblS]; rfl
  have hs0 : shapeForm tblFinal (.ref State.bookIdxHash) =
      some (.and .u64 (.and .u64 (.and .u64 .u64))) := by
    rw [shapeForm_ref tblFinal htbl0]; rfl
  have hs1 : shapeForm tblFinal (.ref State.bookIdxData) =
      some (.sum .top (.and .u64 (.ref State.bookIdxData))) := by
    rw [shapeForm_ref tblFinal htbl1]; rfl
  have hs2 : shapeForm tblFinal (.ref State.bookIdxActn) = some State.genesisActnTy := by
    rw [shapeForm_ref tblFinal htbl2]; rfl
  let mainD := transferParsedDef b.tyPool.size recipient sendAmt
  let fullD := bookDefs b ++ #[mainD]
  have hchkAt : checkDefAt tblFinal fullD (b.size + 0) mainD = true := by
    simp [mainD, fullD, checkDefAt, transferParsedDef, transferMainFn, valToExp,
      Ledger.encodeActn, State.hashToVal, State.dataToVal, State.genesisActnTy,
      checkFn, checkExp, checkLinear, checkLinearAux, countVar, Use.allows, hsS, hs0, hs1, hs2]
  have hchkDef : checkDef tblFinal fullD mainD = true := hchkAt
  have hchkSig : checkTxBodyMainSig tblFinal mainD = true := by
    simp [mainD, checkTxBodyMainSig, transferParsedDef, hsS]
  have hr1 : List.range (#[mainD].size) = [0] := rfl
  have hm0 : (#[mainD])[0]? = some mainD := rfl
  change (match (#[mainD])[0]? with
    | none => none
    | some mainDef =>
      let localsTyped := (List.range (#[mainD]).size).all fun i =>
        match (#[mainD])[i]? with
        | some d => checkDefAt tblFinal fullD (b.size + i) d
        | none => true
      if localsTyped && checkDef tblFinal fullD mainDef && checkTxBodyMainSig tblFinal mainDef then
        some (fullD, mainDef, [])
      else none) = some (fullD, mainD, [])
  rw [hm0]
  dsimp only
  rw [hr1]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hm0, hchkAt, hchkDef, hchkSig, ↓reduceIte]

/-! ### Regression Sanity Checks (`P0-1`, `P0-2`, `P0-4`) -/

/-- `P0-4` regression: nested unguarded `μ X. (μ Y. X) | ⊤` and `μ X. ⊤ | (μ Y. X)` are rejected
by the NanoBend type parser (matching `parser.rs` `"a fixed point of nothing"` and `clang/nanobend.c`). -/
theorem nested_unguarded_mu_rejected :
    (parseItemsLoop 64 256 true (bookDescsOf State.Book.genesis) [] none
      { tbl := bookTyTable State.Book.genesis, typeMarks := 0, aliases := [], funs := #[], bookDeps := [] }
      "T = μ X. (μ Y. X) | ⊤;\nf : T → T = λx. x;\n".toUTF8.data.toList).isNone = true ∧
    (parseItemsLoop 64 256 true (bookDescsOf State.Book.genesis) [] none
      { tbl := bookTyTable State.Book.genesis, typeMarks := 0, aliases := [], funs := #[], bookDeps := [] }
      "T = μ X. ⊤ | (μ Y. X);\nf : T → T = λx. x;\n".toUTF8.data.toList).isNone = true := by
  decide

/-- `P0-1` & `P0-2` regression: `S = ⊤ | ⊤; T = S;` and `H = @0;` in `alignBookSlots = true` mode
reuse the target `TypeId` (`.ref 0` for `H`, shared `.ref 3` for `S` and `T`) and `L = μ X. ...`
reuses its `μ` slot without corrupting `tyPool` indices. -/
theorem defn_mu_and_alias_sharing_slots :
    (match parseItemsLoop 128 512 true (bookDescsOf State.Book.genesis) [] none
        { tbl := bookTyTable State.Book.genesis, typeMarks := 0, aliases := [], funs := #[], bookDeps := [] }
        [76, 61, 206, 188, 88, 46, 226, 138, 164, 124, 85, 54, 52, 38, 88, 59,
         72, 61, 64, 48, 59,
         83, 61, 226, 138, 164, 124, 226, 138, 164, 59,
         84, 61, 83, 59] with
     | some ([.tyAlias _ sL (.ref rL), .tyAlias _ sH (.ref rH),
              .tyAlias _ sS (.ref rS), .tyAlias _ sT (.ref rT)], _, st) =>
       sL == 3 && rL == 3 && sH == 0 && rH == 0 && sS == 4 && rS == 4 && sT == 4 && rT == 4 &&
       st.tbl.size == 5
     | _ => false) = true := by
  decide +kernel

end Kindliad.NanoBend
