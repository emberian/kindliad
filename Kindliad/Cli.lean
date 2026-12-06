import Kindliad

/-!
# `kindliad-eval`: Deterministic Differential Test Vector Generator

Generates locked TSV test vectors over stdout for differential verification against the Rust
reference interpreter and native JIT (`diff_against_lean.rs`):
- **Format A (`EVAL`)**: 55 typechecked (`checkDefs` + `checkDef` + `HasTy`) NanoBend evaluation
  vectors covering all 13 `U64` operations and wrap/zero/shift-64 edge cases, path linearity and
  `λ+` dynamic use charges, kept cell reads (`2^7`), `Mat` erasing vs opening arms on boxed `U64`,
  sign-row overflow (`> 20` over pairs, `> 40` over `$`), `μ`-list recursion, `D3` intra-file `μ`
  unrolling, `D6` local-vs-Book call provenance equivalence, multi-statement `Defn` books with `μ`
  and cross-file `H = @0` / `T = S` alias sharing, post-order `Inj`/`Tup`/`Opr` and `λ+` 1st-use-free
  work-timing (`f1..f4`), `D1`/`Far` exact `2^18` window
  boundary, `1024`-cell hot-page reuse, `257`-page FIFO ring thrashing where `coldLeft < workLeft`
  clamps remaining work, `no_arm`, and `out_of_work` (step, kept-read, and cold-read exhaustion).
- **Format B (`TX_RESET` / `TX`)**: 10 end-to-end Winternitz-signed wire transactions (with ground
  `byteSum == 4080` salt) executed through `Ledger.applyTxDetailed (Spec.nanoBendVmRuntime fe)`,
  covering contract `Defn` + `Inst`, multi-call cross-invocation `FarState` cold reads (`> 2^18`
  fresh cells born between two calls to the same contract in one `Tx`), mid-transaction `Defn` OOM
  atomic rollback, `Hash` action execution + 4-limb digest verification, `Send` to an unallocated
  address (`+10` trie cells), `Inst` inheriting a prefunded user account's balance, `.busy`
  self-reentrancy rejection + `Book`/map rollback, insufficient-coin `Send` rollback after a
  state write, nested unguarded `μ X. (μ Y. X) | ⊤` `Defn` rejection, and multi-statement `Defn`
  with `μ` + cross-file `H = @0` / `T = S` alias sharing.
-/

namespace Kindliad.Cli

open Kindliad
open Kindliad.NanoBend

/-! ## §1. Hex and Little-Endian `Data` Helpers -/

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def bytesToHex (b : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (b.size * 2)
  for i in [0:b.size] do
    let byte := b[i]!.toNat
    chars := chars.push (hexDigit (byte / 16))
    chars := chars.push (hexDigit (byte % 16))
  return String.ofList chars.toList

def strToHex (s : String) : String :=
  bytesToHex s.toUTF8

/-- Pack UTF-8 text into little-endian `UInt64` words (zero-padded to an 8-byte multiple when
`size % 8 != 0`, matching `exec_data` + `bytesUpToZero`). -/
def strToCodeWords (s : String) : List UInt64 := Id.run do
  let raw := s.toUTF8
  let rem := raw.size % 8
  let padded :=
    if rem == 0 then raw
    else Id.run do
      let mut p := raw
      for _ in [0 : 8 - rem] do
        p := p.push 0
      return p
  let numWords := padded.size / 8
  let mut words : Array UInt64 := Array.mkEmpty numWords
  for w in [0:numWords] do
    let base := w * 8
    let u := ofLE64
      padded[base]! padded[base + 1]! padded[base + 2]! padded[base + 3]!
      padded[base + 4]! padded[base + 5]! padded[base + 6]! padded[base + 7]!
    words := words.push u
  return words.toList

/-- Render a `List UInt64` as a NanoBend `@1 Data` surface expression (`-$` or `+(w, ...)`). -/
def renderDataExpr : List UInt64 → String
  | [] => "-$"
  | x :: xs => s!"+({x.toNat}, {renderDataExpr xs})"

/-- Render a 32-byte `Hash` as a NanoBend `@0 Hash` 4-tuple literal `(l0, (l1, (l2, l3)))`. -/
def renderHashExpr (h : Hash) : String :=
  match State.hashToLimbs h with
  | [a, b, c, d] => s!"({a.toNat}, ({b.toNat}, ({c.toNat}, {d.toNat})))"
  | _ => "(0, (0, (0, 0)))"

/-- Alias to the verified library UTF-8 NanoBend `SourceFrontend` (`Kindliad.NanoBend.Parse`). -/
abbrev cliSourceFrontend : Spec.SourceFrontend := Spec.nanoBendFrontend

/-! ## §2. Format A (`EVAL`) Corpus and Runner -/

inductive ArgSpec where
  | u64 (n : UInt64)
  | keptPair (a b : UInt64)
  | inlOne
  | inrOne
  deriving Repr, Inhabited

def ArgSpec.render : ArgSpec → String
  | .u64 n => s!"u64:{n.toNat}"
  | .keptPair a b => s!"kept_pair:{a.toNat}:{b.toNat}"
  | .inlOne => "inl_one"
  | .inrOne => "inr_one"

def ArgSpec.toPVal : ArgSpec → State.PVal
  | .u64 n => .num n
  | .keptPair a b => .tup .kept (.num a) (.num b)
  | .inlOne => .inj (.fresh 0) false .one
  | .inrOne => .inj (.fresh 0) true .one

/-- Runtime boolean check of `HasTy tbl pv.toVal argTy` for `ArgSpec` inputs. -/
private def checkValTy (tbl : TyTable) : Val → Ty → Bool
  | .one, T => shapeForm tbl T == some .top
  | .num _, T => shapeForm tbl T == some .u64
  | .tup a b, T =>
    match shapeForm tbl T with
    | some (.and A B) => checkValTy tbl a A && checkValTy tbl b B
    | _ => false
  | .inj false a, T =>
    match shapeForm tbl T with
    | some (.sum A _) => checkValTy tbl a A
    | _ => false
  | .inj true b, T =>
    match shapeForm tbl T with
    | some (.sum _ B) => checkValTy tbl b B
    | _ => false

structure EvalCase where
  name     : String
  bookSrc? : Option String := none
  bodySrc  : String
  arg      : ArgSpec
  fuel     : Nat

def evalCorpus : List EvalCase := [
  -- 1. All 13 U64 operations + wrap / divide-by-zero / shift-64 edge cases (26 cases)
  { name := "u64_add_basic"
    bodySrc := "f : U64 → U64 = λx. [x + 25];"
    arg := .u64 17, fuel := 100 },
  { name := "u64_add_wrap"
    bodySrc := "f : U64 → U64 = λx. [x + 1];"
    arg := .u64 0xffffffffffffffff, fuel := 100 },
  { name := "u64_sub_basic"
    bodySrc := "f : U64 → U64 = λx. [x - 19];"
    arg := .u64 61, fuel := 100 },
  { name := "u64_sub_wrap"
    bodySrc := "f : U64 → U64 = λx. [x - 1];"
    arg := .u64 0, fuel := 100 },
  { name := "u64_mul_basic"
    bodySrc := "f : U64 → U64 = λx. [x * 7];"
    arg := .u64 6, fuel := 100 },
  { name := "u64_mul_wrap"
    bodySrc := "f : U64 → U64 = λx. [x * 2];"
    arg := .u64 0x8000000000000001, fuel := 100 },
  { name := "u64_mulhi_max"
    bodySrc := "f : U64 → U64 = λx. [x *^ 0xffffffffffffffff];"
    arg := .u64 0xffffffffffffffff, fuel := 100 },
  { name := "u64_div_basic"
    bodySrc := "f : U64 → U64 = λx. [x / 7];"
    arg := .u64 100, fuel := 100 },
  { name := "u64_div_zero_lit"
    bodySrc := "f : U64 → U64 = λx. [x / 0];"
    arg := .u64 777, fuel := 100 },
  { name := "u64_div_zero_var"
    bodySrc := "f : U64 → U64 = λx. [777 / x];"
    arg := .u64 0, fuel := 100 },
  { name := "u64_mod_basic"
    bodySrc := "f : U64 → U64 = λx. [x % 7];"
    arg := .u64 100, fuel := 100 },
  { name := "u64_mod_zero_lit"
    bodySrc := "f : U64 → U64 = λx. [x % 0];"
    arg := .u64 777, fuel := 100 },
  { name := "u64_mod_zero_var"
    bodySrc := "f : U64 → U64 = λx. [777 % x];"
    arg := .u64 0, fuel := 100 },
  { name := "u64_band"
    bodySrc := "f : U64 → U64 = λx. [x & 0xff0f];"
    arg := .u64 0xffff, fuel := 100 },
  { name := "u64_bor"
    bodySrc := "f : U64 → U64 = λx. [x | 0x00f0];"
    arg := .u64 0x0f0f, fuel := 100 },
  { name := "u64_bxor"
    bodySrc := "f : U64 → U64 = λx. [x ^ 0xffff];"
    arg := .u64 0xaaaa, fuel := 100 },
  { name := "u64_shl_63"
    bodySrc := "f : U64 → U64 = λx. [1 << x];"
    arg := .u64 63, fuel := 100 },
  { name := "u64_shl_64_lit"
    bodySrc := "f : U64 → U64 = λx. [x << 64];"
    arg := .u64 1, fuel := 100 },
  { name := "u64_shl_64_var"
    bodySrc := "f : U64 → U64 = λx. [1 << x];"
    arg := .u64 64, fuel := 100 },
  { name := "u64_shr_63"
    bodySrc := "f : U64 → U64 = λx. [0x8000000000000000 >> x];"
    arg := .u64 63, fuel := 100 },
  { name := "u64_shr_64_lit"
    bodySrc := "f : U64 → U64 = λx. [x >> 64];"
    arg := .u64 0xffffffffffffffff, fuel := 100 },
  { name := "u64_shr_64_var"
    bodySrc := "f : U64 → U64 = λx. [0xffffffffffffffff >> x];"
    arg := .u64 65, fuel := 100 },
  { name := "u64_eq_true"
    bodySrc := "f : U64 → ⊤ | ⊤ = λx. [x == 42];"
    arg := .u64 42, fuel := 100 },
  { name := "u64_eq_false"
    bodySrc := "f : U64 → ⊤ | ⊤ = λx. [x == 42];"
    arg := .u64 43, fuel := 100 },
  { name := "u64_lt_true"
    bodySrc := "f : U64 → ⊤ | ⊤ = λx. [x < 42];"
    arg := .u64 41, fuel := 100 },
  { name := "u64_lt_false"
    bodySrc := "f : U64 → ⊤ | ⊤ = λx. [x < 42];"
    arg := .u64 42, fuel := 100 },

  -- 2. Linearity (`λ+`, `λ-`), kept pair reads (`2^7`), and `Mat` erasing vs opening arms (6 cases)
  { name := "lin_many_triple_use"
    bodySrc := "f : U64 → U64 & (U64 & U64) = λ+x. (x, (x, x));"
    arg := .u64 9, fuel := 100 },
  { name := "lin_many_zero_uses"
    bodySrc := "f : U64 → U64 = λ+x. 77;"
    arg := .u64 9, fuel := 100 },
  { name := "kept_pair_open_charges_128"
    bodySrc := "f : U64 & U64 → U64 = λ! λa. λb. [a + b];"
    arg := .keptPair 10 20, fuel := 500 },
  { name := "kept_pair_erase_charges_0"
    bodySrc := "f : U64 & U64 → U64 = λ-p. 7;"
    arg := .keptPair 10 20, fuel := 500 },
  { name := "mat_boxed_u64_erase_arm"
    bodySrc :=
      "g : U64 | U64 → U64 = λ{ -: λ-x. 1; +: λ-x. 2 };\n" ++
      "f : U64 → U64 = λx. g(-x);"
    arg := .u64 99, fuel := 100 },
  { name := "mat_boxed_u64_open_arm"
    bodySrc :=
      "g : U64 | U64 → U64 = λ{ -: λx. [x + 1]; +: λx. [x + 2] };\n" ++
      "f : U64 → U64 = λx. g(-x);"
    arg := .u64 99, fuel := 100 },

  -- 3. Sign row overflow (`> 20` over pair, `> 40` over `$`) and `μ`-list recursion (3 cases)
  { name := "signs_over_pair_23"
    bodySrc :=
      "S = μX. (U64 & U64) | X;\n" ++
      "step : (⊤ | ⊤) & (U64 & S) → S = λ! λ{ -: λ$ λ! λ+n. λs. wrap(([n - 1], +s)); +: λ$ λ! λ-n. λs. s };\n" ++
      "wrap : U64 & S → S = λ! λ+n. λs. step(([n == 0], (n, s)));\n" ++
      "peel : S → U64 = λ{ -: λ! λa. λb. [a + b]; +: λs. peel(s) };\n" ++
      "f : U64 → U64 = λx. peel(wrap((22, -(x, 5))));"
    arg := .u64 37, fuel := 5000 },
  { name := "signs_over_one_43"
    bodySrc :=
      "U = μX. ⊤ | X;\n" ++
      "step : (⊤ | ⊤) & (U64 & U) → U = λ! λ{ -: λ$ λ! λ+n. λu. wrap(([n - 1], +u)); +: λ$ λ! λ-n. λu. u };\n" ++
      "wrap : U64 & U → U = λ! λ+n. λu. step(([n == 0], (n, u)));\n" ++
      "count : U → U64 = λ{ -: λ$ 0; +: λu. [1 + count(u)] };\n" ++
      "f : U64 → U64 = λx. count(wrap((x, -$)));"
    arg := .u64 42, fuel := 5000 },
  { name := "mu_list_build_sum_10"
    bodySrc :=
      "L = μX. ⊤ | (U64 & X);\n" ++
      "step : (⊤ | ⊤) & U64 → L = λ! λ{ -: λ$ λ+n. +(n, build([n - 1])); +: λ$ λ-n. -$ };\n" ++
      "build : U64 → L = λ+n. step(([n == 0], n));\n" ++
      "sum : L → U64 = λ{ -: λ$ 0; +: λ! λh. λt. [h + sum(t)] };\n" ++
      "f : U64 → U64 = λn. sum(build(n));"
    arg := .u64 10, fuel := 5000 },

  -- 4. D3 intra-file `μ` and alias unrolling (2 cases)
  { name := "d3_mu_unrolls_list"
    bodySrc :=
      "L = μX. ⊤ | (U64 & X);\n" ++
      "U = ⊤ | (U64 & L);\n" ++
      "id_u : L → U = λx. x;\n" ++
      "hd : U → U64 = λ{ -: λ$ 0; +: λ! λa. λ-t. a };\n" ++
      "f : U64 → U64 = λx. hd(id_u(+(x, -$)));"
    arg := .u64 123, fuel := 200 },
  { name := "d3_mu_transparent_book_ref"
    bodySrc :=
      "M = μX. @0;\n" ++
      "to_hash : M → @0 = λx. x;\n" ++
      "fst0 : @0 → U64 = λ! λa. λ-r. a;\n" ++
      "f : U64 → U64 = λx. fst0(to_hash((x, (1, (2, 3)))));"
    arg := .u64 88, fuel := 200 },

  -- 5. D6 semantic value-provenance equivalence across local and `@N` Book calls (4 cases)
  { name := "d6_local_pair_call"
    bodySrc :=
      "g : U64 & U64 → U64 = λ! λa. λb. [a + b];\n" ++
      "f : U64 → U64 = λx. g((x, 5));"
    arg := .u64 37, fuel := 200 },
  { name := "d6_book_pair_call"
    bookSrc? := some "g : U64 & U64 → U64 = λ! λa. λb. [a + b];\n"
    bodySrc := "f : U64 → U64 = λx. @3((x, 5));"
    arg := .u64 37, fuel := 200 },
  { name := "d6_branch_lazy_kept_pair_erase"
    bodySrc :=
      "g : (⊤ | ⊤) & (U64 & U64) → U64 = λ! λ{ -: λ$ λ-p. 99; +: λ$ λ! λa. λb. [a + b] };\n" ++
      "f : U64 & U64 → U64 = λp. g(( -$, p ));"
    arg := .keptPair 10 20, fuel := 500 },
  { name := "d6_branch_lazy_kept_pair_open"
    bodySrc :=
      "g : (⊤ | ⊤) & (U64 & U64) → U64 = λ! λ{ -: λ$ λ-p. 99; +: λ$ λ! λa. λb. [a + b] };\n" ++
      "f : U64 & U64 → U64 = λp. g(( +$, p ));"
    arg := .keptPair 10 20, fuel := 500 },

  -- 6. D1 + Far window (`2^18`), cold read (`256`), hot page (`1024`-cell), and 257-page FIFO thrash (4 cases)
  { name := "far_within_window_262143"
    bodySrc :=
      "step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. churn([n - 1]); +: λ$ λ-n. 0 };\n" ++
      "churn : U64 → U64 = λ+n. step(([n == 0], n));\n" ++
      "open_after : U64 & (U64 & U64) → U64 = λ! λd. λ! λa. λb. [d + [a + b]];\n" ++
      "run_it : (U64 & U64) & U64 → U64 = λ! λc0. λk. open_after((churn(k), c0));\n" ++
      "f : U64 → U64 = λx. run_it(((x, 5), 262139));"
    arg := .u64 37, fuel := 3000000 },
  { name := "far_cold_read_exact_boundary_262144"
    bodySrc :=
      "step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. churn([n - 1]); +: λ$ λ-n. 0 };\n" ++
      "churn : U64 → U64 = λ+n. step(([n == 0], n));\n" ++
      "open_two : U64 & ((U64 & U64) & (U64 & U64)) → U64 = λ! λd. λ! λ! λa0. λb0. λ! λa1. λb1. [d + [[a0 + b0] + [a1 + b1]]];\n" ++
      "run_two : ((U64 & U64) & (U64 & U64)) & U64 → U64 = λ! λcs. λk. open_two((churn(k), cs));\n" ++
      "f : U64 → U64 = λ+x. run_two((((x, 1), (x, 2)), 262138));"
    arg := .u64 10, fuel := 3000000 },
  { name := "far_hot_page_reuse_262146"
    bodySrc :=
      "step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. churn([n - 1]); +: λ$ λ-n. 0 };\n" ++
      "churn : U64 → U64 = λ+n. step(([n == 0], n));\n" ++
      "open_two : U64 & ((U64 & U64) & (U64 & U64)) → U64 = λ! λd. λ! λ! λa0. λb0. λ! λa1. λb1. [d + [[a0 + b0] + [a1 + b1]]];\n" ++
      "run_two : ((U64 & U64) & (U64 & U64)) & U64 → U64 = λ! λcs. λk. open_two((churn(k), cs));\n" ++
      "f : U64 → U64 = λ+x. run_two((((x, 1), (x, 2)), 262140));"
    arg := .u64 10, fuel := 3000000 },
  { name := "far_ring_thrash_cold_dominates"
    bodySrc :=
      "L = μX. ⊤ | (U64 & X);\n" ++
      "c_step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. churn([n - 1]); +: λ$ λ-n. 0 };\n" ++
      "churn : U64 → U64 = λ+n. c_step(([n == 0], n));\n" ++
      "p_push : U64 & (U64 & L) → L = λ! λd. λ! λn. λacc. p_loop(([n - 1], +(d, acc)));\n" ++
      "p_step : (⊤ | ⊤) & (U64 & L) → L = λ! λ{ -: λ$ λ! λ+n. λacc. p_push((churn(1024), (n, acc))); +: λ$ λ! λ-n. λacc. acc };\n" ++
      "p_loop : U64 & L → L = λ! λ+n. λacc. p_step(([n == 0], (n, acc)));\n" ++
      "walk : L → U64 = λ{ -: λ$ 0; +: λ! λ-h. λt. walk(t) };\n" ++
      "t_next : U64 & (U64 & L) → U64 = λ! λ-w. λ! λr. λxs. thrash(([r - 1], xs));\n" ++
      "t_step : (⊤ | ⊤) & (U64 & L) → U64 = λ! λ{ -: λ$ λ! λ+r. λ+xs. t_next((walk(xs), (r, xs))); +: λ$ λ! λ-r. λ-xs. 42 };\n" ++
      "thrash : U64 & L → U64 = λ! λ+r. λxs. t_step(([r == 0], (r, xs)));\n" ++
      "run_all : L & U64 → U64 = λ! λxs. λ-pad. thrash((95, xs));\n" ++
      "f : U64 → U64 = λr0. run_all((p_loop((257, -$)), churn([262150 + r0])));"
    arg := .u64 0, fuel := 8000000 },

  -- 7. `no_arm` and `out_of_work` (step, kept-read, and cold-read exhaustion) verdicts (4 cases)
  { name := "verdict_no_arm"
    bodySrc := "f : ⊤ | ⊤ → U64 = λ{ -: λ$ 42 };"
    arg := .inrOne, fuel := 100 },
  { name := "verdict_out_of_work_steps"
    bodySrc :=
      "step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. loop([n - 1]); +: λ$ λ-n. 0 };\n" ++
      "loop : U64 → U64 = λ+n. step(([n == 0], n));\n" ++
      "f : U64 → U64 = λn. loop(n);"
    arg := .u64 100, fuel := 50 },
  { name := "verdict_out_of_work_kept_read"
    bodySrc := "f : U64 & U64 → U64 = λ! λa. λb. [a + b];"
    arg := .keptPair 10 20, fuel := 100 },
  { name := "verdict_out_of_work_cold_read"
    bodySrc :=
      "L = μX. ⊤ | (U64 & X);\n" ++
      "c_step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. churn([n - 1]); +: λ$ λ-n. 0 };\n" ++
      "churn : U64 → U64 = λ+n. c_step(([n == 0], n));\n" ++
      "p_push : U64 & (U64 & L) → L = λ! λd. λ! λn. λacc. p_loop(([n - 1], +(d, acc)));\n" ++
      "p_step : (⊤ | ⊤) & (U64 & L) → L = λ! λ{ -: λ$ λ! λ+n. λacc. p_push((churn(1024), (n, acc))); +: λ$ λ! λ-n. λacc. acc };\n" ++
      "p_loop : U64 & L → L = λ! λ+n. λacc. p_step(([n == 0], (n, acc)));\n" ++
      "walk : L → U64 = λ{ -: λ$ 0; +: λ! λ-h. λt. walk(t) };\n" ++
      "t_next : U64 & (U64 & L) → U64 = λ! λ-w. λ! λr. λxs. thrash(([r - 1], xs));\n" ++
      "t_step : (⊤ | ⊤) & (U64 & L) → U64 = λ! λ{ -: λ$ λ! λ+r. λ+xs. t_next((walk(xs), (r, xs))); +: λ$ λ! λ-r. λ-xs. 42 };\n" ++
      "thrash : U64 & L → U64 = λ! λ+r. λxs. t_step(([r == 0], (r, xs)));\n" ++
      "run_all : L & U64 → U64 = λ! λxs. λ-pad. thrash((95, xs));\n" ++
      "f : U64 → U64 = λr0. run_all((p_loop((257, -$)), churn([262150 + r0])));"
    arg := .u64 0, fuel := 6000000 },

  -- 8. Multi-statement `Defn` book with `μ`, cross-file `H = @0` / `T = S` aliases, and `f1..f4` work timing (6 cases)
  { name := "defn_mu_list_book_call"
    bookSrc? := some
      ("L = μ X. ⊤ | (U64 & X);\n" ++
       "f : L → L = λx. x;\n")
    bodySrc :=
      "tail_sum : @3 → U64 = λ{ -: λ$ 0; +: λ! λh. λt. [h + tail_sum(@4(t))] };\n" ++
      "run : U64 → U64 = λ+x. tail_sum(@4(+(x, +([x + 1], -$))));"
    arg := .u64 20, fuel := 500 },
  { name := "cross_file_alias_hash_and_chain"
    bookSrc? := some
      ("H = @0;\n" ++
       "S = ⊤ | ⊤;\n" ++
       "T = S;\n" ++
       "id_h : H → @0 = λx. x;\n" ++
       "id_st : S → T = λx. x;\n")
    bodySrc :=
      "use_h : @0 → @3 = λx. x;\n" ++
      "use_st : @4 → @5 = λx. x;\n" ++
      "fst_h : @3 → U64 = λ! λa. λ-r. a;\n" ++
      "chk : @5 & U64 → U64 = λ! λ{ -: λ$ λn. n; +: λ$ λn. [n + 1] };\n" ++
      "run : U64 → U64 = λx. chk((use_st(@7(-$)), fst_h(use_h(@6((x, (1, (2, 3))))))));"
    arg := .u64 41, fuel := 500 },
  { name := "work_timing_f1_inj_fail"
    bodySrc :=
      "empty_mat : ⊤ | ⊤ → U64 = λ{ +: λ$ 0 };\n" ++
      "fail : U64 → U64 = λ-x. empty_mat(-$);\n" ++
      "f1 : U64 → U64 | ⊤ = λx. -(fail(x));"
    arg := .u64 7, fuel := 6 },
  { name := "work_timing_f2_tup_fail"
    bodySrc :=
      "empty_mat : ⊤ | ⊤ → U64 = λ{ +: λ$ 0 };\n" ++
      "fail : U64 → U64 = λ-x. empty_mat(-$);\n" ++
      "f2 : U64 → U64 & U64 = λx. (fail(x), 0);"
    arg := .u64 7, fuel := 6 },
  { name := "work_timing_f3_opr_fail"
    bodySrc :=
      "empty_mat : ⊤ | ⊤ → U64 = λ{ +: λ$ 0 };\n" ++
      "fail : U64 → U64 = λ-x. empty_mat(-$);\n" ++
      "f3 : U64 → U64 = λx. [fail(x) + 1];"
    arg := .u64 7, fuel := 6 },
  { name := "work_timing_f4_many_var_fail"
    bodySrc :=
      "empty_mat : ⊤ | ⊤ → U64 = λ{ +: λ$ 0 };\n" ++
      "fail : U64 → U64 = λ-x. empty_mat(-$);\n" ++
      "f4 : U64 → U64 & U64 = λ+x. (fail(x), x);"
    arg := .u64 7, fuel := 6 }
]

def runEvalCase (c : EvalCase) : IO String := do
  let some (tbl, defs, d) := loadEvalCase c.bookSrc? c.bodySrc
    | throw (IO.userError s!"EVAL case '{c.name}': failed to parse NanoBend source")
  if !(checkDefs tbl defs && checkDef tbl defs d) then
    throw (IO.userError s!"EVAL case '{c.name}': failed checkDefs/checkDef")
  let some argTy := d.arg
    | throw (IO.userError s!"EVAL case '{c.name}': entry definition has no argument")
  let pv := c.arg.toPVal
  if !checkValTy tbl pv.toVal argTy then
    throw (IO.userError s!"EVAL case '{c.name}': input arg does not have declared argument type")
  let rep := evalPValFromFar defs d pv c.fuel (FarState.init c.fuel)
  let bookHex := match c.bookSrc? with | some s => strToHex s | none => "_"
  let bodyHex := strToHex c.bodySrc
  let (verdict, valHex, wLeftStr, cLeftStr, bornStr) ←
    match rep.outcome with
    | .done v remWork =>
      pure ("ok", bytesToHex (State.encodeVal v),
        toString remWork, toString rep.far.coldLeft, toString rep.far.cellsBorn)
    | .noArm =>
      pure ("no_arm", "_", "0", "0", "0")
    | .outOfWork =>
      pure ("out_of_work", "_", "0", "0", "0")
    | .typeErr =>
      throw (IO.userError s!"EVAL case '{c.name}': unexpected typeErr on well-typed AST")
  return s!"EVAL\t{c.name}\t{bookHex}\t{bodyHex}\t{c.arg.render}\t{c.fuel}\t{verdict}\t{valHex}\t{wLeftStr}\t{cLeftStr}\t{bornStr}"

/-! ## §3. Format B (`TX_RESET` and `TX`) End-to-End Signed Wire Transactions -/

private def grindAndSignTx (start level : UInt64) (secret : Hash) (uTx : Ledger.Tx) :
    IO Ledger.Tx := do
  for s in [0:1000000] do
    let cand := { uTx with salt := UInt64.ofNat s }
    let dig := Ledger.txDigest start level cand
    if dig.byteSum == Crypto.signSum then
      let sig := Crypto.signSha3 secret dig
      return { cand with sign := sig }
  throw (IO.userError "failed to grind salt achieving byteSum == 4080 within 1,000,000 attempts")

private def runAndFormatTx (rt : Ledger.VmRuntime) (name : String)
    (start level : UInt64) (height : Nat) (s : Ledger.LedgerState) (tx : Ledger.Tx) :
    IO (Ledger.TxOutcome × String) := do
  let preRootHex := bytesToHex (State.Trie.rootHash s.map).bytes
  let some out := Ledger.applyTxDetailed rt start level height s tx
    | throw (IO.userError s!"TX '{name}': Step 1 TxValid check failed")
  let postRootHex := bytesToHex (State.Trie.rootHash out.state.map).bytes
  let wireHex := bytesToHex (Ledger.txWireBytes tx)
  let cellsBefore := State.stateCells out.paidMap
  let cellsAfter := State.stateCells out.state.map
  let line :=
    s!"TX\t{name}\t{start.toNat}\t{level.toNat}\t{height}\t{wireHex}\t{out.bodyOk}\t{out.workLeft}\t{cellsBefore}\t{cellsAfter}\t{out.codeCells}\t{preRootHex}\t{postRootHex}"
  return (out, line)

def emitTxSuite : IO (List String) := do
  let start : UInt64 := 1000
  let level : UInt64 := 1
  let height : Nat := 1
  let rt := Spec.nanoBendVmRuntime Spec.nanoBendFrontend

  let secret0 := Crypto.sha3_256 "kindliad-diff-seed-0".toUTF8
  let key0 := Crypto.pubkeySha3 secret0
  let seedAddr := key0
  let seedCoin : UInt64 := 1000000000

  let secret1 := Crypto.sha3_256 "kindliad-diff-seed-1".toUTF8
  let key1 := Crypto.pubkeySha3 secret1
  let secret2 := Crypto.sha3_256 "kindliad-diff-seed-2".toUTF8
  let key2 := Crypto.pubkeySha3 secret2
  let secret3 := Crypto.sha3_256 "kindliad-diff-seed-3".toUTF8
  let key3 := Crypto.pubkeySha3 secret3
  let secret4 := Crypto.sha3_256 "kindliad-diff-seed-4".toUTF8
  let key4 := Crypto.pubkeySha3 secret4
  let secret5 := Crypto.sha3_256 "kindliad-diff-seed-5".toUTF8
  let key5 := Crypto.pubkeySha3 secret5
  let secret6 := Crypto.sha3_256 "kindliad-diff-seed-6".toUTF8
  let key6 := Crypto.pubkeySha3 secret6
  let secret7 := Crypto.sha3_256 "kindliad-diff-seed-7".toUTF8
  let key7 := Crypto.pubkeySha3 secret7
  let secret8 := Crypto.sha3_256 "kindliad-diff-seed-8".toUTF8
  let key8 := Crypto.pubkeySha3 secret8

  let resetLine :=
    s!"TX_RESET\t{bytesToHex seedAddr.bytes}\t{bytesToHex key0.bytes}\t{seedCoin.toNat}"

  let s0 : Ledger.LedgerState := {
    map := Ledger.LedgerState.genesis.map.insert seedAddr (.account key0 seedCoin)
    book := State.Book.genesis
  }

  -- Tx 1: `Defn` (@3 S, @4 init, @5 main) + `Inst(5, 4, 77, [])` + `Done`
  let contractSrc :=
    "S = U64 & U64;\n" ++
    "init : @1 → S = λ-d. (10, 20);\n" ++
    "main : S & (@0 & (U64 & (U64 & @1))) → (S & @1) | (@2 & S) = λ! λ! λa. λb. λ-rest. -(([a + 1], [b + 1]), -$);\n"
  let contractDataExpr := renderDataExpr (strToCodeWords contractSrc)
  let tx1BodySrc :=
    "B = ⊤ | (⊤ | ⊤);\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(-{contractDataExpr}, +(-$));\n" ++
    "    +: λ{\n" ++
    "      -: λ$ λ-rest. +(+-(5, (4, (77, -$))), +(+$));\n" ++
    "      +: λ$ λ-rest. -(+(+$), -$)\n" ++
    "    }\n" ++
    "  };\n"
  let tx1Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key1
    fees     := 1000
    work     := 500000
    size     := 4096
    salt     := 0
    body     := tx1BodySrc.toUTF8
    sign     := default
  }
  let tx1 ← grindAndSignTx start level secret0 tx1Unsigned
  let (out1, tx1Line) ← runAndFormatTx rt "tx_deploy_counter_contract" start level height s0 tx1
  let s1 := out1.state
  let contractAddr := Crypto.hashWith seedAddr 77
  if !out1.bodyOk || s1.map.get contractAddr != some (.contract 0 5 (.tup (.num 10) (.num 20))) then
    throw (IO.userError "tx_deploy_counter_contract did not deploy expected (10, 20) contract")

  -- Tx 2: Multi-call `Send` -> `churn(262200)` (`> 2^18` cells) -> `Send` triggering cold read on fresh `stat`!
  let addrExpr := renderHashExpr contractAddr
  let tx2BodySrc :=
    "B = ⊤ | (⊤ | ⊤);\n" ++
    "step : (⊤ | ⊤) & U64 → U64 = λ! λ{ -: λ$ λ+n. churn([n - 1]); +: λ$ λ-n. 0 };\n" ++
    "churn : U64 → U64 = λ+n. step(([n == 0], n));\n" ++
    s!"after_churn : U64 → (B & @1) | (@2 & B) = λ-d. +(++-({addrExpr}, (0, -$)), +(+$));\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(++-({addrExpr}, (0, -$)), +(-$));\n" ++
    "    +: λ{\n" ++
    "      -: λ$ λ-rest. after_churn(churn(262200));\n" ++
    "      +: λ$ λ-rest. -(+(+$), -$)\n" ++
    "    }\n" ++
    "  };\n"
  let tx2Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key2
    fees     := 1000
    work     := 5000000
    size     := 4096
    salt     := 0
    body     := tx2BodySrc.toUTF8
    sign     := default
  }
  let tx2 ← grindAndSignTx start level secret1 tx2Unsigned
  let (out2, tx2Line) ← runAndFormatTx rt "tx_multicall_far_cold_stat" start level height s1 tx2
  let s2 := out2.state
  if !out2.bodyOk || s2.map.get contractAddr != some (.contract 0 5 (.tup (.num 12) (.num 22))) then
    throw (IO.userError "tx_multicall_far_cold_stat did not advance contract stat to (12, 22)")

  -- Tx 3: Mid-Tx `Defn` followed by Step-2 out-of-work (`body_ok = false`, atomic Book + map rollback)
  let tinyDefnExpr := renderDataExpr (strToCodeWords "T = ⊤ | ⊤;\n")
  let tx3BodySrc :=
    "B = ⊤ | ⊤;\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(-{tinyDefnExpr}, +$);\n" ++
    s!"    +: λ$ λ-rest. +(++-({addrExpr}, (0, -$)), +$)\n" ++
    "  };\n"
  let tx3Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key3
    fees     := 500
    work     := 12000
    size     := 2048
    salt     := 0
    body     := tx3BodySrc.toUTF8
    sign     := default
  }
  let tx3 ← grindAndSignTx start level secret2 tx3Unsigned
  let (out3, tx3Line) ← runAndFormatTx rt "tx_defn_then_oom_atomic_rollback" start level height s2 tx3
  let s3 := out3.state
  if out3.bodyOk || out3.workLeft != 0 || out3.codeCells != 0 || s3.book.size != s2.book.size then
    throw (IO.userError "tx_defn_then_oom_atomic_rollback failed to roll back Book")

  -- Tx 4: `Hash([0x0102030405060708, 0x1112131415161718, 0x2122232425262728])` (`3 * 256` work),
  -- opening the 4-limb SHA3-256 digest answer and checking + storing its first limb before `Done`
  let hashWords : List UInt64 :=
    [0x0102030405060708, 0x1112131415161718, 0x2122232425262728]
  let expectedDigest := Crypto.sha3_256 (State.dataToBytesLE hashWords)
  let expectedLimb0 := expectedDigest.limb ⟨0, by decide⟩
  let hashDataExpr := renderDataExpr hashWords
  let tx4BodySrc :=
    "B = ⊤ | U64;\n" ++
    "open_ans : @1 → U64 = λ{ +: λ! λw0. λ-rest. w0 };\n" ++
    "chk : (⊤ | ⊤) & U64 → (B & @1) | (@2 & B) = λ! λ{ +: λ$ λ+w0. -(+w0, +(w0, -$)) };\n" ++
    s!"verify_w0 : U64 → (B & @1) | (@2 & B) = λ+w0. chk(([w0 == {expectedLimb0.toNat}], w0));\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(+++{hashDataExpr}, +0);\n" ++
    "    +: λ-prev. λ! λ-from. λ! λ-coin. λ! λ-h. λans. verify_w0(open_ans(ans))\n" ++
    "  };\n"
  let tx4Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key4
    fees     := 1000
    work     := 100000
    size     := 4096
    salt     := 0
    body     := tx4BodySrc.toUTF8
    sign     := default
  }
  let tx4 ← grindAndSignTx start level secret3 tx4Unsigned
  let (out4, tx4Line) ← runAndFormatTx rt "tx_hash_action" start level height s3 tx4
  let s4 := out4.state
  if !out4.bodyOk then
    throw (IO.userError "tx_hash_action failed unexpectedly")

  -- Tx 5: `Send(unallocatedAddr, 25000, [])` creating a brand-new `Entry.account` (`+10` trie cells)
  let unallocatedAddr := Crypto.sha3_256 "kindliad-diff-unallocated-bob".toUTF8
  let unallocAddrExpr := renderHashExpr unallocatedAddr
  let tx5BodySrc :=
    "B = ⊤ | ⊤;\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(++-({unallocAddrExpr}, (25000, -$)), +$);\n" ++
    "    +: λ$ λ-rest. -( +$, -$ )\n" ++
    "  };\n"
  let tx5Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key5
    fees     := 1000
    work     := 100000
    size     := 4096
    salt     := 0
    body     := tx5BodySrc.toUTF8
    sign     := default
  }
  let tx5 ← grindAndSignTx start level secret4 tx5Unsigned
  let (out5, tx5Line) ← runAndFormatTx rt "tx_send_to_new_account" start level height s4 tx5
  let s5 := out5.state
  if !out5.bodyOk ||
      s5.map.get unallocatedAddr != some (.account unallocatedAddr 25000) ||
      State.stateCells out5.state.map != State.stateCells out5.paidMap + 10 then
    throw (IO.userError "tx_send_to_new_account did not create expected +10-cell account")

  -- Tx 6: Pre-funds `targetContractAddr = hashWith seedAddr 99` with `50000` via `Send` and then
  -- executes `Inst(5, 4, 99, [])`, verifying the contract inherits `coin = 50000`
  let targetContractAddr := Crypto.hashWith seedAddr 99
  let targetContractExpr := renderHashExpr targetContractAddr
  let tx6BodySrc :=
    "B = ⊤ | (⊤ | ⊤);\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(++-({targetContractExpr}, (50000, -$)), +(-$));\n" ++
    "    +: λ{\n" ++
    "      -: λ$ λ-rest. +(+-(5, (4, (99, -$))), +(+$));\n" ++
    "      +: λ$ λ-rest. -(+(+$), -$)\n" ++
    "    }\n" ++
    "  };\n"
  let tx6Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key6
    fees     := 1000
    work     := 200000
    size     := 4096
    salt     := 0
    body     := tx6BodySrc.toUTF8
    sign     := default
  }
  let tx6 ← grindAndSignTx start level secret5 tx6Unsigned
  let (out6, tx6Line) ← runAndFormatTx rt "tx_inst_inherits_prefunded_account" start level height s5 tx6
  let s6 := out6.state
  if !out6.bodyOk ||
      s6.map.get targetContractAddr != some (.contract 50000 5 (.tup (.num 10) (.num 20))) then
    throw (IO.userError "tx_inst_inherits_prefunded_account did not inherit coin = 50000")

  -- Tx 7: Deploys `SelfCaller` (@6 SC, @7 sc_init, @8 sc_main) and calls it via `Send` so it
  -- attempts to re-enter itself while `.busy`; Step 2 fails and rolls back Book + map atomically!
  let selfCallerAddr := Crypto.hashWith seedAddr 105
  let selfCallerExpr := renderHashExpr selfCallerAddr
  let selfCallerSrc :=
    "SC = ⊤;\n" ++
    "sc_init : @1 → SC = λ-d. $;\n" ++
    s!"sc_main : SC & (@0 & (U64 & (U64 & @1))) → (SC & @1) | (@2 & SC) = λ! λ$ λ-rest. +(++-({selfCallerExpr}, (0, -$)), $);\n"
  let selfCallerDataExpr := renderDataExpr (strToCodeWords selfCallerSrc)
  let tx7BodySrc :=
    "B = ⊤ | (⊤ | ⊤);\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(-{selfCallerDataExpr}, +(-$));\n" ++
    "    +: λ{\n" ++
    "      -: λ$ λ-rest. +(+-(8, (7, (105, -$))), +(+$));\n" ++
    s!"      +: λ$ λ-rest. +(++-({selfCallerExpr}, (0, -$)), +(+$))\n" ++
    "    }\n" ++
    "  };\n"
  let tx7Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key7
    fees     := 1000
    work     := 500000
    size     := 8192
    salt     := 0
    body     := tx7BodySrc.toUTF8
    sign     := default
  }
  let tx7 ← grindAndSignTx start level secret6 tx7Unsigned
  let (out7, tx7Line) ← runAndFormatTx rt "tx_busy_reentrancy_rejected" start level height s6 tx7
  let s7 := out7.state
  if out7.bodyOk || out7.workLeft != 0 || out7.codeCells != 0 ||
      s7.book.size != s6.book.size || s7.map.get selfCallerAddr != none then
    throw (IO.userError "tx_busy_reentrancy_rejected failed to reject .busy reentrancy and roll back")

  -- Tx 8: Executes a valid `Send` state write followed by `Send(unallocatedAddr, 999999999999, [])`
  -- exceeding sender balance; Step 2 fails (`body_ok = false`) and rolls back the first `Send`!
  let tx8BodySrc :=
    "B = ⊤ | ⊤;\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(++-({unallocAddrExpr}, (1000, -$)), +$);\n" ++
    s!"    +: λ$ λ-rest. +(++-({unallocAddrExpr}, (999999999999, -$)), +$)\n" ++
    "  };\n"
  let tx8Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key8
    fees     := 500
    work     := 200000
    size     := 4096
    salt     := 0
    body     := tx8BodySrc.toUTF8
    sign     := default
  }
  let tx8 ← grindAndSignTx start level secret7 tx8Unsigned
  let (out8, tx8Line) ←
    runAndFormatTx rt "tx_send_insufficient_coin_rejected" start level height s7 tx8
  let s8 := out8.state
  let seedEntryAfter8 := s8.map.get seedAddr
  let rotatedKey8Ok :=
    match seedEntryAfter8 with
    | some (.account k _) => k == key8
    | _ => false
  if out8.bodyOk || out8.workLeft != 0 || out8.codeCells != 0 || !rotatedKey8Ok ||
      s8.map.get unallocatedAddr != some (.account unallocatedAddr 25000) then
    throw (IO.userError "tx_send_insufficient_coin_rejected failed atomic Step-2 rollback")

  let secret9 := Crypto.sha3_256 "kindliad-diff-seed-9".toUTF8
  let key9 := Crypto.pubkeySha3 secret9
  let secret10 := Crypto.sha3_256 "kindliad-diff-seed-10".toUTF8
  let key10 := Crypto.pubkeySha3 secret10

  -- Tx 9: Attempts `Defn` with nested unguarded `T = μ X. (μ Y. X) | ⊤;` -> rejected (`body_ok = false`)
  let badMuDefnExpr := renderDataExpr (strToCodeWords "T = μ X. (μ Y. X) | ⊤;\nf : T → T = λx. x;\n")
  let tx9BodySrc :=
    "B = ⊤ | ⊤;\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(-{badMuDefnExpr}, +$);\n" ++
    "    +: λ$ λ-rest. -( +$, -$ )\n" ++
    "  };\n"
  let tx9Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key9
    fees     := 500
    work     := 200000
    size     := 4096
    salt     := 0
    body     := tx9BodySrc.toUTF8
    sign     := default
  }
  let tx9 ← grindAndSignTx start level secret8 tx9Unsigned
  let (out9, tx9Line) ←
    runAndFormatTx rt "tx_nested_unguarded_mu_defn_rejected" start level height s8 tx9
  let s9 := out9.state
  if out9.bodyOk || out9.workLeft != 0 || out9.codeCells != 0 || s9.book.size != s8.book.size then
    throw (IO.userError "tx_nested_unguarded_mu_defn_rejected failed to reject unguarded nested mu")

  -- Tx 10: Loads `Defn` #1 (`@6 L = μ X. ⊤ | (U64 & X)`, `@7 f : L → L`, `@8 H = @0`, `@9 S = ⊤ | ⊤`,
  -- `@10 T = S`) followed by `Defn` #2 consuming `@6..@10` across files -> `body_ok = true`!
  let defn1Expr := renderDataExpr (strToCodeWords
    "L = μ X. ⊤ | (U64 & X);\nf : L → L = λx. x;\nH = @0;\nS = ⊤ | ⊤;\nT = S;\n")
  let defn2Expr := renderDataExpr (strToCodeWords
    "tail : @6 → @6 = λ{ -: λ$ -$; +: λ! λ-h. λt. @7(t) };\nidH : @8 → @0 = λx. x;\nidST : @9 → @10 = λx. x;\n")
  let tx10BodySrc :=
    "B = ⊤ | (⊤ | ⊤);\n" ++
    "main : B & (@0 & (U64 & (U64 & @1))) → (B & @1) | (@2 & B) =\n" ++
    "  λ! λ{\n" ++
    s!"    -: λ$ λ-rest. +(-{defn1Expr}, +(-$));\n" ++
    "    +: λ{\n" ++
    s!"      -: λ$ λ-rest. +(-{defn2Expr}, +(+$));\n" ++
    "      +: λ$ λ-rest. -(+(+$), -$)\n" ++
    "    }\n" ++
    "  };\n"
  let tx10Unsigned : Ledger.Tx := {
    fromAddr := seedAddr
    nextKey  := key10
    fees     := 1000
    work     := 500000
    size     := 8192
    salt     := 0
    body     := tx10BodySrc.toUTF8
    sign     := default
  }
  let tx10 ← grindAndSignTx start level secret9 tx10Unsigned
  let (out10, tx10Line) ←
    runAndFormatTx rt "tx_defn_mu_and_alias_sharing" start level height s9 tx10
  let s10 := out10.state
  if !out10.bodyOk || s10.book.size != 14 then
    throw (IO.userError "tx_defn_mu_and_alias_sharing failed expected Book advancement to 14 entries")

  return [resetLine, tx1Line, tx2Line, tx3Line, tx4Line, tx5Line, tx6Line, tx7Line, tx8Line, tx9Line, tx10Line]

end Kindliad.Cli

def main : IO Unit := do
  if (Kindliad.NanoBend.loadEvalCase none "T = μ X. (μ Y. X) | ⊤;\nf : U64 → U64 = λx. x;\n").isSome then
    throw (IO.userError "regression check failed: loadEvalCase accepted nested unguarded mu")
  for c in Kindliad.Cli.evalCorpus do
    let line ← Kindliad.Cli.runEvalCase c
    IO.println line
  let txLines ← Kindliad.Cli.emitTxSuite
  for line in txLines do
    IO.println line
