import Kindliad.Bytes
import Kindliad.Crypto.Sha3
import Kindliad.State.Value

/-!
# Canonical Bit-Keyed Path-Compressed Merkle Trie

Canonical bit-keyed path-compressed binary crit-bit map keyed by 32-byte `Hash` addresses
(256 bits, LSB-first via `Hash.bit`, matching `clang/state.c:121`), caching domain-separated
SHA3-256 node digests:
- `empty = H([0])`
- `leaf  = H([1] ++ addr ++ vdigest)`
- `node  = H([2] ++ u16 splitBit ++ left ++ right)` (committing `splitBit` so exclusion proofs cannot forge)

Proves unconditional map laws (`get_empty`, `get_insert_same`, `get_insert_ne`), canonical
internal-node count (`nodes_eq_entries_sub_one`), coin aggregation (`sumBy_insert`), and
constructive SHA3-256 preimage collision extraction (`root_collision_extractor`).
-/

namespace Kindliad.State

/-- Typeclass of values stored in a `Trie` with an injective byte serialization for leaf hashing. -/
class ValHash (V : Type) where
  encode : V → ByteArray
  encode_inj : ∀ {a b : V}, encode a = encode b → a = b

/-- Domain-independent SHA3-256 digest of a leaf value's canonical byte encoding. -/
def valDigest {V : Type} [ValHash V] (v : V) : Hash :=
  Crypto.sha3_256 (ValHash.encode v)

/-! ## Bit Extensionality of `Hash` -/

private theorem uint8_bit0_iff (z : UInt8) :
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

private theorem uint8_eq_of_bits (x y : UInt8)
    (h : ∀ r, r < 8 →
      decide (((x >>> r.toUInt8) &&& 1) = 1) = decide (((y >>> r.toUInt8) &&& 1) = 1)) :
    x = y := by
  apply UInt8.eq_of_toBitVec_eq
  ext r hr
  have hr_eq := h r hr
  rw [uint8_bit0_iff, uint8_bit0_iff] at hr_eq
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> try omega
  all_goals simpa [UInt8.toBitVec_shiftRight] using hr_eq

/-- Two 32-byte `Hash`es that agree on all 256 bits (`Hash.bit`) are identical. -/
theorem Hash.eq_of_bit_eq {a b : Hash} (h : ∀ i < 256, a.bit i = b.bit i) : a = b := by
  apply Hash.ext
  apply ByteArray.ext_iff.mpr
  apply Array.ext
  · have ha : a.bytes.data.size = 32 := a.size_eq
    have hb : b.bytes.data.size = 32 := b.size_eq
    omega
  · intro j hj1 hj2
    have hj : j < 32 := by
      have ha : a.bytes.data.size = 32 := a.size_eq
      omega
    change a.bytes[j]'(by have := a.size_eq; omega) = b.bytes[j]'(by have := b.size_eq; omega)
    apply uint8_eq_of_bits
    intro r hr
    have hi : 8 * j + r < 256 := by omega
    have hbit := h (8 * j + r) hi
    have hdiv : (8 * j + r) / 8 = j := by omega
    have hmod : (8 * j + r) % 8 = r := by omega
    simpa [Hash.bit, hi, hdiv, hmod] using hbit

/-! ## Domain-Separated SHA3-256 Node Commitments -/

/-- Big-endian `u16` encoding of a split bit (`< 2^16`). -/
def u16Bytes (b : Nat) : ByteArray :=
  ⟨#[(b / 256).toUInt8, b.toUInt8]⟩

theorem u16Bytes_size (b : Nat) : (u16Bytes b).size = 2 := rfl

theorem u16Bytes_inj {b1 b2 : Nat} (h1 : b1 < 65536) (h2 : b2 < 65536)
    (heq : u16Bytes b1 = u16Bytes b2) : b1 = b2 := by
  have hd : (u16Bytes b1).data.toList = (u16Bytes b2).data.toList :=
    congrArg (fun x => x.data.toList) heq
  simp only [u16Bytes, List.cons.injEq, and_true] at hd
  have hi0 : ((b1 / 256).toUInt8).toNat = ((b2 / 256).toUInt8).toNat := congrArg UInt8.toNat hd.1
  have hi1 : (b1.toUInt8).toNat = (b2.toUInt8).toNat := congrArg UInt8.toNat hd.2
  simp only [UInt8.toNat_ofNat'] at hi0 hi1
  omega

def emptyPreimage : ByteArray := ⟨#[0]⟩

def leafPreimage (addr vdig : Hash) : ByteArray :=
  ⟨#[1]⟩ ++ addr.bytes ++ vdig.bytes

def nodePreimage (splitBit : Nat) (left right : Hash) : ByteArray :=
  ⟨#[2]⟩ ++ u16Bytes splitBit ++ left.bytes ++ right.bytes

theorem emptyPreimage_size : emptyPreimage.size = 1 := rfl

theorem leafPreimage_size (addr vdig : Hash) : (leafPreimage addr vdig).size = 65 := by
  simp [leafPreimage, ByteArray.size_append, addr.size_eq, vdig.size_eq]
  rfl

theorem nodePreimage_size (b : Nat) (l r : Hash) : (nodePreimage b l r).size = 67 := by
  simp [nodePreimage, ByteArray.size_append, u16Bytes_size, l.size_eq, r.size_eq]
  rfl

private theorem byteArray_ext {a b : ByteArray} (hsize : a.size = b.size)
    (helem : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i] = b[i]) : a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsize (fun i ha hb => helem i ha hb)

private theorem byteArray_congr_elem {a b : ByteArray} (h : a = b) (i : Nat) (ha : i < a.size) :
    a[i]'ha = b[i]'(h ▸ ha) := by
  subst h; rfl

private theorem byteArray_mid_inj {pre1 mid1 post1 pre2 mid2 post2 : ByteArray}
    (hpre : pre1.size = pre2.size) (hmid : mid1.size = mid2.size)
    (heq : pre1 ++ mid1 ++ post1 = pre2 ++ mid2 ++ post2) : mid1 = mid2 := by
  apply byteArray_ext hmid
  intro i hi1 hi2
  have hl1 : pre1.size + i < (pre1 ++ mid1).size := by simp [ByteArray.size_append]; omega
  have hl2 : pre2.size + i < (pre2 ++ mid2).size := by simp [ByteArray.size_append]; omega
  have ha1 : pre1.size + i < (pre1 ++ mid1 ++ post1).size := by simp [ByteArray.size_append]; omega
  have el1 : (pre1 ++ mid1 ++ post1)[pre1.size + i]'ha1 = mid1[i]'hi1 := by
    rw [ByteArray.getElem_append_left hl1, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have el2 : (pre2 ++ mid2 ++ post2)[pre2.size + i]'(by simp [ByteArray.size_append]; omega) =
      mid2[i]'hi2 := by
    rw [ByteArray.getElem_append_left hl2, ByteArray.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  have hcong := byteArray_congr_elem heq (pre1.size + i) ha1
  simp only [hpre] at hcong el1
  exact el1.symm.trans (hcong.trans el2)

theorem leafPreimage_inj {a1 v1 a2 v2 : Hash}
    (h : leafPreimage a1 v1 = leafPreimage a2 v2) : a1 = a2 ∧ v1 = v2 := by
  have ha : a1.bytes = a2.bytes :=
    byteArray_mid_inj rfl (a1.size_eq.trans a2.size_eq.symm) h
  have hv : v1.bytes = v2.bytes := by
    have h' : (⟨#[1]⟩ ++ a1.bytes) ++ v1.bytes ++ ByteArray.empty =
        (⟨#[1]⟩ ++ a2.bytes) ++ v2.bytes ++ ByteArray.empty := by
      have hemp : ∀ x : ByteArray, x ++ ByteArray.empty = x := fun x => by
        cases x; congr 1; simp
      rw [hemp, hemp]; exact h
    exact byteArray_mid_inj
      (by simp [ByteArray.size_append, a1.size_eq, a2.size_eq])
      (v1.size_eq.trans v2.size_eq.symm) h'
  exact ⟨Hash.ext ha, Hash.ext hv⟩

theorem nodePreimage_inj {b1 b2 : Nat} {l1 r1 l2 r2 : Hash}
    (hb1 : b1 < 65536) (hb2 : b2 < 65536)
    (h : nodePreimage b1 l1 r1 = nodePreimage b2 l2 r2) :
    b1 = b2 ∧ l1 = l2 ∧ r1 = r2 := by
  have hu16 : u16Bytes b1 = u16Bytes b2 := by
    have h' : ⟨#[2]⟩ ++ u16Bytes b1 ++ (l1.bytes ++ r1.bytes) =
        ⟨#[2]⟩ ++ u16Bytes b2 ++ (l2.bytes ++ r2.bytes) := by
      simpa [nodePreimage, ByteArray.append_assoc] using h
    exact byteArray_mid_inj rfl rfl h'
  have hl : l1.bytes = l2.bytes :=
    byteArray_mid_inj
      (by simp [ByteArray.size_append, u16Bytes_size])
      (l1.size_eq.trans l2.size_eq.symm) h
  have hr : r1.bytes = r2.bytes := by
    have hemp : ∀ x : ByteArray, x ++ ByteArray.empty = x := fun x => by
      cases x; congr 1; simp
    have h' : (⟨#[2]⟩ ++ u16Bytes b1 ++ l1.bytes) ++ r1.bytes ++ ByteArray.empty =
        (⟨#[2]⟩ ++ u16Bytes b2 ++ l2.bytes) ++ r2.bytes ++ ByteArray.empty := by
      rw [hemp, hemp]; exact h
    exact byteArray_mid_inj
      (by simp [ByteArray.size_append, u16Bytes_size, l1.size_eq, l2.size_eq])
      (r1.size_eq.trans r2.size_eq.symm) h'
  exact ⟨u16Bytes_inj hb1 hb2 hu16, Hash.ext hl, Hash.ext hr⟩

def emptyHash : Hash := Crypto.sha3_256 emptyPreimage

def leafHash {V : Type} [ValHash V] (addr : Hash) (v : V) : Hash :=
  Crypto.sha3_256 (leafPreimage addr (valDigest v))

def nodeHash (splitBit : Nat) (left right : Hash) : Hash :=
  Crypto.sha3_256 (nodePreimage splitBit left right)

/-! ## Trie Data Structure and Operations -/

/-- Path-compressed binary crit-bit Merkle trie keyed by `Hash`.
`rep` caches the leftmost key of `left` (not hashed directly) so `get` and `insert` agree on
skipped prefix bits unconditionally. -/
inductive Trie (V : Type) where
  | empty
  | leaf (h : Hash) (addr : Hash) (val : V)
  | node (h : Hash) (splitBit : Nat) (rep : Hash) (left right : Trie V)
  deriving DecidableEq, Repr, Inhabited

namespace Trie

def rootHash {V : Type} : Trie V → Hash
  | .empty => emptyHash
  | .leaf h _ _ => h
  | .node h _ _ _ _ => h

def mkLeaf {V : Type} [ValHash V] (addr : Hash) (val : V) : Trie V :=
  .leaf (leafHash addr val) addr val

def mkNode {V : Type} (splitBit : Nat) (rep : Hash) (left right : Trie V) : Trie V :=
  .node (nodeHash splitBit left.rootHash right.rootHash) splitBit rep left right

/-- Number of leaves (`entries`) in `t`. -/
def entries {V : Type} : Trie V → Nat
  | .empty => 0
  | .leaf _ _ _ => 1
  | .node _ _ _ l r => l.entries + r.entries

/-- Number of internal branching nodes in `t`. -/
def nodes {V : Type} : Trie V → Nat
  | .empty => 0
  | .leaf _ _ _ => 0
  | .node _ _ _ l r => 1 + l.nodes + r.nodes

/-- Leftmost key in trie order, read in `O(1)` from root (`clang/state.c` / `nanodregg`). -/
def firstKey {V : Type} : Trie V → Option Hash
  | .empty => none
  | .leaf _ addr _ => some addr
  | .node _ _ rep _ _ => some rep

/-- All keys in `t`, left to right. -/
def keys {V : Type} : Trie V → List Hash
  | .empty => []
  | .leaf _ addr _ => [addr]
  | .node _ _ _ l r => l.keys ++ r.keys

/-- Sum a `Nat` measure across all leaf values in `t`. -/
def sumBy {V : Type} (f : V → Nat) : Trie V → Nat
  | .empty => 0
  | .leaf _ _ v => f v
  | .node _ _ _ l r => l.sumBy f + r.sumBy f

/-- First bit in `[d, hi)` where `a` and `b` differ. -/
def diverge (a b : Hash) (d hi : Nat) : Option Nat :=
  (List.range' d (hi - d)).find? fun i => a.bit i != b.bit i

/-- Trie-order comparison from bit `d` up to `256`. -/
def precedes (a b : Hash) (d : Nat) : Bool :=
  match diverge a b d 256 with
  | some c => !a.bit c
  | none => false

/-- Lookup `k` from bit depth `d`, checking skipped prefix bits against `rep`. -/
def getAt {V : Type} (k : Hash) : Nat → Trie V → Option V
  | _, .empty => none
  | _, .leaf _ addr val => if k = addr then some val else none
  | d, .node _ b rep l r =>
    match diverge k rep d b with
    | some _ => none
    | none =>
      if k.bit b then getAt k (b + 1) r else getAt k (b + 1) l

/-- Insert `(k, v)` from bit depth `d`, preserving cached leaf hashes on split. -/
def insAt {V : Type} [ValHash V] (k : Hash) (v : V) : Nat → Trie V → Trie V
  | _, .empty => mkLeaf k v
  | d, .leaf h addr val =>
    if k = addr then
      mkLeaf k v
    else
      match diverge k addr d 256 with
      | some c =>
        if k.bit c then
          mkNode c addr (.leaf h addr val) (mkLeaf k v)
        else
          mkNode c k (mkLeaf k v) (.leaf h addr val)
      | none => mkLeaf k v
  | d, .node h b rep l r =>
    match diverge k rep d b with
    | some c =>
      if k.bit c then
        mkNode c rep (.node h b rep l r) (mkLeaf k v)
      else
        mkNode c k (mkLeaf k v) (.node h b rep l r)
    | none =>
      if k.bit b then
        mkNode b rep l (insAt k v (b + 1) r)
      else
        mkNode b (if precedes k rep (b + 1) then k else rep) (insAt k v (b + 1) l) r

/-- Lookup `k` in `t`. -/
def get {V : Type} (t : Trie V) (k : Hash) : Option V :=
  getAt k 0 t

/-- Insert or overwrite `(k, v)` in `t`. -/
def insert {V : Type} [ValHash V] (t : Trie V) (k : Hash) (v : V) : Trie V :=
  insAt k v 0 t

/-! ## `MET` Walk Node Accounting & Dirty Batch Cell Accounting (`SPEC.md` §5, §6, §8) -/

/-- Nearest leaf reached by routing `addr`'s bits (`map_near` in `clang/state.c:113-125`),
paired with the number of internal nodes met (`MET`). -/
def nearWalk {V : Type} (t : Trie V) (addr : Hash) : Option Hash × Nat :=
  match t with
  | .empty => (none, 0)
  | .leaf _ a _ => (some a, 0)
  | .node _ b _ l r =>
    if addr.bit b then
      let (leaf?, n) := nearWalk r addr
      (leaf?, n + 1)
    else
      let (leaf?, n) := nearWalk l addr
      (leaf?, n + 1)

/-- Internal nodes met on a single map read (`map_get` / `map_near` in `clang/state.c`). -/
def walkNodes {V : Type} (t : Trie V) (addr : Hash) : Nat :=
  (nearWalk t addr).2

/-- Internal nodes met on `map_set`'s second walk (`clang/state.c:132-164`):
meets only internal nodes whose `splitBit < split`. -/
def walkSetNodes {V : Type} (t : Trie V) (split : Nat) (addr : Hash) : Nat :=
  match t with
  | .empty => 0
  | .leaf _ _ _ => 0
  | .node _ b _ l r =>
    if b < split then
      if addr.bit b then
        1 + walkSetNodes r split addr
      else
        1 + walkSetNodes l split addr
    else
      0

/-- Total `MET` internal nodes met by `state_set` (`clang/state.c:182-194`, `SPEC.md` §8):
first walk (`map_near`) plus second walk (`map_set` up to `split`). -/
def writeWalkNodes {V : Type} (t : Trie V) (addr : Hash) : Nat :=
  let (near?, met1) := nearWalk t addr
  match near? with
  | none => met1
  | some atAddr =>
    let split := (diverge addr atAddr 0 256).getD 256
    met1 + walkSetNodes t split addr

/-- Exact run-arena pair cells allocated by `map_set` (`clang/state.c:132-164`, `state.rs:256-306`):
- Empty map: `3` (`hash_val`) + `1` (`map_leaf`) = `4`
- Existing key (`split = 256`): `4 + 2 * walkSetNodes t 256 addr`
- New key (`split < 256`): `6 + 2 * walkSetNodes t split addr` (`hash_val` 3 + `map_leaf` 1 + split `map_node` 2 + 2 per ancestor). -/
def mapSetCells {V : Type} (t : Trie V) (addr : Hash) : Nat :=
  match (nearWalk t addr).1 with
  | none => 4
  | some atAddr =>
    let split := (diverge addr atAddr 0 256).getD 256
    (if split = 256 then 4 else 6) + 2 * walkSetNodes t split addr

/-- Cells written anew across a transaction's modified addresses `dirtyAddrs` in post-state `tAfter`
(`SPEC.md` §5 "The map" & §6 `keep` charge):
- Each dirty leaf writes `4 + bodyNewCells val` cells (`4` for the leaf pair + 3-cell `Hash` address).
- Each internal node above at least one dirty address is written **once** (`2` cells), even when
  several modified addresses share it! -/
def dirtyBatchCells {V : Type} (bodyNewCells : Hash → V → Nat)
    (tAfter : Trie V) (dirtyAddrs : List Hash) : Nat :=
  let addrs := dirtyAddrs.eraseDups
  let rec go : Trie V → List Hash → Nat
    | .empty, _ => 0
    | .leaf _ addr val, ds =>
      if addr ∈ ds then 4 + bodyNewCells addr val else 0
    | .node _ b _ l r, ds =>
      let dl := ds.filter fun a => !a.bit b
      let dr := ds.filter fun a => a.bit b
      if dl.isEmpty && dr.isEmpty then 0
      else 2 + go l dl + go r dr
  go tAfter addrs

/-! ## Unconditional Map Proofs (`get_empty`, `get_insert_same`, `get_insert_ne`) -/

private theorem find_range' (P : Nat → Bool) :
    ∀ (n d c : Nat), (List.range' d n).find? P = some c ↔
      d ≤ c ∧ c < d + n ∧ P c = true ∧ ∀ i, d ≤ i → i < c → P i = false
  | 0, _, _ => by
    simp only [List.range'_zero, List.find?_nil]
    constructor
    · intro h; nomatch h
    · rintro ⟨h1, h2, _⟩; omega
  | n + 1, d, c => by
    rw [List.range'_succ]
    cases hP : P d
    · simp only [List.find?_cons, hP]
      rw [find_range' P n (d + 1) c]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by omega, h3, fun i hi hic => ?_⟩
        rcases Nat.lt_or_eq_of_le hi with h | rfl
        · exact h4 i h hic
        · exact hP
      · rintro ⟨h1, h2, h3, h4⟩
        have hne : c ≠ d := by rintro rfl; rw [hP] at h3; cases h3
        exact ⟨by omega, by omega, h3, fun i hi hic => h4 i (by omega) hic⟩
    · simp only [List.find?_cons, hP, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨Nat.le_refl _, by omega, hP, fun i hi hic => absurd hic (by omega)⟩
      · rintro ⟨h1, _, _, h4⟩
        rcases Nat.lt_or_eq_of_le h1 with h | h
        · have := h4 d (Nat.le_refl _) h; rw [hP] at this; cases this
        · exact h

private theorem find_range'_none (P : Nat → Bool) (n d : Nat) :
    (List.range' d n).find? P = none ↔ ∀ i, d ≤ i → i < d + n → P i = false := by
  rw [List.find?_eq_none]
  constructor
  · intro h i h1 h2; simpa using h i (List.mem_range'_1.mpr ⟨h1, h2⟩)
  · intro h i hi; have := List.mem_range'_1.mp hi; simp [h i this.1 this.2]

theorem diverge_none {a b : Hash} {d hi : Nat} :
    diverge a b d hi = none ↔ ∀ i, d ≤ i → i < hi → a.bit i = b.bit i := by
  unfold diverge; rw [find_range'_none]
  constructor
  · intro h i h1 h2; simpa using h i h1 (by omega)
  · intro h i h1 h2; simp [h i h1 (by omega)]

theorem diverge_some {a b : Hash} {d hi c : Nat} :
    diverge a b d hi = some c ↔
      d ≤ c ∧ c < hi ∧ a.bit c ≠ b.bit c ∧ ∀ i, d ≤ i → i < c → a.bit i = b.bit i := by
  unfold diverge; rw [find_range']
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, by simpa using h3, fun i hi' hic => by simpa using h4 i hi' hic⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by omega, by simpa using h3, fun i hi' hic => by simpa using h4 i hi' hic⟩

private theorem bool_ne {x y : Bool} (h : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

private theorem diverge_congr {k a b : Hash} {d hi : Nat}
    (h : ∀ i, d ≤ i → i < hi → a.bit i = b.bit i) :
    diverge k a d hi = diverge k b d hi := by
  cases h1 : diverge k b d hi with
  | none =>
    rw [diverge_none] at h1 ⊢
    intro i hd hlt; rw [h1 i hd hlt, h i hd hlt]
  | some c =>
    rw [diverge_some] at h1 ⊢
    obtain ⟨h1a, h1b, h1c, h1d⟩ := h1
    exact ⟨h1a, h1b, by rwa [h c h1a h1b], fun i hd hic => by rw [h1d i hd hic, h i hd (by omega)]⟩

private theorem diverge_skip {a b : Hash} {d d' hi : Nat} (hd : d ≤ d')
    (h : ∀ i, d ≤ i → i < d' → a.bit i = b.bit i) :
    diverge a b d hi = diverge a b d' hi := by
  cases h1 : diverge a b d' hi with
  | none =>
    rw [diverge_none] at h1 ⊢
    intro i hdi hihi
    by_cases hl : i < d'
    · exact h i hdi hl
    · exact h1 i (by omega) hihi
  | some c =>
    rw [diverge_some] at h1 ⊢
    obtain ⟨ha, hb, hc, hg⟩ := h1
    refine ⟨by omega, hb, hc, fun i hdi hic => ?_⟩
    by_cases hl : i < d'
    · exact h i hdi hl
    · exact hg i (by omega) hic

private theorem diverge_widen {a b : Hash} {d hi hi' c : Nat}
    (h : diverge a b d hi = some c) (hle : hi ≤ hi') :
    diverge a b d hi' = some c := by
  obtain ⟨h1, h2, h3, h4⟩ := diverge_some.mp h
  exact diverge_some.mpr ⟨h1, by omega, h3, h4⟩

theorem diverge_some_of_ne {a b : Hash} {d : Nat}
    (hne : a ≠ b) (hag : ∀ i < d, a.bit i = b.bit i) :
    ∃ c, diverge a b d 256 = some c := by
  cases hd : diverge a b d 256 with
  | some c => exact ⟨c, rfl⟩
  | none =>
    exfalso
    apply hne
    apply Hash.eq_of_bit_eq
    intro i hi
    by_cases hlt : i < d
    · exact hag i hlt
    · exact diverge_none.mp hd i (by omega) hi

theorem getAt_insAt {V : Type} [ValHash V] (k k' : Hash) (v : V) :
    ∀ (d : Nat) (t : Trie V),
      (∀ i < d, k'.bit i = k.bit i) →
      getAt k' d (insAt k v d t) = if k' = k then some v else getAt k' d t
  | d, .empty, _ => by
    simp [insAt, mkLeaf, getAt]
  | d, .leaf h addr val, hag => by
    simp only [insAt]
    by_cases hka : k = addr
    · subst hka
      by_cases hk' : k' = k <;> simp [mkLeaf, getAt, hk']
    · simp only [hka, ↓reduceIte]
      cases hdiv : diverge k addr d 256 with
      | none =>
        have htail := diverge_none.mp hdiv
        have hk'_ne_addr : k' ≠ addr := by
          rintro rfl
          apply hka
          apply Hash.eq_of_bit_eq
          intro i hi
          by_cases hlt : i < d
          · exact (hag i hlt).symm
          · exact htail i (by omega) hi
        simp [mkLeaf, getAt, hk'_ne_addr]
      | some c =>
        obtain ⟨hdc, hc256, hkc, hpre⟩ := diverge_some.mp hdiv
        have hac : addr.bit c = !k.bit c := bool_ne (Ne.symm hkc)
        cases hkb : k.bit c
        · -- `k` goes left, `addr` goes right, `rep = k`
          simp only [hkb, Bool.false_eq_true, ↓reduceIte, mkNode, mkLeaf, getAt]
          cases h1 : diverge k' k d c with
          | some e =>
            obtain ⟨hde, _, hne, _⟩ := diverge_some.mp h1
            have hk'k : k' ≠ k := by rintro rfl; exact hne rfl
            have hk'a : k' ≠ addr := by
              rintro rfl
              exact hne (hpre e hde ‹e < c›).symm
            simp [hk'k, hk'a]
          | none =>
            cases h2 : k'.bit c
            · by_cases hk'k : k' = k
              · subst hk'k; simp
              · have hk'a : k' ≠ addr := by
                  rintro rfl; rw [hac, hkb] at h2; cases h2
                simp [hk'k, hk'a]
            · have hk'k : k' ≠ k := by rintro rfl; rw [hkb] at h2; cases h2
              simp [hk'k]
        · -- `k` goes right, `addr` goes left, `rep = addr`
          simp only [hkb, ↓reduceIte, mkNode, mkLeaf, getAt]
          cases h1 : diverge k' addr d c with
          | some e =>
            obtain ⟨hde, hec, hne, _⟩ := diverge_some.mp h1
            have hk'a : k' ≠ addr := by rintro rfl; exact hne rfl
            have hk'k : k' ≠ k := by
              rintro rfl
              exact hne (hpre e hde hec)
            simp [hk'k, hk'a]
          | none =>
            cases h2 : k'.bit c
            · have hk'k : k' ≠ k := by rintro rfl; rw [hkb] at h2; cases h2
              simp [hk'k]
            · by_cases hk'k : k' = k
              · subst hk'k; simp
              · have hk'a : k' ≠ addr := by
                  rintro rfl; rw [hac, hkb] at h2; cases h2
                simp [hk'k, hk'a]
  | d, .node h b rep l r, hag => by
    simp only [insAt]
    cases hdk : diverge k rep d b with
    | some c =>
      obtain ⟨hdc, hcb, hkc, hpre⟩ := diverge_some.mp hdk
      have hrc : rep.bit c = !k.bit c := bool_ne (Ne.symm hkc)
      have hsplit : ∀ (hk' : ∀ i, d ≤ i → i < c → k'.bit i = rep.bit i),
          k'.bit c = rep.bit c → diverge k' rep d b = diverge k' rep (c + 1) b :=
        fun hk' hc => diverge_skip (by omega) fun i hi hic =>
          if hlt : i < c then hk' i hi hlt else by rw [show i = c by omega]; exact hc
      have hout : ∀ (hk' : ∀ i, d ≤ i → i < c → k'.bit i = rep.bit i),
          k'.bit c ≠ rep.bit c → diverge k' rep d b = some c :=
        fun hk' hc => diverge_some.mpr ⟨hdc, hcb, hc, hk'⟩
      have hfar : ∀ e, diverge k' rep d c = some e → diverge k' rep d b = some e ∧ k' ≠ k := by
        intro e he
        obtain ⟨hde, hec, hne, _⟩ := diverge_some.mp he
        refine ⟨diverge_widen he (by omega), fun hkk => ?_⟩
        subst hkk; exact hne (hpre e hde hec)
      cases hkb : k.bit c
      · have hcong : diverge k' k d c = diverge k' rep d c := diverge_congr hpre
        simp only [hkb, Bool.false_eq_true, ↓reduceIte, mkNode, mkLeaf, getAt, hcong]
        cases h1 : diverge k' rep d c with
        | some e =>
          obtain ⟨h2, hne⟩ := hfar e h1
          simp [h2, hne]
        | none =>
          have hk' := diverge_none.mp h1
          cases h3 : k'.bit c
          · by_cases hkk : k' = k
            · subst hkk; simp
            · have : diverge k' rep d b = some c := hout hk' (by rw [h3, hrc, hkb]; decide)
              simp [this, hkk]
          · have hkk : k' ≠ k := by rintro rfl; rw [hkb] at h3; cases h3
            rw [hsplit hk' (by rw [h3, hrc, hkb]; rfl)]
            simp [hkk]
      · simp only [hkb, ↓reduceIte, mkNode, mkLeaf, getAt]
        cases h1 : diverge k' rep d c with
        | some e =>
          obtain ⟨h2, hne⟩ := hfar e h1
          simp [h2, hne]
        | none =>
          have hk' := diverge_none.mp h1
          cases h3 : k'.bit c
          · have hkk : k' ≠ k := by rintro rfl; rw [hkb] at h3; cases h3
            rw [hsplit hk' (by rw [h3, hrc, hkb]; rfl)]
            simp [hkk]
          · by_cases hkk : k' = k
            · subst hkk; simp
            · have : diverge k' rep d b = some c := hout hk' (by rw [h3, hrc, hkb]; decide)
              simp [this, hkk]
    | none =>
      have hagk := diverge_none.mp hdk
      cases hkb : k.bit b
      · have hcong : diverge k' (if precedes k rep (b + 1) then k else rep) d b =
            diverge k' rep d b := by
          split
          · exact diverge_congr hagk
          · rfl
        simp only [Bool.false_eq_true, ↓reduceIte, mkNode, getAt, hcong]
        cases h1 : diverge k' rep d b with
        | some e =>
          have hkk : k' ≠ k := by rintro rfl; rw [hdk] at h1; cases h1
          simp [hkk]
        | none =>
          have hagk' := diverge_none.mp h1
          cases h2 : k'.bit b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply getAt_insAt k k' v (b + 1) l
            intro i hi
            by_cases hlt : i < d
            · exact hag i hlt
            · by_cases hltb : i < b
              · exact (hagk' i (by omega) hltb).trans (hagk i (by omega) hltb).symm
              · have : i = b := by omega
                subst this; rw [h2, hkb]
          · have hkk : k' ≠ k := by rintro rfl; rw [hkb] at h2; cases h2
            simp [hkk]
      · simp only [↓reduceIte, mkNode, getAt]
        cases h1 : diverge k' rep d b with
        | some e =>
          have hkk : k' ≠ k := by rintro rfl; rw [hdk] at h1; cases h1
          simp [hkk]
        | none =>
          have hagk' := diverge_none.mp h1
          cases h2 : k'.bit b
          · have hkk : k' ≠ k := by rintro rfl; rw [hkb] at h2; cases h2
            simp [hkk]
          · simp only [↓reduceIte]
            apply getAt_insAt k k' v (b + 1) r
            intro i hi
            by_cases hlt : i < d
            · exact hag i hlt
            · by_cases hltb : i < b
              · exact (hagk' i (by omega) hltb).trans (hagk i (by omega) hltb).symm
              · have : i = b := by omega
                subst this; rw [h2, hkb]

@[simp] theorem get_empty {V : Type} (k : Hash) : (Trie.empty : Trie V).get k = none := rfl

/-- Unconditional lookup-after-insert for any key pair. -/
theorem get_insert {V : Type} [ValHash V] (t : Trie V) (k k' : Hash) (v : V) :
    (t.insert k v).get k' = if k' = k then some v else t.get k' :=
  getAt_insAt k k' v 0 t (fun _ h => absurd h (by omega))

@[simp] theorem get_insert_same {V : Type} [ValHash V] (t : Trie V) (k : Hash) (v : V) :
    (t.insert k v).get k = some v := by
  simp [get_insert]

theorem get_insert_ne {V : Type} [ValHash V] (t : Trie V) {k k' : Hash} (v : V) (hne : k' ≠ k) :
    (t.insert k v).get k' = t.get k' := by
  simp [get_insert, hne]

/-! ## Canonical Trie Invariant, `nodes_eq_entries_sub_one`, and `sumBy_insert` -/

/-- Canonical non-empty subtree invariant starting from bit depth `d`. -/
def SubtreeCanonical {V : Type} [ValHash V] : Nat → Trie V → Prop
  | _, .empty => False
  | d, .leaf h addr val => d ≤ 256 ∧ h = leafHash addr val
  | d, .node h b rep l r =>
    d ≤ b ∧ b < 256 ∧
    h = nodeHash b l.rootHash r.rootHash ∧
    l.firstKey = some rep ∧
    SubtreeCanonical (b + 1) l ∧
    SubtreeCanonical (b + 1) r ∧
    (∀ x ∈ l.keys, (∀ i, d ≤ i → i < b → x.bit i = rep.bit i) ∧ x.bit b = false) ∧
    (∀ x ∈ r.keys, (∀ i, d ≤ i → i < b → x.bit i = rep.bit i) ∧ x.bit b = true)

/-- Canonical full trie: either `.empty` or a `SubtreeCanonical 0` tree. -/
def Canonical {V : Type} [ValHash V] (t : Trie V) : Prop :=
  t = .empty ∨ SubtreeCanonical 0 t

theorem Canonical.empty {V : Type} [ValHash V] : Canonical (Trie.empty : Trie V) :=
  .inl rfl

theorem SubtreeCanonical.entries_pos {V : Type} [ValHash V] :
    ∀ {d : Nat} {t : Trie V}, SubtreeCanonical d t → 0 < t.entries
  | _, .empty, h => nomatch h
  | _, .leaf _ _ _, _ => by simp [entries]
  | _, .node _ _ _ l r, ⟨_, _, _, _, hl, hr, _, _⟩ => by
    have := hl.entries_pos
    have := hr.entries_pos
    simp [entries]; omega

theorem SubtreeCanonical.nodes_add_one {V : Type} [ValHash V] :
    ∀ {d : Nat} {t : Trie V}, SubtreeCanonical d t → t.nodes + 1 = t.entries
  | _, .empty, h => nomatch h
  | _, .leaf _ _ _, _ => rfl
  | _, .node _ _ _ l r, ⟨_, _, _, _, hl, hr, _, _⟩ => by
    have ihl := hl.nodes_add_one
    have ihr := hr.nodes_add_one
    simp only [nodes, entries]
    omega

/-- `SPEC.md` §5: A non-empty canonical trie with `n` entries has `n - 1` internal nodes
(and `0 = 0 - 1` on `.empty`, so `t.nodes = t.entries - 1` holds for all canonical tries). -/
theorem nodes_eq_entries_sub_one {V : Type} [ValHash V] {t : Trie V}
    (hc : Canonical t) : t.nodes = t.entries - 1 := by
  rcases hc with rfl | hsub
  · rfl
  · have := hsub.nodes_add_one
    omega

theorem nodes_add_one_eq_entries {V : Type} [ValHash V] {t : Trie V}
    (hc : Canonical t) (hne : t ≠ .empty) : t.nodes + 1 = t.entries := by
  rcases hc with rfl | hsub
  · exact absurd rfl hne
  · exact hsub.nodes_add_one

private theorem firstKey_mem_keys {V : Type} [ValHash V] :
    ∀ {t : Trie V} {x : Hash}, (∃ d, SubtreeCanonical d t) → t.firstKey = some x → x ∈ t.keys
  | .empty, _, ⟨_, h⟩, _ => nomatch h
  | .leaf _ _ _, _, _, hf => by simp [firstKey, keys] at hf ⊢; exact hf.symm
  | .node _ b _ l _, _, ⟨_, _, _, _, hrep, hl, _, _, _⟩, hf => by
    simp only [firstKey, Option.some.injEq] at hf
    subst hf
    exact List.mem_append_left _ (firstKey_mem_keys ⟨b + 1, hl⟩ hrep)

private theorem keys_insAt_subset {V : Type} [ValHash V] (k : Hash) (v : V) :
    ∀ (d : Nat) (t : Trie V) (x : Hash), x ∈ (insAt k v d t).keys → x = k ∨ x ∈ t.keys
  | _, .empty, x, hx => by simp [insAt, mkLeaf, keys] at hx; exact .inl hx
  | d, .leaf h addr val, x, hx => by
    simp only [insAt] at hx
    by_cases hka : k = addr
    · subst hka; simp [mkLeaf, keys] at hx; exact .inl hx
    · simp only [hka, ↓reduceIte] at hx
      cases hdiv : diverge k addr d 256 with
      | none => rw [hdiv] at hx; simp [mkLeaf, keys] at hx; exact .inl hx
      | some c =>
        rw [hdiv] at hx; dsimp only at hx
        cases hkb : k.bit c <;> rw [hkb] at hx <;> simp [mkNode, mkLeaf, keys] at hx <;>
          rcases hx with rfl | rfl
        · exact .inl rfl
        · exact .inr (by simp [keys])
        · exact .inr (by simp [keys])
        · exact .inl rfl
  | d, .node h b rep l r, x, hx => by
    simp only [insAt] at hx
    cases hdiv : diverge k rep d b with
    | some c =>
      rw [hdiv] at hx; dsimp only at hx
      cases hkb : k.bit c <;> rw [hkb] at hx <;> simp [mkNode, mkLeaf, keys] at hx
      · rcases hx with rfl | hx'
        · exact .inl rfl
        · exact .inr (by simp [keys, hx'])
      · rcases hx with hxl | hxr | rfl
        · exact .inr (by simp [keys, hxl])
        · exact .inr (by simp [keys, hxr])
        · exact .inl rfl
    | none =>
      rw [hdiv] at hx; dsimp only at hx
      cases hkb : k.bit b <;> rw [hkb] at hx <;> simp [mkNode, keys] at hx
      · rcases hx with hxl | hxr
        · rcases keys_insAt_subset k v (b + 1) l x hxl with rfl | hxl'
          · exact .inl rfl
          · exact .inr (List.mem_append_left _ hxl')
        · exact .inr (List.mem_append_right _ hxr)
      · rcases hx with hxl | hxr
        · exact .inr (List.mem_append_left _ hxl)
        · rcases keys_insAt_subset k v (b + 1) r x hxr with rfl | hxr'
          · exact .inl rfl
          · exact .inr (List.mem_append_right _ hxr')

private theorem insAt_canonical_bundle {V : Type} [ValHash V] (k : Hash) (v : V) :
    ∀ (d : Nat) (t : Trie V) (first : Hash),
      SubtreeCanonical d t →
      t.firstKey = some first →
      (∀ x ∈ t.keys, ∀ i < d, k.bit i = x.bit i) →
      SubtreeCanonical d (insAt k v d t) ∧
      (insAt k v d t).firstKey = some (if precedes k first d then k else first)
  | _, .empty, _, hsub, _, _ => nomatch hsub
  | d, .leaf h addr val, first, ⟨hd256, hh⟩, hfirst, hag => by
    simp only [firstKey, Option.some.injEq] at hfirst
    subst hfirst
    simp only [insAt]
    by_cases hka : k = addr
    · subst hka
      have hprec : precedes k k d = false := by
        unfold precedes
        rw [diverge_none.mpr (fun _ _ _ => rfl)]
      simp [hprec, SubtreeCanonical, mkLeaf, leafHash, hd256, firstKey]
    · simp only [hka, ↓reduceIte]
      have hag_addr : ∀ i < d, k.bit i = addr.bit i := hag addr (by simp [keys])
      obtain ⟨c, hc⟩ := diverge_some_of_ne hka hag_addr
      rw [hc]
      obtain ⟨hdc, hc256, hkc, hpre⟩ := diverge_some.mp hc
      have hac : addr.bit c = !k.bit c := bool_ne (Ne.symm hkc)
      have hprec : precedes k addr d = !k.bit c := by simp [precedes, hc]
      cases hkb : k.bit c
      · simp only [hkb, Bool.false_eq_true, ↓reduceIte, hprec, Bool.not_false]
        refine ⟨⟨hdc, hc256, rfl, rfl, ⟨by omega, rfl⟩, ⟨by omega, hh⟩, ?_, ?_⟩, rfl⟩
        · intro x hx; simp [mkLeaf, keys] at hx; subst hx
          exact ⟨fun _ _ _ => rfl, hkb⟩
        · intro x hx; simp [keys] at hx; subst hx
          exact ⟨fun i hi hic => (hpre i hi hic).symm, by simp [hac, hkb]⟩
      · simp only [hkb, ↓reduceIte, hprec, Bool.not_true]
        refine ⟨⟨hdc, hc256, rfl, rfl, ⟨by omega, hh⟩, ⟨by omega, rfl⟩, ?_, ?_⟩, rfl⟩
        · intro x hx; simp [keys] at hx; subst hx
          exact ⟨fun _ _ _ => rfl, by simp [hac, hkb]⟩
        · intro x hx; simp [mkLeaf, keys] at hx; subst hx
          exact ⟨fun i hi hic => hpre i hi hic, hkb⟩
  | d, .node h b rep l r, first, hsub, hfirst, hag => by
    simp only [firstKey, Option.some.injEq] at hfirst
    subst hfirst
    obtain ⟨hdb, hb256, hh, hrep, hl, hr, hlk, hrk⟩ := hsub
    have hrep_in_l : rep ∈ l.keys := firstKey_mem_keys ⟨b + 1, hl⟩ hrep
    have hrep_bit_b : rep.bit b = false := (hlk rep hrep_in_l).2
    have hall_agree : ∀ x ∈ (Trie.node h b rep l r).keys, ∀ i, d ≤ i → i < b → x.bit i = rep.bit i := by
      intro x hx i hdi hib
      rcases List.mem_append.mp hx with hxl | hxr
      · exact (hlk x hxl).1 i hdi hib
      · exact (hrk x hxr).1 i hdi hib
    simp only [insAt]
    cases hdk : diverge k rep d b with
    | some c =>
      obtain ⟨hdc, hcb, hkc, hpre⟩ := diverge_some.mp hdk
      have hrc : rep.bit c = !k.bit c := bool_ne (Ne.symm hkc)
      have hdk256 : diverge k rep d 256 = some c := diverge_widen hdk (by omega)
      have hprec : precedes k rep d = !k.bit c := by simp [precedes, hdk256]
      have hsub_c1 : SubtreeCanonical (c + 1) (.node h b rep l r) := by
        refine ⟨by omega, hb256, hh, hrep, hl, hr, ?_, ?_⟩
        · intro x hx; exact ⟨fun i hi hib => (hlk x hx).1 i (by omega) hib, (hlk x hx).2⟩
        · intro x hx; exact ⟨fun i hi hib => (hrk x hx).1 i (by omega) hib, (hrk x hx).2⟩
      cases hkb : k.bit c
      · simp only [hkb, Bool.false_eq_true, ↓reduceIte, hprec, Bool.not_false]
        refine ⟨⟨hdc, by omega, rfl, rfl, ⟨by omega, rfl⟩, hsub_c1, ?_, ?_⟩, rfl⟩
        · intro x hx; simp [mkLeaf, keys] at hx; subst hx
          exact ⟨fun _ _ _ => rfl, hkb⟩
        · intro x hx
          refine ⟨fun i hi hic => (hall_agree x hx i hi (by omega)).trans (hpre i hi hic).symm, ?_⟩
          rw [hall_agree x hx c hdc hcb, hrc, hkb]; rfl
      · simp only [hkb, ↓reduceIte, hprec, Bool.not_true]
        refine ⟨⟨hdc, by omega, rfl, rfl, hsub_c1, ⟨by omega, rfl⟩, ?_, ?_⟩, rfl⟩
        · intro x hx
          refine ⟨fun i hi hic => hall_agree x hx i hi (by omega), ?_⟩
          rw [hall_agree x hx c hdc hcb, hrc, hkb]; rfl
        · intro x hx; simp [mkLeaf, keys] at hx; subst hx
          exact ⟨fun i hi hic => hpre i hi hic, hkb⟩
    | none =>
      have hagk := diverge_none.mp hdk
      cases hkb : k.bit b
      · -- `k` goes left into `l`
        have hag_l : ∀ x ∈ l.keys, ∀ i < b + 1, k.bit i = x.bit i := by
          intro x hx i hi
          by_cases hlt : i < d
          · exact hag x (List.mem_append_left _ hx) i hlt
          · by_cases hltb : i < b
            · exact (hagk i (by omega) hltb).trans ((hlk x hx).1 i (by omega) hltb).symm
            · have : i = b := by omega
              subst this; rw [hkb, (hlk x hx).2]
        obtain ⟨hl'_sub, hl'_first⟩ := insAt_canonical_bundle k v (b + 1) l rep hl hrep hag_l
        have hprec_eq : precedes k rep d = precedes k rep (b + 1) := by
          unfold precedes
          rw [diverge_skip (d := d) (d' := b + 1) (by omega)]
          intro i hdi hi
          by_cases hltb : i < b
          · exact hagk i hdi hltb
          · have : i = b := by omega
            subst this; rw [hkb, hrep_bit_b]
        simp only [Bool.false_eq_true, ↓reduceIte, hprec_eq]
        let rep' := if precedes k rep (b + 1) then k else rep
        have hrep'_agree : ∀ i, d ≤ i → i < b → rep'.bit i = rep.bit i := by
          intro i hdi hib
          dsimp [rep']
          split
          · exact hagk i hdi hib
          · rfl
        refine ⟨⟨hdb, hb256, rfl, hl'_first, hl'_sub, hr, ?_, ?_⟩, rfl⟩
        · intro x hx
          rcases keys_insAt_subset k v (b + 1) l x hx with rfl | hxl
          · exact ⟨fun i hdi hib => (hagk i hdi hib).trans (hrep'_agree i hdi hib).symm, hkb⟩
          · exact ⟨fun i hdi hib => ((hlk x hxl).1 i hdi hib).trans (hrep'_agree i hdi hib).symm,
              (hlk x hxl).2⟩
        · intro x hx
          exact ⟨fun i hdi hib => ((hrk x hx).1 i hdi hib).trans (hrep'_agree i hdi hib).symm,
            (hrk x hx).2⟩
      · -- `k` goes right into `r`
        have hag_r : ∀ x ∈ r.keys, ∀ i < b + 1, k.bit i = x.bit i := by
          intro x hx i hi
          by_cases hlt : i < d
          · exact hag x (List.mem_append_right _ hx) i hlt
          · by_cases hltb : i < b
            · exact (hagk i (by omega) hltb).trans ((hrk x hx).1 i (by omega) hltb).symm
            · have : i = b := by omega
              subst this; rw [hkb, (hrk x hx).2]
        have hr_first_ex : ∃ rf, r.firstKey = some rf := by
          cases r with
          | empty => nomatch hr
          | leaf _ a _ => exact ⟨a, rfl⟩
          | node _ _ rp _ _ => exact ⟨rp, rfl⟩
        obtain ⟨rf, hrf⟩ := hr_first_ex
        obtain ⟨hr'_sub, _⟩ := insAt_canonical_bundle k v (b + 1) r rf hr hrf hag_r
        have hdk_b : diverge k rep d 256 = some b := by
          refine diverge_some.mpr ⟨hdb, hb256, ?_, hagk⟩
          rw [hkb, hrep_bit_b]; decide
        have hprec : precedes k rep d = false := by
          simp [precedes, hdk_b, hkb]
        simp only [↓reduceIte, hprec]
        refine ⟨⟨hdb, hb256, rfl, hrep, hl, hr'_sub, hlk, ?_⟩, rfl⟩
        intro x hx
        rcases keys_insAt_subset k v (b + 1) r x hx with rfl | hxr
        · exact ⟨hagk, hkb⟩
        · exact hrk x hxr

/-- Inserting into a `Canonical` trie preserves `Canonical`. -/
theorem Canonical.insert {V : Type} [ValHash V] {t : Trie V}
    (hc : Canonical t) (k : Hash) (v : V) : Canonical (t.insert k v) := by
  rcases hc with rfl | hsub
  · exact .inr ⟨by omega, rfl⟩
  · have hfirst : ∃ f, t.firstKey = some f := by
      cases t with
      | empty => nomatch hsub
      | leaf _ a _ => exact ⟨a, rfl⟩
      | node _ _ rp _ _ => exact ⟨rp, rfl⟩
    obtain ⟨f, hf⟩ := hfirst
    exact .inr (insAt_canonical_bundle k v 0 t f hsub hf (fun _ _ _ hi => absurd hi (by omega))).1

/-- Exact conservation of `sumBy` across `insert` on any `Canonical` trie! -/
private theorem sumBy_insAt {V : Type} [ValHash V] (f : V → Nat) (k : Hash) (v : V) :
    ∀ (d : Nat) (t : Trie V),
      SubtreeCanonical d t →
      (∀ x ∈ t.keys, ∀ i < d, k.bit i = x.bit i) →
      (insAt k v d t).sumBy f + (match getAt k d t with | some old => f old | none => 0) =
        t.sumBy f + f v
  | _, .empty, hsub, _ => nomatch hsub
  | d, .leaf h addr val, _, hag => by
    simp only [insAt, getAt]
    by_cases hka : k = addr
    · subst hka
      simp [mkLeaf, sumBy, Nat.add_comm]
    · simp only [hka, ↓reduceIte]
      obtain ⟨c, hc⟩ := diverge_some_of_ne hka (hag addr (by simp [keys]))
      rw [hc]
      dsimp only
      cases hkb : k.bit c <;> simp [mkNode, mkLeaf, sumBy, Nat.add_comm]
  | d, .node h b rep l r, ⟨_, _, _, _, hl, hr, hlk, hrk⟩, hag => by
    simp only [insAt, getAt]
    cases hdk : diverge k rep d b with
    | some c =>
      dsimp only
      cases hkb : k.bit c <;> simp [mkNode, mkLeaf, sumBy]; omega
    | none =>
      dsimp only
      have hagk := diverge_none.mp hdk
      cases hkb : k.bit b
      · simp only [Bool.false_eq_true, ↓reduceIte, mkNode, sumBy]
        have hag_l : ∀ x ∈ l.keys, ∀ i < b + 1, k.bit i = x.bit i := by
          intro x hx i hi
          by_cases hlt : i < d
          · exact hag x (List.mem_append_left _ hx) i hlt
          · by_cases hltb : i < b
            · exact (hagk i (by omega) hltb).trans ((hlk x hx).1 i (by omega) hltb).symm
            · have : i = b := by omega
              subst this; rw [hkb, (hlk x hx).2]
        have ih := sumBy_insAt f k v (b + 1) l hl hag_l
        omega
      · simp only [↓reduceIte, mkNode, sumBy]
        have hag_r : ∀ x ∈ r.keys, ∀ i < b + 1, k.bit i = x.bit i := by
          intro x hx i hi
          by_cases hlt : i < d
          · exact hag x (List.mem_append_right _ hx) i hlt
          · by_cases hltb : i < b
            · exact (hagk i (by omega) hltb).trans ((hrk x hx).1 i (by omega) hltb).symm
            · have : i = b := by omega
              subst this; rw [hkb, (hrk x hx).2]
        have ih := sumBy_insAt f k v (b + 1) r hr hag_r
        omega

theorem sumBy_insert {V : Type} [ValHash V] (f : V → Nat) {t : Trie V}
    (hc : Canonical t) (k : Hash) (v : V) :
    (t.insert k v).sumBy f + (match t.get k with | some old => f old | none => 0) =
      t.sumBy f + f v := by
  rcases hc with rfl | hsub
  · simp [insert, insAt, mkLeaf, get, getAt, sumBy]
  · exact sumBy_insAt f k v 0 t hsub (fun _ _ _ hi => absurd hi (by omega))

/-! ## Constructive `root_collision_extractor` (`0 Classical.choice`) -/

/-- Top-level SHA3-256 preimage of a trie node. -/
def topPreimage {V : Type} [ValHash V] : Trie V → ByteArray
  | .empty => emptyPreimage
  | .leaf _ addr val => leafPreimage addr (valDigest val)
  | .node _ b _ l r => nodePreimage b l.rootHash r.rootHash

theorem rootHash_eq_sha3_topPreimage {V : Type} [ValHash V] {t : Trie V}
    (hc : Canonical t) : t.rootHash = Crypto.sha3_256 (topPreimage t) := by
  rcases hc with rfl | hsub
  · rfl
  · cases t with
    | empty => nomatch hsub
    | leaf h a v => exact hsub.2
    | node h b rep l r => exact hsub.2.2.1

/-- Constructive collision finder: given two distinct canonical tries with equal `rootHash`,
returns a concrete pair `(b₁, b₂)` of distinct `ByteArray` preimages colliding under `sha3_256`. -/
def rootCollisionFind {V : Type} [DecidableEq V] [ValHash V] :
    Trie V → Trie V → Option (ByteArray × ByteArray)
  | .leaf _ a1 v1, .leaf _ a2 v2 =>
    if a1 = a2 ∧ valDigest v1 = valDigest v2 then
      if v1 = v2 then none
      else some (ValHash.encode v1, ValHash.encode v2)
    else
      some (leafPreimage a1 (valDigest v1), leafPreimage a2 (valDigest v2))
  | .node _ b1 _ l1 r1, .node _ b2 _ l2 r2 =>
    if b1 = b2 ∧ l1.rootHash = l2.rootHash ∧ r1.rootHash = r2.rootHash then
      if l1 ≠ l2 then rootCollisionFind l1 l2
      else if r1 ≠ r2 then rootCollisionFind r1 r2
      else none
    else
      some (nodePreimage b1 l1.rootHash r1.rootHash, nodePreimage b2 l2.rootHash r2.rootHash)
  | t1, t2 =>
    if topPreimage t1 = topPreimage t2 then none
    else some (topPreimage t1, topPreimage t2)

private theorem canonical_child_left {V : Type} [ValHash V] {d : Nat}
    {h : Hash} {b : Nat} {rep : Hash} {l r : Trie V}
    (hsub : SubtreeCanonical d (.node h b rep l r)) : SubtreeCanonical (b + 1) l :=
  hsub.2.2.2.2.1

private theorem canonical_child_right {V : Type} [ValHash V] {d : Nat}
    {h : Hash} {b : Nat} {rep : Hash} {l r : Trie V}
    (hsub : SubtreeCanonical d (.node h b rep l r)) : SubtreeCanonical (b + 1) r :=
  hsub.2.2.2.2.2.1

private theorem rootCollisionFind_subtree {V : Type} [DecidableEq V] [ValHash V] :
    ∀ {d1 d2 : Nat} {t1 t2 : Trie V},
      SubtreeCanonical d1 t1 →
      SubtreeCanonical d2 t2 →
      t1 ≠ t2 →
      t1.rootHash = t2.rootHash →
      ∃ b1 b2 : ByteArray,
        rootCollisionFind t1 t2 = some (b1, b2) ∧
        b1 ≠ b2 ∧
        Crypto.sha3_256 b1 = Crypto.sha3_256 b2
  | _, _, .empty, _, hs1, _, _, _ => nomatch hs1
  | _, _, _, .empty, _, hs2, _, _ => nomatch hs2
  | _, _, .leaf h1 a1 v1, .node h2 b2 rep2 l2 r2, hs1, hs2, _, hroot => by
    have hsz : (leafPreimage a1 (valDigest v1)).size ≠
        (nodePreimage b2 l2.rootHash r2.rootHash).size := by
      rw [leafPreimage_size, nodePreimage_size]; decide
    have hne_pre : leafPreimage a1 (valDigest v1) ≠ nodePreimage b2 l2.rootHash r2.rootHash :=
      fun heq => hsz (congrArg ByteArray.size heq)
    refine ⟨_, _, ?_, hne_pre, ?_⟩
    · simp [rootCollisionFind, topPreimage, hne_pre]
    · have hh1 : h1 = Crypto.sha3_256 (leafPreimage a1 (valDigest v1)) := hs1.2
      have hh2 : h2 = Crypto.sha3_256 (nodePreimage b2 l2.rootHash r2.rootHash) := hs2.2.2.1
      simpa [rootHash, hh1, hh2] using hroot
  | _, _, .node h1 b1 rep1 l1 r1, .leaf h2 a2 v2, hs1, hs2, _, hroot => by
    have hsz : (nodePreimage b1 l1.rootHash r1.rootHash).size ≠
        (leafPreimage a2 (valDigest v2)).size := by
      rw [nodePreimage_size, leafPreimage_size]; decide
    have hne_pre : nodePreimage b1 l1.rootHash r1.rootHash ≠ leafPreimage a2 (valDigest v2) :=
      fun heq => hsz (congrArg ByteArray.size heq)
    refine ⟨_, _, ?_, hne_pre, ?_⟩
    · simp [rootCollisionFind, topPreimage, hne_pre]
    · have hh1 : h1 = Crypto.sha3_256 (nodePreimage b1 l1.rootHash r1.rootHash) := hs1.2.2.1
      have hh2 : h2 = Crypto.sha3_256 (leafPreimage a2 (valDigest v2)) := hs2.2
      simpa [rootHash, hh1, hh2] using hroot
  | _, _, .leaf h1 a1 v1, .leaf h2 a2 v2, hs1, hs2, hne, hroot => by
    simp only [rootCollisionFind]
    have hh_eq : h1 = h2 := hroot
    if had : a1 = a2 ∧ valDigest v1 = valDigest v2 then
      obtain ⟨ha, hvd⟩ := had
      have hv_ne : v1 ≠ v2 := by
        intro hv; apply hne; subst hh_eq ha hv; rfl
      simp only [ha, hvd, and_self, ↓reduceIte, hv_ne]
      refine ⟨ValHash.encode v1, ValHash.encode v2, rfl, ?_, hvd⟩
      intro henc; exact hv_ne (ValHash.encode_inj henc)
    else
      simp only [had, ↓reduceIte]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · intro heq; exact had (leafPreimage_inj heq)
      · have hh1 : h1 = Crypto.sha3_256 (leafPreimage a1 (valDigest v1)) := hs1.2
        have hh2 : h2 = Crypto.sha3_256 (leafPreimage a2 (valDigest v2)) := hs2.2
        simpa [rootHash, hh1, hh2] using hroot
  | _, _, .node h1 b1 rep1 l1 r1, .node h2 b2 rep2 l2 r2, hs1, hs2, hne, hroot => by
    simp only [rootCollisionFind]
    have hh_eq : h1 = h2 := hroot
    if hsame : b1 = b2 ∧ l1.rootHash = l2.rootHash ∧ r1.rootHash = r2.rootHash then
      obtain ⟨hb, hlr, hrr⟩ := hsame
      simp only [hb, hlr, hrr, and_self, ↓reduceIte]
      if hl_ne : l1 ≠ l2 then
        rw [ite_eq_left_iff.mpr fun h => absurd hl_ne h]
        exact rootCollisionFind_subtree (canonical_child_left hs1) (canonical_child_left hs2) hl_ne hlr
      else
        have hl_eq : l1 = l2 := Decidable.of_not_not hl_ne
        have hr_ne : r1 ≠ r2 := by
          intro hr_eq
          apply hne
          have hrep1 : l1.firstKey = some rep1 := hs1.2.2.2.1
          have hrep2 : l2.firstKey = some rep2 := hs2.2.2.2.1
          rw [hl_eq] at hrep1
          have hrep_eq : rep1 = rep2 := Option.some.inj (hrep1.symm.trans hrep2)
          subst hh_eq hb hl_eq hr_eq hrep_eq
          rfl
        rw [ite_eq_right_iff.mpr fun h => absurd h hl_ne,
            ite_eq_left_iff.mpr fun h => absurd hr_ne h]
        exact rootCollisionFind_subtree (canonical_child_right hs1) (canonical_child_right hs2) hr_ne hrr
    else
      simp only [hsame, ↓reduceIte]
      refine ⟨_, _, rfl, ?_, ?_⟩
      · intro heq
        have hb1 : b1 < 65536 := by have := hs1.2.1; omega
        have hb2 : b2 < 65536 := by have := hs2.2.1; omega
        exact hsame (nodePreimage_inj hb1 hb2 heq)
      · have hh1 : h1 = Crypto.sha3_256 (nodePreimage b1 l1.rootHash r1.rootHash) := hs1.2.2.1
        have hh2 : h2 = Crypto.sha3_256 (nodePreimage b2 l2.rootHash r2.rootHash) := hs2.2.2.1
        simpa [rootHash, hh1, hh2] using hroot

/-- Soundness of `rootCollisionFind`: any two distinct canonical tries with equal `rootHash`
cause `rootCollisionFind` to output `some (b1, b2)` with `b1 ≠ b2` and `sha3_256 b1 = sha3_256 b2`. -/
theorem root_collision_find_sound {V : Type} [DecidableEq V] [ValHash V]
    {t1 t2 : Trie V} (hc1 : Canonical t1) (hc2 : Canonical t2)
    (hne : t1 ≠ t2) (hroot : t1.rootHash = t2.rootHash) :
    ∃ b1 b2 : ByteArray,
      rootCollisionFind t1 t2 = some (b1, b2) ∧
      b1 ≠ b2 ∧
      Crypto.sha3_256 b1 = Crypto.sha3_256 b2 := by
  rcases hc1 with rfl | hs1
  · rcases hc2 with rfl | hs2
    · exact absurd rfl hne
    · cases t2 with
      | empty => nomatch hs2
      | leaf h2 a2 v2 =>
        have hne_pre : emptyPreimage ≠ leafPreimage a2 (valDigest v2) := by
          intro heq
          have := congrArg ByteArray.size heq
          rw [emptyPreimage_size, leafPreimage_size] at this
          omega
        refine ⟨_, _, ?_, hne_pre, ?_⟩
        · simp [rootCollisionFind, topPreimage, hne_pre]
        · have hh2 : h2 = leafHash a2 v2 := hs2.2
          simpa [rootHash, emptyHash, leafHash, hh2] using hroot
      | node h2 b2 rep2 l2 r2 =>
        have hne_pre : emptyPreimage ≠ nodePreimage b2 l2.rootHash r2.rootHash := by
          intro heq
          have := congrArg ByteArray.size heq
          rw [emptyPreimage_size, nodePreimage_size] at this
          omega
        refine ⟨_, _, ?_, hne_pre, ?_⟩
        · simp [rootCollisionFind, topPreimage, hne_pre]
        · have hh2 : h2 = nodeHash b2 l2.rootHash r2.rootHash := hs2.2.2.1
          simpa [rootHash, emptyHash, nodeHash, hh2] using hroot
  · rcases hc2 with rfl | hs2
    · cases t1 with
      | empty => nomatch hs1
      | leaf h1 a1 v1 =>
        have hne_pre : leafPreimage a1 (valDigest v1) ≠ emptyPreimage := by
          intro heq
          have := congrArg ByteArray.size heq
          rw [leafPreimage_size, emptyPreimage_size] at this
          omega
        refine ⟨_, _, ?_, hne_pre, ?_⟩
        · simp [rootCollisionFind, topPreimage, hne_pre]
        · have hh1 : h1 = leafHash a1 v1 := hs1.2
          simpa [rootHash, emptyHash, leafHash, hh1] using hroot
      | node h1 b1 rep1 l1 r1 =>
        have hne_pre : nodePreimage b1 l1.rootHash r1.rootHash ≠ emptyPreimage := by
          intro heq
          have := congrArg ByteArray.size heq
          rw [nodePreimage_size, emptyPreimage_size] at this
          omega
        refine ⟨_, _, ?_, hne_pre, ?_⟩
        · simp [rootCollisionFind, topPreimage, hne_pre]
        · have hh1 : h1 = nodeHash b1 l1.rootHash r1.rootHash := hs1.2.2.1
          simpa [rootHash, emptyHash, nodeHash, hh1] using hroot
    · exact rootCollisionFind_subtree hs1 hs2 hne hroot

/-- Constructive `Type`-valued SHA3-256 collision extractor (`0 Classical.choice`):
two distinct canonical tries with equal `rootHash` constructively yield a pair `(b₁, b₂)` of
distinct byte strings with `sha3_256 b₁ = sha3_256 b₂`. -/
def root_collision_extractor {V : Type} [DecidableEq V] [ValHash V]
    (t1 t2 : Trie V) (hc1 : Canonical t1) (hc2 : Canonical t2)
    (hne : t1 ≠ t2) (hroot : t1.rootHash = t2.rootHash) :
    { p : ByteArray × ByteArray // p.1 ≠ p.2 ∧ Crypto.sha3_256 p.1 = Crypto.sha3_256 p.2 } :=
  match h : rootCollisionFind t1 t2 with
  | some p =>
    ⟨p, by
      obtain ⟨b1, b2, hf, hne_b, hcol⟩ := root_collision_find_sound hc1 hc2 hne hroot
      rw [h] at hf
      injection hf with hp
      subst hp
      exact ⟨hne_b, hcol⟩⟩
  | none =>
    False.elim (by
      obtain ⟨b1, b2, hf, _, _⟩ := root_collision_find_sound hc1 hc2 hne hroot
      rw [h] at hf
      cases hf)

end Trie
end Kindliad.State
