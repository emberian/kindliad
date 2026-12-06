//! Canonical LSB-bit crit-bit state map (`state.c` & `vm.c` exact match), Genesis Book setup,
//! canonical SHA3-256 off-wire state root, and `WitnessedReceipt`.

use kindliad_jit::{
    book_load, val_peel, Book, BookDef, Heap, TypeNode, TypeTag, Val, BODY_TYPE_BIT, HIGH, UNIT,
};
use kindliad_sha3::{hash_bit, hash_from, sha3_256, Hash, SpecMode};

use crate::wire::Sha3Hasher;

/// Genesis Book definitions (`@0 Hash`, `@1 Data`, `@2 Actn`) matching `vm.c`.
pub const GENESIS_SOURCE: &str = "\
Hash = U64 & U64 & U64 & U64;\n\
Data = μX. ⊤ | U64 & X;\n\
Actn = Data | (U64 & U64 & U64 & Data) | (Hash & U64 & Data) | Data;\n";

/// Cells added by a new account in a non-empty map (`state.c` `SIZE_USER = 10`).
pub const SIZE_USER: u64 = 10;

/// Built-in and hand-built state types (`vm.c`).
#[derive(Clone, Copy, Debug)]
pub struct VmTypes {
    pub unit: u32,
    pub numb: u32,
    pub hash: u32,
    pub data: u32,
    pub actn: u32,
    pub open: u32,
    pub cont: u32,
    pub user: u32,
    pub body: u32,
    pub leaf: u32,
    pub node: u32,
    pub map: u32,
}

/// Initialize a fresh `Book` with Genesis (`@0 Hash`, `@1 Data`, `@2 Actn`, plus Rollup `@3..@7`
/// when `book.spec_mode == SpecMode::Rollup`) and hand-built state map types (matching `vm.c` `vm_init`).
pub fn vm_init(book: &mut Book) -> VmTypes {
    if book.defs.len() < 3 {
        book_load(book, GENESIS_SOURCE).expect("genesis book_load must succeed");
    }
    let type_hash = book.defs[0].alias_type;
    let type_data = book.defs[1].alias_type;
    let type_actn = book.defs[2].alias_type;
    let type_unit = book.types[type_data as usize].a;
    let type_numb = book.u64_type;

    let type_open = book.type_new(TypeTag::And, type_numb, type_unit);
    let type_cont = book.type_new(TypeTag::And, type_numb, type_open);
    let type_user = book.type_new(TypeTag::And, type_hash, type_numb);
    let body_r = book.type_new(TypeTag::Sum, type_cont, type_unit);
    let type_body = book.type_new(TypeTag::Sum, type_user, body_r);
    let type_leaf = book.type_new(TypeTag::And, type_hash, type_body);
    let type_map = book.type_new(TypeTag::Sum, type_unit, 0);
    let node_r = book.type_new(TypeTag::And, type_map, type_map);
    let type_node = book.type_new(TypeTag::And, type_numb, node_r);
    let map_r = book.type_new(TypeTag::Sum, type_leaf, type_node);
    book.types[type_map as usize].b = map_r;
    book.open_pair = type_open;

    VmTypes {
        unit: type_unit,
        numb: type_numb,
        hash: type_hash,
        data: type_data,
        actn: type_actn,
        open: type_open,
        cont: type_cont,
        user: type_user,
        body: type_body,
        leaf: type_leaf,
        node: type_node,
        map: type_map,
    }
}

#[inline]
fn is_type_in_scope(t: u32, own_range: Option<(u32, u32)>, allow_body: bool) -> bool {
    if (t & BODY_TYPE_BIT) != 0 {
        allow_body
    } else {
        own_range.is_some_and(|(lo, hi)| t >= lo && t < hi)
    }
}

#[inline]
fn resolve_own_compound(
    book: &Book,
    mut t: u32,
    body_types: &[TypeNode],
    own_range: Option<(u32, u32)>,
    allow_body: bool,
) -> Option<TypeNode> {
    if book.spec_mode.is_kindliad_semantics() {
        if !is_type_in_scope(t, own_range, allow_body) {
            return None;
        }
        for _ in 0..16 {
            let n = book.get_type(t, body_types);
            if n.unroll != 0 && is_type_in_scope(n.unroll, own_range, allow_body) {
                t = n.unroll;
            } else {
                break;
            }
        }
        if !is_type_in_scope(t, own_range, allow_body) {
            return None;
        }
    }
    Some(book.get_type(t, body_types))
}

/// Check if `(arg_type, ret_type)` is a valid `main` signature:
/// `S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S)` under explicit file/body ownership scope.
/// Returns `Some(S)` if valid (`vm.c` `def_main`, `Kindliad/NanoBend/Parse.lean` `checkTxBodyMainSig`).
pub fn check_main_sig_in_scope(
    book: &Book,
    vt: &VmTypes,
    arg_type: u32,
    ret_type: u32,
    body_types: &[TypeNode],
    own_range: Option<(u32, u32)>,
    allow_body: bool,
) -> Option<u32> {
    if arg_type == 0 || ret_type == 0 {
        return None;
    }
    let arg0 = resolve_own_compound(book, arg_type, body_types, own_range, allow_body)?;
    let ret = resolve_own_compound(book, ret_type, body_types, own_range, allow_body)?;
    if arg0.tag != TypeTag::And || ret.tag != TypeTag::Sum {
        return None;
    }
    let stat = arg0.a;
    let want = [vt.hash, vt.numb, vt.numb];
    let mut cur_node = arg0;
    for &w in &want {
        let next_id = cur_node.b;
        let t = resolve_own_compound(book, next_id, body_types, own_range, allow_body)?;
        if t.tag != TypeTag::And
            || !book.type_one_in_scope(t.a, w, body_types, own_range, allow_body)
        {
            return None;
        }
        cur_node = t;
    }
    let final_arg = cur_node.b;
    let done = resolve_own_compound(book, ret.a, body_types, own_range, allow_body)?;
    let exec = resolve_own_compound(book, ret.b, body_types, own_range, allow_body)?;
    if book.type_one_in_scope(final_arg, vt.data, body_types, own_range, allow_body)
        && done.tag == TypeTag::And
        && exec.tag == TypeTag::And
        && book.type_one_in_scope(done.a, stat, body_types, own_range, allow_body)
        && book.type_one_in_scope(done.b, vt.data, body_types, own_range, allow_body)
        && book.type_one_in_scope(exec.a, vt.actn, body_types, own_range, allow_body)
        && book.type_one_in_scope(exec.b, stat, body_types, own_range, allow_body)
    {
        Some(stat)
    } else {
        None
    }
}

/// Check if `(arg_type, ret_type)` is a valid transaction-body `main` signature:
/// `S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S)` (body types structural, Book `@N` nominal).
pub fn check_main_sig(
    book: &Book,
    vt: &VmTypes,
    arg_type: u32,
    ret_type: u32,
    body_types: &[TypeNode],
) -> Option<u32> {
    check_main_sig_in_scope(book, vt, arg_type, ret_type, body_types, None, true)
}

/// Check whether a Book definition is a valid `main` (`vm.c` `def_main`):
/// intra-file types in `def.file_idx` unify structurally, while `@0`/`@1`/`@2` and cross-file
/// `@N` types remain strictly nominal.
pub fn def_main(book: &Book, vt: &VmTypes, def: &BookDef) -> Option<u32> {
    if def.alias_type != 0 {
        return None;
    }
    let f = book.files.get(def.file_idx as usize)?;
    check_main_sig_in_scope(
        book,
        vt,
        def.arg_type,
        def.ret_type,
        &[],
        Some((f.types_start, f.types_end)),
        false,
    )
}

/// Check whether a Book definition is a valid `init : @1 → S` paired with `main` in
/// `main_file_idx` (`vm.c` `def_init` & `Kindliad/Spec/Top.lean` `checkBookInst`):
/// - `def.arg_type` must match Genesis `@1 Data` nominally (`f_init` does not own Genesis file 0);
/// - when `def.file_idx == main_file_idx`, `def.ret_type` and `stat` unify structurally within
///   that file (`SPEC.md` §6 L236);
/// - when `def.file_idx != main_file_idx`, `def.ret_type` and `stat` must share an identical
///   Book `@N` type ID (after unrolling any local `μX. @N` wrapper) or primitive `⊤`/`⊥`/`U64`
///   (`SPEC.md` §6 L237).
pub fn def_init(
    book: &Book,
    vt: &VmTypes,
    def: &BookDef,
    main_file_idx: u32,
    stat: u32,
) -> bool {
    if def.alias_type != 0 || def.arg_type == 0 {
        return false;
    }
    let Some(f_init) = book.files.get(def.file_idx as usize) else {
        return false;
    };
    let init_own = Some((f_init.types_start, f_init.types_end));
    if !book.type_one_in_scope(def.arg_type, vt.data, &[], init_own, false) {
        return false;
    }
    if def.file_idx == main_file_idx {
        book.type_one_in_scope(def.ret_type, stat, &[], init_own, false)
    } else {
        let init_ret = book.unroll_in_file(def.ret_type, def.file_idx);
        let main_stat = book.unroll_in_file(stat, main_file_idx);
        book.type_one_in_scope(init_ret, main_stat, &[], None, false)
    }
}

/// Check whether `stat` is a valid Tx body state type `⊤ | K` (`exec.c` `type_body`).
pub fn type_body(book: &Book, mut stat: u32, body_types: &[TypeNode]) -> bool {
    if book.spec_mode.is_kindliad_semantics() {
        for _ in 0..16 {
            let u = book.get_type(stat, body_types).unroll;
            if u != 0 {
                stat = u;
            } else {
                break;
            }
        }
    }
    let s = book.get_type(stat, body_types);
    if s.tag != TypeTag::Sum {
        return false;
    }
    let mut sa = s.a;
    if book.spec_mode.is_kindliad_semantics() {
        for _ in 0..16 {
            let u = book.get_type(sa, body_types).unroll;
            if u != 0 {
                sa = u;
            } else {
                break;
            }
        }
    }
    book.get_type(sa, body_types).tag == TypeTag::Top
}

// ---- Hash & Data value builders / readers (`vm.c`) ----

/// Canonical empty `Data` (`-$`) value (`val_sign(UNIT, vt.unit, 0) == 2`).
pub const EMPTY_DATA: Val = 2;

pub fn hash_val(heap: &mut Heap, h: Hash) -> Val {
    let w3 = u64::from_le_bytes(h[24..32].try_into().unwrap());
    let w2 = u64::from_le_bytes(h[16..24].try_into().unwrap());
    let w1 = u64::from_le_bytes(h[8..16].try_into().unwrap());
    let w0 = u64::from_le_bytes(h[0..8].try_into().unwrap());
    let p2 = heap.val_pair(w2, w3);
    let p1 = heap.val_pair(w1, p2);
    heap.val_pair(w0, p1)
}

pub fn val_see_hash(heap: &Heap, v: Val) -> Hash {
    let (w0, v1) = heap.val_open(v);
    let (w1, v2) = heap.val_open(v1);
    let (w2, w3) = heap.val_open(v2);
    hash_from(&[w0, w1, w2, w3])
}

pub fn data_val(heap: &mut Heap, book: &Book, vt: &VmTypes, nums: &[u64]) -> Val {
    if nums.is_empty() {
        return EMPTY_DATA;
    }
    let mut v = EMPTY_DATA;
    let cons_ty = book.types[vt.data as usize].b;
    for &n in nums.iter().rev() {
        let pair = heap.val_pair(n, v);
        v = heap.val_sign(pair, cons_ty, 1, book, &[]);
    }
    v
}

// ---- State map entries (`state.c`) ----

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    None,
    User { key: Hash, coin: u64 },
    Cont { coin: u64, main: u64, stat: Val },
    Busy,
}

pub fn entry_val(heap: &mut Heap, book: &Book, vt: &VmTypes, e: Entry) -> Val {
    let body_b = book.types[vt.body as usize].b;
    match e {
        Entry::User { key, coin } => {
            let kv = hash_val(heap, key);
            let v = heap.val_pair(kv, coin);
            heap.val_sign(v, vt.user, 0, book, &[])
        }
        Entry::Cont { coin, main, stat } => {
            let p1 = heap.val_pair(main, stat);
            let p0 = heap.val_pair(coin, p1);
            let s0 = heap.val_sign(p0, vt.cont, 0, book, &[]);
            heap.val_sign(s0, body_b, 1, book, &[])
        }
        Entry::Busy | Entry::None => {
            let s0 = heap.val_sign(UNIT, vt.unit, 1, book, &[]);
            heap.val_sign(s0, body_b, 1, book, &[])
        }
    }
}

#[inline]
fn peel_map_side(v: &mut Val) -> u32 {
    let side = (*v & 1) as u32;
    *v = val_peel(*v);
    side
}

#[inline]
pub(crate) fn first_diff_bit(a: Hash, b: Hash) -> u32 {
    for i in 0..4 {
        let wa = u64::from_le_bytes(a[8 * i..8 * i + 8].try_into().unwrap());
        let wb = u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
        let d = wa ^ wb;
        if d != 0 {
            return (i as u32) * 64 + d.trailing_zeros();
        }
    }
    256
}

pub fn val_see_entry(heap: &Heap, _book: &Book, _vt: &VmTypes, mut v: Val) -> Entry {
    if peel_map_side(&mut v) == 0 {
        let (kv, coin) = heap.val_open(v);
        let key = val_see_hash(heap, kv);
        Entry::User { key, coin }
    } else if peel_map_side(&mut v) == 0 {
        let (coin, rest) = heap.val_open(v);
        let (main, stat) = heap.val_open(rest);
        Entry::Cont { coin, main, stat }
    } else {
        Entry::Busy
    }
}

// ---- Domain-separated HashedTrie slotKey (`Kindliad/State/HashedTrie.lean`) ----

/// 2-byte domain-separation prefix `"KT"` (`[0x4B, 0x54]`) for 34-byte `HashedTrie` slot keys
/// (`Kindliad/State/HashedTrie.lean` `slotKeyPreimage`).
pub const SLOT_KEY_DOMAIN_TAG: [u8; 2] = [0x4B, 0x54];

/// Domain-separated hashed crit-bit trie key `sha3_256([0x4B, 0x54] || addr)` (`34` B, single
/// Keccak-f[1600] block), matching `Kindliad/State/HashedTrie.lean` `slotKey` byte-for-byte.
#[inline]
pub fn slot_key(addr: Hash) -> Hash {
    let mut buf = [0u8; 34];
    buf[0] = SLOT_KEY_DOMAIN_TAG[0];
    buf[1] = SLOT_KEY_DOMAIN_TAG[1];
    buf[2..34].copy_from_slice(&addr);
    sha3_256(&buf)
}

/// Active crit-bit trie key for `addr` under `mode`: raw `addr` in `Kindliad`/`KindeliaC` and
/// [`slot_key`] in `SpecMode::Rollup`.
#[inline]
pub fn trie_slot_key(mode: SpecMode, addr: Hash) -> Hash {
    if mode.is_rollup() {
        slot_key(addr)
    } else {
        addr
    }
}

// ---- LSB-bit crit-bit state map (`state.c` / `HashedTrie.lean`) ----

pub fn map_none(_heap: &mut Heap, _book: &Book, _vt: &VmTypes) -> Val {
    2
}

#[inline]
fn map_leaf(heap: &mut Heap, _book: &Book, _vt: &VmTypes, addr: Val, body: Val) -> Val {
    let p = heap.val_pair(addr, body);
    (p & HIGH) | 5
}

#[inline]
fn map_node(heap: &mut Heap, _book: &Book, _vt: &VmTypes, bit: u64, zero: Val, one: Val) -> Val {
    let sides = heap.val_pair(zero, one);
    let p = heap.val_pair(bit, sides);
    (p & HIGH) | 7
}

fn map_near(heap: &Heap, book: &Book, _vt: &VmTypes, mut map: Val, addr: Hash, met: &mut u64) -> Val {
    if peel_map_side(&mut map) == 0 {
        return 0;
    }
    let nav_key = trie_slot_key(book.spec_mode, addr);
    while peel_map_side(&mut map) != 0 {
        let (bit, sides) = heap.val_open(map);
        *met += 1;
        let (zero, one) = heap.val_open(sides);
        map = if hash_bit(nav_key, bit as usize) != 0 {
            one
        } else {
            zero
        };
        peel_map_side(&mut map);
    }
    map
}

#[derive(Clone, Copy)]
struct MapFrame {
    whole: Val,
    bit: u64,
    zero: Val,
    one: Val,
}

pub fn state_get(heap: &Heap, book: &Book, vt: &VmTypes, root: Val, addr: Hash, met: &mut u64) -> Entry {
    let leaf = map_near(heap, book, vt, root, addr, met);
    if leaf != 0 {
        let (at_v, body_v) = heap.val_open(leaf);
        if val_see_hash(heap, at_v) == addr {
            return val_see_entry(heap, book, vt, body_v);
        }
    }
    Entry::None
}

pub fn state_set(
    heap: &mut Heap,
    book: &Book,
    vt: &VmTypes,
    root: &mut Val,
    addr: Hash,
    entry: Entry,
    met: &mut u64,
) -> Val {
    let mut cur = *root;
    let mut whole = cur;
    if peel_map_side(&mut cur) == 0 {
        let bv = entry_val(heap, book, vt, entry);
        let av = hash_val(heap, addr);
        *root = map_leaf(heap, book, vt, av, bv);
        return 0;
    }
    let nav_key = trie_slot_key(book.spec_mode, addr);
    let mut path = [MapFrame {
        whole: 0,
        bit: 0,
        zero: 0,
        one: 0,
    }; 256];
    let mut depth = 0usize;
    while peel_map_side(&mut cur) != 0 {
        let (bit, sides) = heap.val_open(cur);
        let (zero, one) = heap.val_open(sides);
        path[depth] = MapFrame {
            whole,
            bit,
            zero,
            one,
        };
        depth += 1;
        whole = if hash_bit(nav_key, bit as usize) != 0 {
            one
        } else {
            zero
        };
        cur = whole;
        peel_map_side(&mut cur);
    }
    let (at_v, near_old) = heap.val_open(cur);
    let at = val_see_hash(heap, at_v);
    let split = if at == addr {
        256
    } else {
        let at_nav = trie_slot_key(book.spec_mode, at);
        first_diff_bit(at_nav, nav_key)
    };
    let mut split_idx = 0usize;
    while split_idx < depth && path[split_idx].bit < split as u64 {
        split_idx += 1;
    }
    *met += (depth + split_idx) as u64;

    let bv = entry_val(heap, book, vt, entry);
    let av = hash_val(heap, addr);
    let leaf = map_leaf(heap, book, vt, av, bv);
    let (mut child, old) = if split == 256 {
        debug_assert_eq!(split_idx, depth);
        (leaf, near_old)
    } else {
        let whole_sub = if split_idx == depth {
            whole
        } else {
            path[split_idx].whole
        };
        let node = if hash_bit(nav_key, split as usize) != 0 {
            map_node(heap, book, vt, split as u64, whole_sub, leaf)
        } else {
            map_node(heap, book, vt, split as u64, leaf, whole_sub)
        };
        (node, 0)
    };
    for i in (0..split_idx).rev() {
        let f = path[i];
        child = if hash_bit(nav_key, f.bit as usize) != 0 {
            map_node(heap, book, vt, f.bit, f.zero, child)
        } else {
            map_node(heap, book, vt, f.bit, child, f.one)
        };
    }
    *root = child;
    old
}

pub fn state_put(
    heap: &mut Heap,
    book: &Book,
    vt: &VmTypes,
    root: &mut Val,
    addr: Hash,
    entry: Entry,
    met: &mut u64,
) {
    let _ = state_set(heap, book, vt, root, addr, entry, met);
}

pub fn state_take(
    heap: &mut Heap,
    book: &Book,
    vt: &VmTypes,
    root: &mut Val,
    addr: Hash,
    met: &mut u64,
) -> Entry {
    let mut old = state_set(heap, book, vt, root, addr, Entry::Busy, met);
    peel_map_side(&mut old);
    peel_map_side(&mut old);
    let (coin, rest) = heap.val_open(old);
    let (main, stat) = heap.val_open(rest);
    Entry::Cont { coin, main, stat }
}

// ---- Off-wire Canonical SHA3-256 State Root & WitnessedReceipt ----
// Exact byte-for-byte alignment with Lean `Kindliad/State/Trie.lean`, `Kindliad/State/Book.lean`,
// `Kindliad/State/Value.lean`, and `Kindliad/Extensions/Receipt.lean`.

/// Domain-separation tag `0x52` (`'R'`) prefixing every 169-byte [`WitnessedReceipt`] encoding.
pub const RECEIPT_DOMAIN_TAG: u8 = 0x52;

/// Exact byte length of a canonical [`WitnessedReceipt`] (`1 + 8 + 5 * 32 = 169`).
pub const RECEIPT_BYTES: usize = 169;

/// 1-byte domain-separation tag `0x00` hashed as the empty receipt-chain genesis tip.
pub const EMPTY_CHAIN_TAG: [u8; 1] = [0x00];

/// Compact self-delimiting base-128 `Nat` encoding matching `Kindliad/State/Book.lean` `encodeNat`.
pub fn encode_nat(mut n: u64, out: &mut Vec<u8>) {
    while n > 0 {
        out.push(((n % 128) as u8) | 0x80);
        n /= 128;
    }
    out.push(0);
}

/// Prefix-free canonical binary encoding of a typed `Val` using caller-supplied scratch stack.
pub fn encode_val_with_scratch(
    heap: &Heap,
    book: &Book,
    body_types: &[TypeNode],
    v: Val,
    ty: u32,
    out: &mut Vec<u8>,
    stack: &mut Vec<(Val, u32)>,
) {
    stack.clear();
    stack.push((v, ty));
    while let Some((mut cur_v, mut cur_ty)) = stack.pop() {
        loop {
            let t = book.get_type(cur_ty, body_types);
            match t.tag {
                TypeTag::Top => {
                    out.push(0);
                    break;
                }
                TypeTag::U64 => {
                    out.push(1);
                    out.extend_from_slice(&cur_v.to_le_bytes());
                    break;
                }
                TypeTag::Sum => {
                    if (cur_v & !HIGH) == UNIT {
                        cur_v = heap.val_rest_raw(cur_v);
                    }
                    let side = (cur_v & 1) as u8;
                    out.push(if side == 0 { 2 } else { 3 });
                    cur_ty = if side != 0 { t.b } else { t.a };
                    cur_v = val_peel(cur_v);
                    if book.get_type(cur_ty, body_types).tag == TypeTag::U64 {
                        cur_v = heap.read_cell_raw(cur_v)[0];
                    }
                }
                TypeTag::And => {
                    let (a, c) = heap.val_open(cur_v);
                    out.push(4);
                    stack.push((c, t.b));
                    cur_v = a;
                    cur_ty = t.a;
                }
                TypeTag::Nil | TypeTag::Bot => {
                    out.push(0);
                    break;
                }
            }
        }
    }
}

/// Prefix-free canonical binary encoding of a typed `Val` (supporting transient `body_types`)
/// matching `Kindliad/State/Value.lean` `encodeVal`
/// (`0` = `$`, `1 || u64_le` = `U64`, `2` = `-`, `3` = `+`, `4` = `(,)`).
pub fn encode_val_with_body_types(
    heap: &Heap,
    book: &Book,
    body_types: &[TypeNode],
    v: Val,
    ty: u32,
    out: &mut Vec<u8>,
) {
    let mut stack = Vec::with_capacity(16);
    encode_val_with_scratch(heap, book, body_types, v, ty, out, &mut stack);
}

/// Prefix-free canonical binary encoding of a typed `Val` matching `Kindliad/State/Value.lean`
/// `encodeVal` (`0` = `$`, `1 || u64_le` = `U64`, `2` = `-`, `3` = `+`, `4` = `(,)`).
#[inline]
pub fn encode_val(heap: &Heap, book: &Book, v: Val, ty: u32, out: &mut Vec<u8>) {
    encode_val_with_body_types(heap, book, &[], v, ty, out);
}

/// Canonical injective `Entry` byte encoding matching `Kindliad/State/Book.lean` `encodeEntry`.
pub fn encode_entry(heap: &Heap, book: &Book, entry: Entry) -> Vec<u8> {
    match entry {
        Entry::User { key, coin } => {
            let mut out = Vec::with_capacity(41);
            out.push(0);
            out.extend_from_slice(&key);
            out.extend_from_slice(&coin.to_le_bytes());
            out
        }
        Entry::Cont { coin, main, stat } => {
            let mut out = Vec::with_capacity(32);
            out.push(1);
            out.extend_from_slice(&coin.to_le_bytes());
            encode_nat(main, &mut out);
            let stat_ty = book.type_stat(main);
            encode_val(heap, book, stat, stat_ty, &mut out);
            out
        }
        Entry::Busy | Entry::None => vec![2],
    }
}

/// Collect all `(addr, Entry)` leaves stored in crit-bit `root` in deterministic left-to-right order
/// using an explicit stack (zero host-stack recursion).
pub fn collect_state_entries(heap: &Heap, book: &Book, vt: &VmTypes, root: Val) -> Vec<(Hash, Entry)> {
    let mut out = Vec::new();
    let mut cur = root;
    if peel_map_side(&mut cur) == 0 {
        return out;
    }
    let mut stack = vec![root];
    while let Some(mut node) = stack.pop() {
        if peel_map_side(&mut node) == 0 {
            continue;
        }
        if peel_map_side(&mut node) == 0 {
            let (at_v, body_v) = heap.val_open(node);
            let addr = val_see_hash(heap, at_v);
            let entry = val_see_entry(heap, book, vt, body_v);
            out.push((addr, entry));
        } else {
            let (_bit, sides) = heap.val_open(node);
            let (zero, one) = heap.val_open(sides);
            stack.push(one);
            stack.push(zero);
        }
    }
    out
}

/// Inverse of [`encode_nat`].
pub fn decode_nat(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let mut acc = 0u64;
    let mut shift = 0u32;
    loop {
        let b = *bytes.get(*pos)?;
        *pos += 1;
        if b == 0 {
            return Some(acc);
        }
        if (b & 0x80) == 0 || shift >= 64 {
            return None;
        }
        let digit = (b & 0x7f) as u64;
        if shift == 63 && digit > 1 {
            return None;
        }
        acc |= digit << shift;
        shift += 7;
    }
}

/// Iterative inverse of [`encode_val`] allocating into `heap`'s run arena (without calling
/// `val_keep` / `heap_back`, so caller can batch-keep an entire state trie atomically).
pub fn decode_val_run(
    heap: &mut Heap,
    book: &Book,
    ty: u32,
    bytes: &[u8],
    pos: &mut usize,
) -> Option<Val> {
    enum Step {
        Parse(u32),
        WrapSign { arm_ty: u32, side: u32 },
        MakePair,
    }
    let mut todo = vec![Step::Parse(ty)];
    let mut vals: Vec<Val> = Vec::new();
    while let Some(step) = todo.pop() {
        match step {
            Step::Parse(cur_ty) => {
                let t = book.get_type(cur_ty, &[]);
                let tag = *bytes.get(*pos)?;
                *pos += 1;
                match t.tag {
                    TypeTag::Top => {
                        if tag != 0 {
                            return None;
                        }
                        vals.push(UNIT);
                    }
                    TypeTag::U64 => {
                        if tag != 1 {
                            return None;
                        }
                        let end = pos.checked_add(8).filter(|&e| e <= bytes.len())?;
                        let w = u64::from_le_bytes(bytes[*pos..end].try_into().ok()?);
                        *pos = end;
                        vals.push(w);
                    }
                    TypeTag::Sum => {
                        let side = match tag {
                            2 => 0u32,
                            3 => 1u32,
                            _ => return None,
                        };
                        let arm_ty = if side != 0 { t.b } else { t.a };
                        todo.push(Step::WrapSign { arm_ty, side });
                        todo.push(Step::Parse(arm_ty));
                    }
                    TypeTag::And => {
                        if tag != 4 {
                            return None;
                        }
                        todo.push(Step::MakePair);
                        todo.push(Step::Parse(t.b));
                        todo.push(Step::Parse(t.a));
                    }
                    TypeTag::Nil | TypeTag::Bot => {
                        return None;
                    }
                }
            }
            Step::WrapSign { arm_ty, side } => {
                let inner = vals.pop()?;
                vals.push(heap.val_sign(inner, arm_ty, side, book, &[]));
            }
            Step::MakePair => {
                let b_val = vals.pop()?;
                let a_val = vals.pop()?;
                vals.push(heap.val_pair(a_val, b_val));
            }
        }
    }
    if vals.len() != 1 {
        return None;
    }
    vals.pop()
}

/// Iterative inverse of [`encode_val`] promoting the decoded value directly to `kept`.
pub fn decode_kept_val(
    heap: &mut Heap,
    book: &Book,
    ty: u32,
    bytes: &[u8],
    pos: &mut usize,
) -> Option<Val> {
    let Some(mut v) = decode_val_run(heap, book, ty, bytes, pos) else {
        heap.heap_back();
        return None;
    };
    heap.val_keep(&mut v, ty, book, &[]);
    Some(v)
}

/// Inverse of [`encode_entry`] (allocates any `Cont.stat` on `heap`'s run arena so the caller can
/// insert into `root` and call `val_keep(&mut root, vt.map, ...)` without clobbering unkept cells).
pub fn decode_entry_exact(heap: &mut Heap, book: &Book, bytes: &[u8]) -> Option<Entry> {
    let mut pos = 0usize;
    let kind = *bytes.get(pos)?;
    pos += 1;
    let out = match kind {
        0 => {
            if bytes.len() != 41 {
                return None;
            }
            let mut key = [0u8; 32];
            key.copy_from_slice(&bytes[1..33]);
            let coin = u64::from_le_bytes(bytes[33..41].try_into().ok()?);
            pos = 41;
            Entry::User { key, coin }
        }
        1 => {
            let end_coin = pos.checked_add(8).filter(|&e| e <= bytes.len())?;
            let coin = u64::from_le_bytes(bytes[pos..end_coin].try_into().ok()?);
            pos = end_coin;
            let main = decode_nat(bytes, &mut pos)?;
            let main_usize = usize::try_from(main).ok()?;
            if main_usize >= book.defs.len() || book.defs[main_usize].alias_type != 0 {
                return None;
            }
            let stat_ty = book.type_stat(main);
            if stat_ty == 0 {
                return None;
            }
            let stat = decode_val_run(heap, book, stat_ty, bytes, &mut pos)?;
            Entry::Cont { coin, main, stat }
        }
        _ => return None,
    };
    if pos == bytes.len() {
        Some(out)
    } else {
        None
    }
}

/// Zero-allocation SHA3-256 leaf entry digest for `Entry::User`.
#[inline]
pub fn entry_digest_user(key: Hash, coin: u64) -> Hash {
    let mut b = [0u8; 41];
    b[0] = 0;
    b[1..33].copy_from_slice(&key);
    b[33..41].copy_from_slice(&coin.to_le_bytes());
    sha3_256(&b)
}

/// Scratch-reusing SHA3-256 leaf entry digest (`0` heap allocations for `User`/`Busy`/`None`,
/// buffer-reusing for `Cont`).
#[inline]
pub fn entry_digest_scratch(
    heap: &Heap,
    book: &Book,
    entry: Entry,
    buf: &mut Vec<u8>,
    stack: &mut Vec<(Val, u32)>,
) -> Hash {
    match entry {
        Entry::User { key, coin } => entry_digest_user(key, coin),
        Entry::Busy | Entry::None => sha3_256(&[2u8]),
        Entry::Cont { coin, main, stat } => {
            buf.clear();
            buf.push(1);
            buf.extend_from_slice(&coin.to_le_bytes());
            encode_nat(main, buf);
            let stat_ty = book.type_stat(main);
            encode_val_with_scratch(heap, book, &[], stat, stat_ty, buf, stack);
            sha3_256(buf)
        }
    }
}

/// Zero-allocation SHA3-256 leaf entry digest for `Entry::User` in `SpecMode::Rollup`
/// (`HashedTrie.lean:726-727`: `sha3_256(raw_addr(32) || 0x00 || key(32) || coin(8 LE))`, 73B < 136).
#[inline]
pub fn hashed_entry_digest_user(addr: Hash, key: Hash, coin: u64) -> Hash {
    let mut b = [0u8; 73];
    b[0..32].copy_from_slice(&addr);
    b[32] = 0;
    b[33..65].copy_from_slice(&key);
    b[65..73].copy_from_slice(&coin.to_le_bytes());
    sha3_256(&b)
}

/// Mode-aware zero-allocation `Entry::User` leaf value digest.
#[inline]
pub fn entry_digest_user_for_mode(mode: SpecMode, addr: Hash, key: Hash, coin: u64) -> Hash {
    if mode.is_rollup() {
        hashed_entry_digest_user(addr, key, coin)
    } else {
        entry_digest_user(key, coin)
    }
}

/// Mode-aware scratch-reusing leaf value digest (`encodeEntry` in V1; `raw_addr || encodeEntry` in
/// `SpecMode::Rollup`, matching `Kindliad/State/HashedTrie.lean:726-741` byte-for-byte).
#[inline]
pub fn entry_digest_scratch_for_mode(
    heap: &Heap,
    book: &Book,
    addr: Hash,
    entry: Entry,
    buf: &mut Vec<u8>,
    stack: &mut Vec<(Val, u32)>,
) -> Hash {
    if !book.spec_mode.is_rollup() {
        return entry_digest_scratch(heap, book, entry, buf, stack);
    }
    match entry {
        Entry::User { key, coin } => hashed_entry_digest_user(addr, key, coin),
        Entry::Busy | Entry::None => {
            let mut b = [0u8; 33];
            b[0..32].copy_from_slice(&addr);
            b[32] = 2;
            sha3_256(&b)
        }
        Entry::Cont { coin, main, stat } => {
            buf.clear();
            buf.extend_from_slice(&addr);
            buf.push(1);
            buf.extend_from_slice(&coin.to_le_bytes());
            encode_nat(main, buf);
            let stat_ty = book.type_stat(main);
            encode_val_with_scratch(heap, book, &[], stat, stat_ty, buf, stack);
            sha3_256(buf)
        }
    }
}

/// Domain-independent SHA3-256 digest of a leaf entry (`valDigest` in `Kindliad/State/Trie.lean`).
#[inline]
pub fn entry_digest(heap: &Heap, book: &Book, entry: Entry) -> Hash {
    match entry {
        Entry::User { key, coin } => entry_digest_user(key, coin),
        Entry::Busy | Entry::None => sha3_256(&[2u8]),
        Entry::Cont { coin, main, stat } => {
            let mut buf = Vec::with_capacity(64);
            let mut stack = Vec::with_capacity(16);
            buf.push(1);
            buf.extend_from_slice(&coin.to_le_bytes());
            encode_nat(main, &mut buf);
            let stat_ty = book.type_stat(main);
            encode_val_with_scratch(heap, book, &[], stat, stat_ty, &mut buf, &mut stack);
            sha3_256(&buf)
        }
    }
}

/// Empty crit-bit trie hash `sha3_256(&[0])` (`emptyHash` in `Kindliad/State/Trie.lean`).
#[inline]
pub fn trie_empty_hash() -> Hash {
    sha3_256(&[0u8])
}

/// Leaf crit-bit trie hash `sha3_256([1] || addr(32B) || val_digest(32B))` (65 bytes, `leafHash`
/// in `Kindliad/State/Trie.lean`).
#[inline]
pub fn trie_leaf_hash(addr: Hash, val_digest: Hash) -> Hash {
    let mut buf = [0u8; 65];
    buf[0] = 1;
    buf[1..33].copy_from_slice(&addr);
    buf[33..65].copy_from_slice(&val_digest);
    sha3_256(&buf)
}

/// Internal crit-bit node hash `sha3_256([2] || u16_be(split_bit) || left(32B) || right(32B))`
/// (67 bytes, `nodeHash` in `Kindliad/State/Trie.lean`).
#[inline]
pub fn trie_node_hash(split_bit: u16, left: Hash, right: Hash) -> Hash {
    let mut buf = [0u8; 67];
    buf[0] = 2;
    buf[1] = (split_bit >> 8) as u8;
    buf[2] = split_bit as u8;
    buf[3..35].copy_from_slice(&left);
    buf[35..67].copy_from_slice(&right);
    sha3_256(&buf)
}

/// Persistent copy-on-write arena-backed Merkle crit-bit trie mirroring the canonical SHA3-256
/// `state_root` (`Kindliad/State/Trie.lean`) in `O(log N)` per dirty address and `O(1)` per
/// snapshot / `root_hash` query.
#[derive(Clone, Copy, Debug)]
enum MNode {
    Empty,
    Leaf {
        addr: Hash,
        hash: Hash,
    },
    Branch {
        bit: u16,
        left: u32,
        right: u32,
        hash: Hash,
    },
}

#[derive(Clone, Debug)]
pub struct MerkleArena {
    nodes: Vec<MNode>,
    empty_hash: Hash,
}

impl Default for MerkleArena {
    fn default() -> Self {
        Self::new()
    }
}

impl MerkleArena {
    /// Root ID of the empty crit-bit trie (`trie_empty_hash()`).
    pub const EMPTY_ROOT: u32 = 0;

    pub fn new() -> Self {
        Self {
            nodes: vec![MNode::Empty],
            empty_hash: trie_empty_hash(),
        }
    }

    #[inline]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn mark(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn truncate(&mut self, mark: usize) {
        if mark >= 1 && mark < self.nodes.len() {
            self.nodes.truncate(mark);
        }
    }

    #[inline]
    fn alloc(&mut self, node: MNode) -> u32 {
        let id = u32::try_from(self.nodes.len()).expect("MerkleArena node u32 overflow");
        self.nodes.push(node);
        id
    }

    /// `O(1)` root hash lookup (zero SHA3 calls, zero heap allocations).
    #[inline]
    pub fn root_hash(&self, id: u32) -> Hash {
        match self.nodes[id as usize] {
            MNode::Empty => self.empty_hash,
            MNode::Leaf { hash, .. } | MNode::Branch { hash, .. } => hash,
        }
    }

    /// `O(log N)` persistent COW insert/update of `(addr, val_digest)` returning the new root ID.
    /// Produces the exact same crit-bit topology and SHA3-256 hashes as [`state_set`] + [`state_root`].
    pub fn upsert(&mut self, root: u32, addr: Hash, val_digest: Hash) -> u32 {
        let leaf_hash = trie_leaf_hash(addr, val_digest);
        if root == Self::EMPTY_ROOT {
            return self.alloc(MNode::Leaf {
                addr,
                hash: leaf_hash,
            });
        }

        let mut cur = root;
        let near_addr = loop {
            match self.nodes[cur as usize] {
                MNode::Empty => unreachable!("non-empty MerkleArena subtree cannot hit Empty"),
                MNode::Leaf { addr: a, .. } => break a,
                MNode::Branch {
                    bit, left, right, ..
                } => {
                    cur = if hash_bit(addr, bit as usize) != 0 {
                        right
                    } else {
                        left
                    };
                }
            }
        };

        let split = first_diff_bit(near_addr, addr);
        if split == 256 && self.root_hash(cur) == leaf_hash {
            return root;
        }

        let new_leaf = self.alloc(MNode::Leaf {
            addr,
            hash: leaf_hash,
        });
        let mut stack = [(0u16, 0u32, false); 256];
        let mut depth = 0usize;
        cur = root;
        loop {
            match self.nodes[cur as usize] {
                MNode::Branch {
                    bit, left, right, ..
                } if (bit as u32) < split => {
                    let go_right = hash_bit(addr, bit as usize) != 0;
                    let sibling = if go_right { left } else { right };
                    stack[depth] = (bit, sibling, go_right);
                    depth += 1;
                    cur = if go_right { right } else { left };
                }
                _ => break,
            }
        }

        let mut child = if split == 256 {
            new_leaf
        } else {
            let cur_hash = self.root_hash(cur);
            let (left, right, l_hash, r_hash) = if hash_bit(addr, split as usize) != 0 {
                (cur, new_leaf, cur_hash, leaf_hash)
            } else {
                (new_leaf, cur, leaf_hash, cur_hash)
            };
            let h = trie_node_hash(split as u16, l_hash, r_hash);
            self.alloc(MNode::Branch {
                bit: split as u16,
                left,
                right,
                hash: h,
            })
        };

        while depth > 0 {
            depth -= 1;
            let (bit, sibling, went_right) = stack[depth];
            let sib_hash = self.root_hash(sibling);
            let child_hash = self.root_hash(child);
            let (left, right, l_hash, r_hash) = if went_right {
                (sibling, child, sib_hash, child_hash)
            } else {
                (child, sibling, child_hash, sib_hash)
            };
            let h = trie_node_hash(bit, l_hash, r_hash);
            child = self.alloc(MNode::Branch {
                bit,
                left,
                right,
                hash: h,
            });
        }
        child
    }

    /// Count internal branch nodes traversed when looking up `key` in `root`.
    pub fn walk_depth(&self, root: u32, key: Hash) -> u64 {
        let mut cur = root;
        let mut depth = 0u64;
        loop {
            match self.nodes[cur as usize] {
                MNode::Empty | MNode::Leaf { .. } => return depth,
                MNode::Branch {
                    bit, left, right, ..
                } => {
                    depth += 1;
                    cur = if hash_bit(key, bit as usize) != 0 {
                        right
                    } else {
                        left
                    };
                }
            }
        }
    }

    /// `O(log N)` persistent COW helper encoding `entry` with reusable scratch buffers and upserting `addr`
    /// (keyed by raw `addr` in V1 and `slot_key(addr)` with `HashedTrie.lean` leaf encoding in `SpecMode::Rollup`).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    pub fn upsert_entry(
        &mut self,
        root: u32,
        heap: &Heap,
        book: &Book,
        addr: Hash,
        entry: Entry,
        buf: &mut Vec<u8>,
        stack: &mut Vec<(Val, u32)>,
    ) -> u32 {
        let key = trie_slot_key(book.spec_mode, addr);
        let vdig = entry_digest_scratch_for_mode(heap, book, addr, entry, buf, stack);
        self.upsert(root, key, vdig)
    }

    /// `O(log N)` persistent COW leaf removal (collapses parent `Branch` to surviving sibling, or
    /// returns `root` unchanged if `addr` is absent).
    pub fn remove(&mut self, root: u32, addr: Hash) -> u32 {
        if root == Self::EMPTY_ROOT {
            return Self::EMPTY_ROOT;
        }
        let mut stack = [(0u16, 0u32, false); 256];
        let mut depth = 0usize;
        let mut cur = root;
        loop {
            match self.nodes[cur as usize] {
                MNode::Empty => return root,
                MNode::Leaf { addr: a, .. } => {
                    if a != addr {
                        return root;
                    }
                    break;
                }
                MNode::Branch {
                    bit, left, right, ..
                } => {
                    let go_right = hash_bit(addr, bit as usize) != 0;
                    let sibling = if go_right { left } else { right };
                    stack[depth] = (bit, sibling, go_right);
                    depth += 1;
                    cur = if go_right { right } else { left };
                }
            }
        }
        if depth == 0 {
            return Self::EMPTY_ROOT;
        }
        depth -= 1;
        let (_, mut child, _) = stack[depth];
        while depth > 0 {
            depth -= 1;
            let (bit, sibling, went_right) = stack[depth];
            let sib_hash = self.root_hash(sibling);
            let child_hash = self.root_hash(child);
            let (left, right, l_hash, r_hash) = if went_right {
                (sibling, child, sib_hash, child_hash)
            } else {
                (child, sibling, child_hash, sib_hash)
            };
            let h = trie_node_hash(bit, l_hash, r_hash);
            child = self.alloc(MNode::Branch {
                bit,
                left,
                right,
                hash: h,
            });
        }
        child
    }

    /// Count unique reachable `MNode`s across `roots` (including `EMPTY_ROOT == 0`), using an
    /// iterative stack (zero host-stack recursion).
    pub fn live_node_count(&self, roots: &[u32]) -> usize {
        let mut seen = std::collections::HashSet::with_capacity(roots.len().saturating_mul(32).max(64));
        seen.insert(Self::EMPTY_ROOT);
        let mut stack: Vec<u32> = Vec::new();
        for &r in roots {
            if seen.insert(r) {
                stack.push(r);
            }
            while let Some(id) = stack.pop() {
                if let MNode::Branch { left, right, .. } = self.nodes[id as usize] {
                    if seen.insert(right) {
                        stack.push(right);
                    }
                    if seen.insert(left) {
                        stack.push(left);
                    }
                }
            }
        }
        seen.len()
    }

    /// Compact the arena in place by copying only `MNode`s reachable from `roots` (preserving DAG
    /// sharing across retained snapshots, `EMPTY_ROOT == 0`, topological `left/right < parent` order,
    /// and cached SHA3 hashes with zero re-hashing) and remapping `roots` in place.
    pub fn gc_compact(&mut self, roots: &mut [u32]) {
        let mut new_nodes = Vec::with_capacity(roots.len().saturating_mul(32).max(64));
        new_nodes.push(MNode::Empty);
        let mut remap: std::collections::HashMap<u32, u32> =
            std::collections::HashMap::with_capacity(new_nodes.capacity());
        remap.insert(Self::EMPTY_ROOT, Self::EMPTY_ROOT);

        let mut stack: Vec<(u32, bool)> = Vec::new();
        for &root in roots.iter() {
            if remap.contains_key(&root) {
                continue;
            }
            stack.push((root, false));
            while let Some((id, children_done)) = stack.pop() {
                if remap.contains_key(&id) {
                    continue;
                }
                match self.nodes[id as usize] {
                    MNode::Empty => {
                        remap.insert(id, Self::EMPTY_ROOT);
                    }
                    MNode::Leaf { addr, hash } => {
                        let new_id =
                            u32::try_from(new_nodes.len()).expect("MerkleArena node u32 overflow");
                        new_nodes.push(MNode::Leaf { addr, hash });
                        remap.insert(id, new_id);
                    }
                    MNode::Branch {
                        bit,
                        left,
                        right,
                        hash,
                    } => {
                        if children_done {
                            let new_left = remap[&left];
                            let new_right = remap[&right];
                            let new_id = u32::try_from(new_nodes.len())
                                .expect("MerkleArena node u32 overflow");
                            new_nodes.push(MNode::Branch {
                                bit,
                                left: new_left,
                                right: new_right,
                                hash,
                            });
                            remap.insert(id, new_id);
                        } else {
                            stack.push((id, true));
                            if !remap.contains_key(&right) {
                                stack.push((right, false));
                            }
                            if !remap.contains_key(&left) {
                                stack.push((left, false));
                            }
                        }
                    }
                }
            }
        }

        for root in roots.iter_mut() {
            *root = remap[root];
        }
        self.nodes = new_nodes;
    }
}

/// Compute the deterministic canonical SHA3-256 Merkle root of the entire crit-bit state map,
/// matching `Kindliad/State/Trie.lean` byte-for-byte. Strictly off-wire: never alters block/head hashes.
pub fn state_root(heap: &Heap, book: &Book, vt: &VmTypes, mut map: Val) -> Hash {
    if peel_map_side(&mut map) == 0 {
        return trie_empty_hash();
    }
    enum Frame {
        Visit(Val),
        Combine(u16),
    }
    let mut frames = Vec::with_capacity(64);
    let mut hashes = Vec::with_capacity(64);
    let mut buf = Vec::new();
    let mut val_stack = Vec::new();

    // Push post-peeled root (`map` already had outer `vt.map` sign peeled above)
    if peel_map_side(&mut map) == 0 {
        let (av, bv) = heap.val_open(map);
        let addr = val_see_hash(heap, av);
        let entry = val_see_entry(heap, book, vt, bv);
        let key = trie_slot_key(book.spec_mode, addr);
        let vdig = entry_digest_scratch_for_mode(heap, book, addr, entry, &mut buf, &mut val_stack);
        return trie_leaf_hash(key, vdig);
    }
    let (bit0, sides0) = heap.val_open(map);
    let (zero0, one0) = heap.val_open(sides0);
    debug_assert!(bit0 < 256);
    frames.push(Frame::Combine(bit0 as u16));
    frames.push(Frame::Visit(one0));
    frames.push(Frame::Visit(zero0));

    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Visit(mut cur) => {
                if peel_map_side(&mut cur) == 0 {
                    hashes.push(trie_empty_hash());
                } else if peel_map_side(&mut cur) == 0 {
                    let (av, bv) = heap.val_open(cur);
                    let addr = val_see_hash(heap, av);
                    let entry = val_see_entry(heap, book, vt, bv);
                    let key = trie_slot_key(book.spec_mode, addr);
                    let vdig = entry_digest_scratch_for_mode(
                        heap,
                        book,
                        addr,
                        entry,
                        &mut buf,
                        &mut val_stack,
                    );
                    hashes.push(trie_leaf_hash(key, vdig));
                } else {
                    let (bit, sides) = heap.val_open(cur);
                    let (zero, one) = heap.val_open(sides);
                    debug_assert!(bit < 256);
                    frames.push(Frame::Combine(bit as u16));
                    frames.push(Frame::Visit(one));
                    frames.push(Frame::Visit(zero));
                }
            }
            Frame::Combine(bit) => {
                let ho = hashes.pop().unwrap();
                let hz = hashes.pop().unwrap();
                hashes.push(trie_node_hash(bit, hz, ho));
            }
        }
    }
    hashes.pop().unwrap()
}

/// Canonical 1-byte failure code committed in [`TxReceipt::digest`] and [`effects_root`] so
/// off-wire [`WitnessedReceipt`] commitments (`Kindliad/Extensions/Receipt.lean`) never depend on
/// free-form diagnostic `why` text or function-name strings.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TxFailTag {
    #[default]
    None = 0,
    OutOfWork = 1,
    OutOfStack = 2,
    OutOfSize = 3,
    NoArm = 4,
    BadBody = 5,
    BadDefn = 6,
    BadInst = 7,
    BadSend = 8,
}

/// Off-wire execution telemetry for a single landed transaction (`tx_apply`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TxReceipt {
    pub tx_hash: Hash,
    pub height: u64,
    pub from: Hash,
    pub fees: u64,
    pub work_limit: u64,
    pub work_used: u64,
    pub work_left: u64,
    pub size_limit: u64,
    pub cells_before: u64,
    pub cells_after: u64,
    pub book_cells_added: u64,
    pub body_ok: bool,
    pub fail_tag: TxFailTag,
    pub why: String,
    pub pre_state_root: Hash,
    pub post_state_root: Hash,
}

impl TxReceipt {
    /// Deterministic SHA3-256 commitment over canonical fields of this transaction telemetry record
    /// (committing fixed 1-byte [`TxFailTag`] rather than free-text `why`, zero heap allocations).
    pub fn digest(&self) -> Hash {
        let mut h = Sha3Hasher::new();
        h.update(&[0x54]); // 'T'
        h.update(&self.tx_hash);
        h.update(&self.height.to_le_bytes());
        h.update(&self.from);
        h.update(&self.fees.to_le_bytes());
        h.update(&self.work_limit.to_le_bytes());
        h.update(&self.work_used.to_le_bytes());
        h.update(&self.work_left.to_le_bytes());
        h.update(&self.size_limit.to_le_bytes());
        h.update(&self.cells_before.to_le_bytes());
        h.update(&self.cells_after.to_le_bytes());
        h.update(&self.book_cells_added.to_le_bytes());
        h.update(&[u8::from(self.body_ok), self.fail_tag as u8]);
        h.update(&self.pre_state_root);
        h.update(&self.post_state_root);
        h.finalize()
    }
}

/// Deterministic `effects_root` committing to all per-transaction execution outcomes in a block
/// (zero heap allocations).
pub fn effects_root(tx_receipts: &[TxReceipt]) -> Hash {
    if tx_receipts.is_empty() {
        return sha3_256(&EMPTY_CHAIN_TAG);
    }
    let mut h = Sha3Hasher::new();
    h.update(&[0x01]);
    h.update(&(tx_receipts.len() as u64).to_le_bytes());
    for r in tx_receipts {
        h.update(&r.digest());
    }
    h.finalize()
}

/// Off-wire 169-byte per-block witnessed execution receipt matching
/// `Kindliad/Extensions/Receipt.lean` byte-for-byte while keeping on-wire `Head` strictly 112 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WitnessedReceipt {
    pub height: u64,
    pub prev_receipt: Hash,
    pub block_hash: Hash,
    pub pre_state_root: Hash,
    pub post_state_root: Hash,
    pub effects_root: Hash,
}

impl WitnessedReceipt {
    /// Canonical 169-byte domain-separated encoding (`WitnessedReceipt.toBytes` in `Receipt.lean`):
    /// `[0x52] || u64_le(height) || prev_receipt(32B) || block_hash(32B) || pre_state_root(32B) || post_state_root(32B) || effects_root(32B)`.
    pub fn to_bytes(&self) -> [u8; RECEIPT_BYTES] {
        let mut out = [0u8; RECEIPT_BYTES];
        out[0] = RECEIPT_DOMAIN_TAG;
        out[1..9].copy_from_slice(&self.height.to_le_bytes());
        out[9..41].copy_from_slice(&self.prev_receipt);
        out[41..73].copy_from_slice(&self.block_hash);
        out[73..105].copy_from_slice(&self.pre_state_root);
        out[105..137].copy_from_slice(&self.post_state_root);
        out[137..169].copy_from_slice(&self.effects_root);
        out
    }

    /// Parse a 169-byte domain-separated slice back into a `WitnessedReceipt`
    /// (`WitnessedReceipt.ofBytes?` in `Receipt.lean`).
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != RECEIPT_BYTES || b[0] != RECEIPT_DOMAIN_TAG {
            return None;
        }
        let height = u64::from_le_bytes(b[1..9].try_into().ok()?);
        let mut prev_receipt = [0u8; 32];
        let mut block_hash = [0u8; 32];
        let mut pre_state_root = [0u8; 32];
        let mut post_state_root = [0u8; 32];
        let mut effects_root = [0u8; 32];
        prev_receipt.copy_from_slice(&b[9..41]);
        block_hash.copy_from_slice(&b[41..73]);
        pre_state_root.copy_from_slice(&b[73..105]);
        post_state_root.copy_from_slice(&b[105..137]);
        effects_root.copy_from_slice(&b[137..169]);
        Some(Self {
            height,
            prev_receipt,
            block_hash,
            pre_state_root,
            post_state_root,
            effects_root,
        })
    }

    /// SHA3-256 digest of this 169-byte domain-separated receipt (`receiptDigest sha3_256`).
    #[inline]
    pub fn digest(&self) -> Hash {
        sha3_256(&self.to_bytes())
    }

    /// Alias for [`Self::digest`].
    #[inline]
    pub fn receipt_hash(&self) -> Hash {
        self.digest()
    }

    /// Empty receipt-chain tip commitment (`sha3_256(&[0x00])`, `receiptChainTip sha3_256 []`).
    #[inline]
    pub fn empty_chain_tip() -> Hash {
        sha3_256(&EMPTY_CHAIN_TAG)
    }

    /// Tip commitment of a chronological receipt history (`receiptChainTip sha3_256`).
    #[inline]
    pub fn chain_tip(receipts: &[Self]) -> Hash {
        receipts
            .last()
            .map(Self::digest)
            .unwrap_or_else(Self::empty_chain_tip)
    }

    /// Expected `prev_receipt` field for the next receipt appended onto `receipts`
    /// (`nextPrevReceipt sha3_256 Hash.zero`: `[0u8; 32]` at height 0, `last.digest()` thereafter).
    #[inline]
    pub fn next_prev_receipt(receipts: &[Self]) -> Hash {
        receipts.last().map(Self::digest).unwrap_or([0u8; 32])
    }
}
