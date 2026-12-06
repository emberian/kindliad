//! Canonical LSB-bit crit-bit state map (`state.c` & `vm.c` exact match), Genesis Book setup,
//! canonical SHA3-256 off-wire state root, and `WitnessedReceipt`.

use kindliad_jit::{
    book_load, val_peel, Book, BookDef, Heap, TypeNode, TypeTag, Val, HIGH, UNIT,
};
use kindliad_sha3::{hash_bit, hash_from, hash_numb, sha3_256, Hash};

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

/// Initialize a fresh `Book` with Genesis (`@0 Hash`, `@1 Data`, `@2 Actn`) and hand-built state
/// map types (matching `vm.c` `vm_init` verbatim).
pub fn vm_init(book: &mut Book) -> VmTypes {
    book_load(book, GENESIS_SOURCE).expect("genesis book_load must succeed");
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

/// Check if `(arg_type, ret_type)` is a valid `main` signature:
/// `S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S)`.
/// Returns `Some(S)` if valid (`vm.c` `def_main`).
pub fn check_main_sig(
    book: &Book,
    vt: &VmTypes,
    arg_type: u32,
    ret_type: u32,
    body_types: &[TypeNode],
) -> Option<u32> {
    if arg_type == 0 || ret_type == 0 {
        return None;
    }
    let arg0 = book.get_type(arg_type, body_types);
    let ret = book.get_type(ret_type, body_types);
    if arg0.tag != TypeTag::And || ret.tag != TypeTag::Sum {
        return None;
    }
    let stat = arg0.a;
    let want = [vt.hash, vt.numb, vt.numb];
    let mut cur = arg_type;
    for &w in &want {
        cur = book.get_type(cur, body_types).b;
        let t = book.get_type(cur, body_types);
        if t.tag != TypeTag::And || !book.type_one(t.a, w, body_types) {
            return None;
        }
    }
    let final_arg = book.get_type(cur, body_types).b;
    let done = book.get_type(ret.a, body_types);
    let exec = book.get_type(ret.b, body_types);
    if book.type_one(final_arg, vt.data, body_types)
        && done.tag == TypeTag::And
        && exec.tag == TypeTag::And
        && book.type_one(done.a, stat, body_types)
        && book.type_one(done.b, vt.data, body_types)
        && book.type_one(exec.a, vt.actn, body_types)
        && book.type_one(exec.b, stat, body_types)
    {
        Some(stat)
    } else {
        None
    }
}

/// Check whether a Book definition is a valid `main` (`vm.c` `def_main`).
pub fn def_main(book: &Book, vt: &VmTypes, def: &BookDef) -> Option<u32> {
    if def.alias_type != 0 {
        return None;
    }
    check_main_sig(book, vt, def.arg_type, def.ret_type, &[])
}

/// Check whether a Book definition is a valid `init : Data → S` (`vm.c` `def_init`).
pub fn def_init(book: &Book, vt: &VmTypes, def: &BookDef, stat: u32) -> bool {
    def.alias_type == 0
        && def.arg_type != 0
        && book.type_one(def.arg_type, vt.data, &[])
        && book.type_one(def.ret_type, stat, &[])
}

/// Check whether `stat` is a valid Tx body state type `⊤ | K` (`exec.c` `type_body`).
pub fn type_body(book: &Book, stat: u32, body_types: &[TypeNode]) -> bool {
    let s = book.get_type(stat, body_types);
    s.tag == TypeTag::Sum && book.get_type(s.a, body_types).tag == TypeTag::Top
}

// ---- Hash & Data value builders / readers (`vm.c`) ----

pub fn hash_val(heap: &mut Heap, h: Hash) -> Val {
    let mut v = hash_numb(h, 3);
    for i in (0..3).rev() {
        v = heap.val_pair(hash_numb(h, i), v);
    }
    v
}

pub fn val_see_hash(heap: &Heap, mut v: Val) -> Hash {
    let mut words = [0u64; 4];
    for w in words.iter_mut().take(3) {
        *w = heap.val_fst(v);
        v = heap.val_snd(v);
    }
    words[3] = v;
    hash_from(&words)
}

pub fn data_val(heap: &mut Heap, book: &Book, vt: &VmTypes, nums: &[u64]) -> Val {
    let mut v = heap.val_sign(UNIT, vt.unit, 0, book, &[]);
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

pub fn val_see_entry(heap: &Heap, book: &Book, vt: &VmTypes, mut v: Val) -> Entry {
    if heap.val_side(&mut v, vt.body, book, &[]) == 0 {
        let key = val_see_hash(heap, heap.val_fst(v));
        let coin = heap.val_snd(v);
        Entry::User { key, coin }
    } else if heap.val_side(&mut v, book.types[vt.body as usize].b, book, &[]) == 0 {
        let coin = heap.val_fst(v);
        let rest = heap.val_snd(v);
        let main = heap.val_fst(rest);
        let stat = heap.val_snd(rest);
        Entry::Cont { coin, main, stat }
    } else {
        Entry::Busy
    }
}

// ---- LSB-bit crit-bit state map (`state.c`) ----

pub fn map_none(heap: &mut Heap, book: &Book, vt: &VmTypes) -> Val {
    heap.val_sign(UNIT, vt.unit, 0, book, &[])
}

fn map_leaf(heap: &mut Heap, book: &Book, vt: &VmTypes, addr: Val, body: Val) -> Val {
    let p = heap.val_pair(addr, body);
    let s0 = heap.val_sign(p, vt.leaf, 0, book, &[]);
    heap.val_sign(s0, book.types[vt.map as usize].b, 1, book, &[])
}

fn map_node(heap: &mut Heap, book: &Book, vt: &VmTypes, bit: u64, zero: Val, one: Val) -> Val {
    let sides = heap.val_pair(zero, one);
    let p = heap.val_pair(bit, sides);
    let s0 = heap.val_sign(p, vt.node, 1, book, &[]);
    heap.val_sign(s0, book.types[vt.map as usize].b, 1, book, &[])
}

fn map_near(heap: &Heap, book: &Book, vt: &VmTypes, mut map: Val, addr: Hash, met: &mut u64) -> Val {
    if heap.val_side(&mut map, vt.map, book, &[]) == 0 {
        return 0;
    }
    let map_b = book.types[vt.map as usize].b;
    while heap.val_side(&mut map, map_b, book, &[]) != 0 {
        let bit = heap.val_fst(map) as usize;
        let sides = heap.val_snd(map);
        *met += 1;
        map = if hash_bit(addr, bit) != 0 {
            heap.val_snd(sides)
        } else {
            heap.val_fst(sides)
        };
        heap.val_side(&mut map, vt.map, book, &[]);
    }
    map
}

fn map_set(
    heap: &mut Heap,
    book: &Book,
    vt: &VmTypes,
    mut map: Val,
    split: u32,
    addr: Hash,
    body: Val,
    met: &mut u64,
) -> (Val, Val) {
    let mut whole = map;
    if heap.val_side(&mut map, vt.map, book, &[]) == 0 {
        let av = hash_val(heap, addr);
        return (map_leaf(heap, book, vt, av, body), 0);
    }
    let map_b = book.types[vt.map as usize].b;
    let is_leaf = heap.val_side(&mut map, map_b, book, &[]) == 0;
    if !is_leaf && heap.val_fst(map) < split as u64 {
        heap.val_side(&mut whole, vt.map, book, &[]);
        heap.val_side(&mut whole, map_b, book, &[]);
        let (bit, sides) = heap.val_open(whole);
        let (mut zero, mut one) = heap.val_open(sides);
        *met += 1;
        let old;
        if hash_bit(addr, bit as usize) != 0 {
            let (n1, o) = map_set(heap, book, vt, one, split, addr, body, met);
            one = n1;
            old = o;
        } else {
            let (n0, o) = map_set(heap, book, vt, zero, split, addr, body, met);
            zero = n0;
            old = o;
        }
        return (map_node(heap, book, vt, bit, zero, one), old);
    }
    if split == 256 {
        heap.val_side(&mut whole, vt.map, book, &[]);
        heap.val_side(&mut whole, map_b, book, &[]);
        let (_, old) = heap.val_open(whole);
        let av = hash_val(heap, addr);
        return (map_leaf(heap, book, vt, av, body), old);
    }
    let av = hash_val(heap, addr);
    let leaf = map_leaf(heap, book, vt, av, body);
    let node = if hash_bit(addr, split as usize) != 0 {
        map_node(heap, book, vt, split as u64, whole, leaf)
    } else {
        map_node(heap, book, vt, split as u64, leaf, whole)
    };
    (node, 0)
}

pub fn state_get(heap: &Heap, book: &Book, vt: &VmTypes, root: Val, addr: Hash, met: &mut u64) -> Entry {
    let leaf = map_near(heap, book, vt, root, addr, met);
    if leaf != 0 && val_see_hash(heap, heap.val_fst(leaf)) == addr {
        val_see_entry(heap, book, vt, heap.val_snd(leaf))
    } else {
        Entry::None
    }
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
    let near = map_near(heap, book, vt, *root, addr, met);
    let mut split = 256u32;
    if near != 0 {
        let at = val_see_hash(heap, heap.val_fst(near));
        split = 0;
        while split < 256 && hash_bit(at, split as usize) == hash_bit(addr, split as usize) {
            split += 1;
        }
    }
    let bv = entry_val(heap, book, vt, entry);
    let (new_root, old) = map_set(heap, book, vt, *root, split, addr, bv, met);
    *root = new_root;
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
    heap.val_side(&mut old, vt.body, book, &[]);
    heap.val_side(&mut old, book.types[vt.body as usize].b, book, &[]);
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
    let mut stack = vec![(v, ty)];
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

/// Domain-independent SHA3-256 digest of a leaf entry (`valDigest` in `Kindliad/State/Trie.lean`).
#[inline]
pub fn entry_digest(heap: &Heap, book: &Book, entry: Entry) -> Hash {
    sha3_256(&encode_entry(heap, book, entry))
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

/// Compute the deterministic canonical SHA3-256 Merkle root of the entire crit-bit state map,
/// matching `Kindliad/State/Trie.lean` byte-for-byte. Strictly off-wire: never alters block/head hashes.
pub fn state_root(heap: &Heap, book: &Book, vt: &VmTypes, mut map: Val) -> Hash {
    if heap.val_side(&mut map, vt.map, book, &[]) == 0 {
        return trie_empty_hash();
    }
    let map_b = book.types[vt.map as usize].b;
    if heap.val_side(&mut map, map_b, book, &[]) == 0 {
        let addr = val_see_hash(heap, heap.val_fst(map));
        let entry = val_see_entry(heap, book, vt, heap.val_snd(map));
        let vdig = entry_digest(heap, book, entry);
        trie_leaf_hash(addr, vdig)
    } else {
        let (bit, sides) = heap.val_open(map);
        let (zero, one) = heap.val_open(sides);
        let hz = state_root(heap, book, vt, zero);
        let ho = state_root(heap, book, vt, one);
        debug_assert!(bit < 256);
        trie_node_hash(bit as u16, hz, ho)
    }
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
    pub why: String,
    pub pre_state_root: Hash,
    pub post_state_root: Hash,
}

impl TxReceipt {
    /// Deterministic SHA3-256 commitment over all fields of this transaction telemetry record.
    pub fn digest(&self) -> Hash {
        let mut buf = Vec::with_capacity(192usize.saturating_add(self.why.len()));
        buf.push(0x54); // 'T'
        buf.extend_from_slice(&self.tx_hash);
        buf.extend_from_slice(&self.height.to_le_bytes());
        buf.extend_from_slice(&self.from);
        buf.extend_from_slice(&self.fees.to_le_bytes());
        buf.extend_from_slice(&self.work_limit.to_le_bytes());
        buf.extend_from_slice(&self.work_used.to_le_bytes());
        buf.extend_from_slice(&self.work_left.to_le_bytes());
        buf.extend_from_slice(&self.size_limit.to_le_bytes());
        buf.extend_from_slice(&self.cells_before.to_le_bytes());
        buf.extend_from_slice(&self.cells_after.to_le_bytes());
        buf.extend_from_slice(&self.book_cells_added.to_le_bytes());
        buf.push(u8::from(self.body_ok));
        buf.extend_from_slice(&(self.why.len() as u64).to_le_bytes());
        buf.extend_from_slice(self.why.as_bytes());
        buf.extend_from_slice(&self.pre_state_root);
        buf.extend_from_slice(&self.post_state_root);
        sha3_256(&buf)
    }
}

/// Deterministic `effects_root` committing to all per-transaction execution outcomes in a block.
pub fn effects_root(tx_receipts: &[TxReceipt]) -> Hash {
    if tx_receipts.is_empty() {
        return sha3_256(&EMPTY_CHAIN_TAG);
    }
    let mut buf =
        Vec::with_capacity(9usize.saturating_add(tx_receipts.len().saturating_mul(32)));
    buf.push(0x01);
    buf.extend_from_slice(&(tx_receipts.len() as u64).to_le_bytes());
    for r in tx_receipts {
        buf.extend_from_slice(&r.digest());
    }
    sha3_256(&buf)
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
