//! Exact consensus transaction and block execution (`exec.c` & `chain.c` match).
//!
//! Supports both 1-pass Native JIT (`ExecBackend::Jit`) and Reference Interpreter
//! (`ExecBackend::Interpreter`) for differential parity verification.

use std::collections::HashSet;

use kindliad_jit::{
    body_load_bytes, book_load_bytes, eval_function_with_inputs, val_peel, Book, CompiledJit, Heap,
    IncrementalJit, LoadedFile, RunInputSlices, Val, Verdict, DEFAULT_RUN_CELLS, FILE_MOST,
    REACH_BYTE, REACH_WORK, UNIT,
};
use kindliad_sha3::{
    hash_numb, hash_sum, hash_with, keccak_f1600_scalar, sha3_256, sign_open, Hash, SpecMode,
    SIGN_SUM,
};

use crate::state::{
    check_main_sig, data_val, def_init, def_main, effects_root, entry_digest_user_for_mode,
    hash_val, state_get, state_put, state_root, state_take, trie_slot_key, type_body, val_see_hash,
    Entry, MerkleArena, TxFailTag, TxReceipt, VmTypes, EMPTY_DATA,
};
use crate::wire::{
    block_reward, Block, RollupBlock, RollupEnvelope, RollupTarget, Tx, BLOCK_SIZE, BLOCK_WORK,
    ROLLUP_WITNESS_MAX,
};

/// Action work prices (`SPEC.md` section 2 & `exec.c`).
pub const WORK_CALL: u64 = 1 << 10;
pub const WORK_INST: u64 = 1 << 13;
pub const WORK_SEND: u64 = 1 << 12;
pub const WORK_NODE: u64 = 1 << 7;
pub const WORK_HASH: u64 = 1 << 8;

/// Selectable execution backend for transaction bodies and contracts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecBackend {
    Jit,
    Interpreter,
}

#[derive(Clone, Copy)]
struct CallFrame {
    self_addr: Hash,
    from_addr: Hash,
    ret_type: u32,
    is_body: bool,
    main_book_id: u64,
    coin: u64,
    stat: Val,
}

struct StepFail {
    tag: TxFailTag,
    why: String,
}

impl StepFail {
    #[inline]
    fn new(tag: TxFailTag, why: impl Into<String>) -> Self {
        Self {
            tag,
            why: why.into(),
        }
    }
}

enum ActnOutcome {
    Fail(StepFail),
    Answer(Val),
    Called(Val),
}

/// Per-transaction JIT compilation counters verifying `O(|code|)` single-compilation behavior.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct JitCompileStats {
    pub body_compiles: usize,
    pub book_file_compiles: usize,
    pub total_code_bytes: usize,
}

struct ExecCtx<'a> {
    book: &'a mut Book,
    vt: &'a VmTypes,
    heap: &'a mut Heap,
    body: Option<&'a LoadedFile>,
    body_last_fun: usize,
    inputs: RunInputSlices<'a>,
    backend: ExecBackend,
    reached_files: HashSet<usize>,
    pending_book_files: Vec<usize>,
    jit: &'a mut IncrementalJit,
    root: Val,
    height: u64,
    work: u64,
    cold_left: u64,
    met: u64,
    code_cells: u64,
    calls: Vec<CallFrame>,
    dirty_set: HashSet<Hash>,
    dirty_addrs: Vec<Hash>,
}

impl<'a> ExecCtx<'a> {
    #[inline]
    fn mark_dirty(&mut self, addr: Hash) {
        if self.dirty_set.insert(addr) {
            self.dirty_addrs.push(addr);
        }
    }

    fn pay(&mut self, amount: u64) -> Result<(), StepFail> {
        if self.work < amount {
            self.work = 0;
            return Err(StepFail::new(TxFailTag::OutOfWork, "out of work"));
        }
        self.work -= amount;
        Ok(())
    }

    fn ensure_book_entry_reached(&mut self, entry_id: u32) -> Result<(), StepFail> {
        let Some(fi) = self.book.file_of_entry(entry_id) else {
            return Ok(());
        };
        if self.reached_files.contains(&fi) {
            return Ok(());
        }
        let mut fuel = self.work;
        let newly = CompiledJit::reach_book_files(
            self.book,
            &mut self.reached_files,
            &[entry_id],
            &mut fuel,
        )
        .map_err(|()| {
            self.work = 0;
            StepFail::new(TxFailTag::OutOfWork, "out of work")
        })?;
        self.work = fuel;
        if !newly.is_empty() {
            self.pending_book_files.extend(newly);
        }
        Ok(())
    }

    fn ensure_compiled(&mut self) {
        if self.backend == ExecBackend::Jit {
            if self.book.spec_mode.is_rollup() {
                self.jit
                    .ensure_rollup_intrinsics(self.book)
                    .expect("internal JIT rollup intrinsics invariant violated");
            }
            if let Some(body) = self.body {
                self.jit
                    .ensure_body_compiled(self.book, body)
                    .expect("internal JIT body compilation invariant violated");
            }
            for file_idx in std::mem::take(&mut self.pending_book_files) {
                self.jit
                    .ensure_book_file_compiled(self.book, file_idx)
                    .expect("internal JIT BookFile compilation invariant violated");
            }
        }
    }

    fn run_entry(
        &mut self,
        is_body: bool,
        book_id: Option<u32>,
        arg: Val,
    ) -> Result<Val, StepFail> {
        if let Some(bid) = book_id {
            self.ensure_book_entry_reached(bid)?;
        }
        // Ensure run arena can cover worst-case allocations (at most `self.work` cells).
        let verdict = match self.backend {
            ExecBackend::Interpreter => eval_function_with_inputs(
                self.book,
                self.body,
                book_id,
                if is_body {
                    Some(self.body_last_fun)
                } else {
                    None
                },
                Some(arg),
                self.heap,
                self.work,
                self.cold_left,
                self.inputs,
            ),
            ExecBackend::Jit => {
                self.ensure_compiled();
                if let Some(bid) = book_id {
                    self.jit.run_book_with_inputs(
                        bid,
                        arg,
                        self.heap,
                        self.work,
                        self.cold_left,
                        self.inputs,
                    )
                } else {
                    self.jit.run_body_with_inputs(
                        self.body_last_fun,
                        arg,
                        self.heap,
                        self.work,
                        self.cold_left,
                        self.inputs,
                    )
                }
            }
        };
        match verdict {
            Verdict::Ok {
                value,
                fuel_left,
                cold_left,
            } => {
                self.work = fuel_left;
                self.cold_left = cold_left;
                Ok(value)
            }
            Verdict::OutOfWork => {
                self.work = 0;
                Err(StepFail::new(TxFailTag::OutOfWork, "out of work"))
            }
            Verdict::OutOfStack => {
                self.work = 0;
                Err(StepFail::new(TxFailTag::OutOfStack, "out of stack"))
            }
            Verdict::InvalidEntry => {
                panic!("internal VM invariant violated: InvalidEntry during consensus execution")
            }
            Verdict::NoArm { fun_name, side } => {
                self.work = 0;
                let ch = if side == 0 { '-' } else { '+' };
                Err(StepFail::new(
                    TxFailTag::NoArm,
                    format!("{fun_name} has no arm for {ch}"),
                ))
            }
        }
    }

    fn exec_call(
        &mut self,
        frame_idx: usize,
        stat: Val,
        coin: u64,
        argm: Val,
    ) -> Result<Val, StepFail> {
        let node_cost = self.met.saturating_mul(WORK_NODE);
        self.pay(WORK_CALL.saturating_add(node_cost))?;
        self.met = 0;

        let c = self.calls[frame_idx];
        let p_h_a = self.heap.val_pair(self.height, argm);
        let p_c_ha = self.heap.val_pair(coin, p_h_a);
        let from_v = hash_val(self.heap, c.from_addr);
        let p_f_cha = self.heap.val_pair(from_v, p_c_ha);
        let full_arg = self.heap.val_pair(stat, p_f_cha);

        if c.is_body {
            self.run_entry(true, None, full_arg)
        } else {
            self.run_entry(false, Some(c.main_book_id as u32), full_arg)
        }
    }

    fn exec_defn(&mut self, mut v: Val) -> ActnOutcome {
        let was = self.book.mark();
        let from = was.defs as u64;
        if let Err(e) = self.pay(REACH_WORK) {
            return ActnOutcome::Fail(e);
        }
        // Cap materialized source bytes once a NUL terminator is seen or `bytes.len() >= FILE_MOST`
        // (64 KiB instead of up to 4 MiB) while metering `8 * REACH_BYTE` and `numbers` identically.
        let mut bytes = Vec::new();
        let mut numbers = 0u64;
        let mut stop_copy = false;
        while (v & 1) != 0 {
            v = val_peel(v);
            if let Err(e) = self.pay(8 * REACH_BYTE) {
                return ActnOutcome::Fail(e);
            }
            let (n, rest) = self.heap.val_open(v);
            numbers += 1;
            if !stop_copy {
                let wb = n.to_le_bytes();
                bytes.extend_from_slice(&wb);
                if wb.contains(&0) || bytes.len() >= FILE_MOST {
                    stop_copy = true;
                }
            }
            v = rest;
        }
        let res = book_load_bytes(self.book, &bytes);
        self.code_cells = self
            .code_cells
            .saturating_add(self.book.defn_cells(numbers, was));
        match res {
            Ok(_) => {
                let ans = data_val(self.heap, self.book, self.vt, &[from]);
                ActnOutcome::Answer(ans)
            }
            Err(why) => ActnOutcome::Fail(StepFail::new(TxFailTag::BadDefn, format!("Defn: {why}"))),
        }
    }

    fn exec_inst(&mut self, mut v: Val) -> ActnOutcome {
        let mut nums = [0u64; 3];
        for n in &mut nums {
            let (a, b) = self.heap.val_open(v);
            *n = a;
            v = b;
        }
        if let Err(e) = self.pay(WORK_INST) {
            return ActnOutcome::Fail(e);
        }
        let main_id = nums[0];
        let init_id = nums[1];
        let salt = nums[2];
        if main_id >= self.book.defs.len() as u64 || init_id >= self.book.defs.len() as u64 {
            return ActnOutcome::Fail(StepFail::new(
                TxFailTag::BadInst,
                "Inst: the Book has no such entry",
            ));
        }
        let main_def = &self.book.defs[main_id as usize];
        let Some(stat_ty) = def_main(self.book, self.vt, main_def) else {
            return ActnOutcome::Fail(StepFail::new(
                TxFailTag::BadInst,
                "Inst: not a main and the init of its state",
            ));
        };
        if !def_init(
            self.book,
            self.vt,
            &self.book.defs[init_id as usize],
            main_def.file_idx,
            stat_ty,
        ) {
            return ActnOutcome::Fail(StepFail::new(
                TxFailTag::BadInst,
                "Inst: not a main and the init of its state",
            ));
        }
        let maker = self.calls.last().unwrap().self_addr;
        let addr = hash_with(maker, salt);
        let at = state_get(self.heap, self.book, self.vt, self.root, addr, &mut self.met);
        let inherited_coin = match at {
            Entry::Cont { .. } | Entry::Busy => {
                return ActnOutcome::Fail(StepFail::new(
                    TxFailTag::BadInst,
                    "Inst: the address is taken",
                ));
            }
            Entry::User { coin, .. } => coin,
            Entry::None => 0,
        };
        let first_stat = match self.run_entry(false, Some(init_id as u32), v) {
            Ok(s) => s,
            Err(sf) => {
                return ActnOutcome::Fail(StepFail::new(sf.tag, format!("Inst: {}", sf.why)));
            }
        };
        state_put(
            self.heap,
            self.book,
            self.vt,
            &mut self.root,
            addr,
            Entry::Cont {
                coin: inherited_coin,
                main: main_id,
                stat: first_stat,
            },
            &mut self.met,
        );
        self.mark_dirty(addr);
        let words = [
            hash_numb(addr, 0),
            hash_numb(addr, 1),
            hash_numb(addr, 2),
            hash_numb(addr, 3),
        ];
        ActnOutcome::Answer(data_val(self.heap, self.book, self.vt, &words))
    }

    fn exec_send(&mut self, v: Val) -> ActnOutcome {
        let (addr_v, rest) = self.heap.val_open(v);
        let (coin, argm) = self.heap.val_open(rest);
        let addr = val_see_hash(self.heap, addr_v);
        if let Err(e) = self.pay(WORK_SEND) {
            return ActnOutcome::Fail(e);
        }
        let depth = self.calls.len();
        let sender_addr = self.calls[depth - 1].self_addr;
        if depth == 1 {
            let mut self_entry = state_get(
                self.heap,
                self.book,
                self.vt,
                self.root,
                sender_addr,
                &mut self.met,
            );
            match &mut self_entry {
                Entry::User { coin: bal, .. } | Entry::Cont { coin: bal, .. } if *bal >= coin => {
                    *bal -= coin;
                }
                _ => {
                    return ActnOutcome::Fail(StepFail::new(
                        TxFailTag::BadSend,
                        "Send: not enough coin",
                    ));
                }
            }
            state_put(
                self.heap,
                self.book,
                self.vt,
                &mut self.root,
                sender_addr,
                self_entry,
                &mut self.met,
            );
            self.mark_dirty(sender_addr);
        } else {
            let c = &mut self.calls[depth - 1];
            if c.coin < coin {
                return ActnOutcome::Fail(StepFail::new(
                    TxFailTag::BadSend,
                    "Send: not enough coin",
                ));
            }
            c.coin -= coin;
        }

        let to = state_get(self.heap, self.book, self.vt, self.root, addr, &mut self.met);
        match to {
            Entry::None => {
                state_put(
                    self.heap,
                    self.book,
                    self.vt,
                    &mut self.root,
                    addr,
                    Entry::User { key: addr, coin },
                    &mut self.met,
                );
                self.mark_dirty(addr);
                ActnOutcome::Answer(EMPTY_DATA)
            }
            Entry::User { key, coin: old_c } => {
                let Some(new_coin) = old_c.checked_add(coin) else {
                    return ActnOutcome::Fail(StepFail::new(
                        TxFailTag::BadSend,
                        "Send: coin overflow",
                    ));
                };
                state_put(
                    self.heap,
                    self.book,
                    self.vt,
                    &mut self.root,
                    addr,
                    Entry::User {
                        key,
                        coin: new_coin,
                    },
                    &mut self.met,
                );
                self.mark_dirty(addr);
                ActnOutcome::Answer(EMPTY_DATA)
            }
            Entry::Cont { coin: old_c, .. } => {
                let Some(new_coin) = old_c.checked_add(coin) else {
                    return ActnOutcome::Fail(StepFail::new(
                        TxFailTag::BadSend,
                        "Send: coin overflow",
                    ));
                };
                let Entry::Cont {
                    coin: _,
                    main,
                    stat,
                } = state_take(
                    self.heap,
                    self.book,
                    self.vt,
                    &mut self.root,
                    addr,
                    &mut self.met,
                )
                else {
                    unreachable!()
                };
                self.mark_dirty(addr);
                let ret_type = self.book.defs[main as usize].ret_type;
                self.calls.push(CallFrame {
                    self_addr: addr,
                    from_addr: sender_addr,
                    ret_type,
                    is_body: false,
                    main_book_id: main,
                    coin: new_coin,
                    stat: 0,
                });
                let new_idx = self.calls.len() - 1;
                match self.exec_call(new_idx, stat, coin, argm) {
                    Ok(io) => ActnOutcome::Called(io),
                    Err(e) => ActnOutcome::Fail(e),
                }
            }
            Entry::Busy => ActnOutcome::Fail(StepFail::new(
                TxFailTag::BadSend,
                "Send: the contract is waiting",
            )),
        }
    }

    fn exec_hash(&mut self, mut v: Val) -> ActnOutcome {
        // Stream 8-byte `Data` words directly into a stack Keccak-f[1600] sponge
        // (`SHA3_256_RATE = 136 = 17 * 8`, zero heap allocations, zero byte copies).
        let mut state = [0u64; 25];
        let mut lane = 0usize;
        while (v & 1) != 0 {
            v = val_peel(v);
            if let Err(e) = self.pay(WORK_HASH) {
                return ActnOutcome::Fail(e);
            }
            let (n, rest) = self.heap.val_open(v);
            state[lane] ^= n;
            lane += 1;
            if lane == 17 {
                keccak_f1600_scalar(&mut state);
                lane = 0;
            }
            v = rest;
        }
        state[lane] ^= 0x06u64;
        state[16] ^= 0x80u64 << 56;
        keccak_f1600_scalar(&mut state);
        let words = [state[0], state[1], state[2], state[3]];
        ActnOutcome::Answer(data_val(self.heap, self.book, self.vt, &words))
    }

    fn exec_actn(&mut self, mut actn: Val) -> ActnOutcome {
        let t0 = self.vt.actn;
        if self.heap.val_side(&mut actn, t0, self.book, &[]) == 0 {
            return self.exec_defn(actn);
        }
        let t1 = self.book.types[t0 as usize].b;
        if self.heap.val_side(&mut actn, t1, self.book, &[]) == 0 {
            return self.exec_inst(actn);
        }
        let t2 = self.book.types[t1 as usize].b;
        if self.heap.val_side(&mut actn, t2, self.book, &[]) == 0 {
            return self.exec_send(actn);
        }
        self.exec_hash(actn)
    }

    fn exec_loop(&mut self, mut io: Val) -> Result<(), StepFail> {
        loop {
            let depth = self.calls.len();
            let c_ret = self.calls[depth - 1].ret_type;
            let btypes: &[kindliad_jit::TypeNode] = if self.calls[depth - 1].is_body {
                self.body.map_or(&[], |b| b.body_types.as_slice())
            } else {
                &[]
            };
            let side = self.heap.val_side(&mut io, c_ret, self.book, btypes);
            let answer = if side != 0 {
                // Exec(actn, stat)
                let (actn, next_stat) = self.heap.val_open(io);
                self.calls[depth - 1].stat = next_stat;
                match self.exec_actn(actn) {
                    ActnOutcome::Fail(e) => return Err(e),
                    ActnOutcome::Called(child_io) => {
                        io = child_io;
                        continue;
                    }
                    ActnOutcome::Answer(ans) => ans,
                }
            } else {
                // Done(stat, retr)
                let (stat, retr) = self.heap.val_open(io);
                if depth == 1 {
                    return Ok(());
                }
                let done_c = self.calls.pop().unwrap();
                state_put(
                    self.heap,
                    self.book,
                    self.vt,
                    &mut self.root,
                    done_c.self_addr,
                    Entry::Cont {
                        coin: done_c.coin,
                        main: done_c.main_book_id,
                        stat,
                    },
                    &mut self.met,
                );
                self.mark_dirty(done_c.self_addr);
                retr
            };
            let top_idx = self.calls.len() - 1;
            let top_stat = self.calls[top_idx].stat;
            io = self.exec_call(top_idx, top_stat, 0, answer)?;
        }
    }
}

/// Apply a single transaction to `*root` at `height` on network `(start, level)`.
///
/// Returns:
/// - `Err(reason)` if the transaction is **invalid** (nothing mutated; block containing it is invalid).
/// - `Ok(TxReceipt)` if the transaction **landed** (fee paid & key rotated; if body failed,
///   `receipt.body_ok == false` and all body state/Book changes were rolled back).
#[allow(clippy::too_many_arguments)]
pub fn tx_apply(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    tx: &Tx,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<TxReceipt, String> {
    tx_apply_with_stats(book, vt, heap, root, tx, start, level, height, backend).map(|(r, _)| r)
}

/// Apply a single transaction to `*root` and also return incremental JIT compilation counters.
#[allow(clippy::too_many_arguments)]
pub fn tx_apply_with_stats(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    tx: &Tx,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<(TxReceipt, JitCompileStats), String> {
    let mut scratch_buf = Vec::new();
    let mut scratch_stack = Vec::new();
    tx_apply_internal(
        book,
        vt,
        heap,
        root,
        tx,
        None,
        None,
        None,
        None,
        None,
        &mut scratch_buf,
        &mut scratch_stack,
        start,
        level,
        height,
        backend,
    )
}

#[allow(clippy::too_many_arguments)]
fn tx_apply_internal(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    tx: &Tx,
    precomputed_tx_hash: Option<Hash>,
    preopened_key: Option<Hash>,
    known_pre_root: Option<Hash>,
    mut merkle: Option<(&mut MerkleArena, &mut u32)>,
    jit_cache: Option<&mut IncrementalJit>,
    scratch_buf: &mut Vec<u8>,
    scratch_stack: &mut Vec<(Val, u32)>,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<(TxReceipt, JitCompileStats), String> {
    if tx.work > BLOCK_WORK {
        return Err("transaction work exceeds BLOCK_WORK".to_string());
    }
    if tx.size > BLOCK_SIZE {
        return Err("transaction size exceeds BLOCK_SIZE".to_string());
    }
    if tx.body.len() >= FILE_MOST {
        return Err("transaction body exceeds FILE_MOST".to_string());
    }
    let needed_cells = tx
        .work
        .saturating_mul(2)
        .saturating_add(262_144)
        .min(DEFAULT_RUN_CELLS);
    heap.ensure_run_capacity(needed_cells);

    let mut dummy_met = 0u64;
    let from = state_get(heap, book, vt, *root, tx.from, &mut dummy_met);
    let Entry::User {
        key: from_key,
        coin: from_coin,
    } = from
    else {
        return Err("the account cannot pay the fee".to_string());
    };
    if from_coin < tx.fees {
        return Err("the account cannot pay the fee".to_string());
    }
    if tx.size < tx.wire_bytes() {
        return Err("size is less than the bytes of the transaction".to_string());
    }
    let sig_valid = match preopened_key {
        Some(opened) => opened == from_key,
        None => tx.verify_signed(start, level, from_key),
    };
    if !sig_valid {
        return Err("the signature is not of the account's key".to_string());
    }

    // Defer `tx_hash` and `pre_root` until AFTER Step-1 validation succeeds so invalid Txs
    // never hash wire bytes or walk the state trie.
    let tx_hash = precomputed_tx_hash.unwrap_or_else(|| tx.hash());
    let pre_root = if let Some((ref arena, ref mroot)) = merkle {
        arena.root_hash(**mroot)
    } else if let Some(r) = known_pre_root {
        r
    } else {
        state_root(heap, book, vt, *root)
    };

    // Charge fee and rotate one-time key (unconditional once valid!)
    let mut paid = *root;
    let paid_coin = from_coin - tx.fees;
    state_put(
        heap,
        book,
        vt,
        &mut paid,
        tx.from,
        Entry::User {
            key: tx.next,
            coin: paid_coin,
        },
        &mut dummy_met,
    );
    if let Some((ref mut arena, ref mut mroot)) = merkle {
        **mroot = arena.upsert(
            **mroot,
            trie_slot_key(book.spec_mode, tx.from),
            entry_digest_user_for_mode(book.spec_mode, tx.from, tx.next, paid_coin),
        );
    }
    let cells_before = heap.val_keep(&mut paid, vt.map, book, &[]);
    heap.val_lose(*root);
    *root = paid;

    let mark = book.mark();
    let mut local_jit;
    let jit_ref: &mut IncrementalJit = match jit_cache {
        Some(j) => {
            j.reset_for_next_tx();
            j
        }
        None => {
            local_jit = IncrementalJit::new();
            &mut local_jit
        }
    };

    let mut work_left = tx.work;
    let mut cold_left = tx.work;
    let mut code_cells = 0u64;
    let mut next_root = paid;
    let mut body_err: Option<StepFail> = None;
    let mut jit_stats = JitCompileStats::default();
    let mut committed_dirty: Vec<Hash> = Vec::new();

    match body_load_bytes(book, &tx.body) {
        Err(e) => {
            body_err = Some(StepFail::new(TxFailTag::BadBody, format!("body: {e}")));
        }
        Ok(loaded_body) => {
            // Reach any Book files referenced directly by body terms (paying reach work!)
            let mut reached_files = HashSet::new();
            let reached_order_res = CompiledJit::reach_book_files(
                book,
                &mut reached_files,
                &loaded_body.book_deps,
                &mut work_left,
            );
            match reached_order_res {
                Err(()) => {
                    body_err = Some(StepFail::new(TxFailTag::OutOfWork, "body: out of work"));
                }
                Ok(reached_order) => {
                    let last_check = loaded_body.last_fun.and_then(|fi| {
                        let fd = &loaded_body.funs[fi as usize];
                        let stat = check_main_sig(
                            book,
                            vt,
                            fd.arg_type,
                            fd.ret_type,
                            &loaded_body.body_types,
                        )?;
                        if type_body(book, stat, &loaded_body.body_types) {
                            Some((fi as usize, stat, fd.ret_type))
                        } else {
                            None
                        }
                    });
                    match last_check {
                        None => {
                            body_err = Some(StepFail::new(
                                TxFailTag::BadBody,
                                "body: its last definition is not a main",
                            ));
                        }
                        Some((last_fun, stat_ty, ret_ty)) => {
                            let init_stat_a =
                                book.get_type(stat_ty, &loaded_body.body_types).a;
                            let init_stat = heap.val_sign(
                                UNIT,
                                init_stat_a,
                                0,
                                book,
                                &loaded_body.body_types,
                            );
                            let init_argm = EMPTY_DATA;

                            let prev_body_c = jit_ref.body_compile_count;
                            let prev_book_c = jit_ref.book_file_compile_count;
                            let mut ctx = ExecCtx {
                                book,
                                vt,
                                heap,
                                body: Some(&loaded_body),
                                body_last_fun: last_fun,
                                inputs: RunInputSlices::EMPTY,
                                backend,
                                reached_files,
                                pending_book_files: reached_order,
                                jit: jit_ref,
                                root: paid,
                                height,
                                work: work_left,
                                cold_left,
                                met: 0,
                                code_cells: 0,
                                calls: vec![CallFrame {
                                    self_addr: tx.from,
                                    from_addr: tx.from,
                                    ret_type: ret_ty,
                                    is_body: true,
                                    main_book_id: 0,
                                    coin: 0,
                                    stat: 0,
                                }],
                                dirty_set: HashSet::new(),
                                dirty_addrs: Vec::new(),
                            };

                            let run_res = ctx
                                .exec_call(0, init_stat, 0, init_argm)
                                .and_then(|io| ctx.exec_loop(io));

                            work_left = ctx.work;
                            cold_left = ctx.cold_left;
                            code_cells = ctx.code_cells;
                            next_root = ctx.root;
                            jit_stats = JitCompileStats {
                                body_compiles: ctx.jit.body_compile_count - prev_body_c,
                                book_file_compiles: ctx.jit.book_file_compile_count - prev_book_c,
                                total_code_bytes: ctx.jit.total_code_bytes,
                            };
                            match run_res {
                                Ok(()) => committed_dirty = ctx.dirty_addrs,
                                Err(e) => body_err = Some(e),
                            }
                        }
                    }
                }
            }
        }
    }

    let mut body_ok = body_err.is_none();
    let mut cells_after = cells_before;

    if !body_ok {
        heap.heap_back();
    } else if heap.val_pay(next_root, vt.map, book, &[], &mut work_left).is_err() {
        body_ok = false;
        body_err = Some(StepFail::new(TxFailTag::OutOfWork, "out of work"));
        heap.heap_back();
    } else {
        let kept_cells = heap.val_keep(&mut next_root, vt.map, book, &[]);
        let max_growth = (tx.size - tx.wire_bytes()) / 16;
        if (kept_cells as u128) + (code_cells as u128)
            > (cells_before as u128) + (max_growth as u128)
        {
            body_ok = false;
            body_err = Some(StepFail::new(TxFailTag::OutOfSize, "out of size"));
            heap.val_lose(next_root);
        } else {
            heap.val_lose(paid);
            *root = next_root;
            cells_after = kept_cells;
        }
    }

    if !body_ok {
        book.undo(mark);
        jit_ref.truncate_to_book_mark(mark);
        work_left = 0;
        code_cells = 0;
    } else if cold_left < work_left {
        work_left = cold_left;
    }
    jit_ref.reset_for_next_tx();

    let post_root = if let Some((arena, mroot)) = merkle {
        if body_ok {
            for addr in committed_dirty {
                let entry = state_get(heap, book, vt, *root, addr, &mut dummy_met);
                *mroot = arena.upsert_entry(
                    *mroot,
                    heap,
                    book,
                    addr,
                    entry,
                    scratch_buf,
                    scratch_stack,
                );
            }
        }
        let h = arena.root_hash(*mroot);
        debug_assert_eq!(h, state_root(heap, book, vt, *root));
        h
    } else {
        state_root(heap, book, vt, *root)
    };

    let (fail_tag, why) = match body_err {
        None => (TxFailTag::None, String::new()),
        Some(sf) => (sf.tag, sf.why),
    };

    Ok((
        TxReceipt {
            tx_hash,
            height,
            from: tx.from,
            fees: tx.fees,
            work_limit: tx.work,
            work_used: tx.work.saturating_sub(work_left),
            work_left,
            size_limit: tx.size,
            cells_before,
            cells_after,
            book_cells_added: code_cells,
            body_ok,
            fail_tag,
            why,
            pre_state_root: pre_root,
            post_state_root: post_root,
        },
        jit_stats,
    ))
}

/// Apply all transactions of `block` at `height` atomically, then credit `block_reward(height) + fees`
/// to `block.mine` (`chain.c` `chain_apply` & `Kindliad/Ledger/Apply.lean` `applyBlock`).
pub fn block_apply(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    block: &Block,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<Vec<TxReceipt>, String> {
    block_apply_internal(
        book,
        vt,
        heap,
        root,
        None,
        None,
        block,
        None,
        start,
        level,
        height,
        backend,
    )
}

/// Apply `block` while maintaining `Chain`'s incremental persistent `MerkleArena` root in `O(D log N)`
/// and reusing `Chain`'s persistent `IncrementalJit` cache across blocks/transactions.
#[allow(clippy::too_many_arguments)]
pub(crate) fn block_apply_merkle(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    merkle: &mut MerkleArena,
    merkle_root: &mut u32,
    jit_cache: &mut IncrementalJit,
    block: &Block,
    tx_hashes: Option<&[Hash]>,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<Vec<TxReceipt>, String> {
    block_apply_internal(
        book,
        vt,
        heap,
        root,
        Some((merkle, merkle_root)),
        Some(jit_cache),
        block,
        tx_hashes,
        start,
        level,
        height,
        backend,
    )
}

#[allow(clippy::too_many_arguments)]
fn block_apply_internal(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    mut merkle: Option<(&mut MerkleArena, &mut u32)>,
    jit_cache: Option<&mut IncrementalJit>,
    block: &Block,
    tx_hashes: Option<&[Hash]>,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<Vec<TxReceipt>, String> {
    let mut sum_work = 0u64;
    let mut sum_size = 0u64;
    let mut total_fees = 0u64;
    let mut digests = Vec::with_capacity(block.txns.len());
    for tx in &block.txns {
        if tx.work > BLOCK_WORK || tx.size > BLOCK_SIZE || tx.body.len() >= FILE_MOST {
            return Err("transaction exceeds block work or size limit".to_string());
        }
        if tx.size < tx.wire_bytes() {
            return Err("size is less than the bytes of the transaction".to_string());
        }
        sum_work = sum_work
            .checked_add(tx.work)
            .filter(|&w| w <= BLOCK_WORK)
            .ok_or_else(|| "block total work exceeds BLOCK_WORK".to_string())?;
        sum_size = sum_size
            .checked_add(tx.size)
            .filter(|&s| s <= BLOCK_SIZE)
            .ok_or_else(|| "block total size exceeds BLOCK_SIZE".to_string())?;
        total_fees = total_fees
            .checked_add(tx.fees)
            .ok_or_else(|| "block fee overflow".to_string())?;
        let digest = tx.digest(start, level);
        if hash_sum(digest) != SIGN_SUM {
            return Err("the signature is not of the account's key".to_string());
        }
        digests.push(digest);
    }

    // Verify pure state-independent WOTS `sign_open` in parallel across cores when >= 4 Txs.
    let mut opened_keys = vec![[0u8; 32]; block.txns.len()];
    if block.txns.len() >= 4 {
        let workers = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
            .clamp(2, 8)
            .min(block.txns.len());
        let chunk_len = block.txns.len().div_ceil(workers);
        std::thread::scope(|s| {
            let mut tx_slice = block.txns.as_slice();
            let mut dig_slice = digests.as_slice();
            let mut out_slice = opened_keys.as_mut_slice();
            while !tx_slice.is_empty() {
                let take = chunk_len.min(tx_slice.len());
                let (t_head, t_tail) = tx_slice.split_at(take);
                let (d_head, d_tail) = dig_slice.split_at(take);
                let (o_head, o_tail) = out_slice.split_at_mut(take);
                tx_slice = t_tail;
                dig_slice = d_tail;
                out_slice = o_tail;
                s.spawn(move || {
                    for i in 0..t_head.len() {
                        o_head[i] = sign_open(&t_head[i].sign, d_head[i]);
                    }
                });
            }
        });
    } else {
        for i in 0..block.txns.len() {
            opened_keys[i] = sign_open(&block.txns[i].sign, digests[i]);
        }
    }

    let mark = book.mark();
    let past = heap.val_hold(*root);
    let saved_merkle = merkle
        .as_ref()
        .map(|(arena, mroot)| (**mroot, arena.mark()));
    let mut local_block_jit;
    let jit_ref: &mut IncrementalJit = match jit_cache {
        Some(j) => j,
        None => {
            local_block_jit = IncrementalJit::new();
            &mut local_block_jit
        }
    };
    let mut receipts = Vec::with_capacity(block.txns.len());
    let mut cur_pre_root: Option<Hash> = None;
    let mut scratch_buf = Vec::new();
    let mut scratch_stack = Vec::new();

    for (idx, tx) in block.txns.iter().enumerate() {
        let tx_h = tx_hashes.and_then(|hs| hs.get(idx).copied());
        let res = tx_apply_internal(
            book,
            vt,
            heap,
            root,
            tx,
            tx_h,
            Some(opened_keys[idx]),
            cur_pre_root,
            merkle
                .as_mut()
                .map(|(arena, mroot)| (&mut **arena, &mut **mroot)),
            Some(jit_ref),
            &mut scratch_buf,
            &mut scratch_stack,
            start,
            level,
            height,
            backend,
        );
        match res {
            Ok((r, _)) => {
                cur_pre_root = Some(r.post_state_root);
                receipts.push(r);
            }
            Err(e) => {
                heap.val_lose(*root);
                *root = past;
                book.undo(mark);
                jit_ref.truncate_to_book_mark(mark);
                if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
                    (merkle.as_mut(), saved_merkle)
                {
                    **mroot = old_mroot;
                    arena.truncate(old_mark);
                }
                return Err(e);
            }
        }
    }

    let mut dummy_met = 0u64;
    let mut mine_entry = state_get(heap, book, vt, *root, block.mine, &mut dummy_met);
    let Some(reward_plus_fees) = block_reward(height).checked_add(total_fees) else {
        heap.val_lose(*root);
        *root = past;
        book.undo(mark);
        jit_ref.truncate_to_book_mark(mark);
        if let (Some((arena, mroot)), Some((old_mroot, old_mark))) = (merkle.as_mut(), saved_merkle)
        {
            **mroot = old_mroot;
            arena.truncate(old_mark);
        }
        return Err("miner reward overflow".to_string());
    };
    match &mut mine_entry {
        Entry::None => {
            mine_entry = Entry::User {
                key: block.mine,
                coin: reward_plus_fees,
            };
        }
        Entry::User { coin, .. } | Entry::Cont { coin, .. } => {
            let Some(new_coin) = coin.checked_add(reward_plus_fees) else {
                heap.val_lose(*root);
                *root = past;
                book.undo(mark);
                jit_ref.truncate_to_book_mark(mark);
                if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
                    (merkle.as_mut(), saved_merkle)
                {
                    **mroot = old_mroot;
                    arena.truncate(old_mark);
                }
                return Err("miner coin overflow".to_string());
            };
            *coin = new_coin;
        }
        Entry::Busy => {
            heap.val_lose(*root);
            *root = past;
            book.undo(mark);
            jit_ref.truncate_to_book_mark(mark);
            if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
                (merkle.as_mut(), saved_merkle)
            {
                **mroot = old_mroot;
                arena.truncate(old_mark);
            }
            return Err("miner contract is busy".to_string());
        }
    }

    let mut next = *root;
    state_put(heap, book, vt, &mut next, block.mine, mine_entry, &mut dummy_met);
    heap.val_keep(&mut next, vt.map, book, &[]);
    heap.val_lose(*root);
    heap.val_lose(past);
    *root = next;

    if let Some((arena, mroot)) = merkle {
        *mroot = arena.upsert_entry(
            *mroot,
            heap,
            book,
            block.mine,
            mine_entry,
            &mut scratch_buf,
            &mut scratch_stack,
        );
        debug_assert_eq!(arena.root_hash(*mroot), state_root(heap, book, vt, *root));
    }

    Ok(receipts)
}

/// Apply a single transaction under explicit [`SpecMode`], restoring `book.spec_mode` afterward.
#[allow(clippy::too_many_arguments)]
pub fn tx_apply_with_mode(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    tx: &Tx,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
    mode: SpecMode,
) -> Result<TxReceipt, String> {
    let prev_mode = book.spec_mode;
    book.spec_mode = mode;
    let res = tx_apply(book, vt, heap, root, tx, start, level, height, backend);
    book.spec_mode = prev_mode;
    res
}

/// Apply a full block under explicit [`SpecMode`], restoring `book.spec_mode` afterward.
#[allow(clippy::too_many_arguments)]
pub fn block_apply_with_mode(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    block: &Block,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
    mode: SpecMode,
) -> Result<Vec<TxReceipt>, String> {
    let prev_mode = book.spec_mode;
    book.spec_mode = mode;
    let res = block_apply(book, vt, heap, root, block, start, level, height, backend);
    book.spec_mode = prev_mode;
    res
}

// ============================================================================
// SpecMode::Rollup — 8-Leaf XMSS-micro, Detached FeeBump, DirectCall,
// Zero-Copy RunInputSlices, HashedTrie, and Lagged Header Root Verification
// ============================================================================

/// Apply a single `SpecMode::Rollup` envelope (`Direct` or detached `FeeBump` `Sponsored`) to `*root`.
#[allow(clippy::too_many_arguments)]
pub fn rollup_envelope_apply(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    env: &RollupEnvelope,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<TxReceipt, String> {
    rollup_envelope_apply_with_stats(book, vt, heap, root, env, start, level, height, backend)
        .map(|(r, _)| r)
}

/// Apply a single `SpecMode::Rollup` envelope and return incremental JIT compilation counters.
#[allow(clippy::too_many_arguments)]
pub fn rollup_envelope_apply_with_stats(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    env: &RollupEnvelope,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<(TxReceipt, JitCompileStats), String> {
    let mut scratch_buf = Vec::new();
    let mut scratch_stack = Vec::new();
    rollup_envelope_apply_internal(
        book,
        vt,
        heap,
        root,
        env,
        None,
        None,
        None,
        None,
        None,
        &mut scratch_buf,
        &mut scratch_stack,
        start,
        level,
        height,
        backend,
    )
}

#[allow(clippy::too_many_arguments)]
fn rollup_envelope_apply_internal(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    env: &RollupEnvelope,
    preopened_from_root: Option<Hash>,
    preopened_sponsor_root: Option<Hash>,
    known_pre_root: Option<Hash>,
    mut merkle: Option<(&mut MerkleArena, &mut u32)>,
    jit_cache: Option<&mut IncrementalJit>,
    scratch_buf: &mut Vec<u8>,
    scratch_stack: &mut Vec<(Val, u32)>,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<(TxReceipt, JitCompileStats), String> {
    if !book.spec_mode.is_rollup() {
        return Err("rollup execution requires SpecMode::Rollup".to_string());
    }
    let tx = env.tx();
    if tx.work > BLOCK_WORK {
        return Err("rollup transaction work exceeds BLOCK_WORK".to_string());
    }
    if tx.size < tx.permanent_wire_bytes() {
        return Err("rollup transaction size is less than permanent wire bytes".to_string());
    }
    if env.budget_size() > BLOCK_SIZE {
        return Err("rollup envelope size exceeds BLOCK_SIZE".to_string());
    }
    if let RollupTarget::Code(ref code) = tx.target {
        if code.len() >= FILE_MOST {
            return Err("rollup transaction code exceeds FILE_MOST".to_string());
        }
    }
    if tx.witness_len > ROLLUP_WITNESS_MAX
        || (tx.witness.len() as u64) != tx.witness_len
        || sha3_256(&tx.witness) != tx.witness_hash
    {
        return Err("rollup witness length or sha3_256 commitment mismatch".to_string());
    }
    let Some(total_fee) = env.total_fee() else {
        return Err("rollup combined fee overflows u64".to_string());
    };

    let needed_cells = tx
        .work
        .saturating_mul(2)
        .saturating_add(262_144)
        .min(DEFAULT_RUN_CELLS);
    heap.ensure_run_capacity(needed_cells);

    let mut dummy_met = 0u64;

    // Validate optional detached FeeBump sponsor BEFORE any state mutation (`Sponsor.lean` parity)
    let sponsor_plan: Option<(Hash, Hash, u64, u64)> = match env {
        RollupEnvelope::Direct(_) => None,
        RollupEnvelope::Sponsored {
            sponsor,
            sponsor_next,
            extra_fee,
            sponsor_auth,
            ..
        } => {
            if *sponsor == tx.from {
                return Err("FeeBump sponsor must differ from tx.from".to_string());
            }
            let Entry::User {
                key: sp_key,
                coin: sp_coin,
            } = state_get(heap, book, vt, *root, *sponsor, &mut dummy_met)
            else {
                return Err("FeeBump sponsor account cannot pay extra_fee".to_string());
            };
            if sp_coin < *extra_fee {
                return Err("FeeBump sponsor account cannot pay extra_fee".to_string());
            }
            let sp_sig_ok = match preopened_sponsor_root {
                Some(opened) => opened == sp_key,
                None => env
                    .sponsor_digest(start, level)
                    .is_some_and(|d| sponsor_auth.verify_digest(d, sp_key)),
            };
            if !sp_sig_ok {
                return Err("FeeBump sponsor XMSS-micro signature is invalid".to_string());
            }
            Some((*sponsor, *sponsor_next, sp_coin - *extra_fee, *extra_fee))
        }
    };

    // Validate sender balance & 8-leaf XMSS-micro auth
    let Entry::User {
        key: from_key,
        coin: from_coin,
    } = state_get(heap, book, vt, *root, tx.from, &mut dummy_met)
    else {
        return Err("the account cannot pay the fee".to_string());
    };
    if from_coin < tx.fees {
        return Err("the account cannot pay the fee".to_string());
    }
    let from_sig_ok = match preopened_from_root {
        Some(opened) => opened == from_key,
        None => tx.verify_signed(start, level, from_key, false),
    };
    if !from_sig_ok {
        return Err("the XMSS-micro signature is not of the account's key".to_string());
    }

    let tx_hash = env.permanent_hash();
    let pre_root = if let Some((ref arena, ref mroot)) = merkle {
        arena.root_hash(**mroot)
    } else if let Some(r) = known_pre_root {
        r
    } else {
        state_root(heap, book, vt, *root)
    };

    // Step 1: atomic fee debit & key rotation for sponsor (if any) and sender (unconditional once valid!)
    let mut paid = *root;
    if let Some((sponsor, sponsor_next, sp_paid_coin, _)) = sponsor_plan {
        state_put(
            heap,
            book,
            vt,
            &mut paid,
            sponsor,
            Entry::User {
                key: sponsor_next,
                coin: sp_paid_coin,
            },
            &mut dummy_met,
        );
        if let Some((ref mut arena, ref mut mroot)) = merkle {
            **mroot = arena.upsert(
                **mroot,
                trie_slot_key(SpecMode::Rollup, sponsor),
                entry_digest_user_for_mode(SpecMode::Rollup, sponsor, sponsor_next, sp_paid_coin),
            );
        }
    }
    let paid_coin = from_coin - tx.fees;
    state_put(
        heap,
        book,
        vt,
        &mut paid,
        tx.from,
        Entry::User {
            key: tx.next,
            coin: paid_coin,
        },
        &mut dummy_met,
    );
    if let Some((ref mut arena, ref mut mroot)) = merkle {
        **mroot = arena.upsert(
            **mroot,
            trie_slot_key(SpecMode::Rollup, tx.from),
            entry_digest_user_for_mode(SpecMode::Rollup, tx.from, tx.next, paid_coin),
        );
    }
    let cells_before = heap.val_keep(&mut paid, vt.map, book, &[]);
    heap.val_lose(*root);
    *root = paid;

    let mark = book.mark();
    let mut local_jit;
    let jit_ref: &mut IncrementalJit = match jit_cache {
        Some(j) => {
            j.reset_for_next_tx();
            j
        }
        None => {
            local_jit = IncrementalJit::new();
            &mut local_jit
        }
    };

    let mut work_left = tx.work;
    let mut cold_left = tx.work;
    let mut code_cells = 0u64;
    let mut next_root = paid;
    let mut body_err: Option<StepFail> = None;
    let mut jit_stats = JitCompileStats::default();
    let mut committed_dirty: Vec<Hash> = Vec::new();
    let inputs = RunInputSlices::new(&tx.calldata, &tx.witness);

    match &tx.target {
        RollupTarget::Code(code) => match body_load_bytes(book, code) {
            Err(e) => {
                body_err = Some(StepFail::new(TxFailTag::BadBody, format!("body: {e}")));
            }
            Ok(loaded_body) => {
                let mut reached_files = HashSet::new();
                match CompiledJit::reach_book_files(
                    book,
                    &mut reached_files,
                    &loaded_body.book_deps,
                    &mut work_left,
                ) {
                    Err(()) => {
                        body_err =
                            Some(StepFail::new(TxFailTag::OutOfWork, "body: out of work"));
                    }
                    Ok(reached_order) => {
                        let last_check = loaded_body.last_fun.and_then(|fi| {
                            let fd = &loaded_body.funs[fi as usize];
                            let stat = check_main_sig(
                                book,
                                vt,
                                fd.arg_type,
                                fd.ret_type,
                                &loaded_body.body_types,
                            )?;
                            if type_body(book, stat, &loaded_body.body_types) {
                                Some((fi as usize, stat, fd.ret_type))
                            } else {
                                None
                            }
                        });
                        match last_check {
                            None => {
                                body_err = Some(StepFail::new(
                                    TxFailTag::BadBody,
                                    "body: its last definition is not a main",
                                ));
                            }
                            Some((last_fun, stat_ty, ret_ty)) => {
                                let init_stat_a =
                                    book.get_type(stat_ty, &loaded_body.body_types).a;
                                let init_stat = heap.val_sign(
                                    UNIT,
                                    init_stat_a,
                                    0,
                                    book,
                                    &loaded_body.body_types,
                                );
                                let prev_body_c = jit_ref.body_compile_count;
                                let prev_book_c = jit_ref.book_file_compile_count;
                                let mut ctx = ExecCtx {
                                    book,
                                    vt,
                                    heap,
                                    body: Some(&loaded_body),
                                    body_last_fun: last_fun,
                                    inputs,
                                    backend,
                                    reached_files,
                                    pending_book_files: reached_order,
                                    jit: jit_ref,
                                    root: paid,
                                    height,
                                    work: work_left,
                                    cold_left,
                                    met: 0,
                                    code_cells: 0,
                                    calls: vec![CallFrame {
                                        self_addr: tx.from,
                                        from_addr: tx.from,
                                        ret_type: ret_ty,
                                        is_body: true,
                                        main_book_id: 0,
                                        coin: 0,
                                        stat: 0,
                                    }],
                                    dirty_set: HashSet::new(),
                                    dirty_addrs: Vec::new(),
                                };
                                let run_res = ctx
                                    .exec_call(0, init_stat, 0, EMPTY_DATA)
                                    .and_then(|io| ctx.exec_loop(io));
                                work_left = ctx.work;
                                cold_left = ctx.cold_left;
                                code_cells = ctx.code_cells;
                                next_root = ctx.root;
                                jit_stats = JitCompileStats {
                                    body_compiles: ctx.jit.body_compile_count - prev_body_c,
                                    book_file_compiles: ctx.jit.book_file_compile_count
                                        - prev_book_c,
                                    total_code_bytes: ctx.jit.total_code_bytes,
                                };
                                match run_res {
                                    Ok(()) => committed_dirty = ctx.dirty_addrs,
                                    Err(e) => body_err = Some(e),
                                }
                            }
                        }
                    }
                }
            }
        },
        RollupTarget::DirectCall(main_idx) => {
            let main_idx = *main_idx;
            let direct_check = book.defs.get(main_idx as usize).and_then(|def| {
                let stat = def_main(book, vt, def)?;
                if type_body(book, stat, &[]) {
                    Some((stat, def.ret_type))
                } else {
                    None
                }
            });
            match direct_check {
                None => {
                    body_err = Some(StepFail::new(
                        TxFailTag::BadBody,
                        "DirectCall: Book entry is not a valid tx-body main",
                    ));
                }
                Some((stat_ty, ret_ty)) => {
                    let mut reached_files = HashSet::new();
                    match CompiledJit::reach_book_files(
                        book,
                        &mut reached_files,
                        &[main_idx],
                        &mut work_left,
                    ) {
                        Err(()) => {
                            body_err = Some(StepFail::new(
                                TxFailTag::OutOfWork,
                                "DirectCall: out of work",
                            ));
                        }
                        Ok(reached_order) => {
                            let init_stat_a = book.get_type(stat_ty, &[]).a;
                            let init_stat = heap.val_sign(UNIT, init_stat_a, 0, book, &[]);
                            let prev_body_c = jit_ref.body_compile_count;
                            let prev_book_c = jit_ref.book_file_compile_count;
                            let mut ctx = ExecCtx {
                                book,
                                vt,
                                heap,
                                body: None,
                                body_last_fun: 0,
                                inputs,
                                backend,
                                reached_files,
                                pending_book_files: reached_order,
                                jit: jit_ref,
                                root: paid,
                                height,
                                work: work_left,
                                cold_left,
                                met: 0,
                                code_cells: 0,
                                calls: vec![CallFrame {
                                    self_addr: tx.from,
                                    from_addr: tx.from,
                                    ret_type: ret_ty,
                                    is_body: false,
                                    main_book_id: main_idx as u64,
                                    coin: 0,
                                    stat: 0,
                                }],
                                dirty_set: HashSet::new(),
                                dirty_addrs: Vec::new(),
                            };
                            let run_res = ctx
                                .exec_call(0, init_stat, 0, EMPTY_DATA)
                                .and_then(|io| ctx.exec_loop(io));
                            work_left = ctx.work;
                            cold_left = ctx.cold_left;
                            code_cells = ctx.code_cells;
                            next_root = ctx.root;
                            jit_stats = JitCompileStats {
                                body_compiles: ctx.jit.body_compile_count - prev_body_c,
                                book_file_compiles: ctx.jit.book_file_compile_count - prev_book_c,
                                total_code_bytes: ctx.jit.total_code_bytes,
                            };
                            match run_res {
                                Ok(()) => committed_dirty = ctx.dirty_addrs,
                                Err(e) => body_err = Some(e),
                            }
                        }
                    }
                }
            }
        }
    }

    let mut body_ok = body_err.is_none();
    let mut cells_after = cells_before;

    if !body_ok {
        heap.heap_back();
    } else if heap.val_pay(next_root, vt.map, book, &[], &mut work_left).is_err() {
        body_ok = false;
        body_err = Some(StepFail::new(TxFailTag::OutOfWork, "out of work"));
        heap.heap_back();
    } else {
        let kept_cells = heap.val_keep(&mut next_root, vt.map, book, &[]);
        let max_growth = (tx.size - tx.permanent_wire_bytes()) / 16;
        if (kept_cells as u128) + (code_cells as u128)
            > (cells_before as u128) + (max_growth as u128)
        {
            body_ok = false;
            body_err = Some(StepFail::new(TxFailTag::OutOfSize, "out of size"));
            heap.val_lose(next_root);
        } else {
            heap.val_lose(paid);
            *root = next_root;
            cells_after = kept_cells;
        }
    }

    if !body_ok {
        book.undo(mark);
        jit_ref.truncate_to_book_mark(mark);
        work_left = 0;
        code_cells = 0;
    } else if cold_left < work_left {
        work_left = cold_left;
    }
    jit_ref.reset_for_next_tx();

    let post_root = if let Some((arena, mroot)) = merkle {
        if body_ok {
            for addr in committed_dirty {
                let entry = state_get(heap, book, vt, *root, addr, &mut dummy_met);
                *mroot = arena.upsert_entry(
                    *mroot,
                    heap,
                    book,
                    addr,
                    entry,
                    scratch_buf,
                    scratch_stack,
                );
            }
        }
        let h = arena.root_hash(*mroot);
        debug_assert_eq!(h, state_root(heap, book, vt, *root));
        h
    } else {
        state_root(heap, book, vt, *root)
    };

    let (fail_tag, why) = match body_err {
        None => (TxFailTag::None, String::new()),
        Some(sf) => (sf.tag, sf.why),
    };

    Ok((
        TxReceipt {
            tx_hash,
            height,
            from: tx.from,
            fees: total_fee,
            work_limit: tx.work,
            work_used: tx.work.saturating_sub(work_left),
            work_left,
            size_limit: tx.size,
            cells_before,
            cells_after,
            book_cells_added: code_cells,
            body_ok,
            fail_tag,
            why,
            pre_state_root: pre_root,
            post_state_root: post_root,
        },
        jit_stats,
    ))
}

/// Apply a full unpruned [`RollupBlock`] atomically in `SpecMode::Rollup`, verifying lagged
/// `parent_state_root`, `witness_root`, `effects_root`, `XMSS-micro` & detached `FeeBump` auths,
/// and crediting `block_reward(height) + sum(tx.fees + extra_fee)` to `block.mine`.
#[allow(clippy::too_many_arguments)]
pub fn rollup_block_apply(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    block: &RollupBlock,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<Vec<TxReceipt>, String> {
    rollup_block_apply_internal(
        book,
        vt,
        heap,
        root,
        None,
        None,
        block,
        true,
        start,
        level,
        height,
        backend,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn rollup_block_apply_merkle(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    merkle: &mut MerkleArena,
    merkle_root: &mut u32,
    jit_cache: &mut IncrementalJit,
    block: &RollupBlock,
    verify_header_roots: bool,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<Vec<TxReceipt>, String> {
    rollup_block_apply_internal(
        book,
        vt,
        heap,
        root,
        Some((merkle, merkle_root)),
        Some(jit_cache),
        block,
        verify_header_roots,
        start,
        level,
        height,
        backend,
    )
}

#[allow(clippy::too_many_arguments)]
fn rollup_block_apply_internal(
    book: &mut Book,
    vt: &VmTypes,
    heap: &mut Heap,
    root: &mut Val,
    mut merkle: Option<(&mut MerkleArena, &mut u32)>,
    jit_cache: Option<&mut IncrementalJit>,
    block: &RollupBlock,
    verify_header_roots: bool,
    start: u64,
    level: u32,
    height: u64,
    backend: ExecBackend,
) -> Result<Vec<TxReceipt>, String> {
    if !book.spec_mode.is_rollup() {
        return Err("rollup_block_apply requires SpecMode::Rollup".to_string());
    }
    if block.witnesses_pruned {
        return Err("cannot execute witness-pruned RollupBlock directly".to_string());
    }

    let pre_block_root = if let Some((ref arena, ref mroot)) = merkle {
        arena.root_hash(**mroot)
    } else {
        state_root(heap, book, vt, *root)
    };
    if verify_header_roots {
        if block.parent_state_root != pre_block_root {
            return Err("rollup block parent_state_root mismatch".to_string());
        }
        if block.witness_root != block.computed_witness_root() {
            return Err("rollup block witness_root mismatch".to_string());
        }
    }

    let mut sum_work = 0u64;
    let mut sum_size = 0u64;
    let mut sum_witness = 0u64;
    let mut total_fees = 0u64;
    let mut tx_sighashes = Vec::with_capacity(block.envelopes.len());
    let mut sponsor_digests: Vec<Option<Hash>> = Vec::with_capacity(block.envelopes.len());

    for env in &block.envelopes {
        let tx = env.tx();
        let env_size = env.budget_size();
        if tx.work > BLOCK_WORK || tx.size < tx.permanent_wire_bytes() || env_size > BLOCK_SIZE {
            return Err("rollup envelope exceeds work or permanent size limit".to_string());
        }
        if let RollupTarget::Code(ref code) = tx.target {
            if code.len() >= FILE_MOST {
                return Err("rollup transaction code exceeds FILE_MOST".to_string());
            }
        }
        if tx.witness_len > ROLLUP_WITNESS_MAX
            || (tx.witness.len() as u64) != tx.witness_len
            || sha3_256(&tx.witness) != tx.witness_hash
        {
            return Err("rollup witness commitment mismatch".to_string());
        }
        sum_work = sum_work
            .checked_add(tx.work)
            .filter(|&w| w <= BLOCK_WORK)
            .ok_or_else(|| "rollup block total work exceeds BLOCK_WORK".to_string())?;
        sum_size = sum_size
            .checked_add(env_size)
            .filter(|&s| s <= BLOCK_SIZE)
            .ok_or_else(|| "rollup block permanent size exceeds BLOCK_SIZE".to_string())?;
        sum_witness = sum_witness
            .checked_add(tx.witness_len)
            .filter(|&w| w <= ROLLUP_WITNESS_MAX)
            .ok_or_else(|| "rollup block total witness exceeds ROLLUP_WITNESS_MAX".to_string())?;
        let env_fee = env
            .total_fee()
            .ok_or_else(|| "rollup envelope combined fee overflow".to_string())?;
        total_fees = total_fees
            .checked_add(env_fee)
            .ok_or_else(|| "rollup block total fee overflow".to_string())?;
        let sighash = tx.sighash(start, level);
        if hash_sum(sighash) != SIGN_SUM {
            return Err("rollup tx sighash byte sum != 4080".to_string());
        }
        let sp_dig = match env {
            RollupEnvelope::Direct(_) => None,
            RollupEnvelope::Sponsored { sponsor, .. } => {
                if *sponsor == tx.from {
                    return Err("FeeBump sponsor must differ from tx.from".to_string());
                }
                let d = env.sponsor_digest(start, level).unwrap();
                if hash_sum(d) != SIGN_SUM {
                    return Err("FeeBump sponsor digest byte sum != 4080".to_string());
                }
                Some(d)
            }
        };
        tx_sighashes.push(sighash);
        sponsor_digests.push(sp_dig);
    }

    // Open all XMSS-micro auth roots (state-independent WOTS + 3-level Merkle folding).
    let mut opened_from: Vec<Option<Hash>> = vec![None; block.envelopes.len()];
    let mut opened_sponsor: Vec<Option<Hash>> = vec![None; block.envelopes.len()];
    for i in 0..block.envelopes.len() {
        let env = &block.envelopes[i];
        opened_from[i] = env.tx().auth.open_root(tx_sighashes[i]);
        if opened_from[i].is_none() {
            return Err("rollup tx XMSS-micro auth failed".to_string());
        }
        if let (
            RollupEnvelope::Sponsored { sponsor_auth, .. },
            Some(sp_dig),
        ) = (env, sponsor_digests[i])
        {
            opened_sponsor[i] = sponsor_auth.open_root(sp_dig);
            if opened_sponsor[i].is_none() {
                return Err("FeeBump sponsor XMSS-micro auth failed".to_string());
            }
        }
    }

    let mark = book.mark();
    let past = heap.val_hold(*root);
    let saved_merkle = merkle
        .as_ref()
        .map(|(arena, mroot)| (**mroot, arena.mark()));
    let mut local_block_jit;
    let jit_ref: &mut IncrementalJit = match jit_cache {
        Some(j) => j,
        None => {
            local_block_jit = IncrementalJit::new();
            &mut local_block_jit
        }
    };
    let mut receipts = Vec::with_capacity(block.envelopes.len());
    let mut cur_pre_root = Some(pre_block_root);
    let mut scratch_buf = Vec::new();
    let mut scratch_stack = Vec::new();

    for (idx, env) in block.envelopes.iter().enumerate() {
        let res = rollup_envelope_apply_internal(
            book,
            vt,
            heap,
            root,
            env,
            opened_from[idx],
            opened_sponsor[idx],
            cur_pre_root,
            merkle
                .as_mut()
                .map(|(arena, mroot)| (&mut **arena, &mut **mroot)),
            Some(jit_ref),
            &mut scratch_buf,
            &mut scratch_stack,
            start,
            level,
            height,
            backend,
        );
        match res {
            Ok((r, _)) => {
                cur_pre_root = Some(r.post_state_root);
                receipts.push(r);
            }
            Err(e) => {
                heap.val_lose(*root);
                *root = past;
                book.undo(mark);
                jit_ref.truncate_to_book_mark(mark);
                if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
                    (merkle.as_mut(), saved_merkle)
                {
                    **mroot = old_mroot;
                    arena.truncate(old_mark);
                }
                return Err(e);
            }
        }
    }

    if verify_header_roots && effects_root(&receipts) != block.effects_root {
        heap.val_lose(*root);
        *root = past;
        book.undo(mark);
        jit_ref.truncate_to_book_mark(mark);
        if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
            (merkle.as_mut(), saved_merkle)
        {
            **mroot = old_mroot;
            arena.truncate(old_mark);
        }
        return Err("rollup block effects_root mismatch".to_string());
    }

    let mut dummy_met = 0u64;
    let mut mine_entry = state_get(heap, book, vt, *root, block.mine, &mut dummy_met);
    let Some(reward_plus_fees) = block_reward(height).checked_add(total_fees) else {
        heap.val_lose(*root);
        *root = past;
        book.undo(mark);
        jit_ref.truncate_to_book_mark(mark);
        if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
            (merkle.as_mut(), saved_merkle)
        {
            **mroot = old_mroot;
            arena.truncate(old_mark);
        }
        return Err("miner reward overflow".to_string());
    };
    match &mut mine_entry {
        Entry::None => {
            mine_entry = Entry::User {
                key: block.mine,
                coin: reward_plus_fees,
            };
        }
        Entry::User { coin, .. } | Entry::Cont { coin, .. } => {
            let Some(new_coin) = coin.checked_add(reward_plus_fees) else {
                heap.val_lose(*root);
                *root = past;
                book.undo(mark);
                jit_ref.truncate_to_book_mark(mark);
                if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
                    (merkle.as_mut(), saved_merkle)
                {
                    **mroot = old_mroot;
                    arena.truncate(old_mark);
                }
                return Err("miner coin overflow".to_string());
            };
            *coin = new_coin;
        }
        Entry::Busy => {
            heap.val_lose(*root);
            *root = past;
            book.undo(mark);
            jit_ref.truncate_to_book_mark(mark);
            if let (Some((arena, mroot)), Some((old_mroot, old_mark))) =
                (merkle.as_mut(), saved_merkle)
            {
                **mroot = old_mroot;
                arena.truncate(old_mark);
            }
            return Err("miner contract is busy".to_string());
        }
    }

    let mut next = *root;
    state_put(heap, book, vt, &mut next, block.mine, mine_entry, &mut dummy_met);
    heap.val_keep(&mut next, vt.map, book, &[]);
    heap.val_lose(*root);
    heap.val_lose(past);
    *root = next;

    if let Some((arena, mroot)) = merkle {
        *mroot = arena.upsert_entry(
            *mroot,
            heap,
            book,
            block.mine,
            mine_entry,
            &mut scratch_buf,
            &mut scratch_stack,
        );
        debug_assert_eq!(arena.root_hash(*mroot), state_root(heap, book, vt, *root));
    }

    Ok(receipts)
}
