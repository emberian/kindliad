//! Exact consensus transaction and block execution (`exec.c` & `chain.c` match).
//!
//! Supports both 1-pass Native JIT (`ExecBackend::Jit`) and Reference Interpreter
//! (`ExecBackend::Interpreter`) for differential parity verification.

use std::collections::HashSet;

use kindliad_jit::{
    body_load_bytes, book_load_bytes, eval_function, Book, CompiledJit, Heap, IncrementalJit,
    LoadedFile, Val, Verdict, FILE_MOST, REACH_BYTE, REACH_WORK, UNIT,
};
use kindliad_sha3::{hash_numb, hash_with, sha3_256, Hash, SpecMode};

use crate::state::{
    check_main_sig, data_val, def_init, def_main, hash_val, state_get, state_put, state_root,
    state_take, type_body, val_see_hash, Entry, TxReceipt, VmTypes,
};
use crate::wire::{block_reward, Block, Tx, BLOCK_SIZE, BLOCK_WORK};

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

enum ActnOutcome {
    Fail(String),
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
    body: &'a LoadedFile,
    body_last_fun: usize,
    backend: ExecBackend,
    reached_files: HashSet<usize>,
    pending_book_files: Vec<usize>,
    jit: IncrementalJit,
    root: Val,
    height: u64,
    work: u64,
    cold_left: u64,
    met: u64,
    code_cells: u64,
    calls: Vec<CallFrame>,
}

impl<'a> ExecCtx<'a> {
    fn pay(&mut self, amount: u64) -> Result<(), String> {
        if self.work < amount {
            self.work = 0;
            return Err("out of work".to_string());
        }
        self.work -= amount;
        Ok(())
    }

    fn ensure_book_entry_reached(&mut self, entry_id: u32) -> Result<(), String> {
        let mut fuel = self.work;
        let newly = CompiledJit::reach_book_files(
            self.book,
            &mut self.reached_files,
            &[entry_id],
            &mut fuel,
        )
        .map_err(|()| {
            self.work = 0;
            "out of work".to_string()
        })?;
        self.work = fuel;
        if !newly.is_empty() {
            self.pending_book_files.extend(newly);
        }
        Ok(())
    }

    fn ensure_compiled(&mut self) -> Result<(), String> {
        if self.backend == ExecBackend::Jit {
            self.jit.ensure_body_compiled(self.book, self.body)?;
            for file_idx in std::mem::take(&mut self.pending_book_files) {
                self.jit.ensure_book_file_compiled(self.book, file_idx)?;
            }
        }
        Ok(())
    }

    fn run_entry(
        &mut self,
        is_body: bool,
        book_id: Option<u32>,
        arg: Val,
    ) -> Result<Val, String> {
        if let Some(bid) = book_id {
            self.ensure_book_entry_reached(bid)?;
        }
        // Ensure run arena can cover worst-case allocations (at most `self.work` cells).
        let verdict = match self.backend {
            ExecBackend::Interpreter => eval_function(
                self.book,
                Some(self.body),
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
            ),
            ExecBackend::Jit => {
                self.ensure_compiled()?;
                if let Some(bid) = book_id {
                    self.jit
                        .run_book(bid, arg, self.heap, self.work, self.cold_left)
                } else {
                    self.jit.run_body(
                        self.body_last_fun,
                        arg,
                        self.heap,
                        self.work,
                        self.cold_left,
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
                Err("out of work".to_string())
            }
            Verdict::OutOfStack => {
                self.work = 0;
                Err("out of stack".to_string())
            }
            Verdict::InvalidEntry => {
                self.work = 0;
                Err("invalid compiled entry offset".to_string())
            }
            Verdict::NoArm { fun_name, side } => {
                self.work = 0;
                let ch = if side == 0 { '-' } else { '+' };
                Err(format!("{fun_name} has no arm for {ch}"))
            }
        }
    }

    fn exec_call(&mut self, frame_idx: usize, stat: Val, coin: u64, argm: Val) -> Result<Val, String> {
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

    fn exec_data(&mut self, mut v: Val, price: u64) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        while self.heap.val_side(&mut v, self.vt.data, self.book, &[]) != 0 {
            self.pay(price)?;
            let (n, rest) = self.heap.val_open(v);
            out.extend_from_slice(&n.to_le_bytes());
            v = rest;
        }
        Ok(out)
    }

    fn exec_defn(&mut self, code: Val) -> ActnOutcome {
        let was = self.book.mark();
        let from = was.defs as u64;
        if let Err(e) = self.pay(REACH_WORK) {
            return ActnOutcome::Fail(e);
        }
        let bytes = match self.exec_data(code, 8 * REACH_BYTE) {
            Ok(b) => b,
            Err(e) => return ActnOutcome::Fail(e),
        };
        let numbers = (bytes.len() / 8) as u64;
        let res = book_load_bytes(self.book, &bytes);
        self.code_cells = self
            .code_cells
            .saturating_add(self.book.defn_cells(numbers, was));
        match res {
            Ok(_) => {
                let ans = data_val(self.heap, self.book, self.vt, &[from]);
                ActnOutcome::Answer(ans)
            }
            Err(why) => ActnOutcome::Fail(format!("Defn: {why}")),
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
            return ActnOutcome::Fail("Inst: the Book has no such entry".to_string());
        }
        let Some(stat_ty) = def_main(self.book, self.vt, &self.book.defs[main_id as usize]) else {
            return ActnOutcome::Fail("Inst: not a main and the init of its state".to_string());
        };
        if !def_init(
            self.book,
            self.vt,
            &self.book.defs[init_id as usize],
            stat_ty,
        ) {
            return ActnOutcome::Fail("Inst: not a main and the init of its state".to_string());
        }
        let maker = self.calls.last().unwrap().self_addr;
        let addr = hash_with(maker, salt);
        let at = state_get(self.heap, self.book, self.vt, self.root, addr, &mut self.met);
        let inherited_coin = match at {
            Entry::Cont { .. } | Entry::Busy => {
                return ActnOutcome::Fail("Inst: the address is taken".to_string());
            }
            Entry::User { coin, .. } => coin,
            Entry::None => 0,
        };
        let first_stat = match self.run_entry(false, Some(init_id as u32), v) {
            Ok(s) => s,
            Err(e) => return ActnOutcome::Fail(format!("Inst: {e}")),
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
                _ => return ActnOutcome::Fail("Send: not enough coin".to_string()),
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
        } else {
            let c = &mut self.calls[depth - 1];
            if c.coin < coin {
                return ActnOutcome::Fail("Send: not enough coin".to_string());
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
                ActnOutcome::Answer(data_val(self.heap, self.book, self.vt, &[]))
            }
            Entry::User { key, coin: old_c } => {
                let Some(new_coin) = old_c.checked_add(coin) else {
                    return ActnOutcome::Fail("Send: coin overflow".to_string());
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
                ActnOutcome::Answer(data_val(self.heap, self.book, self.vt, &[]))
            }
            Entry::Cont { coin: old_c, .. } => {
                let Some(new_coin) = old_c.checked_add(coin) else {
                    return ActnOutcome::Fail("Send: coin overflow".to_string());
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
            Entry::Busy => ActnOutcome::Fail("Send: the contract is waiting".to_string()),
        }
    }

    fn exec_hash(&mut self, data: Val) -> ActnOutcome {
        let bytes = match self.exec_data(data, WORK_HASH) {
            Ok(b) => b,
            Err(e) => return ActnOutcome::Fail(e),
        };
        let h = sha3_256(&bytes);
        let words = [
            hash_numb(h, 0),
            hash_numb(h, 1),
            hash_numb(h, 2),
            hash_numb(h, 3),
        ];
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

    fn exec_loop(&mut self, mut io: Val) -> Result<(), String> {
        loop {
            let depth = self.calls.len();
            let c_ret = self.calls[depth - 1].ret_type;
            let btypes: &[kindliad_jit::TypeNode] = if self.calls[depth - 1].is_body {
                &self.body.body_types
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
    if tx.work > BLOCK_WORK {
        return Err("transaction work exceeds BLOCK_WORK".to_string());
    }
    if tx.size > BLOCK_SIZE {
        return Err("transaction size exceeds BLOCK_SIZE".to_string());
    }
    if tx.body.len() >= FILE_MOST {
        return Err("transaction body exceeds FILE_MOST".to_string());
    }
    let Some(needed_cells) = tx.work.checked_add(65_536) else {
        return Err("transaction work overflow".to_string());
    };
    if !heap.try_ensure_run_capacity(needed_cells) {
        return Err("transaction run heap capacity exceeded".to_string());
    }

    let tx_hash = tx.hash();
    let pre_root = state_root(heap, book, vt, *root);

    let mut dummy_met = 0u64;
    let from = state_get(heap, book, vt, *root, tx.from, &mut dummy_met);
    let Entry::User { key: from_key, coin: from_coin } = from else {
        return Err("the account cannot pay the fee".to_string());
    };
    if from_coin < tx.fees {
        return Err("the account cannot pay the fee".to_string());
    }
    if tx.size < tx.wire_bytes() {
        return Err("size is less than the bytes of the transaction".to_string());
    }
    if !tx.verify_signed(start, level, from_key) {
        return Err("the signature is not of the account's key".to_string());
    }

    // Charge fee and rotate one-time key (unconditional once valid!)
    let mut paid = *root;
    state_put(
        heap,
        book,
        vt,
        &mut paid,
        tx.from,
        Entry::User {
            key: tx.next,
            coin: from_coin - tx.fees,
        },
        &mut dummy_met,
    );
    let cells_before = heap.val_keep(&mut paid, vt.map, book, &[]);
    heap.val_lose(*root);
    *root = paid;

    let mark = book.mark();

    let mut work_left = tx.work;
    let mut cold_left = tx.work;
    let mut code_cells = 0u64;
    let mut next_root = paid;
    let mut body_err: Option<String> = None;
    let mut jit_stats = JitCompileStats::default();

    match body_load_bytes(book, &tx.body) {
        Err(e) => {
            body_err = Some(format!("body: {e}"));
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
                    body_err = Some("body: out of work".to_string());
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
                            body_err = Some("body: its last definition is not a main".to_string());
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
                            let init_argm = data_val(heap, book, vt, &[]);

                            let mut ctx = ExecCtx {
                                book,
                                vt,
                                heap,
                                body: &loaded_body,
                                body_last_fun: last_fun,
                                backend,
                                reached_files,
                                pending_book_files: reached_order,
                                jit: IncrementalJit::new(),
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
                            };

                            let run_res = ctx
                                .exec_call(0, init_stat, 0, init_argm)
                                .and_then(|io| ctx.exec_loop(io));

                            work_left = ctx.work;
                            cold_left = ctx.cold_left;
                            code_cells = ctx.code_cells;
                            next_root = ctx.root;
                            jit_stats = JitCompileStats {
                                body_compiles: ctx.jit.body_compile_count,
                                book_file_compiles: ctx.jit.book_file_compile_count,
                                total_code_bytes: ctx.jit.total_code_bytes,
                            };
                            if let Err(e) = run_res {
                                body_err = Some(e);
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
        body_err = Some("out of work".to_string());
        heap.heap_back();
    } else {
        let kept_cells = heap.val_keep(&mut next_root, vt.map, book, &[]);
        let max_growth = (tx.size - tx.wire_bytes()) / 16;
        if (kept_cells as u128) + (code_cells as u128)
            > (cells_before as u128) + (max_growth as u128)
        {
            body_ok = false;
            body_err = Some("out of size".to_string());
            heap.val_lose(next_root);
        } else {
            heap.val_lose(paid);
            *root = next_root;
            cells_after = kept_cells;
        }
    }

    if !body_ok {
        book.undo(mark);
        work_left = 0;
        code_cells = 0;
    } else if cold_left < work_left {
        work_left = cold_left;
    }

    let post_root = state_root(heap, book, vt, *root);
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
            why: body_err.unwrap_or_default(),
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
    let mut sum_work = 0u64;
    let mut sum_size = 0u64;
    for tx in &block.txns {
        if tx.work > BLOCK_WORK || tx.size > BLOCK_SIZE || tx.body.len() >= FILE_MOST {
            return Err("transaction exceeds block work or size limit".to_string());
        }
        sum_work = sum_work
            .checked_add(tx.work)
            .filter(|&w| w <= BLOCK_WORK)
            .ok_or_else(|| "block total work exceeds BLOCK_WORK".to_string())?;
        sum_size = sum_size
            .checked_add(tx.size)
            .filter(|&s| s <= BLOCK_SIZE)
            .ok_or_else(|| "block total size exceeds BLOCK_SIZE".to_string())?;
    }

    let mark = book.mark();
    let past = heap.val_hold(*root);
    let mut receipts = Vec::with_capacity(block.txns.len());
    let mut total_fees = 0u64;

    for tx in &block.txns {
        match tx_apply(book, vt, heap, root, tx, start, level, height, backend) {
            Ok(r) => {
                let Some(next_fees) = total_fees.checked_add(tx.fees) else {
                    heap.val_lose(*root);
                    *root = past;
                    book.undo(mark);
                    return Err("block fee overflow".to_string());
                };
                total_fees = next_fees;
                receipts.push(r);
            }
            Err(e) => {
                heap.val_lose(*root);
                *root = past;
                book.undo(mark);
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
                return Err("miner coin overflow".to_string());
            };
            *coin = new_coin;
        }
        Entry::Busy => {
            heap.val_lose(*root);
            *root = past;
            book.undo(mark);
            return Err("miner contract is busy".to_string());
        }
    }

    let mut next = *root;
    state_put(heap, book, vt, &mut next, block.mine, mine_entry, &mut dummy_met);
    heap.val_keep(&mut next, vt.map, book, &[]);
    heap.val_lose(*root);
    heap.val_lose(past);
    *root = next;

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
