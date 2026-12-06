//! Wire-compatible `kindliad` consensus node library:
//! - Exact wire codecs (`Tx`, `Block`, `Head`, 1,024-byte UDP packets)
//! - Canonical LSB-bit crit-bit state map + off-wire SHA3-256 state root + `WitnessedReceipt`
//! - Full `tx_apply` and `block_apply` over 1-pass Native JIT or Reference Interpreter
//! - Heaviest-chain fork choice + ASERT difficulty + crash-safe `BlockStore` + anti-clone `WalletLatch`
//! - Eclipse-resistant `/16`-subnet-bucketed `PeerManager` with isolated PoW vs Tx CPU budgets

pub mod chain;
pub mod exec;
pub mod net;
pub mod state;
pub mod storage;
pub mod wire;

pub use chain::{mine_block, AddResult, Chain, ChainLink, ZERO_HASH};
pub use exec::{
    block_apply, block_apply_with_mode, tx_apply, tx_apply_with_mode, tx_apply_with_stats,
    ExecBackend, JitCompileStats, WORK_CALL, WORK_HASH, WORK_INST, WORK_NODE, WORK_SEND,
};
pub use kindliad_sha3::{SpecMode, U256};
pub use net::{
    json_escape, validate_mempool_tx, NodeEndpoint, PeerEntry, PeerManager, Penalty,
    RequestBackoff, SubnetBucket, TrafficClass, DEFAULT_RPC_PORT, DEFAULT_UDP_PORT, MAX_PEERS,
    MAX_PEERS_PER_SUBNET,
};
pub use state::{
    check_main_sig, data_val, def_init, def_main, effects_root, encode_entry, encode_nat,
    encode_val, encode_val_with_body_types, entry_digest, hash_val, map_none, state_get, state_put,
    state_root, state_set, state_take, trie_empty_hash, trie_leaf_hash, trie_node_hash, type_body,
    val_see_hash, vm_init, Entry, TxReceipt, VmTypes, WitnessedReceipt, EMPTY_CHAIN_TAG,
    GENESIS_SOURCE, RECEIPT_BYTES, RECEIPT_DOMAIN_TAG, SIZE_USER,
};
pub use storage::{full_fsync, BlockStore, WalletLatch};
pub use wire::{
    block_reward, Block, Head, NetMsg, PeerReassembler, Tx, BLOCK_BYTES, BLOCK_SIZE, BLOCK_WORK,
    CHUNK_MAX, HALVE_SHIFT, HEAD_BYTES, KI, LEAD_SECS, MAX_PACKET_COUNT, PACKET_MAX, REWARD_KI,
    TX_BYTES,
};

/// Build a canonical single-action Tx body matching `kindelia.c` (`BODY_HEAD` + `actn` + `BODY_TAIL`).
pub fn single_action_body(actn_expr: &str) -> String {
    format!(
        "S = ⊤ | ⊤;\n\
         main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) = λ! λ{{\n\
         \x20 -: λ$ λ-x. +({actn_expr}, +$);\n\
         \x20 +: λ$ λ-x. -(-$, -$);\n\
         }};\n"
    )
}

/// Encode source text as a NanoBend `Data` list literal (`+(0x..., ... -$)`) for a `Defn` action
/// (matching `kindelia.c` `deploy`).
pub fn encode_defn_data_expr(source: &str) -> String {
    let mut bytes = source.as_bytes().to_vec();
    let numbers = bytes.len().div_ceil(8);
    bytes.resize(numbers * 8, 0);
    let mut expr = String::from("-");
    for chunk in bytes.chunks_exact(8) {
        let w = u64::from_le_bytes(chunk.try_into().unwrap());
        expr.push_str(&format!("+(0x{w:x},"));
    }
    expr.push_str("-$");
    for _ in 0..numbers {
        expr.push(')');
    }
    expr
}

/// Format a 32-byte `Hash` as a NanoBend 4-tuple `(w0, w1, w2, w3)`.
pub fn format_hash_tuple(h: kindliad_sha3::Hash) -> String {
    format!(
        "({}, {}, {}, {})",
        kindliad_sha3::hash_numb(h, 0),
        kindliad_sha3::hash_numb(h, 1),
        kindliad_sha3::hash_numb(h, 2),
        kindliad_sha3::hash_numb(h, 3),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use kindliad_jit::Book;
    use kindliad_sha3::{hash_with, sha3_256, sign_key};
    use std::net::SocketAddr;
    use std::time::{Duration, Instant};

    fn test_addr(a: u8, b: u8, c: u8, d: u8, port: u16) -> SocketAddr {
        format!("{a}.{b}.{c}.{d}:{port}").parse().unwrap()
    }

    fn wallet_secret(seed: &[u8], start: u64, level: u32, n: u64) -> kindliad_sha3::Hash {
        let w = sha3_256(seed);
        let mut buf = [0u8; 56];
        buf[0..32].copy_from_slice(&w);
        buf[32..40].copy_from_slice(&start.to_le_bytes());
        buf[40..48].copy_from_slice(&(level as u64).to_le_bytes());
        buf[48..56].copy_from_slice(&n.to_le_bytes());
        sha3_256(&buf)
    }

    #[test]
    fn udp_packet_codec_and_out_of_order_reassembly() {
        let big_block = vec![0xA5u8; 5_000];
        let msg = NetMsg::Block {
            raw: big_block.clone(),
        };
        let pkts = msg.to_packets(42).expect("packetize");
        assert_eq!(pkts.len(), 5);
        for p in &pkts {
            assert!(p.len() <= PACKET_MAX);
        }

        // Unknown peer must be rejected for multi-packet messages
        let mut r = PeerReassembler::new();
        for p in &pkts {
            assert!(r.ingest(p, false).is_none());
        }

        // Known peer reassembles out-of-order packets [4, 2, 0, 3, 1]
        let order = [4, 2, 0, 3, 1];
        let mut out = None;
        for &idx in &order {
            out = r.ingest(&pkts[idx], true);
        }
        let (kind, payload) = out.expect("reassembled");
        assert_eq!(kind, b'b');
        let decoded = NetMsg::decode_payload(kind, &payload).unwrap();
        assert_eq!(decoded, msg);

        // Single-packet hello works even for unknown peer
        let hello = NetMsg::Hello {
            start: 1700000000,
            level: 21,
            mine: 111,
            yours: 222,
            ask: 1,
            who: 0,
        };
        let hp = hello.to_packets(7).unwrap();
        assert_eq!(hp.len(), 1);
        let (hk, hpay) = r.ingest(&hp[0], false).unwrap();
        assert_eq!(NetMsg::decode_payload(hk, &hpay).unwrap(), hello);
    }

    #[test]
    fn ledger_full_lifecycle_jit_and_interpreter_parity() {
        let start = 1_700_000_000u64;
        let level = 8u32; // fast test PoW

        let s0 = wallet_secret(b"alice", start, level, 0);
        let s1 = wallet_secret(b"alice", start, level, 1);
        let s2 = wallet_secret(b"alice", start, level, 2);
        let s3 = wallet_secret(b"alice", start, level, 3);
        let s4 = wallet_secret(b"alice", start, level, 4);
        let alice = sign_key(s0);
        let bob = sign_key(wallet_secret(b"bob", start, level, 0));

        // Contract: a counter storing U64 that adds argm[0] (or 1) to its state and returns new state!
        let counter_src = "\
            init : @1 → U64 = λ-x. 0;\n\
            main : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
              λ! λ+st. λ! λ-from. λ! λ-coin. λ! λ-h. λ{\n\
                -: λ$ -([st + 1], -$);\n\
                +: λ! λdx. λ-rest. -([st + dx], +(st, -$));\n\
              };\n";

        // Build 4 blocks and apply to BOTH a JIT chain and an Interpreter chain!
        let mut chain_jit = Chain::new(start, level, ExecBackend::Jit);
        let mut chain_int = Chain::new(start, level, ExecBackend::Interpreter);

        // Block 0: empty genesis block mined by Alice -> Alice gets 10 Ki = 10_000_000 units!
        let (prev, _h, _after, diff) = chain_jit.next_diff();
        let (b0, _, _) = mine_block(prev, start, alice, vec![], diff, 0, 1_000_000).unwrap();
        let b0_raw = b0.encode();
        assert_eq!(chain_jit.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(chain_int.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(
            chain_jit.canonical_state_root(),
            chain_int.canonical_state_root()
        );
        assert_eq!(
            chain_jit.entry(alice),
            Entry::User {
                key: alice,
                coin: 10_000_000
            }
        );

        // Block 1: Tx 0 deploys counter_src (`Defn`), Tx 1 instantiates it (`Inst` main=@4, init=@3, salt=7)!
        let deploy_body = single_action_body(&encode_defn_data_expr(counter_src));
        let mut tx0 = Tx {
            from: alice,
            next: sign_key(s1),
            fees: 1000,
            work: 2_000_000,
            size: TX_BYTES + deploy_body.len() as u64 + 16 * 128,
            salt: 0,
            body: deploy_body.into_bytes(),
            sign: [0u8; 1024],
        };
        tx0.sign_with(start, level, s0);

        let inst_body = single_action_body("+-(4, 3, 7, -$)");
        let mut tx1 = Tx {
            from: alice,
            next: sign_key(s2),
            fees: 1000,
            work: 2_000_000,
            size: TX_BYTES + inst_body.len() as u64 + 16 * 64,
            salt: 0,
            body: inst_body.into_bytes(),
            sign: [0u8; 1024],
        };
        tx1.sign_with(start, level, s1);

        let (prev, _h, _after, diff) = chain_jit.next_diff();
        let (b1, _, _) =
            mine_block(prev, start + 1, bob, vec![tx0, tx1], diff, 0, 1_000_000).unwrap();
        let b1_raw = b1.encode();
        assert_eq!(chain_jit.add_block(&b1_raw, None), AddResult::Took);
        assert_eq!(chain_int.add_block(&b1_raw, None), AddResult::Took);
        assert_eq!(chain_jit.last_receipts, chain_int.last_receipts);
        assert!(chain_jit.last_receipts[0].body_ok);
        assert!(chain_jit.last_receipts[1].body_ok);
        assert_eq!(
            chain_jit.canonical_state_root(),
            chain_int.canonical_state_root()
        );

        let contract_addr = hash_with(alice, 7);
        assert_eq!(
            chain_jit.entry(contract_addr),
            Entry::Cont {
                coin: 0,
                main: 4,
                stat: 0
            }
        );

        // Block 2: Tx 2 calls contract with 500 coin and arg [42]; Tx 3 has a FAILING body (syntax error)
        // -> Tx 3 must still land, charge fee, rotate key to s4, and leave contract state untouched!
        let call_body = single_action_body(&format!(
            "++-({}, 500, +(42, -$))",
            format_hash_tuple(contract_addr)
        ));
        let mut tx2 = Tx {
            from: alice,
            next: sign_key(s3),
            fees: 1500,
            work: 2_000_000,
            size: TX_BYTES + call_body.len() as u64 + 16 * 64,
            salt: 0,
            body: call_body.into_bytes(),
            sign: [0u8; 1024],
        };
        tx2.sign_with(start, level, s2);

        let bad_body = "this is not valid nanobend code!!!".to_string();
        let mut tx3 = Tx {
            from: alice,
            next: sign_key(s4),
            fees: 2500,
            work: 100_000,
            size: TX_BYTES + bad_body.len() as u64,
            salt: 0,
            body: bad_body.into_bytes(),
            sign: [0u8; 1024],
        };
        tx3.sign_with(start, level, s3);

        let (prev, _h, _after, diff) = chain_jit.next_diff();
        let (b2, _, _) =
            mine_block(prev, start + 2, bob, vec![tx2, tx3], diff, 0, 1_000_000).unwrap();
        let b2_raw = b2.encode();
        assert_eq!(chain_jit.add_block(&b2_raw, None), AddResult::Took);
        assert_eq!(chain_int.add_block(&b2_raw, None), AddResult::Took);
        assert_eq!(chain_jit.last_receipts, chain_int.last_receipts);
        assert!(chain_jit.last_receipts[0].body_ok);
        assert!(!chain_jit.last_receipts[1].body_ok);
        assert_eq!(chain_jit.last_receipts[1].work_left, 0);
        assert_eq!(
            chain_jit.canonical_state_root(),
            chain_int.canonical_state_root()
        );

        // Contract state updated to 42 with 500 coin; Alice key rotated to s4!
        assert_eq!(
            chain_jit.entry(contract_addr),
            Entry::Cont {
                coin: 500,
                main: 4,
                stat: 42
            }
        );
        assert_eq!(
            chain_jit.entry(alice),
            Entry::User {
                key: sign_key(s4),
                coin: 10_000_000 - 1000 - 1000 - 1500 - 500 - 2500
            }
        );

        // Block 3: Reentrancy guard (`BUSY`) — deploy a contract whose `main` tries to `Send`
        // back to itself (`self_addr`); execution must abort with BUSY and roll back cleanly
        // while rotating Alice's key and charging the fee!
        let s5 = wallet_secret(b"alice", start, level, 5);
        let s6 = wallet_secret(b"alice", start, level, 6);
        let s7 = wallet_secret(b"alice", start, level, 7);
        let reent_addr = hash_with(alice, 99);
        let reent_src = format!(
            "rinit : @1 → U64 = λ-x. 1;\n\
             rmain : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
               λ! λst. λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg.\n\
                 +(++-({}, 0, -$), st);\n",
            format_hash_tuple(reent_addr)
        );
        let def_reent = single_action_body(&encode_defn_data_expr(&reent_src));
        let mut tx4 = Tx {
            from: alice,
            next: sign_key(s5),
            fees: 1000,
            work: 2_000_000,
            size: TX_BYTES + def_reent.len() as u64 + 16 * 128,
            salt: 0,
            body: def_reent.into_bytes(),
            sign: [0u8; 1024],
        };
        tx4.sign_with(start, level, s4);

        // New defs are @5 (rinit) and @6 (rmain)
        let inst_reent = single_action_body("+-(6, 5, 99, -$)");
        let mut tx5 = Tx {
            from: alice,
            next: sign_key(s6),
            fees: 1000,
            work: 2_000_000,
            size: TX_BYTES + inst_reent.len() as u64 + 16 * 64,
            salt: 0,
            body: inst_reent.into_bytes(),
            sign: [0u8; 1024],
        };
        tx5.sign_with(start, level, s5);

        let call_reent = single_action_body(&format!(
            "++-({}, 10, -$)",
            format_hash_tuple(reent_addr)
        ));
        let mut tx6 = Tx {
            from: alice,
            next: sign_key(s7),
            fees: 1000,
            work: 2_000_000,
            size: TX_BYTES + call_reent.len() as u64 + 16 * 64,
            salt: 0,
            body: call_reent.into_bytes(),
            sign: [0u8; 1024],
        };
        tx6.sign_with(start, level, s6);

        let (prev, _h, _after, diff) = chain_jit.next_diff();
        let (b3, _, _) =
            mine_block(prev, start + 3, bob, vec![tx4, tx5, tx6], diff, 0, 1_000_000).unwrap();
        let b3_raw = b3.encode();
        assert_eq!(chain_jit.add_block(&b3_raw, None), AddResult::Took);
        assert_eq!(chain_int.add_block(&b3_raw, None), AddResult::Took);
        assert_eq!(chain_jit.last_receipts, chain_int.last_receipts);
        assert!(chain_jit.last_receipts[0].body_ok);
        assert!(chain_jit.last_receipts[1].body_ok);
        assert!(!chain_jit.last_receipts[2].body_ok);
        assert_eq!(
            chain_jit.last_receipts[2].why,
            "Send: the contract is waiting"
        );
        assert_eq!(
            chain_jit.entry(reent_addr),
            Entry::Cont {
                coin: 0,
                main: 6,
                stat: 1
            }
        );
        assert_eq!(
            chain_jit.canonical_state_root(),
            chain_int.canonical_state_root()
        );
        assert_eq!(chain_jit.receipt_chain, chain_int.receipt_chain);
        assert_eq!(chain_jit.receipt_chain_tip(), chain_int.receipt_chain_tip());
    }

    #[test]
    fn tx_apply_budget_guards_and_exec_send_coin_overflow_rollback() {
        let start = 1_700_000_000u64;
        let level = 8u32;
        let s0 = wallet_secret(b"ovf-alice", start, level, 0);
        let s1 = wallet_secret(b"ovf-alice", start, level, 1);
        let s2 = wallet_secret(b"ovf-alice", start, level, 2);
        let alice = sign_key(s0);
        let rich_bob = sign_key(wallet_secret(b"rich-bob", start, level, 0));

        for backend in [ExecBackend::Jit, ExecBackend::Interpreter] {
            let mut book = Book::new();
            let vt = vm_init(&mut book);
            let mut heap = kindliad_jit::Heap::with_run_capacity(8192, 65_536);
            let mut root = map_none(&mut heap, &book, &vt);
            let mut met = 0u64;

            // Deploy a simple receiver contract (@3 init, @4 main) and pre-fund both rich_bob and rich_cont near u64::MAX!
            let cont_src = "\
                init : @1 → U64 = λ-x. 0;\n\
                main : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
                  λ! λst. λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg. -(st, -$);\n";
            kindliad_jit::book_load(&mut book, cont_src).unwrap();
            let rich_cont = hash_with(alice, 42);

            state_put(
                &mut heap,
                &book,
                &vt,
                &mut root,
                alice,
                Entry::User {
                    key: alice,
                    coin: 1_000_000,
                },
                &mut met,
            );
            state_put(
                &mut heap,
                &book,
                &vt,
                &mut root,
                rich_bob,
                Entry::User {
                    key: rich_bob,
                    coin: u64::MAX - 50,
                },
                &mut met,
            );
            state_put(
                &mut heap,
                &book,
                &vt,
                &mut root,
                rich_cont,
                Entry::Cont {
                    coin: u64::MAX - 50,
                    main: 4,
                    stat: 7,
                },
                &mut met,
            );
            heap.val_keep(&mut root, vt.map, &book, &[]);
            let root_before = state_root(&heap, &book, &vt, root);

            // 1. Standalone tx_apply_with_mode MUST reject tx.work > BLOCK_WORK (including 1 << 60) and tx.size > BLOCK_SIZE!
            let mut huge_work_tx = Tx {
                from: alice,
                next: sign_key(s1),
                fees: 100,
                work: 1u64 << 60,
                size: TX_BYTES,
                salt: 0,
                body: Vec::new(),
                sign: [0u8; 1024],
            };
            huge_work_tx.sign_with(start, level, s0);
            assert!(
                tx_apply_with_mode(
                    &mut book,
                    &vt,
                    &mut heap,
                    &mut root,
                    &huge_work_tx,
                    start,
                    level,
                    0,
                    backend,
                    SpecMode::Kindliad,
                )
                .is_err(),
                "standalone tx_apply_with_mode must reject tx.work = 1 << 60"
            );
            let mut huge_size_tx = huge_work_tx.clone();
            huge_size_tx.work = 10_000;
            huge_size_tx.size = BLOCK_SIZE + 16;
            huge_size_tx.sign_with(start, level, s0);
            assert!(
                tx_apply_with_mode(
                    &mut book,
                    &vt,
                    &mut heap,
                    &mut root,
                    &huge_size_tx,
                    start,
                    level,
                    0,
                    backend,
                    SpecMode::Kindliad,
                )
                .is_err(),
                "standalone tx_apply_with_mode must reject tx.size > BLOCK_SIZE"
            );
            assert_eq!(state_root(&heap, &book, &vt, root), root_before);

            // 2. Send(rich_bob, 100, -$) overflows (u64::MAX - 50) + 100 -> Step 2 rolls back, Step 1 fee/rotation persists!
            let send_bob_body = single_action_body(&format!(
                "++-({}, 100, -$)",
                format_hash_tuple(rich_bob)
            ));
            let mut tx_user_ovf = Tx {
                from: alice,
                next: sign_key(s1),
                fees: 1_000,
                work: 500_000,
                size: TX_BYTES + send_bob_body.len() as u64 + 16 * 32,
                salt: 0,
                body: send_bob_body.into_bytes(),
                sign: [0u8; 1024],
            };
            tx_user_ovf.sign_with(start, level, s0);
            let rec_u = tx_apply(
                &mut book,
                &vt,
                &mut heap,
                &mut root,
                &tx_user_ovf,
                start,
                level,
                0,
                backend,
            )
            .expect("valid tx must land with body_ok=false");
            assert!(!rec_u.body_ok);
            assert_eq!(rec_u.why, "Send: coin overflow");
            assert_eq!(rec_u.work_left, 0);
            assert_eq!(
                state_get(&heap, &book, &vt, root, rich_bob, &mut met),
                Entry::User {
                    key: rich_bob,
                    coin: u64::MAX - 50,
                }
            );
            assert_eq!(
                state_get(&heap, &book, &vt, root, alice, &mut met),
                Entry::User {
                    key: sign_key(s1),
                    coin: 999_000,
                }
            );

            // 3. Send(rich_cont, 100, -$) to contract ALSO fails cleanly with "Send: coin overflow"!
            let send_cont_body = single_action_body(&format!(
                "++-({}, 100, -$)",
                format_hash_tuple(rich_cont)
            ));
            let mut tx_cont_ovf = Tx {
                from: alice,
                next: sign_key(s2),
                fees: 2_000,
                work: 500_000,
                size: TX_BYTES + send_cont_body.len() as u64 + 16 * 32,
                salt: 0,
                body: send_cont_body.into_bytes(),
                sign: [0u8; 1024],
            };
            tx_cont_ovf.sign_with(start, level, s1);
            let rec_c = tx_apply(
                &mut book,
                &vt,
                &mut heap,
                &mut root,
                &tx_cont_ovf,
                start,
                level,
                0,
                backend,
            )
            .expect("valid tx to rich_cont must land with body_ok=false");
            assert!(!rec_c.body_ok);
            assert_eq!(rec_c.why, "Send: coin overflow");
            assert_eq!(
                state_get(&heap, &book, &vt, root, rich_cont, &mut met),
                Entry::Cont {
                    coin: u64::MAX - 50,
                    main: 4,
                    stat: 7,
                }
            );
            assert_eq!(
                state_get(&heap, &book, &vt, root, alice, &mut met),
                Entry::User {
                    key: sign_key(s2),
                    coin: 997_000,
                }
            );

            // 4. Miner credit overflow in block_apply returns Err and rolls back root cleanly!
            let root_pre_blk = state_root(&heap, &book, &vt, root);
            let ovf_blk = Block {
                prev: ZERO_HASH,
                time: start,
                nonc: 0,
                mine: rich_bob, // has u64::MAX - 50; adding 10_000_000 block reward overflows u64!
                txns: Vec::new(),
            };
            assert!(
                block_apply(
                    &mut book,
                    &vt,
                    &mut heap,
                    &mut root,
                    &ovf_blk,
                    start,
                    level,
                    0,
                    backend,
                )
                .is_err(),
                "miner coin overflow must fail block_apply cleanly"
            );
            assert_eq!(state_root(&heap, &book, &vt, root), root_pre_blk);
        }
    }

    #[test]
    fn state_root_domain_tags_and_169_byte_witnessed_receipt_alignment() {
        let mut book = Book::new();
        let vt = vm_init(&mut book);
        let mut heap = kindliad_jit::Heap::with_run_capacity(8192, 65_536);
        let mut root = map_none(&mut heap, &book, &vt);
        let mut met = 0u64;

        // 1. Empty trie: H([0])
        assert_eq!(state_root(&heap, &book, &vt, root), sha3_256(&[0u8]));

        // 2. Single-leaf trie: H([1] || addr(32B) || H([0] || key(32B) || coin_le(8B)))
        let mut addr0 = [0xAAu8; 32];
        addr0[0] = 0b0000_0000; // bit 0 = 0, bit 8 = 0
        addr0[1] = 0b0000_0000;
        let key0 = sha3_256(b"key0");
        let coin0 = 12_345_678u64;
        state_put(
            &mut heap,
            &book,
            &vt,
            &mut root,
            addr0,
            Entry::User {
                key: key0,
                coin: coin0,
            },
            &mut met,
        );
        let mut expected_e0 = Vec::new();
        expected_e0.push(0u8);
        expected_e0.extend_from_slice(&key0);
        expected_e0.extend_from_slice(&coin0.to_le_bytes());
        let vdig0 = sha3_256(&expected_e0);
        let mut expected_leaf0 = [0u8; 65];
        expected_leaf0[0] = 1u8;
        expected_leaf0[1..33].copy_from_slice(&addr0);
        expected_leaf0[33..65].copy_from_slice(&vdig0);
        let leaf0_hash = sha3_256(&expected_leaf0);
        assert_eq!(state_root(&heap, &book, &vt, root), leaf0_hash);

        // 3. Two-leaf trie diverging first at bit 9 (byte 1, bit 1 -> split_bit = 9 = 0x0009 BE `[0x00, 0x09]`;
        //    also verify `trie_node_hash(0x0102, ...)` encodes `[2, 0x01, 0x02, ...]` big-endian!)
        let mut addr1 = addr0;
        addr1[1] = 0b0000_0010; // first differing bit from addr0 is bit 9!
        let key1 = sha3_256(b"key1");
        let coin1 = 99_999u64;
        state_put(
            &mut heap,
            &book,
            &vt,
            &mut root,
            addr1,
            Entry::User {
                key: key1,
                coin: coin1,
            },
            &mut met,
        );
        let mut expected_e1 = Vec::new();
        expected_e1.push(0u8);
        expected_e1.extend_from_slice(&key1);
        expected_e1.extend_from_slice(&coin1.to_le_bytes());
        let vdig1 = sha3_256(&expected_e1);
        let leaf1_hash = trie_leaf_hash(addr1, vdig1);

        let mut expected_node = [0u8; 67];
        expected_node[0] = 2u8;
        expected_node[1] = 0x00; // (9 >> 8) as u8
        expected_node[2] = 0x09; // 9 as u8
        expected_node[3..35].copy_from_slice(&leaf0_hash);
        expected_node[35..67].copy_from_slice(&leaf1_hash);
        assert_eq!(state_root(&heap, &book, &vt, root), sha3_256(&expected_node));

        // Verify high-byte u16_be node preimage `[2, 0x01, 0x02, ...]` directly
        let mut hi_node = [0u8; 67];
        hi_node[0] = 2u8;
        hi_node[1] = 0x01;
        hi_node[2] = 0x02;
        hi_node[3..35].copy_from_slice(&leaf0_hash);
        hi_node[35..67].copy_from_slice(&leaf1_hash);
        assert_eq!(
            trie_node_hash(0x0102, leaf0_hash, leaf1_hash),
            sha3_256(&hi_node)
        );

        // 4. 169-byte WitnessedReceipt layout, roundtrip, and empty chain tip H([0x00])
        assert_eq!(WitnessedReceipt::empty_chain_tip(), sha3_256(&[0x00]));
        assert_eq!(WitnessedReceipt::chain_tip(&[]), sha3_256(&[0x00]));

        let r = WitnessedReceipt {
            height: 0x0102_0304_0506_0708,
            prev_receipt: [0x11; 32],
            block_hash: [0x22; 32],
            pre_state_root: [0x33; 32],
            post_state_root: [0x44; 32],
            effects_root: [0x55; 32],
        };
        let bytes = r.to_bytes();
        assert_eq!(bytes.len(), RECEIPT_BYTES);
        assert_eq!(RECEIPT_BYTES, 169);
        assert_eq!(bytes[0], 0x52);
        assert_eq!(&bytes[1..9], &0x0102_0304_0506_0708u64.to_le_bytes());
        assert_eq!(&bytes[9..41], &[0x11; 32]);
        assert_eq!(&bytes[41..73], &[0x22; 32]);
        assert_eq!(&bytes[73..105], &[0x33; 32]);
        assert_eq!(&bytes[105..137], &[0x44; 32]);
        assert_eq!(&bytes[137..169], &[0x55; 32]);
        assert_eq!(WitnessedReceipt::from_bytes(&bytes), Some(r));
        assert_eq!(r.digest(), sha3_256(&bytes));
        assert!(WitnessedReceipt::from_bytes(&bytes[..168]).is_none());
        let mut bad_tag = bytes;
        bad_tag[0] = 0x53;
        assert!(WitnessedReceipt::from_bytes(&bad_tag).is_none());
    }

    #[test]
    fn wallet_latch_tx_log_recovery_and_block_store_open_and_verify() {
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("kindliad-h2-wallet-test-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let start = 1_700_000_000u64;
        let level = 6u32;

        // 1. WalletLatch persists signed Tx log across simulated post-fsync pre-broadcast crash!
        let wpath = dir.join("wallet.dat");
        let master = sha3_256(b"wallet-log-seed");
        let mut latch = WalletLatch::create_new(&wpath, master, start, level).unwrap();
        let alice = latch.address();
        let mut tx0 = Tx {
            from: ZERO_HASH,
            next: ZERO_HASH,
            fees: 500,
            work: 10_000,
            size: TX_BYTES,
            salt: 0,
            body: Vec::new(),
            sign: [0u8; 1024],
        };
        assert_eq!(latch.sign_next_tx(&mut tx0).unwrap(), 0);
        let tx0_raw = tx0.encode();
        assert_eq!(latch.latched_tx(0), Some(tx0_raw.as_slice()));

        let mut tx1 = tx0.clone();
        tx1.fees = 750;
        assert_eq!(latch.sign_next_tx(&mut tx1).unwrap(), 1);
        let tx1_raw = tx1.encode();
        drop(latch); // Simulate crash before network broadcast!

        let reopened = WalletLatch::open_existing(&wpath).unwrap();
        assert_eq!(reopened.next_index(), 2);
        assert_eq!(reopened.pending_txs().len(), 2);
        assert_eq!(reopened.latched_tx(0), Some(tx0_raw.as_slice()));
        assert_eq!(reopened.latched_tx(1), Some(tx1_raw.as_slice()));
        let (decoded0, _) = Tx::decode_exact(reopened.latched_tx(0).unwrap()).unwrap();
        assert!(decoded0.verify_signed(start, level, alice));
        drop(reopened);

        // 2. BlockStore::open_and_verify verifies PoW + WOTS + execution and rejects tampered blocks!
        let spath = dir.join("blocks.log");
        let mut chain0 = Chain::new(start, level, ExecBackend::Jit);
        let (prev0, _, _, diff0) = chain0.next_diff();
        let (b0, _, _) = mine_block(prev0, start, alice, vec![], diff0, 0, 1_000_000).unwrap();
        let b0_raw = b0.encode();
        assert_eq!(chain0.add_block(&b0_raw, None), AddResult::Took);

        let (prev1, _, _, diff1) = chain0.next_diff();
        let (b1, _, _) =
            mine_block(prev1, start + 1, alice, vec![tx0.clone()], diff1, 0, 1_000_000).unwrap();
        let b1_raw = b1.encode();
        assert_eq!(chain0.add_block(&b1_raw, None), AddResult::Took);

        let (mut store, count0, _) =
            BlockStore::open_and_verify(&spath, &mut Chain::new(start, level, ExecBackend::Jit))
                .unwrap();
        assert_eq!(count0, 0);
        store.append_block(&b0_raw).unwrap();
        store.append_block(&b1_raw).unwrap();
        drop(store);

        let mut verified_chain = Chain::new(start, level, ExecBackend::Jit);
        let (mut store2, verified_cnt, trunc) =
            BlockStore::open_and_verify(&spath, &mut verified_chain).unwrap();
        assert_eq!(verified_cnt, 2);
        assert_eq!(trunc, 0);
        assert_eq!(
            verified_chain.canonical_state_root(),
            chain0.canonical_state_root()
        );
        assert_eq!(
            verified_chain.receipt_chain_tip(),
            chain0.receipt_chain_tip()
        );

        // Tamper: mine a PoW-valid block whose Tx has a corrupted WOTS signature, and append it
        // with a VALID framing checksum! `open_and_verify` MUST reject it!
        let mut forged_tx = tx1.clone();
        forged_tx.sign[0] ^= 0xFF;
        let (prev2, _, _, diff2) = verified_chain.next_diff();
        let (bad_blk, _, _) =
            mine_block(prev2, start + 2, alice, vec![forged_tx], diff2, 0, 1_000_000).unwrap();
        store2.append_block(&bad_blk.encode()).unwrap();
        drop(store2);

        let mut check_chain = Chain::new(start, level, ExecBackend::Jit);
        assert!(
            BlockStore::open_and_verify(&spath, &mut check_chain).is_err(),
            "open_and_verify must reject framing-valid block with invalid WOTS signature"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn loopback_udp_handshake_and_http_rpc_end_to_end() {
        use kindliad_sha3::hex_encode;
        use std::io::{Read, Write};
        use std::net::TcpStream;

        // 1. Lazy PeerReassembler + spoof-proof unproved penalties + MAX_PEERS LRU cap
        let fresh_r = PeerReassembler::new();
        assert_eq!(fresh_r.allocated_bytes(), 0, "reassembler must allocate 0 bytes when idle");

        let now = Instant::now();
        let mut pm = PeerManager::new(sha3_256(b"anti-spoof-secret"));
        let anchor = test_addr(198, 51, 100, 9, 42000);
        pm.mark_anchor(anchor, now);
        // Spoofed unproved ByzantineFault MUST NOT blacklist anchor or allocate reassembler!
        pm.penalize(anchor, Penalty::ByzantineFault, now);
        assert!(!pm.is_graylisted(&anchor));
        assert!(pm.peer(&anchor).unwrap().reassembler.is_none());

        // Flood > MAX_PEERS distinct source addresses -> peer table stays bounded at MAX_PEERS and anchor survives!
        for i in 0..(MAX_PEERS + 200) {
            let a = test_addr(10, ((i >> 8) & 0xFF) as u8, (i & 0xFF) as u8, 1, 40000);
            pm.observe(a, now);
        }
        assert!(pm.peer_count() <= MAX_PEERS);
        assert!(pm.peer(&anchor).is_some(), "anchor must never be evicted by LRU flood");

        // 2. Live loopback UDP (:0) + TCP HTTP RPC (:0) between Node A and Node B!
        let start = 1_700_000_000u64;
        let level = 6u32;
        let s0 = wallet_secret(b"net-alice", start, level, 0);
        let s1 = wallet_secret(b"net-alice", start, level, 1);
        let alice = sign_key(s0);

        let mut chain_a = Chain::new(start, level, ExecBackend::Jit);
        let mut chain_b = Chain::new(start, level, ExecBackend::Jit);

        let (prev0, _, _, diff0) = chain_a.next_diff();
        let (b0, _, _) = mine_block(prev0, start, alice, vec![], diff0, 0, 1_000_000).unwrap();
        let b0_raw = b0.encode();
        assert_eq!(chain_a.add_block(&b0_raw, None), AddResult::Took);

        let lo: SocketAddr = "127.0.0.1:0".parse().unwrap();
        let mut node_a = NodeEndpoint::bind(lo, lo, sha3_256(b"node-a-cookie")).unwrap();
        let mut node_b = NodeEndpoint::bind(lo, lo, sha3_256(b"node-b-cookie")).unwrap();
        let udp_a = node_a.udp_local_addr().unwrap();
        let udp_b = node_b.udp_local_addr().unwrap();
        let rpc_b = node_b.rpc_local_addr().unwrap();

        // Complete mutual cookie handshake A <-> B over real UDP sockets
        node_a.send_hello(udp_b, &chain_a).unwrap();
        for _ in 0..8 {
            let t = Instant::now();
            let _ = node_b.poll_udp_once(&mut chain_b, None, t, start + 1);
            let _ = node_a.poll_udp_once(&mut chain_a, None, t, start + 1);
            std::thread::sleep(Duration::from_millis(2));
        }
        assert!(node_b.peers.is_handshake_proved(&udp_a));
        assert!(node_a.peers.is_handshake_proved(&udp_b));

        // Send genesis block from A -> B over UDP and verify B syncs to height 1!
        node_a
            .send_udp(udp_b, &NetMsg::Block { raw: b0_raw })
            .unwrap();
        for _ in 0..5 {
            let _ = node_b.poll_udp_once(&mut chain_b, None, Instant::now(), start + 1);
            std::thread::sleep(Duration::from_millis(2));
        }
        assert_eq!(chain_b.height(), 1);
        assert_eq!(
            chain_b.canonical_state_root(),
            chain_a.canonical_state_root()
        );

        // Query GET /head on Node B's live TCP HTTP RPC listener!
        let mut get_conn = TcpStream::connect(rpc_b).unwrap();
        get_conn
            .write_all(b"GET /head HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        get_conn.flush().unwrap();
        for _ in 0..10 {
            if node_b.poll_rpc_once(&chain_b).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let mut get_resp = String::new();
        get_conn.read_to_string(&mut get_resp).unwrap();
        assert!(get_resp.starts_with("HTTP/1.1 200 OK"), "resp={get_resp}");
        assert!(get_resp.contains("\"height\":1"), "resp={get_resp}");
        assert!(
            get_resp.contains(&hex_encode(&chain_b.canonical_state_root())),
            "resp={get_resp}"
        );

        // Submit a valid signed Tx via POST /tx to Node B's HTTP RPC!
        let mut tx = Tx {
            from: alice,
            next: sign_key(s1),
            fees: 1000,
            work: 50_000,
            size: TX_BYTES,
            salt: 0,
            body: Vec::new(),
            sign: [0u8; 1024],
        };
        tx.sign_with(start, level, s0);
        let tx_hex = hex_encode(&tx.encode());
        let post_req = format!(
            "POST /tx HTTP/1.1\r\nHost: localhost\r\nContent-Length: {}\r\n\r\n{tx_hex}",
            tx_hex.len()
        );
        let mut post_conn = TcpStream::connect(rpc_b).unwrap();
        post_conn.write_all(post_req.as_bytes()).unwrap();
        post_conn.flush().unwrap();
        for _ in 0..10 {
            if node_b.poll_rpc_once(&chain_b).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let mut post_resp = String::new();
        post_conn.read_to_string(&mut post_resp).unwrap();
        assert!(post_resp.starts_with("HTTP/1.1 200 OK"), "resp={post_resp}");
        assert!(post_resp.contains("\"ok\":true"), "resp={post_resp}");
        assert_eq!(node_b.mempool.len(), 1);
        assert_eq!(node_b.mempool[0].hash(), tx.hash());
    }

    #[test]
    fn block_store_torn_tail_recovery_and_wallet_latch_anti_clone() {
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("kindliad-storage-test-{pid}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        // 1. BlockStore append + simulated crash torn tail
        let store_path = dir.join("blocks.log");
        let (mut store, blocks0, trunc0) = BlockStore::open_and_recover(&store_path).unwrap();
        assert!(blocks0.is_empty());
        assert_eq!(trunc0, 0);

        let b0 = Block {
            prev: ZERO_HASH,
            time: 1_700_000_000,
            nonc: 12,
            mine: sha3_256(b"miner"),
            txns: vec![],
        };
        let b0_raw = b0.encode();
        store.append_block(&b0_raw).unwrap();
        drop(store);

        // Inject torn tail bytes directly at EOF
        {
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new()
                .append(true)
                .open(&store_path)
                .unwrap();
            f.write_all(&[0xDE, 0xAD, 0xBE, 0xEF, 0x11, 0x22, 0x33]).unwrap();
        }
        let (_store2, recovered, truncated) = BlockStore::open_and_recover(&store_path).unwrap();
        assert_eq!(truncated, 7);
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0], b0_raw);

        // 2. WalletLatch monotonic signing + anti-clone inode seal rejection!
        let wpath = dir.join("wallet.dat");
        let master = sha3_256(b"my-master-seed");
        let mut latch = WalletLatch::create_new(&wpath, master, 1_700_000_000, 12).unwrap();
        let addr = latch.address();
        let mut tx = Tx {
            from: ZERO_HASH,
            next: ZERO_HASH,
            fees: 100,
            work: 10000,
            size: TX_BYTES,
            salt: 0,
            body: vec![],
            sign: [0u8; 1024],
        };
        let idx = latch.sign_next_tx(&mut tx).unwrap();
        assert_eq!(idx, 0);
        assert_eq!(tx.from, addr);
        assert!(tx.verify_signed(1_700_000_000, 12, addr));
        assert_eq!(latch.next_index(), 1);
        drop(latch);

        // Reopen original wallet -> succeeds at next_index == 1
        let reopened = WalletLatch::open_existing(&wpath).unwrap();
        assert_eq!(reopened.next_index(), 1);
        drop(reopened);

        // Copy BOTH wallet.dat and wallet.dat.lock to a cloned path (new inode!)
        let clone_path = dir.join("wallet_clone.dat");
        let clone_lock = dir.join("wallet_clone.dat.lock");
        std::fs::copy(&wpath, &clone_path).unwrap();
        std::fs::copy(dir.join("wallet.dat.lock"), &clone_lock).unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = std::fs::set_permissions(&clone_path, std::fs::Permissions::from_mode(0o600));
            let _ = std::fs::set_permissions(&clone_lock, std::fs::Permissions::from_mode(0o600));
        }
        let clone_res = WalletLatch::open_existing(&clone_path);
        assert!(
            clone_res.is_err(),
            "copied wallet with different st_dev/st_ino MUST refuse to open!"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn eclipse_resistant_subnet_bucketing_and_dual_cpu_budgets() {
        let now = Instant::now();
        let mut pm = PeerManager::new(sha3_256(b"node-secret"));

        // 1. Anchor peer protection + /16 subnet diversity bound
        let anchor = test_addr(198, 51, 100, 1, 42000);
        pm.mark_anchor(anchor, now);
        // Penalize anchor mildly (score erosion) -> anchor MUST NOT be graylisted!
        for _ in 0..5 {
            pm.penalize(anchor, Penalty::InvalidMessage, now);
        }
        assert!(!pm.is_graylisted(&anchor));

        // Attacker floods 50 high-score Sybils in a single /16 (10.99.x.x)
        let mut sybils = Vec::new();
        for i in 0..50u16 {
            let a = test_addr(10, 99, (i >> 8) as u8, (i & 0xff) as u8, 42000 + i);
            for _ in 0..10 {
                pm.reward_pow_delivery(a, now);
            }
            sybils.push(a);
        }
        let honest_a = test_addr(172, 16, 0, 1, 42000);
        let honest_b = test_addr(192, 168, 0, 1, 42000);
        pm.observe(honest_a, now);
        pm.observe(honest_b, now);

        let mut all = sybils.clone();
        all.push(anchor);
        all.push(honest_a);
        all.push(honest_b);

        let selected = pm.select_peers(&all, 5);
        assert!(selected.contains(&anchor), "anchor must be pinned");
        assert!(selected.contains(&honest_a), "diverse honest peer A admitted");
        assert!(selected.contains(&honest_b), "diverse honest peer B admitted");
        let sybil_count = selected.iter().filter(|a| sybils.contains(a)).count();
        assert!(
            sybil_count <= MAX_PEERS_PER_SUBNET,
            "single /16 captured {sybil_count} slots (> {MAX_PEERS_PER_SUBNET})"
        );

        // 2. Dual CPU budget isolation (Gap 19): exhausting TxGossip NEVER starves PowSync!
        let peer = test_addr(203, 0, 113, 5, 42000);
        let mut tx_admitted = 0;
        for _ in 0..100 {
            if pm.admit_message(peer, TrafficClass::TxGossip, 1.0, now) {
                tx_admitted += 1;
            }
        }
        assert_eq!(tx_admitted, 16, "TxGossip capped at TX_BUCKET_CAP");
        assert!(
            !pm.admit_message(peer, TrafficClass::TxGossip, 1.0, now),
            "further Tx spam rejected"
        );
        // Immediately after Tx flood, PowSync MUST STILL BE ADMITTED!
        assert!(
            pm.admit_message(peer, TrafficClass::PowSync, 1.0, now),
            "PoW header/block budget must remain completely unaffected by Tx spam"
        );

        // Refill after 1 second allows Tx again
        let later = now + Duration::from_secs(1);
        assert!(pm.admit_message(peer, TrafficClass::TxGossip, 1.0, later));
    }

    #[test]
    fn d4_sibling_fork_choice_arrival_order_independence_vs_kindelia_c_first_seen() {
        let start = 1_700_000_000u64;
        let level = 6u32;

        let genesis_miner = sha3_256(b"d4-genesis-miner");
        let miner_a = sha3_256(b"d4-sibling-miner-a");
        let miner_b = sha3_256(b"d4-sibling-miner-b");

        // Mine common parent block 0
        let mut ref_chain = Chain::new(start, level, ExecBackend::Jit);
        assert_eq!(ref_chain.spec_mode, SpecMode::Kindliad);
        let (prev0, _, _, diff0) = ref_chain.next_diff();
        let (b0, _, _) = mine_block(prev0, start, genesis_miner, vec![], diff0, 0, 1_000_000)
            .expect("mine genesis");
        let b0_raw = b0.encode();
        assert_eq!(ref_chain.add_block(&b0_raw, None), AddResult::Took);

        // Mine two distinct valid sibling blocks A and B on the SAME parent (b0) -> identical ASERT difficulty!
        let (prev1, _, after1, diff1) = ref_chain.next_diff();
        let (blk_a, _, hash_a) =
            mine_block(prev1, after1 + 1, miner_a, vec![], diff1, 0, 1_000_000)
                .expect("mine sibling A");
        let (blk_b, _, hash_b) =
            mine_block(prev1, after1 + 2, miner_b, vec![], diff1, 0, 1_000_000)
                .expect("mine sibling B");
        assert_ne!(hash_a, hash_b);
        let raw_a = blk_a.encode();
        let raw_b = blk_b.encode();

        let expected_canonical_winner = if U256::from_hash_le(hash_a) < U256::from_hash_le(hash_b)
        {
            hash_a
        } else {
            hash_b
        };

        // 1. SpecMode::Kindliad: inserting [A, B] vs [B, A] MUST select the EXACT SAME winner & state root!
        let mut k_ab = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Kindliad);
        assert_eq!(k_ab.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(k_ab.add_block(&raw_a, None), AddResult::Took);
        assert_eq!(k_ab.add_block(&raw_b, None), AddResult::Took);

        let mut k_ba = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Kindliad);
        assert_eq!(k_ba.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(k_ba.add_block(&raw_b, None), AddResult::Took);
        assert_eq!(k_ba.add_block(&raw_a, None), AddResult::Took);

        assert_eq!(k_ab.best_hash(), expected_canonical_winner);
        assert_eq!(k_ba.best_hash(), expected_canonical_winner);
        assert_eq!(k_ab.canonical_state_root(), k_ba.canonical_state_root());
        assert_eq!(k_ab.best_work(), k_ba.best_work());

        // 2. SpecMode::KindeliaC: first-seen tie-break FLIPS winner between [A, B] and [B, A]!
        let mut c_ab = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::KindeliaC);
        assert_eq!(c_ab.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(c_ab.add_block(&raw_a, None), AddResult::Took);
        assert_eq!(c_ab.add_block(&raw_b, None), AddResult::Took);

        let mut c_ba = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::KindeliaC);
        assert_eq!(c_ba.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(c_ba.add_block(&raw_b, None), AddResult::Took);
        assert_eq!(c_ba.add_block(&raw_a, None), AddResult::Took);

        assert_eq!(c_ab.best_hash(), hash_a, "KindeliaC [A, B] keeps first-seen A");
        assert_eq!(c_ba.best_hash(), hash_b, "KindeliaC [B, A] keeps first-seen B");
        assert_ne!(
            c_ab.best_hash(),
            c_ba.best_hash(),
            "KindeliaC first-seen tie-break flips with arrival order"
        );
        assert_ne!(c_ab.canonical_state_root(), c_ba.canonical_state_root());
    }

    #[test]
    fn d3_d5_and_post_nul_bytes_end_to_end_on_ledger() {
        use kindliad_sha3::{accumulate_work, diff_at_with_mode};

        let start = 1_700_000_000u64;
        let level = 6u32;

        // D5 check at >= 2^127 difficulty (level = 128 -> per-block difficulty = 2^128):
        let d_b1 = diff_at_with_mode(start, 128, 0, start, SpecMode::Kindliad);
        let d_b2 = diff_at_with_mode(start, 128, 1, start + 1, SpecMode::Kindliad);
        let w1_k = accumulate_work(U256::ZERO, d_b1, SpecMode::Kindliad);
        let w2_k = accumulate_work(w1_k, d_b2, SpecMode::Kindliad);
        assert!(w2_k > w1_k, "Kindliad 256-bit work strictly increases past 2^127");
        let w1_c = accumulate_work(U256::ZERO, d_b1, SpecMode::KindeliaC);
        let w2_c = accumulate_work(w1_c, d_b2, SpecMode::KindeliaC);
        assert_eq!(w1_c, U256::from_u128(1u128 << 127));
        assert_eq!(w2_c, U256::ZERO, "KindeliaC u128 work wraps 2^127 + 2^127 -> 0");

        // End-to-end ledger test for D3 (`μX. @0` in Tx body) + Post-NUL `0xFF 0xFE` raw bytes!
        let s0 = wallet_secret(b"d3-alice", start, level, 0);
        let s1 = wallet_secret(b"d3-alice", start, level, 1);
        let alice = sign_key(s0);

        let mut chain_k = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Kindliad);
        let mut chain_c =
            Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::KindeliaC);

        let (prev0, _, _, diff0) = chain_k.next_diff();
        let (b0, _, _) =
            mine_block(prev0, start, alice, vec![], diff0, 0, 1_000_000).expect("mine b0");
        let b0_raw = b0.encode();
        assert_eq!(chain_k.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(chain_c.add_block(&b0_raw, None), AddResult::Took);

        // Tx body uses helper `unfold_hash : (μX. @0) → @0 = λx. x;` on `from : @0`,
        // AND appends `0x00` followed by non-UTF-8 `0xFF, 0xFE` bytes!
        let d3_body_prefix = "\
            S = ⊤ | ⊤;\n\
            unfold_hash : (μX. @0) → @0 = λx. x;\n\
            drop_hash : @0 → ⊤ = λ-h. $;\n\
            use_from : @0 → ⊤ = λh. drop_hash(unfold_hash(h));\n\
            eat_top : ⊤ & S & @1 → (S & @1) | (@2 & S) = λ! λ$ λ! λs. λd. -(s, d);\n\
            main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) =\n\
              λ! λs. λ! λfrom. λ! λ-coin. λ! λ-h. λ-arg. eat_top(use_from(from), (s, -$));\n";
        let mut raw_body = d3_body_prefix.as_bytes().to_vec();
        raw_body.extend_from_slice(&[0x00, 0xFF, 0xFE]);

        let mut tx = Tx {
            from: alice,
            next: sign_key(s1),
            fees: 1000,
            work: 500_000,
            size: TX_BYTES + raw_body.len() as u64 + 16 * 32,
            salt: 0,
            body: raw_body,
            sign: [0u8; 1024],
        };
        tx.sign_with(start, level, s0);

        let (prev1, _, _, diff1) = chain_k.next_diff();
        let (b1, _, _) =
            mine_block(prev1, start + 1, alice, vec![tx], diff1, 0, 1_000_000).expect("mine b1");
        let b1_raw = b1.encode();
        assert_eq!(chain_k.add_block(&b1_raw, None), AddResult::Took);
        assert_eq!(chain_c.add_block(&b1_raw, None), AddResult::Took);

        assert!(
            chain_k.last_receipts[0].body_ok,
            "SpecMode::Kindliad must accept μX. @0 + post-NUL 0xFF 0xFE body: why={}",
            chain_k.last_receipts[0].why
        );
        assert!(
            !chain_c.last_receipts[0].body_ok,
            "SpecMode::KindeliaC must reject μX. @0 == @0 body just like clang/nanobend.c"
        );
    }

    #[test]
    fn incremental_jit_20_book_files_and_mid_tx_defn_compile_once() {
        let start = 1_700_000_000u64;
        let level = 8u32;
        let s0 = wallet_secret(b"inc20-alice", start, level, 0);
        let s1 = wallet_secret(b"inc20-alice", start, level, 1);
        let alice = sign_key(s0);

        let setup_side = || {
            let mut book = Book::new();
            let vt = vm_init(&mut book);
            let mut heap = kindliad_jit::Heap::with_run_capacity(65_536, 262_144);
            let mut root = map_none(&mut heap, &book, &vt);
            let mut met = 0u64;

            state_put(
                &mut heap,
                &book,
                &vt,
                &mut root,
                alice,
                Entry::User {
                    key: alice,
                    coin: 50_000_000,
                },
                &mut met,
            );

            // Load 20 separate BookFiles (Genesis already has @0 Hash, @1 Data, @2 Actn = 1 file at index 0).
            // Each BookFile `k` (0..20) defines `init_k` and `main_k` (and for k > 0, `init_k` stays standalone
            // so reaching contract `k` dynamically reaches ONLY file `k + 1` one by one!).
            let mut addrs = Vec::with_capacity(20);
            for k in 0..20u64 {
                let bonus = k + 1;
                let file_src = format!(
                    "cinit{k} : @1 → U64 = λ-x. 0;\n\
                     cmain{k} : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
                       λ! λ+st. λ! λ-from. λ! λ-coin. λ! λ-h. λ{{\n\
                         -: λ$ -([st + {bonus}], +([st + {bonus}], -$));\n\
                         +: λ! λ+dx. λ-rest. -([[st + dx] + {bonus}], +([[st + dx] + {bonus}], -$));\n\
                       }};\n"
                );
                let base_def = book.defs.len() as u64;
                assert_eq!(kindliad_jit::book_load(&mut book, &file_src).unwrap(), 2);
                let main_id = base_def + 1;
                let c_addr = hash_with(alice, 1000 + k);
                state_put(
                    &mut heap,
                    &book,
                    &vt,
                    &mut root,
                    c_addr,
                    Entry::Cont {
                        coin: 0,
                        main: main_id,
                        stat: 10 * k,
                    },
                    &mut met,
                );
                addrs.push(c_addr);
            }
            heap.val_keep(&mut root, vt.map, &book, &[]);
            (book, vt, heap, root, addrs)
        };

        let (mut book_jit, vt_jit, mut heap_jit, mut root_jit, addrs) = setup_side();
        let (mut book_int, vt_int, mut heap_int, mut root_int, _) = setup_side();
        assert_eq!(book_jit.files.len(), 21); // 1 genesis file + 20 contract files

        // Also prepare a 21st BookFile to deploy MID-TX via `Defn`, instantiate via `Inst`, and call via `Send`!
        let dyn_def_base = book_jit.defs.len() as u64; // @43 = dinit, @44 = dmain
        let dyn_salt = 9999u64;
        let dyn_addr = hash_with(alice, dyn_salt);
        let dyn_src = "\
            dinit : @1 → U64 = λ-x. 700;\n\
            dmain : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
              λ! λ+st. λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg. -([st + 77], +([st + 77], -$));\n";

        // Build a state-machine Tx body `S = ⊤ | U64` (`-$` on entry, `+step` for steps 0..=22):
        // - Initial (`-$`): Send to contract 0, transition to `+1`
        // - Step `1..=19`: Send to contract `step`, transition to `+(step + 1)`
        // - Step `20`: Defn(`dyn_src`), transition to `+21`
        // - Step `21`: Inst(`@44`, `@43`, `9999`), transition to `+22`
        // - Step `22`: Send to `dyn_addr`, transition to `+23`
        // - Step `>= 23`: Done!
        let mut body_src = String::from("S = ⊤ | U64;\n");
        body_src.push_str(&format!(
            "done_step : U64 → (S & @1) | (@2 & S) = λs. -(+s, -$);\n\
             step22 : U64 → (S & @1) | (@2 & S) = λ-s. +(++-({}, 5, -$), +23);\n\
             step21 : U64 → (S & @1) | (@2 & S) = λ-s. +(+-( {}, {}, {dyn_salt}, -$), +22);\n\
             step20 : U64 → (S & @1) | (@2 & S) = λ-s. +({}, +21);\n",
            format_hash_tuple(dyn_addr),
            dyn_def_base + 1,
            dyn_def_base,
            encode_defn_data_expr(dyn_src),
        ));
        for k in (1..20usize).rev() {
            let next_fn = format!("step{}", k + 1);
            body_src.push_str(&format!(
                "disp{k} : (⊤ | ⊤) & U64 → (S & @1) | (@2 & S) = λ! λ{{\n\
                   -: λ$ λs. {next_fn}(s);\n\
                   +: λ$ λ-s. +(++-({}, 1, +({k}, -$)), +{});\n\
                 }};\n\
                 step{k} : U64 → (S & @1) | (@2 & S) = λ+s. disp{k}([s == {k}], s);\n",
                format_hash_tuple(addrs[k]),
                k + 1,
            ));
        }
        for k in 20..=22usize {
            let next_fn = if k == 22 {
                "done_step".to_string()
            } else {
                format!("chk{}", k + 1)
            };
            body_src.push_str(&format!(
                "cdisp{k} : (⊤ | ⊤) & U64 → (S & @1) | (@2 & S) = λ! λ{{\n\
                   -: λ$ λs. {next_fn}(s);\n\
                   +: λ$ λs. step{k}(s);\n\
                 }};\n\
                 chk{k} : U64 → (S & @1) | (@2 & S) = λ+s. cdisp{k}([s == {k}], s);\n"
            ));
        }
        // Fix step19's fallback to jump into chk20!
        let body_src = body_src.replace("-: λ$ λs. step20(s);", "-: λ$ λs. chk20(s);");
        let full_body = format!(
            "{body_src}\
             main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) = λ! λ{{\n\
               -: λ$ λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg. +(++-({}, 1, +(0, -$)), +1);\n\
               +: λs. λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg. step1(s);\n\
             }};\n",
            format_hash_tuple(addrs[0]),
        );
        assert!(full_body.len() < kindliad_jit::FILE_MOST);

        let mut tx = Tx {
            from: alice,
            next: sign_key(s1),
            fees: 5_000,
            work: 20_000_000,
            size: BLOCK_SIZE,
            salt: 0,
            body: full_body.into_bytes(),
            sign: [0u8; 1024],
        };
        tx.sign_with(start, level, s0);

        let (rec_jit, stats) = tx_apply_with_stats(
            &mut book_jit,
            &vt_jit,
            &mut heap_jit,
            &mut root_jit,
            &tx,
            start,
            level,
            0,
            ExecBackend::Jit,
        )
        .expect("JIT tx_apply must succeed");

        let rec_int = tx_apply(
            &mut book_int,
            &vt_int,
            &mut heap_int,
            &mut root_int,
            &tx,
            start,
            level,
            0,
            ExecBackend::Interpreter,
        )
        .expect("Interpreter tx_apply must succeed");

        assert!(rec_jit.body_ok, "body failed: {}", rec_jit.why);
        assert_eq!(rec_jit, rec_int, "JIT vs Interpreter receipt mismatch");
        assert_eq!(
            state_root(&heap_jit, &book_jit, &vt_jit, root_jit),
            state_root(&heap_int, &book_int, &vt_int, root_int)
        );

        // Verify ALL 20 pre-existing contracts + the 21st mid-Tx `Defn` contract updated state!
        let mut met = 0u64;
        for (k, &c_addr) in addrs.iter().enumerate() {
            let expected_stat = 10 * (k as u64) + (k as u64) + (k as u64 + 1);
            assert_eq!(
                state_get(&heap_jit, &book_jit, &vt_jit, root_jit, c_addr, &mut met),
                Entry::Cont {
                    coin: 1,
                    main: (3 + 2 * k + 1) as u64,
                    stat: expected_stat,
                }
            );
        }
        assert_eq!(
            state_get(&heap_jit, &book_jit, &vt_jit, root_jit, dyn_addr, &mut met),
            Entry::Cont {
                coin: 5,
                main: dyn_def_base + 1,
                stat: 777,
            }
        );

        // Incremental `O(|code|)` compilation invariants:
        // - `body` compiled AT MOST ONCE (`1`) across ~45 `run_entry` invocations!
        // - Each of the 21 reached `BookFile`s (20 pre-deployed + 1 mid-Tx `Defn`) compiled ONCE (`21`),
        //   instead of `1 + 2 + ... + 21 = 231` recompilations!
        assert_eq!(stats.body_compiles, 1, "Tx body must be compiled exactly 1 time");
        assert_eq!(
            stats.book_file_compiles, 21,
            "each of the 21 reached BookFiles must be compiled exactly 1 time (got {})",
            stats.book_file_compiles
        );
    }

    #[test]
    fn http_rpc_slowloris_deadline_json_escape_and_udp_overflow_hardening() {
        use std::io::{Read, Write};
        use std::net::TcpStream;

        // 1. json_escape escaping invariants (`\\`, `"`, `\n`, `\r`, `\t`, `< 0x20` control chars)
        let raw_err = "bad \"quote\" \\slash\\\nline\rret\ttab\x00nul\x07bell\x1funit";
        let escaped = json_escape(raw_err);
        assert_eq!(
            escaped,
            r#"bad \"quote\" \\slash\\\nline\rret\ttab\u0000nul\u0007bell\u001funit"#
        );
        let formatted = format!("{{\"ok\":false,\"error\":\"{escaped}\"}}");
        // Verify no unescaped control chars or unescaped interior quotes exist
        assert!(!formatted.bytes().any(|b| b < 0x20));

        // 2. PeerManager::select_peers with degree = usize::MAX must never panic on capacity overflow
        let pm = PeerManager::new(sha3_256(b"deg-max"));
        let cands = [test_addr(10, 0, 0, 1, 42000), test_addr(10, 1, 0, 1, 42000)];
        assert_eq!(pm.select_peers(&cands, usize::MAX).len(), 2);

        // 3. Pre-handshake 1-packet UDP wrapping-length packet (`kind = 'a'`, `len = u64::MAX - 7`)
        //    sent over a REAL UDP socket to `NodeEndpoint::poll_udp_once` MUST NOT panic!
        let start = 1_700_000_000u64;
        let level = 6u32;
        let mut chain = Chain::new(start, level, ExecBackend::Jit);
        let lo: SocketAddr = "127.0.0.1:0".parse().unwrap();
        let mut node = NodeEndpoint::bind(lo, lo, sha3_256(b"hardened-node")).unwrap();
        let udp_dst = node.udp_local_addr().unwrap();
        let rpc_dst = node.rpc_local_addr().unwrap();

        let attacker_sock = std::net::UdpSocket::bind(lo).unwrap();
        let mut crash_pkt = vec![b'a', 0x42, 0, 0, 0, 0, 1]; // single packet (count = 1)
        crash_pkt.extend_from_slice(&(u64::MAX - 7).to_le_bytes());
        attacker_sock.send_to(&crash_pkt, udp_dst).unwrap();

        for _ in 0..5 {
            if node.poll_udp_once(&mut chain, None, Instant::now(), start + 1).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }

        // 4. Slow-loris HTTP RPC trickle attack: send 1 byte every 200ms (total > 500ms).
        //    `poll_rpc_once` MUST enforce the 500ms total deadline rather than resetting 500ms per read!
        let slow_client = std::thread::spawn(move || {
            let mut s = TcpStream::connect(rpc_dst).unwrap();
            let _ = s.set_write_timeout(Some(Duration::from_millis(500)));
            for &b in b"GET /head" {
                if s.write_all(&[b]).is_err() {
                    break;
                }
                let _ = s.flush();
                std::thread::sleep(Duration::from_millis(180));
            }
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            resp
        });

        let accept_start = Instant::now();
        loop {
            if node.poll_rpc_once(&chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        let rpc_elapsed = accept_start.elapsed();
        assert!(
            rpc_elapsed < Duration::from_millis(900),
            "slow-loris RPC connection must abort near 500ms deadline, took {rpc_elapsed:?}"
        );
        let slow_resp = slow_client.join().unwrap();
        assert!(
            slow_resp.starts_with("HTTP/1.1 400 Bad Request"),
            "expected 400 Bad Request on slow-loris timeout, got: {slow_resp:?}"
        );

        // Node RPC listener remains immediately responsive after slow-loris abort!
        let mut ok_conn = TcpStream::connect(rpc_dst).unwrap();
        ok_conn
            .write_all(b"GET /head HTTP/1.1\r\nHost: localhost\r\n\r\n")
            .unwrap();
        for _ in 0..10 {
            if node.poll_rpc_once(&chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let mut ok_resp = String::new();
        ok_conn.read_to_string(&mut ok_resp).unwrap();
        assert!(ok_resp.starts_with("HTTP/1.1 200 OK"), "resp={ok_resp}");

        // 5. Slow-loris in POST body (valid headers immediately, then trickled body bytes > 500ms)
        let slow_body_client = std::thread::spawn(move || {
            let mut s = TcpStream::connect(rpc_dst).unwrap();
            let _ = s.set_write_timeout(Some(Duration::from_millis(500)));
            let _ = s.write_all(b"POST /tx HTTP/1.1\r\nHost: localhost\r\nContent-Length: 64\r\n\r\n");
            let _ = s.flush();
            for _ in 0..5 {
                std::thread::sleep(Duration::from_millis(180));
                if s.write_all(b"00").is_err() {
                    break;
                }
                let _ = s.flush();
            }
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            resp
        });
        let body_start_t = Instant::now();
        loop {
            if node.poll_rpc_once(&chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(
            body_start_t.elapsed() < Duration::from_millis(900),
            "slow-loris POST body must abort near 500ms deadline"
        );
        let slow_body_resp = slow_body_client.join().unwrap();
        assert!(slow_body_resp.starts_with("HTTP/1.1 400 Bad Request"));

        // 6. POST /tx with valid wire encoding from unfunded account exercises `json_escape(reason)` path
        let unfunded_tx = Tx {
            from: [0x99u8; 32],
            next: [0x88u8; 32],
            fees: 100,
            work: 1000,
            size: TX_BYTES,
            salt: 0,
            body: Vec::new(),
            sign: [0u8; 1024],
        };
        let tx_raw = unfunded_tx.encode();
        let mut rej_conn = TcpStream::connect(rpc_dst).unwrap();
        let hdr = format!(
            "POST /tx HTTP/1.1\r\nHost: localhost\r\nContent-Length: {}\r\n\r\n",
            tx_raw.len()
        );
        rej_conn.write_all(hdr.as_bytes()).unwrap();
        rej_conn.write_all(&tx_raw).unwrap();
        rej_conn.flush().unwrap();
        for _ in 0..10 {
            if node.poll_rpc_once(&chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let mut rej_resp = String::new();
        rej_conn.read_to_string(&mut rej_resp).unwrap();
        assert!(rej_resp.starts_with("HTTP/1.1 400 Bad Request"));
        assert!(rej_resp.contains(r#"{"ok":false,"error":"the account cannot pay the fee"}"#));
    }
}
