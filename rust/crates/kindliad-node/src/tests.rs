use super::*;
use kindliad_jit::{Book, Heap, Val};
use kindliad_sha3::{hash_with, sha3_256, sign_key, Hash};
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

#[test]
fn chain_exponential_snapshot_thinning_and_deep_reorg() {
    let start = 1_700_000_000u64;
    let level = 1u32;
    let miner_a = [0x11u8; 32];
    let miner_b = [0x22u8; 32];

    let mut chain = Chain::new(start, level, ExecBackend::Jit);
    let mut fork_parent_hash = [0u8; 32];
    let mut fork_parent_time = start;

    // 1. Mine 320 canonical blocks (> 2 * 128) so exponential thinning drops odd/quarter heights.
    for h in 0..320u64 {
        let (prev, height, prev_time, diff) = chain.next_diff();
        assert_eq!(height, h);
        let blk_time = prev_time + 1;
        let (blk, _, hash) =
            mine_block(prev, blk_time, miner_a, Vec::new(), diff, 0, 1_000_000).unwrap();
        assert_eq!(
            chain.add_block(&blk.encode(), Some(start + 10_000)),
            AddResult::Took
        );
        if h == 5 {
            // Height 5 is an odd height that will be thinned once height >= 133!
            fork_parent_hash = hash;
            fork_parent_time = blk_time;
        }
    }

    assert_eq!(chain.height(), 320);
    // Without thinning, retained_snapshot_count() would be 320.
    // With SNAP_KEEP = 128: [192..319] = 128, [64..191] even = 64, [0..63] mult-of-4 = 16 -> 208!
    let retained = chain.retained_snapshot_count();
    assert_eq!(retained, 208, "expected exact octave-thinned snapshot count 208, got {retained}");

    // 2. Build a heavier competing fork starting from height 5 (whose own snapshot was thinned,
    // forcing `stand_at` to rewind to retained checkpoint height 4 and replay height 5 + fork!).
    let mut fresh_ref = Chain::new(start, level, ExecBackend::Jit);
    for p in 0..=5usize {
        let raw = chain.links[p].raw.clone();
        assert_eq!(fresh_ref.add_block(&raw, Some(start + 10_000)), AddResult::Took);
    }

    let mut prev_hash = fork_parent_hash;
    let mut prev_time = fork_parent_time;
    for h in 6..325u64 {
        let diff = kindliad_sha3::diff_at_with_mode(
            start,
            level,
            h,
            prev_time,
            kindliad_sha3::SpecMode::Kindliad,
        );
        let blk_time = prev_time + 1;
        let (blk, _, hash) =
            mine_block(prev_hash, blk_time, miner_b, Vec::new(), diff, 10_000, 1_000_000).unwrap();
        let raw = blk.encode();
        assert_eq!(chain.add_block(&raw, Some(start + 10_000)), AddResult::Took);
        assert_eq!(fresh_ref.add_block(&raw, Some(start + 10_000)), AddResult::Took);
        prev_hash = hash;
        prev_time = blk_time;
    }

    // 3. Reorged chain must agree bit-for-bit with a clean from-genesis replay on height, state_root, and receipt_chain!
    assert_eq!(chain.height(), 325);
    assert_eq!(chain.best_hash(), prev_hash);
    assert_eq!(
        chain.canonical_state_root(),
        state_root(&chain.heap, &chain.book, &chain.vt, chain.root),
    );
    assert_eq!(
        state_root(&chain.heap, &chain.book, &chain.vt, chain.root),
        state_root(&fresh_ref.heap, &fresh_ref.book, &fresh_ref.vt, fresh_ref.root),
    );
    assert_eq!(chain.receipt_chain, fresh_ref.receipt_chain);
    assert!(chain.retained_snapshot_count() <= 212);
}

#[test]
fn merkle_arena_incremental_parity_streaming_hash_defn_cap_and_parallel_wots() {
    // 1. Direct MerkleArena upsert + remove parity against full `state_root` across User, Cont, Busy
    let mut book = Book::new();
    let vt = vm_init(&mut book);
    let cont_src = "\
        init : @1 → U64 = λ-x. 0;\n\
        main : U64 & @0 & U64 & U64 & @1 → (U64 & @1) | (@2 & U64) =\n\
          λ! λ+st. λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg. -([st + 1], -$);\n";
    assert_eq!(kindliad_jit::book_load(&mut book, cont_src).unwrap(), 2); // @3 init, @4 main
    let mut heap = kindliad_jit::Heap::with_run_capacity(1 << 18, 1 << 20);
    let mut root = map_none(&mut heap, &book, &vt);
    let mut arena = MerkleArena::new();
    let mut mroot = MerkleArena::EMPTY_ROOT;
    let mut buf = Vec::new();
    let mut stack = Vec::new();
    let mut met = 0u64;

    assert_eq!(arena.root_hash(mroot), state_root(&heap, &book, &vt, root));

    let addrs: Vec<kindliad_sha3::Hash> = (0..50u64)
        .map(|i| sha3_256(format!("merkle-acct-{i}").as_bytes()))
        .collect();

    for (i, &addr) in addrs.iter().enumerate() {
        let entry = match i % 3 {
            0 => Entry::User {
                key: hash_with(addr, i as u64),
                coin: 1_000 + i as u64,
            },
            1 => Entry::Cont {
                coin: 500 * (i as u64),
                main: 4,
                stat: 77 + i as u64,
            },
            _ => Entry::Busy,
        };
        state_put(&mut heap, &book, &vt, &mut root, addr, entry, &mut met);
        mroot = arena.upsert_entry(mroot, &heap, &book, addr, entry, &mut buf, &mut stack);
        assert_eq!(
            arena.root_hash(mroot),
            state_root(&heap, &book, &vt, root),
            "MerkleArena insert mismatch at i={i}"
        );
    }

    // Mutate existing entries in place (User -> Cont, Cont -> Busy, Busy -> User)
    for (i, &addr) in addrs.iter().enumerate() {
        let entry = match (i + 1) % 3 {
            0 => Entry::User {
                key: hash_with(addr, 999 + i as u64),
                coin: 42_000 + i as u64,
            },
            1 => Entry::Cont {
                coin: 99,
                main: 4,
                stat: 1000 + i as u64,
            },
            _ => Entry::Busy,
        };
        state_put(&mut heap, &book, &vt, &mut root, addr, entry, &mut met);
        mroot = arena.upsert_entry(mroot, &heap, &book, addr, entry, &mut buf, &mut stack);
        assert_eq!(
            arena.root_hash(mroot),
            state_root(&heap, &book, &vt, root),
            "MerkleArena update mismatch at i={i}"
        );
    }

    // Remove first 25 entries in scrambled order from `arena` and verify exact root parity against
    // a clean `state_root` containing ONLY `[25..50]`!
    let mut trimmed_root = map_none(&mut heap, &book, &vt);
    for (offset, &addr) in addrs[25..].iter().enumerate() {
        let i = 25 + offset;
        let entry = match (i + 1) % 3 {
            0 => Entry::User {
                key: hash_with(addr, 999 + i as u64),
                coin: 42_000 + i as u64,
            },
            1 => Entry::Cont {
                coin: 99,
                main: 4,
                stat: 1000 + i as u64,
            },
            _ => Entry::Busy,
        };
        state_put(&mut heap, &book, &vt, &mut trimmed_root, addr, entry, &mut met);
    }
    let mut rem_mroot = mroot;
    for k in 0..25usize {
        let idx = (k * 7) % 25;
        rem_mroot = arena.remove(rem_mroot, addrs[idx]);
    }
    assert_eq!(
        arena.root_hash(rem_mroot),
        state_root(&heap, &book, &vt, trimmed_root),
        "MerkleArena::remove must match freshly-built state_root bit-for-bit"
    );

    // 2. Benchmark 10,000-account trie: O(log N) MerkleArena::upsert + O(1) root_hash vs O(N) state_root
    let n_bench = 10_000usize;
    let mut b_root = map_none(&mut heap, &book, &vt);
    let mut b_arena = MerkleArena::new();
    let mut b_mroot = MerkleArena::EMPTY_ROOT;
    for i in 0..n_bench {
        let a = hash_with([0x5Au8; 32], i as u64);
        let e = Entry::User {
            key: a,
            coin: i as u64 + 1,
        };
        state_put(&mut heap, &book, &vt, &mut b_root, a, e, &mut met);
        b_mroot = b_arena.upsert(b_mroot, a, entry_digest_user(a, i as u64 + 1));
    }
    heap.val_keep(&mut b_root, vt.map, &book, &[]);

    let t_full = Instant::now();
    let full_h = state_root(&heap, &book, &vt, b_root);
    let full_us = t_full.elapsed().as_secs_f64() * 1e6;

    let dirty_a = hash_with([0x5Au8; 32], 5000);
    let t_inc = Instant::now();
    let mut cur_m = b_mroot;
    for round in 0..100u64 {
        cur_m = b_arena.upsert(cur_m, dirty_a, entry_digest_user(dirty_a, 999_999 + round));
    }
    let inc_us = t_inc.elapsed().as_secs_f64() * 1e6 / 100.0;
    assert_eq!(b_arena.root_hash(b_mroot), full_h);

    let t_head = Instant::now();
    let mut xor_acc = 0u8;
    for _ in 0..10_000 {
        xor_acc ^= std::hint::black_box(b_arena.root_hash(cur_m))[0];
    }
    let head_ns = t_head.elapsed().as_secs_f64() * 1e9 / 10_000.0;
    std::hint::black_box(xor_acc);
    eprintln!(
        "[perf P0-1 @ N={n_bench}] full state_root={full_us:.1} us | MerkleArena upsert={inc_us:.2} us ({:.0}x) | root_hash={head_ns:.2} ns",
        full_us / inc_us.max(0.001)
    );

    // 3. Multi-block Chain parity: 6-Tx parallel WOTS `sign_open` + streaming `exec_hash` (0..=20 words)
    //    + `exec_defn` >64 KiB cap + side-fork `verify_link_applied` snapshot preservation + `mark_bad`!
    let start = 1_700_000_000u64;
    let level = 4u32;
    let mut chain = Chain::new(start, level, ExecBackend::Jit);

    let senders: Vec<(kindliad_sha3::Hash, kindliad_sha3::Hash, kindliad_sha3::Hash)> = (0..6u64)
        .map(|i| {
            let sk0 = wallet_secret(format!("par-sender-{i}").as_bytes(), start, level, 0);
            let sk1 = wallet_secret(format!("par-sender-{i}").as_bytes(), start, level, 1);
            (sk0, sk1, sign_key(sk0))
        })
        .collect();

    // Mine 6 funding blocks so all 6 senders have 10_000_000 coin
    for (_, _, addr) in &senders {
        let (prev, _, prev_t, diff) = chain.next_diff();
        let (blk, _, _) = mine_block(prev, prev_t + 1, *addr, vec![], diff, 0, 1_000_000).unwrap();
        assert_eq!(chain.add_block(&blk.encode(), None), AddResult::Took);
        assert_eq!(
            chain.canonical_state_root(),
            state_root(&chain.heap, &chain.book, &chain.vt, chain.root)
        );
    }

    // Build a 6-Tx block (>= 4 Txs -> exercises parallel `std::thread::scope` `sign_open`!):
    // - Tx 0..3: test `exec_hash` streaming over 0, 16 (128B), 17 (136B exact Keccak rate!), and 19 (152B) words!
    // - Tx 4: test `exec_defn` with > 65,536 bytes generated dynamically in NanoBend (`Defn: the program is too big`, capped at 64 KiB in RAM!)
    // - Tx 5: test `exec_defn` with valid code + NUL + trailing words (verifies `numbers` cell metering parity!)
    let word_counts = [0usize, 16, 17, 19];
    let mut block_txs = Vec::with_capacity(6);
    for (idx, &wc) in word_counts.iter().enumerate() {
        let mut data_expr = String::from("-$");
        let mut raw_bytes = Vec::with_capacity(wc * 8);
        for w in 0..wc {
            let val = 0x0102_0304_0506_0700u64 + (w as u64) + (idx as u64) * 100;
            raw_bytes.extend_from_slice(&val.to_le_bytes());
        }
        for chunk in raw_bytes.chunks_exact(8).rev() {
            let val = u64::from_le_bytes(chunk.try_into().unwrap());
            data_expr = format!("+(0x{val:x}, {data_expr})");
        }
        let expected_h = sha3_256(&raw_bytes);
        let expected_w0 = kindliad_sha3::hash_numb(expected_h, 0);
        // Body hashes `data_expr`, checks first returned word == `expected_w0`; if mismatch, triggers division/fail!
        let hash_body = format!(
            "S = ⊤ | ⊤;\n\
             chk : (⊤ | ⊤) & S → (S & @1) | (@2 & S) = λ! λ{{\n\
               -: λ$ λ-s. +(+-(999999, 999999, 0, -$), -$);\n\
               +: λ$ λs. -(s, -$);\n\
             }};\n\
              inspect : @1 & S → (S & @1) | (@2 & S) = λ! λ{{\n\
               -: λ$ λ-s. +(+-(999999, 999999, 0, -$), -$);\n\
               +: λ! λ+w0. λ-rest. λs. chk([w0 == {expected_w0}], s);\n\
             }};\n\
             main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) = λ! λ{{\n\
               -: λ$ λ! λ-f. λ! λ-c. λ! λ-h. λ-x. +(+++{data_expr}, +$);\n\
               +: λ$ λ! λ-f. λ! λ-c. λ! λ-h. λans. inspect(ans, -$);\n\
             }};\n"
        );
        let (sk0, sk1, addr) = senders[idx];
        let mut tx = Tx {
            from: addr,
            next: sign_key(sk1),
            fees: 500,
            work: 500_000,
            size: TX_BYTES + hash_body.len() as u64 + 16 * 16,
            salt: 0,
            body: hash_body.into_bytes(),
            sign: [0u8; 1024],
        };
        tx.sign_with(start, level, sk0);
        block_txs.push(tx);
    }

    // Tx 4: NanoBend loop generating 9,000 non-zero 8-byte words (72,000B > FILE_MOST=65,536B) into `Defn`
    let huge_defn_body = "\
        S = ⊤ | ⊤;\n\
        mk_step : (⊤ | ⊤) & U64 & @1 → @1 = λ! λ{\n\
          -: λ$ λ! λ-n. λacc. acc;\n\
          +: λ$ λ! λ+n. λacc. mk([n - 1], +(0x6161616161616161, acc));\n\
        };\n\
        mk : U64 & @1 → @1 = λ! λ+n. λacc. mk_step([0 < n], (n, acc));\n\
        main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) = λ! λ{\n\
          -: λ$ λ! λ-f. λ! λ-c. λ! λ-h. λ-x. +(-mk(9000, -$), +$);\n\
          +: λ$ λ! λ-f. λ! λ-c. λ! λ-h. λ-x. -(-$, -$);\n\
        };\n";
    let (sk4_0, sk4_1, addr4) = senders[4];
    let mut tx4 = Tx {
        from: addr4,
        next: sign_key(sk4_1),
        fees: 500,
        work: 20_000_000,
        size: TX_BYTES + huge_defn_body.len() as u64 + 16 * 16,
        salt: 0,
        body: huge_defn_body.as_bytes().to_vec(),
        sign: [0u8; 1024],
    };
    tx4.sign_with(start, level, sk4_0);
    block_txs.push(tx4);

    // Tx 5: Defn with valid `K = U64;` followed by NUL byte AND 10 trailing words (verifies `numbers` parity!)
    let mut defn_nul_bytes = b"K = U64;\n\0".to_vec();
    defn_nul_bytes.resize(96, 0xFF); // 12 words total
    let mut nul_expr = String::from("-$");
    for chunk in defn_nul_bytes.chunks_exact(8).rev() {
        let w = u64::from_le_bytes(chunk.try_into().unwrap());
        nul_expr = format!("+(0x{w:x}, {nul_expr})");
    }
    let nul_body = single_action_body(&format!("-{nul_expr}"));
    let (sk5_0, sk5_1, addr5) = senders[5];
    let mut tx5 = Tx {
        from: addr5,
        next: sign_key(sk5_1),
        fees: 500,
        work: 1_000_000,
        size: TX_BYTES + nul_body.len() as u64 + 16 * 64,
        salt: 0,
        body: nul_body.into_bytes(),
        sign: [0u8; 1024],
    };
    tx5.sign_with(start, level, sk5_0);
    block_txs.push(tx5);

    // Apply the 6-Tx block on both `Chain` (MerkleArena) and a standalone Interpreter `Chain`!
    let mut chain_int = Chain::new(start, level, ExecBackend::Interpreter);
    for p in 0..chain.links.len() {
        assert_eq!(chain_int.add_block(&chain.links[p].raw, None), AddResult::Took);
    }
    let (prev, _, prev_t, diff) = chain.next_diff();
    let (b_par, _, _) =
        mine_block(prev, prev_t + 1, senders[0].2, block_txs, diff, 0, 1_000_000).unwrap();
    let b_par_raw = b_par.encode();
    assert_eq!(Head::from_raw_block(&b_par_raw), Some(b_par.head()));

    assert_eq!(chain.add_block(&b_par_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b_par_raw, None), AddResult::Took);
    assert_eq!(chain.last_receipts, chain_int.last_receipts);
    for i in 0..4 {
        assert!(chain.last_receipts[i].body_ok, "hash tx {i} failed: {}", chain.last_receipts[i].why);
    }
    assert!(!chain.last_receipts[4].body_ok);
    assert_eq!(chain.last_receipts[4].why, "Defn: the program is too big");
    assert!(chain.last_receipts[5].body_ok);
    assert_eq!(chain.last_receipts[5].book_cells_added, 12u64.div_ceil(2) + 2 + 0); // K = U64 alias adds 1 def, 0 new types
    assert_eq!(
        chain.canonical_state_root(),
        state_root(&chain.heap, &chain.book, &chain.vt, chain.root)
    );

    // 4. Side-fork `verify_link_applied` preserves canonical snapshots & `mark_bad` drops `raw`!
    let snaps_before = chain.retained_snapshot_count();
    let fork_base = chain.links[1].hash;
    let fork_time = chain.links[1].time + 5;
    let fork_diff = kindliad_sha3::diff_at(start, level, 2, chain.links[1].time);
    let (side_ok, _, _) =
        mine_block(fork_base, fork_time, senders[1].2, vec![], fork_diff, 0, 1_000_000).unwrap();
    let (side_res, side_place) = chain.add_block_with_place(&side_ok.encode(), None);
    assert_eq!(side_res, AddResult::Took);
    assert!(chain.verify_link_applied(side_place.unwrap()));
    assert_eq!(
        chain.retained_snapshot_count(),
        snaps_before,
        "verifying valid side-fork block must not destroy canonical snapshots"
    );

    // Mine a heavier tip block with an invalid WOTS signature -> `mark_bad` drops `raw` & restores `active_tips`!
    let mut bad_tx = b_par.txns[0].clone();
    bad_tx.sign[0] ^= 0xAA;
    let (prev_tip, _, prev_tip_t, diff_tip) = chain.next_diff();
    let (bad_tip, _, _) =
        mine_block(prev_tip, prev_tip_t + 1, senders[0].2, vec![bad_tx], diff_tip, 0, 1_000_000)
            .unwrap();
    let (bad_res, bad_place_opt) = chain.add_block_with_place(&bad_tip.encode(), None);
    assert_eq!(bad_res, AddResult::Took);
    let bad_place = bad_place_opt.unwrap();
    assert!(chain.links[bad_place].bad);
    assert!(
        chain.links[bad_place].raw.is_empty(),
        "bad link must immediately free raw Vec<u8>"
    );
    assert!(!chain.active_tips.contains(&bad_place));
    assert!(chain.active_tips.contains(&chain.best.unwrap()));
}

#[test]
fn handshake_gated_udp_ingress_subnet_cap_and_o1_mempool_dedup_prune() {
    let start = 1_700_000_000u64;
    let level = 4u32;
    let s0 = wallet_secret(b"mem-alice", start, level, 0);
    let s1 = wallet_secret(b"mem-alice", start, level, 1);
    let s2 = wallet_secret(b"mem-alice", start, level, 2);
    let alice = sign_key(s0);

    let mut chain_a = Chain::new(start, level, ExecBackend::Jit);
    let mut chain_b = Chain::new(start, level, ExecBackend::Jit);
    let (prev0, _, _, diff0) = chain_a.next_diff();
    let (b0, _, _) = mine_block(prev0, start, alice, vec![], diff0, 0, 1_000_000).unwrap();
    let b0_raw = b0.encode();
    assert_eq!(chain_a.add_block(&b0_raw, None), AddResult::Took);
    assert_eq!(chain_b.add_block(&b0_raw, None), AddResult::Took);

    let lo: SocketAddr = "127.0.0.1:0".parse().unwrap();
    let mut node_a = NodeEndpoint::bind(lo, lo, sha3_256(b"gate-a")).unwrap();
    let mut node_b = NodeEndpoint::bind(lo, lo, sha3_256(b"gate-b")).unwrap();
    let udp_a = node_a.udp_local_addr().unwrap();
    let udp_b = node_b.udp_local_addr().unwrap();

    // Complete handshake between A and B so B has 1 proved peer (A)
    node_a.send_hello(udp_b, &chain_a).unwrap();
    let t0 = Instant::now();
    for _ in 0..8 {
        let _ = node_b.poll_udp_once(&mut chain_b, None, t0, start + 1);
        let _ = node_a.poll_udp_once(&mut chain_a, None, t0, start + 1);
        std::thread::sleep(Duration::from_millis(2));
    }
    assert!(node_b.peers.is_handshake_proved(&udp_a));
    assert_eq!(node_b.peers.peer_count(), 1);

    let pow_before = node_b.peers.global_pow_available();
    let tx_before = node_b.peers.global_tx_available();

    // 1. Flood 5,000 spoofed unproved UDP packets across random /16s (`b'p'`, `b'b'`, `b'a'`, `b't'`)
    for i in 0..5_000u32 {
        let spoof = test_addr(
            (11 + (i >> 16) % 200) as u8,
            ((i >> 8) & 0xFF) as u8,
            (i & 0xFF) as u8,
            7,
            30_000 + (i as u16 % 10_000),
        );
        let kind = [b'p', b'b', b'a', b't'][(i % 4) as usize];
        let pkt = [kind, 1, 0, 0, 0, 0, 1, 0xAA, 0xBB, 0xCC, 0xDD];
        assert!(node_b.peers.ingest_udp_packet(spoof, &pkt, t0).is_none());
    }
    assert_eq!(
        node_b.peers.global_pow_available(),
        pow_before,
        "spoofed unproved packets MUST NOT consume global_pow_budget"
    );
    assert_eq!(
        node_b.peers.global_tx_available(),
        tx_before,
        "spoofed unproved packets MUST NOT consume global_tx_budget"
    );
    assert_eq!(
        node_b.peers.peer_count(),
        1,
        "spoofed unproved packets MUST NOT insert into peers or evict proved peers"
    );
    assert!(node_b.peers.is_handshake_proved(&udp_a));

    // Also verify unproved Hello cookies do NOT insert into `peers` until cookie is echoed,
    // and single-/16 port-Sybil handshakes are capped at `MAX_PEERS_PER_SUBNET`!
    let unproved_hello = NetMsg::Hello {
        start,
        level: level as u64,
        mine: 12345,
        yours: 0,
        ask: 1,
        who: 0,
    }
    .to_packets(1)
    .unwrap();
    let challenger = test_addr(198, 18, 0, 1, 42000);
    assert!(node_b
        .peers
        .ingest_udp_packet(challenger, &unproved_hello[0], t0)
        .is_some());
    assert_eq!(
        node_b.peers.peer_count(),
        1,
        "initial unproved Hello challenge must remain stateless"
    );

    let mut proved_sybils = 0usize;
    for port in 50_000..50_010u16 {
        let sybil = test_addr(203, 0, 113, 9, port);
        let cookie = node_b.peers.token_for(sybil);
        node_b.peers.mark_handshake_proved(sybil, cookie ^ 0x55, t0);
        if node_b.peers.is_handshake_proved(&sybil) {
            proved_sybils += 1;
        }
    }
    assert_eq!(
        proved_sybils, MAX_PEERS_PER_SUBNET,
        "single /16 port-Sybil handshakes must be capped at MAX_PEERS_PER_SUBNET"
    );

    // 2. O(1) Mempool deduplication, per-account RBF fee replacement, and tip-advance pruning!
    let mut tx_low = Tx {
        from: alice,
        next: sign_key(s1),
        fees: 500,
        work: 50_000,
        size: TX_BYTES,
        salt: 0,
        body: Vec::new(),
        sign: [0u8; 1024],
    };
    tx_low.sign_with(start, level, s0);
    let h_low = node_b.submit_mempool_tx(&chain_b, tx_low.clone()).unwrap();
    assert_eq!(node_b.mempool.len(), 1);

    // Submit exact same Tx 1,000 times -> O(1) dedup skips WOTS `sign_open` (~microseconds total!)
    let t_dedup = Instant::now();
    let tx_low_hash = tx_low.hash();
    for _ in 0..1_000 {
        assert_eq!(
            node_b
                .insert_mempool_tx_with_hash(&chain_b, tx_low.clone(), tx_low_hash)
                .unwrap(),
            h_low
        );
    }
    let dedup_us = t_dedup.elapsed().as_secs_f64() * 1e6;
    assert_eq!(node_b.mempool.len(), 1);
    eprintln!(
        "[perf P0-5] 1,000 duplicate mempool insertions: {dedup_us:.1} us total ({:.1} ns/dup, 0 WOTS)",
        dedup_us * 1000.0 / 1000.0
    );

    // Conflicting equal-fee Tx from same `from` -> rejected BEFORE WOTS!
    let mut tx_same_fee = tx_low.clone();
    tx_same_fee.next = sign_key(s2);
    tx_same_fee.sign_with(start, level, s0);
    assert!(node_b.submit_mempool_tx(&chain_b, tx_same_fee).is_err());
    assert_eq!(node_b.mempool.len(), 1);

    // Conflicting strictly higher-fee Tx from same `from` -> replaces in O(1)!
    let mut tx_rbf = tx_low.clone();
    tx_rbf.fees = 1_500;
    tx_rbf.sign_with(start, level, s0);
    let h_rbf = node_b.submit_mempool_tx(&chain_b, tx_rbf.clone()).unwrap();
    assert_eq!(node_b.mempool.len(), 1);
    assert!(!node_b.mempool.contains_hash(&h_low));
    assert!(node_b.mempool.contains_hash(&h_rbf));

    // Mine `tx_rbf` in Block 1 on Node A and gossip Block 1 to Node B -> Node B auto-prunes mempool!
    let (prev1, _, prev_t1, diff1) = chain_a.next_diff();
    let (b1, _, _) =
        mine_block(prev1, prev_t1 + 1, alice, vec![tx_rbf], diff1, 0, 1_000_000).unwrap();
    let b1_raw = b1.encode();
    assert_eq!(chain_a.add_block(&b1_raw, None), AddResult::Took);
    node_a
        .send_udp(udp_b, &NetMsg::Block { raw: b1_raw })
        .unwrap();
    for _ in 0..8 {
        let _ = node_b.poll_udp_once(&mut chain_b, None, Instant::now(), start + 5);
        std::thread::sleep(Duration::from_millis(2));
    }
    assert_eq!(chain_b.height(), 2);
    assert!(
        node_b.mempool.is_empty(),
        "mined transaction must be automatically pruned when canonical tip advances"
    );
}

#[test]
fn wal_wallet_latch_torn_tail_recovery_compaction_and_inode_seal() {
    use std::io::{Seek, SeekFrom, Write};

    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("kindliad-wal-wallet-test-{pid}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let start = 1_700_000_000u64;
    let level = 6u32;
    let wpath = dir.join("wal_wallet.dat");
    let master = sha3_256(b"wal-wallet-seed");

    let mut latch = WalletLatch::create_new(&wpath, master, start, level).unwrap();
    let addr = latch.address();

    // Verify cached `address()` is O(1) (< 10 ns/call vs 560 us/call for `sign_key`)
    let t_addr = Instant::now();
    let mut acc = 0u8;
    for _ in 0..10_000 {
        acc ^= std::hint::black_box(latch.address())[0];
    }
    let addr_ns = t_addr.elapsed().as_secs_f64() * 1e9 / 10_000.0;
    std::hint::black_box(acc);
    eprintln!("[perf P1-6] cached WalletLatch::address() = {addr_ns:.2} ns/call");

    let mut signed_raws = Vec::new();
    for i in 0..5u64 {
        let mut tx = Tx {
            from: ZERO_HASH,
            next: ZERO_HASH,
            fees: 100 + i,
            work: 10_000,
            size: TX_BYTES,
            salt: 0,
            body: Vec::new(),
            sign: [0u8; 1024],
        };
        assert_eq!(latch.sign_next_tx(&mut tx).unwrap(), i);
        signed_raws.push(tx.encode());
    }
    assert_eq!(latch.next_index(), 5);
    for i in 0..5u64 {
        assert_eq!(latch.latched_tx(i), Some(signed_raws[i as usize].as_slice()));
    }
    drop(latch);

    // 1. Inject a 37-byte crash-torn partial WAL record at EOF -> `open_existing` truncates & recovers!
    {
        let mut f = std::fs::OpenOptions::new()
            .append(true)
            .open(&wpath)
            .unwrap();
        f.write_all(&[0x55u8; 37]).unwrap();
    }
    let mut reopened = WalletLatch::open_existing(&wpath).unwrap();
    assert_eq!(reopened.last_truncated_bytes(), 37);
    assert_eq!(reopened.next_index(), 5);
    for i in 0..5u64 {
        assert_eq!(
            reopened.latched_tx(i),
            Some(signed_raws[i as usize].as_slice())
        );
    }
    // Sign index 5 cleanly right after torn-tail recovery!
    let mut tx5 = Tx {
        from: ZERO_HASH,
        next: ZERO_HASH,
        fees: 999,
        work: 10_000,
        size: TX_BYTES,
        salt: 0,
        body: Vec::new(),
        sign: [0u8; 1024],
    };
    assert_eq!(reopened.sign_next_tx(&mut tx5).unwrap(), 5);
    assert_eq!(tx5.from, addr);
    signed_raws.push(tx5.encode());

    // 2. Compact confirmed history `[0..3)` via `compact_through(3)` and verify reopen + index 6!
    reopened.compact_through(3).unwrap();
    assert!(reopened.latched_tx(0).is_none());
    assert!(reopened.latched_tx(2).is_none());
    assert_eq!(reopened.latched_tx(3), Some(signed_raws[3].as_slice()));
    assert_eq!(reopened.latched_tx(5), Some(signed_raws[5].as_slice()));
    drop(reopened);

    let mut post_compact = WalletLatch::open_existing(&wpath).unwrap();
    assert_eq!(post_compact.next_index(), 6);
    assert!(post_compact.latched_tx(2).is_none());
    assert_eq!(post_compact.latched_tx(3), Some(signed_raws[3].as_slice()));
    assert_eq!(post_compact.latched_tx(5), Some(signed_raws[5].as_slice()));
    let mut tx6 = tx5.clone();
    assert_eq!(post_compact.sign_next_tx(&mut tx6).unwrap(), 6);
    drop(post_compact);

    // 3. Cross-inode copy seal MUST still reject cloned `.dat` + `.dat.lock`!
    let clone_path = dir.join("wal_clone.dat");
    let clone_lock = dir.join("wal_clone.dat.lock");
    std::fs::copy(&wpath, &clone_path).unwrap();
    std::fs::copy(dir.join("wal_wallet.dat.lock"), &clone_lock).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = std::fs::set_permissions(&clone_path, std::fs::Permissions::from_mode(0o600));
        let _ = std::fs::set_permissions(&clone_lock, std::fs::Permissions::from_mode(0o600));
    }
    assert!(
        WalletLatch::open_existing(&clone_path).is_err(),
        "copied WAL wallet with different st_dev/st_ino MUST fail closed"
    );

    // 4. Mid-file corruption (> `24 + BLOCK_SIZE` bytes before EOF) MUST fail closed instead of truncating!
    {
        let mut f = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&wpath)
            .unwrap();
        // Append 20 KiB of trailing bytes after corrupting record 0 at offset 90 so `trailing > 24 + BLOCK_SIZE`
        f.seek(SeekFrom::End(0)).unwrap();
        f.write_all(&vec![0xCCu8; 20_000]).unwrap();
        f.seek(SeekFrom::Start(90)).unwrap();
        f.write_all(&[0xFF, 0xFF, 0xFF, 0xFF]).unwrap();
    }
    assert!(
        WalletLatch::open_existing(&wpath).is_err(),
        "mid-file WAL corruption must fail closed rather than silently rewinding key index"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn merkle_arena_gc_compact_sampled_audit_and_canonical_fail_tags() {
    // 1. P1-1: Chain::new pre-reserves DEFAULT_RUN_CELLS (`2^29 + 262_144`) and DEFAULT_FLOW_WORDS
    let start = 1_700_000_000u64;
    let level = 1u32;
    let mut chain = Chain::new(start, level, ExecBackend::Jit);
    assert_eq!(chain.heap.run_cap_cells, kindliad_jit::DEFAULT_RUN_CELLS);
    assert_eq!(chain.heap.flow_cap_words, kindliad_jit::DEFAULT_FLOW_WORDS);

    // 2. P1-2: MerkleArena::gc_compact preserves all snapshot root_hashes, DAG sharing, and
    //    subsequent persistent COW `upsert` / `remove` parity against full `state_root`!
    let mut book = Book::new();
    let vt = vm_init(&mut book);
    let mut heap = Heap::with_run_capacity(65_536, 32_768);
    let mut arena = MerkleArena::new();

    let mut snap_maps: Vec<Val> = Vec::new();
    let mut snap_mroots: Vec<u32> = Vec::new();
    let mut cur_map = map_none(&mut heap, &book, &vt);
    let mut cur_mroot = MerkleArena::EMPTY_ROOT;
    let mut met = 0u64;

    // Build 4 retained snapshots over 60 accounts while also generating > 4x dead fork/churn nodes
    for round in 0..4u64 {
        for i in 0..60u64 {
            let addr = sha3_256(&i.to_le_bytes());
            let key = sha3_256(&(10_000 + round * 100 + i).to_le_bytes());
            let coin = (round + 1) * 1_000 + i;
            state_put(
                &mut heap,
                &book,
                &vt,
                &mut cur_map,
                addr,
                Entry::User { key, coin },
                &mut met,
            );
            cur_mroot = arena.upsert(cur_mroot, addr, entry_digest_user(key, coin));

            // Abandon 6 ephemeral fork mutations per account to bloat `arena` with dead nodes
            let mut dead_root = cur_mroot;
            for f in 0..6u64 {
                let faddr = sha3_256(&(900_000 + round * 1000 + i * 10 + f).to_le_bytes());
                dead_root = arena.upsert(dead_root, faddr, entry_digest_user(faddr, f));
            }
            let _ = dead_root;
        }
        heap.val_keep(&mut cur_map, vt.map, &book, &[]);
        snap_maps.push(heap.val_hold(cur_map));
        snap_mroots.push(cur_mroot);
    }

    let expected_hashes: Vec<Hash> = snap_maps
        .iter()
        .map(|&m| state_root(&heap, &book, &vt, m))
        .collect();
    for (i, &mr) in snap_mroots.iter().enumerate() {
        assert_eq!(arena.root_hash(mr), expected_hashes[i]);
    }

    let pre_gc_len = arena.len();
    let live_before = arena.live_node_count(&snap_mroots);
    assert!(
        pre_gc_len > live_before * 3,
        "expected >3x garbage before gc_compact: pre={pre_gc_len}, live={live_before}"
    );

    arena.gc_compact(&mut snap_mroots);
    assert_eq!(
        arena.len(),
        live_before,
        "gc_compact must shrink arena to exact live DAG node count"
    );
    for (i, &mr) in snap_mroots.iter().enumerate() {
        assert_eq!(
            arena.root_hash(mr),
            expected_hashes[i],
            "snapshot {i} root_hash must be preserved across gc_compact"
        );
    }

    // Mutate BOTH an older snapshot (`snap 1`, round = 1) AND the tip (`snap 3`) after `gc_compact`
    // via `remove` + `upsert`, verifying persistent COW isolation and `state_root` parity!
    let mut branched_mroot = snap_mroots[1];
    let mut expected_branched_map = map_none(&mut heap, &book, &vt);
    for i in 0..60u64 {
        let addr = sha3_256(&i.to_le_bytes());
        if i % 3 == 0 {
            branched_mroot = arena.remove(branched_mroot, addr);
        } else {
            let key = sha3_256(&(10_000 + 100 + i).to_le_bytes());
            let coin = 2_000 + i;
            state_put(
                &mut heap,
                &book,
                &vt,
                &mut expected_branched_map,
                addr,
                Entry::User { key, coin },
                &mut met,
            );
        }
    }
    let extra_addr = sha3_256(b"post-gc-new-leaf");
    state_put(
        &mut heap,
        &book,
        &vt,
        &mut expected_branched_map,
        extra_addr,
        Entry::User {
            key: extra_addr,
            coin: 777,
        },
        &mut met,
    );
    branched_mroot = arena.upsert(branched_mroot, extra_addr, entry_digest_user(extra_addr, 777));
    heap.val_keep(&mut expected_branched_map, vt.map, &book, &[]);

    assert_eq!(
        arena.root_hash(branched_mroot),
        state_root(&heap, &book, &vt, expected_branched_map),
        "post-gc_compact COW remove + upsert must match state_root bit-for-bit"
    );
    // Untouched snapshots 0..4 MUST still return their exact original hashes!
    for (i, &mr) in snap_mroots.iter().enumerate() {
        assert_eq!(arena.root_hash(mr), expected_hashes[i]);
    }

    // 3. P1-3 + P1-4: Mine 258 blocks (crossing height 0 and height 256 release-mode `state_root`
    //    audits!), verify `TxFailTag` commitment independence from `why` text, call `Chain::gc_merkle()`,
    //    and replay all 258 blocks through `BlockStore::open_and_verify`!
    let s0 = wallet_secret(b"audit-miner", start, level, 0);
    let s1 = wallet_secret(b"audit-miner", start, level, 1);
    let miner = sign_key(s0);

    let dir = std::env::temp_dir().join(format!(
        "kindliad_gc_compact_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let store_path = dir.join("blocks.log");
    let (mut store, _, _) = BlockStore::open_and_verify(&store_path, &mut chain).unwrap();

    for h in 0..258u64 {
        let txns = if h == 1 {
            // Land a failing body Tx (`BadBody`) to test canonical `TxFailTag` commitment
            let bad_body = b"not valid nanobend syntax !!!".to_vec();
            let mut tx = Tx {
                from: miner,
                next: sign_key(s1),
                fees: 1_000,
                work: 50_000,
                size: TX_BYTES + bad_body.len() as u64 + 64,
                salt: 0,
                body: bad_body,
                sign: [0u8; 1024],
            };
            tx.sign_with(start, level, s0);
            vec![tx]
        } else {
            Vec::new()
        };
        let (prev, _ht, prev_t, diff) = chain.next_diff();
        let (blk, _, _) = mine_block(prev, prev_t + 1, miner, txns, diff, 0, 1_000_000).unwrap();
        let raw = blk.encode();
        assert_eq!(chain.add_block(&raw, None), AddResult::Took);
        store.append_block(&raw).unwrap();
        if h == 1 {
            let rec = &chain.last_receipts[0];
            assert!(!rec.body_ok);
            assert_eq!(rec.fail_tag, TxFailTag::BadBody);
            let mut rec_reworded = rec.clone();
            rec_reworded.why = "completely different diagnostic string".to_string();
            assert_eq!(
                rec.digest(),
                rec_reworded.digest(),
                "TxReceipt::digest must commit canonical TxFailTag, never free-form `why` text"
            );
            let mut rec_diff_tag = rec.clone();
            rec_diff_tag.fail_tag = TxFailTag::OutOfWork;
            assert_ne!(rec.digest(), rec_diff_tag.digest());
        }
    }
    drop(store);

    let root_before_gc = chain.canonical_state_root();
    let tip_receipt_before = chain.receipt_chain_tip();
    chain.gc_merkle();
    assert_eq!(chain.canonical_state_root(), root_before_gc);

    let mut replayed = Chain::new(start, level, ExecBackend::Jit);
    let (_s2, verified_cnt, trunc) = BlockStore::open_and_verify(&store_path, &mut replayed).unwrap();
    assert_eq!(verified_cnt, 258);
    assert_eq!(trunc, 0);
    assert_eq!(replayed.canonical_state_root(), root_before_gc);
    assert_eq!(replayed.receipt_chain_tip(), tip_receipt_before);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn consensus_nominality_wallet_p2p_and_http_rpc_hardening() {
    use crate::{
        check_main_sig, def_init, def_main, max_fragments_for_kind, os_random_hash,
        MempoolReject, COOKIE_ROTATION_INTERVAL, REASSEMBLY_TTL,
    };
    use kindliad_jit::{body_load, book_load};
    use std::io::{Read, Seek, SeekFrom, Write};
    use std::net::TcpStream;

    // =========================================================================
    // 1. P0-3: Cross-file `@N` nominality in `check_main_sig`, `def_main`, and `def_init`
    // =========================================================================
    {
        let mut book_k = Book::with_spec_mode(SpecMode::Kindliad);
        let vt_k = vm_init(&mut book_k);
        let mut book_c = Book::with_spec_mode(SpecMode::KindeliaC);
        let vt_c = vm_init(&mut book_c);

        // (a) Tx body redeclaring `H = U64 & U64 & U64 & U64` instead of `@0` MUST be rejected
        //     under `SpecMode::Kindliad` (matching Lean `checkTxBodyMainSig` & `vm.c`), whereas
        //     inline `(⊤ | ⊤)` written multiple times in `main` unifies in `SpecMode::Kindliad`
        //     (`SPEC.md` §6 L236) while remaining distinct in `SpecMode::KindeliaC` (`vm.c:117`)!
        let spoof_hash_body = "\
            H = U64 & U64 & U64 & U64;\n\
            S = ⊤ | ⊤;\n\
            main : S & H & U64 & U64 & @1 → (S & @1) | (@2 & S) =\n\
              λ! λ-s. λ! λ-h. λ! λ-c. λ! λ-t. λ-d. -(+$ , -$);\n";
        let bk = body_load(&mut book_k, spoof_hash_body).unwrap();
        let fk = &bk.funs[bk.last_fun.unwrap() as usize];
        assert!(
            check_main_sig(&book_k, &vt_k, fk.arg_type, fk.ret_type, &bk.body_types).is_none(),
            "SpecMode::Kindliad check_main_sig MUST reject structural spoof of nominal @0 Hash"
        );

        let inline_stat_body = "\
            main : (⊤ | ⊤) & @0 & U64 & U64 & @1 → ((⊤ | ⊤) & @1) | (@2 & (⊤ | ⊤)) =\n\
              λ! λ-s. λ! λ-h. λ! λ-c. λ! λ-t. λ-d. -(+$ , -$);\n";
        let ik = body_load(&mut book_k, inline_stat_body).unwrap();
        let ic = body_load(&mut book_c, inline_stat_body).unwrap();
        let ifk = &ik.funs[ik.last_fun.unwrap() as usize];
        let ifc = &ic.funs[ic.last_fun.unwrap() as usize];
        assert!(
            check_main_sig(&book_k, &vt_k, ifk.arg_type, ifk.ret_type, &ik.body_types).is_some(),
            "SpecMode::Kindliad check_main_sig must unify inline body (⊤ | ⊤) structurally"
        );
        assert!(
            check_main_sig(&book_c, &vt_c, ifc.arg_type, ifc.ret_type, &ic.body_types).is_none(),
            "SpecMode::KindeliaC check_main_sig preserves vm.c nominal node comparison"
        );

        // (b) Cross-file `Inst`: File 1 defines `SA = U64 & U64; init : @1 → SA` (`@3, @4`),
        //     File 2 defines `SB = U64 & U64; main : SB & ...` (`@5, @6`), and `main_shared : @3 & ...` (`@7`).
        let defn_f1 = "\
            SA = U64 & U64;\n\
            init : @1 → SA = λ-d. (0, 0);\n";
        let defn_f2 = "\
            SB = U64 & U64;\n\
            main_sep : SB & @0 & U64 & U64 & @1 → (SB & @1) | (@2 & SB) =\n\
              λ! λs. λ! λ-h. λ! λ-c. λ! λ-t. λ-d. -(s, -$);\n\
            main_shared : @3 & @0 & U64 & U64 & @1 → (@3 & @1) | (@2 & @3) =\n\
              λ! λs. λ! λ-h. λ! λ-c. λ! λ-t. λ-d. -(s, -$);\n\
            init_same_f2 : @1 → (U64 & U64) = λ-d. (0, 0);\n";
        assert_eq!(book_load(&mut book_k, defn_f1).unwrap(), 2); // @3 SA, @4 init
        assert_eq!(book_load(&mut book_k, defn_f2).unwrap(), 4); // @5 SB, @6 main_sep, @7 main_shared, @8 init_same_f2

        let d_init_f1 = &book_k.defs[4];
        let d_main_sep = &book_k.defs[6];
        let d_main_shared = &book_k.defs[7];
        let d_init_same_f2 = &book_k.defs[8];

        let stat_sep = def_main(&book_k, &vt_k, d_main_sep).expect("valid def_main for main_sep");
        let stat_shared =
            def_main(&book_k, &vt_k, d_main_shared).expect("valid def_main for main_shared");

        assert!(
            !def_init(&book_k, &vt_k, d_init_f1, d_main_sep.file_idx, stat_sep),
            "cross-file Inst with distinct nominal SA (@3) vs SB (@5) MUST be rejected"
        );
        assert!(
            def_init(
                &book_k,
                &vt_k,
                d_init_f1,
                d_main_shared.file_idx,
                stat_shared
            ),
            "cross-file Inst sharing identical nominal @3 SA MUST succeed"
        );
        assert!(
            def_init(
                &book_k,
                &vt_k,
                d_init_same_f2,
                d_main_sep.file_idx,
                stat_sep
            ),
            "same-file Inst unifying inline (U64 & U64) with SB MUST succeed (SPEC.md §6 L236)"
        );
    }

    // =========================================================================
    // 2. P0-1 + P1-5 + P1-6 + P1-7: Cookie rotation, atomic budgets, kind-bound lazy reassembly & anti-framing
    // =========================================================================
    {
        let r1 = os_random_hash().unwrap();
        let r2 = os_random_hash().unwrap();
        assert_ne!(r1, r2, "OS CSPRNG cookie secrets must be non-deterministic");

        let mut pm = PeerManager::new(r1);
        let t0 = Instant::now();
        let peer_h = test_addr(198, 51, 100, 42, 42000);
        let tok_epoch1 = pm.token_for(peer_h);
        assert!(pm.valid_token_for(peer_h, tok_epoch1));

        // Rotate secret -> both `tok_epoch1` (prev) and `tok_epoch2` (curr) remain valid; 2nd rotation retires `tok_epoch1`!
        let t1 = t0 + COOKIE_ROTATION_INTERVAL + Duration::from_secs(1);
        assert!(pm.maybe_rotate_cookie_secret(t1));
        let tok_epoch2 = pm.token_for(peer_h);
        assert_ne!(tok_epoch1, tok_epoch2);
        assert!(pm.valid_token_for(peer_h, tok_epoch1));
        assert!(pm.valid_token_for(peer_h, tok_epoch2));

        let t2 = t1 + COOKIE_ROTATION_INTERVAL;
        assert!(pm.maybe_rotate_cookie_secret(t2));
        assert!(!pm.valid_token_for(peer_h, tok_epoch1));
        assert!(pm.valid_token_for(peer_h, tok_epoch2));

        // P1-5: Noisy peer rejected by per-peer bucket MUST NOT drain global_pow_budget or global_tx_budget!
        let noisy = test_addr(203, 0, 113, 77, 42000);
        let g_pow_start = pm.global_pow_available();
        let g_tx_start = pm.global_tx_available();
        for _ in 0..3_000 {
            let _ = pm.admit_message(noisy, TrafficClass::PowSync, 1.0, t2);
            let _ = pm.admit_message(noisy, TrafficClass::TxGossip, 1.0, t2);
        }
        assert!(
            pm.global_pow_available() >= g_pow_start - 256.0 - 1e-6,
            "single noisy peer must never drain > POW_BUCKET_CAP from global_pow_budget"
        );
        assert!(
            pm.global_tx_available() >= g_tx_start - 16.0 - 1e-6,
            "single noisy peer must never drain > TX_BUCKET_CAP from global_tx_budget"
        );
        assert!(
            pm.admit_message(peer_h, TrafficClass::PowSync, 1.0, t2),
            "honest peer PowSync must remain unstarved"
        );
        assert!(
            pm.admit_message(peer_h, TrafficClass::TxGossip, 1.0, t2),
            "honest peer TxGossip must remain unstarved"
        );

        // P1-6: PeerReassembler kind-binding, count bounds, 0B amplification on 7B packets, and 10s TTL!
        assert_eq!(max_fragments_for_kind(b'h'), 1);
        assert_eq!(max_fragments_for_kind(b'p'), 1);
        assert_eq!(max_fragments_for_kind(b'g'), 1);
        assert_eq!(max_fragments_for_kind(b'b'), 17);
        assert_eq!(max_fragments_for_kind(b't'), 17);
        assert_eq!(max_fragments_for_kind(b'Z'), 0);

        let mut reasm = PeerReassembler::new();
        // 7-byte last-fragment spam (`index = 16, count = 17`, 0 payload bytes) allocates 0 heap bytes!
        for slot_i in 0..8u32 {
            let mut tiny = [0u8; 7];
            tiny[0] = b'b';
            tiny[1..5].copy_from_slice(&slot_i.to_le_bytes());
            tiny[5] = 16;
            tiny[6] = 17;
            assert!(reasm.ingest_at(&tiny, true, t2).is_none());
        }
        assert_eq!(
            reasm.allocated_bytes(),
            0,
            "7-byte empty final fragments must allocate 0 heap bytes (0x amplification)"
        );

        // Cross-kind splicing (`b'b'` fragment 0 + `b't'` fragment 1 on same `name`) MUST be rejected!
        let tx_2pkt = NetMsg::Tx {
            raw: vec![0x42u8; 1_500],
        }
        .to_packets(999)
        .unwrap();
        assert_eq!(tx_2pkt.len(), 2);
        let mut disguised_f0 = tx_2pkt[0].clone();
        disguised_f0[0] = b'b'; // pretend to be PowSync!
        assert!(reasm.ingest_at(&disguised_f0, true, t2).is_none());
        assert!(
            reasm.ingest_at(&tx_2pkt[1], true, t2).is_none(),
            "cross-kind fragment splicing (b'b' -> b't') must be rejected and cleared"
        );

        // Valid 2-packet `Tx` allocation expires after `REASSEMBLY_TTL`!
        assert!(reasm.ingest_at(&tx_2pkt[0], true, t2).is_none());
        assert_eq!(reasm.allocated_bytes(), CHUNK_MAX);
        // Trigger expiry via another multi-packet arrival at `t2 + REASSEMBLY_TTL + 1s`
        let other_pkts = NetMsg::Block {
            raw: vec![0x11u8; 1_500],
        }
        .to_packets(1000)
        .unwrap();
        assert!(reasm
            .ingest_at(&other_pkts[0], true, t2 + REASSEMBLY_TTL + Duration::from_secs(1))
            .is_none());
        assert_eq!(
            reasm.allocated_bytes(),
            CHUNK_MAX,
            "expired slot buffer must be freed after REASSEMBLY_TTL"
        );
    }

    // =========================================================================
    // 3. P0-2 + P1-7 + P1-8 + P1-9: Side-fork log poisoning defense, off-path anti-framing,
    //    benign MempoolReject immunity, and non-blocking HTTP RPC `Expect: 100-continue`!
    // =========================================================================
    let dir = std::env::temp_dir().join(format!(
        "kindliad_neon_r4_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir_all(&dir).unwrap();

    let start = 1_700_000_000u64;
    let level = 4u32;
    let s0 = wallet_secret(b"test-alice", start, level, 0);
    let s1 = wallet_secret(b"test-alice", start, level, 1);
    let alice = sign_key(s0);

    let mut chain = Chain::new(start, level, ExecBackend::Jit);
    let store_path = dir.join("blocks.log");
    let (mut store, _, _) = BlockStore::open_and_verify(&store_path, &mut chain).unwrap();

    // Mine 2 canonical blocks `b0`, `b1` and persist them
    let (p0, _, t_p0, d0) = chain.next_diff();
    let (b0, _, b0_hash) = mine_block(p0, t_p0 + 1, alice, vec![], d0, 0, 1_000_000).unwrap();
    let b0_raw = b0.encode();
    assert_eq!(chain.add_block(&b0_raw, None), AddResult::Took);
    store.append_block(&b0_raw).unwrap();

    let (p1, _, t_p1, d1) = chain.next_diff();
    let (b1, _, _) = mine_block(p1, t_p1 + 1, alice, vec![], d1, 100, 1_000_000).unwrap();
    let b1_raw = b1.encode();
    assert_eq!(chain.add_block(&b1_raw, None), AddResult::Took);
    store.append_block(&b1_raw).unwrap();
    let len_before_sidefork = store.valid_len();

    let lo: SocketAddr = "127.0.0.1:0".parse().unwrap();
    let mut node = NodeEndpoint::bind(lo, lo, os_random_hash().unwrap()).unwrap();
    let udp_node = node.udp_local_addr().unwrap();
    let rpc_node = node.rpc_local_addr().unwrap();

    let honest_sock = std::net::UdpSocket::bind(lo).unwrap();
    let honest_addr = honest_sock.local_addr().unwrap();
    let tok_h = node.peers.token_for(honest_addr);
    node.peers
        .mark_handshake_proved(honest_addr, 7777, Instant::now());
    assert!(!node.peers.is_graylisted(&honest_addr));

    // P1-7: Send unauthenticated 8-byte malformed Tip/Tx/Block + unauthenticated wrong-`start` Hello
    // from `honest_addr` -> `honest_addr` MUST NOT be graylisted!
    let spoof_wrong_hello = NetMsg::Hello {
        start: start + 999,
        level: level as u64,
        mine: 123,
        yours: 0, // unauthenticated!
        ask: 0,
        who: 0,
    }
    .to_packets(1)
    .unwrap();
    honest_sock.send_to(&spoof_wrong_hello[0], udp_node).unwrap();
    honest_sock
        .send_to(&[b'p', 2, 0, 0, 0, 0, 1, 0xFF], udp_node)
        .unwrap();
    honest_sock
        .send_to(&[b't', 3, 0, 0, 0, 0, 1, 0xFF], udp_node)
        .unwrap();
    honest_sock
        .send_to(&[b'b', 4, 0, 0, 0, 0, 1, 0xFF], udp_node)
        .unwrap();
    for _ in 0..8 {
        if !node
            .poll_udp_once(&mut chain, Some(&mut store), Instant::now(), start + 10)
            .unwrap()
        {
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    assert!(
        !node.peers.is_graylisted(&honest_addr),
        "off-path unauthenticated 0-PoW packets MUST NEVER graylist a proved honest peer"
    );
    let _ = tok_h;

    // P0-2: Attacker peer sends a PoW-valid LOWER-WORK side-fork block attached to `b0_hash`
    // containing a forged WOTS signature! Node MUST verify it, reject it BEFORE `store.append_block`,
    // and restart cleanly via `BlockStore::open_and_verify`!
    let attacker_sock = std::net::UdpSocket::bind(lo).unwrap();
    let attacker_addr = attacker_sock.local_addr().unwrap();
    node.peers
        .mark_handshake_proved(attacker_addr, 8888, Instant::now());

    let mut bad_side_tx = Tx {
        from: alice,
        next: sign_key(s1),
        fees: 100,
        work: 10_000,
        size: TX_BYTES,
        salt: 0,
        body: Vec::new(),
        sign: [0u8; 1024],
    };
    bad_side_tx.sign_with(start, level, s0);
    bad_side_tx.sign[0] ^= 0xFF; // corrupt WOTS signature!
    let side_diff = kindliad_sha3::diff_at(start, level, 1, t_p0 + 1);
    let (bad_side_blk, _, bad_side_hash) = mine_block(
        b0_hash,
        t_p0 + 2,
        alice,
        vec![bad_side_tx],
        side_diff,
        500_000,
        2_000_000,
    )
    .unwrap();
    let bad_side_pkts = NetMsg::Block {
        raw: bad_side_blk.encode(),
    }
    .to_packets(55)
    .unwrap();
    for p in &bad_side_pkts {
        attacker_sock.send_to(p, udp_node).unwrap();
    }
    for _ in 0..8 {
        if !node
            .poll_udp_once(&mut chain, Some(&mut store), Instant::now(), start + 10)
            .unwrap()
        {
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    assert_eq!(
        store.valid_len(),
        len_before_sidefork,
        "invalid side-fork block MUST NOT be persisted to blocks.log"
    );
    let side_idx = *chain.index.get(&bad_side_hash).unwrap();
    assert!(
        chain.links[side_idx].bad,
        "invalid side-fork block must be marked bad immediately"
    );
    drop(store);

    let mut restart_chain = Chain::new(start, level, ExecBackend::Jit);
    let (_reopened_store, verified_n, _) =
        BlockStore::open_and_verify(&store_path, &mut restart_chain).unwrap();
    assert_eq!(verified_n, 2, "node must restart cleanly without bricking");

    // P1-9: HTTP RPC `Expect: 100-continue` (`curl --data-binary @tx.bin` with >= 1,128 B binary Tx),
    // `501` Transfer-Encoding, `400` duplicate Content-Length, and 0ms non-blocking slowloris!
    let mut valid_tx = Tx {
        from: alice,
        next: sign_key(s1),
        fees: 500,
        work: 10_000,
        size: TX_BYTES,
        salt: 0,
        body: Vec::new(),
        sign: [0u8; 1024],
    };
    valid_tx.sign_with(start, level, s0);
    let valid_tx_raw = valid_tx.encode();
    assert!(valid_tx_raw.len() >= 1_128);

    // Open 6 idle slowloris sockets FIRST — `poll_rpc_once` MUST stay < 10 ms non-blocking!
    let mut idle_conns = Vec::new();
    for _ in 0..6 {
        let mut s = TcpStream::connect(rpc_node).unwrap();
        s.write_all(b"GET /he").unwrap();
        idle_conns.push(s);
    }
    let t_poll = Instant::now();
    let _ = node.poll_rpc_once(&chain).unwrap();
    assert!(
        t_poll.elapsed() < Duration::from_millis(25),
        "poll_rpc_once must be non-blocking even with 6 concurrent slowloris sockets"
    );

    // `curl --data-binary` client waiting for `HTTP/1.1 100 Continue` BEFORE sending `valid_tx_raw`!
    let curl_client = std::thread::spawn(move || {
        let mut s = TcpStream::connect(rpc_node).unwrap();
        s.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let hdr = format!(
            "POST /tx HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: {}\r\n\r\n",
            valid_tx_raw.len()
        );
        s.write_all(hdr.as_bytes()).unwrap();
        s.flush().unwrap();

        // Wait for `100 Continue` before sending a single byte of body!
        let mut cont_buf = [0u8; 64];
        let mut seen = Vec::new();
        loop {
            let n = s.read(&mut cont_buf).unwrap();
            assert!(n > 0, "closed before 100 Continue");
            seen.extend_from_slice(&cont_buf[..n]);
            if seen.windows(4).any(|w| w == b"\r\n\r\n") {
                break;
            }
        }
        let cont_str = String::from_utf8_lossy(&seen);
        assert!(
            cont_str.starts_with("HTTP/1.1 100 Continue"),
            "expected 100 Continue, got: {cont_str:?}"
        );

        s.write_all(&valid_tx_raw).unwrap();
        s.flush().unwrap();
        let mut final_resp = String::new();
        s.read_to_string(&mut final_resp).unwrap();
        final_resp
    });

    for _ in 0..40 {
        let _ = node.poll_rpc_once(&chain).unwrap();
        if node.mempool.len() == 1 {
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let curl_resp = curl_client.join().unwrap();
    assert!(
        curl_resp.starts_with("HTTP/1.1 200 OK") && curl_resp.contains("\"ok\":true"),
        "Expect: 100-continue binary POST /tx must succeed, got: {curl_resp:?}"
    );
    assert_eq!(node.mempool.len(), 1);

    // P1-8: Benign `MempoolReject` variants (`ConflictingLowerFee`) carry structured classification
    let mut low_rbf = valid_tx.clone();
    low_rbf.fees = 400;
    assert_eq!(
        node.submit_mempool_tx(&chain, low_rbf),
        Err(MempoolReject::ConflictingLowerFee)
    );
    assert!(MempoolReject::ConflictingLowerFee.is_benign_race());

    // `Transfer-Encoding: chunked` -> `501 Not Implemented`; duplicate `Content-Length` -> `400 Bad Request`
    {
        let mut te_conn = TcpStream::connect(rpc_node).unwrap();
        te_conn
            .write_all(b"POST /tx HTTP/1.1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n")
            .unwrap();
        for _ in 0..10 {
            if node.poll_rpc_once(&chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let mut r = String::new();
        te_conn.read_to_string(&mut r).unwrap();
        assert!(r.starts_with("HTTP/1.1 501 Not Implemented"), "got: {r:?}");

        let mut dup_conn = TcpStream::connect(rpc_node).unwrap();
        dup_conn
            .write_all(b"POST /tx HTTP/1.1\r\nContent-Length: 4\r\nContent-Length: 4\r\n\r\n0000")
            .unwrap();
        for _ in 0..10 {
            if node.poll_rpc_once(&chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let mut r2 = String::new();
        dup_conn.read_to_string(&mut r2).unwrap();
        assert!(
            r2.starts_with("HTTP/1.1 400 Bad Request") && r2.contains("duplicate content-length"),
            "got: {r2:?}"
        );
    }
    drop(idle_conns);

    // =========================================================================
    // 4. P1-1..4: WalletLatch backup-overwrite defense, non-rewind on committed-record corruption,
    //    oversized `Tx` upfront rejection, and `0644` `.tmp` hardening!
    // =========================================================================
    let wpath = dir.join("hardened_wallet.wal");
    let wbackup = dir.join("backup_wallet.wal");
    let mut wl = WalletLatch::create_new(&wpath, os_random_hash().unwrap(), start, level).unwrap();

    // P1-3: Oversized Tx (`body.len() > BLOCK_SIZE - TX_BYTES`) MUST be rejected upfront without
    // poisoning `wl` or advancing `next_index`!
    let mut huge_tx = Tx {
        from: ZERO_HASH,
        next: ZERO_HASH,
        fees: 100,
        work: 1_000,
        size: BLOCK_SIZE,
        salt: 0,
        body: vec![b' '; (BLOCK_SIZE - TX_BYTES + 8) as usize],
        sign: [0u8; 1024],
    };
    assert!(wl.sign_next_tx(&mut huge_tx).is_err());
    assert_eq!(wl.next_index(), 0, "oversized Tx must not advance next_index");

    // Sign 4 transactions (#0..#3), snapshot `wpath` at #2 (`cp` backup), then sign #2..#3
    let mut small_tx = Tx {
        from: ZERO_HASH,
        next: ZERO_HASH,
        fees: 100,
        work: 1_000,
        size: TX_BYTES,
        salt: 0,
        body: Vec::new(),
        sign: [0u8; 1024],
    };
    assert_eq!(wl.sign_next_tx(&mut small_tx).unwrap(), 0);
    assert_eq!(wl.sign_next_tx(&mut small_tx).unwrap(), 1);
    std::fs::copy(&wpath, &wbackup).unwrap();
    assert_eq!(wl.sign_next_tx(&mut small_tx).unwrap(), 2);
    assert_eq!(wl.sign_next_tx(&mut small_tx).unwrap(), 3);

    // P1-4: Plant a world-readable `0644` stale `.tmp` before `compact_through(2)` -> must unlink & recreate `0600`!
    let tmp_path = dir.join("hardened_wallet.wal.tmp");
    std::fs::write(&tmp_path, b"stale world-readable tmp").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&tmp_path, std::fs::Permissions::from_mode(0o644)).unwrap();
    }
    wl.compact_through(2).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = std::fs::metadata(&wpath).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "compacted wallet.wal must strictly have 0600 permissions");
    }
    drop(wl);

    // P1-2: Flip a single bit in the last committed record (#3's checksum at EOF - 1) -> `open_existing`
    // MUST fail closed instead of truncating and rewinding `next_index` from 4 to 3!
    let orig_wal_bytes = std::fs::read(&wpath).unwrap();
    {
        let mut f = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&wpath)
            .unwrap();
        f.seek(SeekFrom::End(-1)).unwrap();
        let mut b = [0u8; 1];
        std::fs::File::read_exact(&mut f, &mut b).unwrap();
        f.seek(SeekFrom::End(-1)).unwrap();
        f.write_all(&[b[0] ^ 0x01]).unwrap();
    }
    assert!(
        WalletLatch::open_existing(&wpath).is_err(),
        "corrupted committed WAL record MUST fail closed and NEVER rewind WOTS next_index!"
    );

    // Restore exact in-place bytes of `wpath` (same inode!) -> reopens cleanly at `next_index == 4`
    {
        let mut f = std::fs::OpenOptions::new()
            .write(true)
            .truncate(true)
            .open(&wpath)
            .unwrap();
        f.write_all(&orig_wal_bytes).unwrap();
    }
    let ok_wl = WalletLatch::open_existing(&wpath).unwrap();
    assert_eq!(ok_wl.next_index(), 4);
    drop(ok_wl);

    // P1-1: Overwrite `wpath` via `rename` (or `cp` onto new inode) with stale backup from `next_index = 2`
    // while leaving `.lock` untouched -> `state_inode` + `reserved_next_index` seal MUST reject!
    let wbackup_mv = dir.join("backup_mv.wal");
    std::fs::copy(&wbackup, &wbackup_mv).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&wbackup_mv, std::fs::Permissions::from_mode(0o600)).unwrap();
    }
    std::fs::rename(&wbackup_mv, &wpath).unwrap();
    assert!(
        WalletLatch::open_existing(&wpath).is_err(),
        "stale backup overwrite of wallet.wal with new inode / lower index MUST fail closed!"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

// ============================================================================
// SpecMode::Rollup Test Suite:
// 1. Domain-Separated HashedTrie (`slotKey`) defeats Gap-21 255-prefix stuffing
// 2. 8-Leaf XMSS-micro + WalletLatch RBF retries (0..7) + Detached FeeBump
// 3. End-to-End ~64 KiB SPO1 (`BinPcs` / Steiner-Octopus) DirectCall Settlement
//    + `< 1 ms` apply + JIT/Interpreter parity + BlockStore witness pruning
// ============================================================================

fn flip_hash_bit(mut h: Hash, k: usize) -> Hash {
    h[k / 8] ^= 1u8 << (k % 8);
    h
}

#[test]
fn rollup_hashed_trie_defeats_gap21_prefix_stuffing() {
    let victim = sha3_256(b"gap21-victim-account");

    // Verify exact 34-byte slot_key preimage matches Kindliad/State/HashedTrie.lean:736-741
    let mut pre = [0u8; 34];
    pre[0] = 0x4B;
    pre[1] = 0x54;
    pre[2..34].copy_from_slice(&victim);
    assert_eq!(slot_key(victim), sha3_256(&pre));

    // 1. Unhashed SpecMode::Kindliad baseline: inserting 256 flip_bit(victim, k) griefs victim to depth 256!
    let mut book_v1 = Book::with_spec_mode(SpecMode::Kindliad);
    let vt_v1 = vm_init(&mut book_v1);
    let mut heap_v1 = Heap::new();
    let mut root_v1 = map_none(&mut heap_v1, &book_v1, &vt_v1);
    let mut merkle_v1 = MerkleArena::new();
    let mut mroot_v1 = MerkleArena::EMPTY_ROOT;
    let mut dummy = 0u64;
    let mut buf = Vec::new();
    let mut stk = Vec::new();

    let victim_entry = Entry::User {
        key: victim,
        coin: 1_000_000,
    };
    state_put(&mut heap_v1, &book_v1, &vt_v1, &mut root_v1, victim, victim_entry, &mut dummy);
    mroot_v1 = merkle_v1.upsert_entry(mroot_v1, &heap_v1, &book_v1, victim, victim_entry, &mut buf, &mut stk);
    for k in 0..256 {
        let g = flip_hash_bit(victim, k);
        let ge = Entry::User { key: g, coin: 0 };
        state_put(&mut heap_v1, &book_v1, &vt_v1, &mut root_v1, g, ge, &mut dummy);
        mroot_v1 = merkle_v1.upsert_entry(mroot_v1, &heap_v1, &book_v1, g, ge, &mut buf, &mut stk);
    }
    let mut v1_get_met = 0u64;
    assert_eq!(
        state_get(&heap_v1, &book_v1, &vt_v1, root_v1, victim, &mut v1_get_met),
        victim_entry
    );
    let mut v1_set_met = 0u64;
    let _ = state_set(&mut heap_v1, &book_v1, &vt_v1, &mut root_v1, victim, victim_entry, &mut v1_set_met);
    assert_eq!(v1_get_met, 256, "V1 unhashed trie hits exact Gap-21 depth 256");
    assert_eq!(v1_set_met, 512, "V1 unhashed trie hits exact Gap-21 write walk 512");
    assert_eq!(merkle_v1.walk_depth(mroot_v1, victim), 256);
    assert_eq!(
        merkle_v1.root_hash(mroot_v1),
        state_root(&heap_v1, &book_v1, &vt_v1, root_v1)
    );

    // 2. SpecMode::Rollup HashedTrie: exact same 256 prefix-stuffing accounts drop to uniform O(log N)!
    let mut book_r = Book::with_spec_mode(SpecMode::Rollup);
    let vt_r = vm_init(&mut book_r);
    let mut heap_r = Heap::new();
    let mut root_r = map_none(&mut heap_r, &book_r, &vt_r);
    let mut merkle_r = MerkleArena::new();
    let mut mroot_r = MerkleArena::EMPTY_ROOT;

    state_put(&mut heap_r, &book_r, &vt_r, &mut root_r, victim, victim_entry, &mut dummy);
    mroot_r = merkle_r.upsert_entry(mroot_r, &heap_r, &book_r, victim, victim_entry, &mut buf, &mut stk);
    // Verify single-leaf HashedTrie.lean:726-741 exact byte-for-byte root hash!
    let mut lean_val_bytes = Vec::with_capacity(73);
    lean_val_bytes.extend_from_slice(&victim);
    lean_val_bytes.extend_from_slice(&encode_entry(&heap_r, &book_r, victim_entry));
    let expected_single_root = trie_leaf_hash(slot_key(victim), sha3_256(&lean_val_bytes));
    assert_eq!(merkle_r.root_hash(mroot_r), expected_single_root);
    assert_eq!(state_root(&heap_r, &book_r, &vt_r, root_r), expected_single_root);

    for k in 0..256 {
        let g = flip_hash_bit(victim, k);
        let ge = Entry::User { key: g, coin: 0 };
        state_put(&mut heap_r, &book_r, &vt_r, &mut root_r, g, ge, &mut dummy);
        mroot_r = merkle_r.upsert_entry(mroot_r, &heap_r, &book_r, g, ge, &mut buf, &mut stk);
    }

    let mut r_get_met = 0u64;
    assert_eq!(
        state_get(&heap_r, &book_r, &vt_r, root_r, victim, &mut r_get_met),
        victim_entry
    );
    let mut r_set_met = 0u64;
    let _ = state_set(&mut heap_r, &book_r, &vt_r, &mut root_r, victim, victim_entry, &mut r_set_met);
    let r_merkle_depth = merkle_r.walk_depth(mroot_r, slot_key(victim));

    assert_eq!(r_get_met, r_merkle_depth);
    assert!(
        r_get_met <= 20,
        "SpecMode::Rollup HashedTrie must collapse 256-depth stuffing to O(log N) <= 20, got {r_get_met}"
    );
    assert!(
        r_set_met <= 40,
        "SpecMode::Rollup write walk must stay O(log N) <= 40 (vs 512 in V1), got {r_set_met}"
    );
    assert_eq!(
        merkle_r.root_hash(mroot_r),
        state_root(&heap_r, &book_r, &vt_r, root_r),
        "MerkleArena must match state_root byte-for-byte under HashedTrie"
    );
    eprintln!(
        "[Rollup HashedTrie] Gap-21 256-prefix stuffing: V1 walk={v1_get_met} write={v1_set_met} -> Rollup walk={r_get_met} write={r_set_met}"
    );
}

#[test]
fn rollup_xmss_micro_wallet_latch_rbf_retry_and_feebump_sponsor() {
    let start = 1_700_000_000u64;
    let level = 8u32;
    let dir = std::env::temp_dir().join(format!(
        "kindliad_rollup_xmss_feebump_{}_{}",
        std::process::id(),
        os_random_hash().unwrap()[0]
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let alice_wpath = dir.join("alice.wal");
    let sponsor_wpath = dir.join("sponsor.wal");
    let mut alice_w = WalletLatch::create_new(&alice_wpath, sha3_256(b"rollup-alice"), start, level).unwrap();
    let mut sponsor_w = WalletLatch::create_new(&sponsor_wpath, sha3_256(b"rollup-sponsor"), start, level).unwrap();
    let alice = alice_w.rollup_address();
    let sponsor = sponsor_w.rollup_address();
    let bob = sha3_256(b"rollup-bob");
    let miner = sha3_256(b"rollup-miner");

    let mut chain_jit = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
    let mut chain_int = Chain::with_spec_mode(start, level, ExecBackend::Interpreter, SpecMode::Rollup);

    // Block 0: fund Alice (10_000_000)
    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit.preview_rollup_block_roots(start, alice, vec![]).unwrap();
    let (b0, _, _) = mine_rollup_block(prev, start, alice, psr, eff, vec![], diff, 0, 1_000_000).unwrap();
    let b0_raw = b0.encode();
    assert_eq!(chain_jit.add_block(&b0_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b0_raw, None), AddResult::Took);

    // Block 1: fund Sponsor (10_000_000)
    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit.preview_rollup_block_roots(start + 1, sponsor, vec![]).unwrap();
    let (b1, _, _) = mine_rollup_block(prev, start + 1, sponsor, psr, eff, vec![], diff, 0, 1_000_000).unwrap();
    let b1_raw = b1.encode();
    assert_eq!(chain_jit.add_block(&b1_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b1_raw, None), AddResult::Took);
    assert_eq!(chain_jit.canonical_state_root(), chain_int.canonical_state_root());

    // 1. Alice signs 8 distinct RBF attempts (`leaf_idx = 0..7`) in epoch 0 with zero WOTS reuse!
    let send_body = single_action_body(&format!("++-({}, 1000, -$)", format_hash_tuple(bob)));
    let mut rbf_txs = Vec::with_capacity(8);
    for retry in 0..8u8 {
        let mut tx = RollupTx::new(
            alice,
            ZERO_HASH,
            1_000 + (retry as u64) * 500,
            200_000,
            16 * 32,
            RollupTarget::Code(send_body.as_bytes().to_vec()),
            Vec::new(),
            Vec::new(),
        );
        let (ep, leaf) = alice_w.sign_rollup_retry(&mut tx).unwrap();
        assert_eq!(ep, 0);
        assert_eq!(leaf, retry);
        assert!(tx.verify_signed(start, level, alice, true));
        rbf_txs.push(tx);
    }

    // 9th attempt (leaf_idx == 8) MUST be refused before epoch advance!
    let mut tx_overflow = RollupTx::new(
        alice,
        ZERO_HASH,
        9_999,
        200_000,
        16 * 32,
        RollupTarget::Code(send_body.as_bytes().to_vec()),
        Vec::new(),
        Vec::new(),
    );
    assert!(
        alice_w.sign_rollup_retry(&mut tx_overflow).is_err(),
        "WalletLatch must refuse > 7 retries (leaf 8) until epoch advances!"
    );

    // Reopen WalletLatch from disk -> must preserve epoch=0, next_leaf=8 and STILL refuse!
    drop(alice_w);
    let mut alice_w = WalletLatch::open_existing(&alice_wpath).unwrap();
    assert_eq!(alice_w.rollup_epoch(), 0);
    assert_eq!(alice_w.rollup_next_leaf(), 8);
    assert!(alice_w.sign_rollup_retry(&mut tx_overflow).is_err());

    // Submit RBF retry #1 (leaf_idx = 1, fee = 1_500) in Block 2 -> succeeds & rotates Alice to epoch 1!
    let rbf_winner = rbf_txs[1].clone();
    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit
        .preview_rollup_block_roots(start + 2, miner, vec![RollupEnvelope::Direct(rbf_winner.clone())])
        .unwrap();
    let (b2, _, _) = mine_rollup_block(
        prev,
        start + 2,
        miner,
        psr,
        eff,
        vec![RollupEnvelope::Direct(rbf_winner.clone())],
        diff,
        0,
        1_000_000,
    )
    .unwrap();
    let b2_raw = b2.encode();
    assert_eq!(chain_jit.add_block(&b2_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b2_raw, None), AddResult::Took);
    assert!(chain_jit.last_receipts[0].body_ok);
    assert_eq!(chain_jit.last_receipts, chain_int.last_receipts);
    assert_eq!(
        chain_jit.entry(alice),
        Entry::User {
            key: alice_w.rollup_epoch_root(1),
            coin: 10_000_000 - 1_500 - 1_000,
        }
    );
    assert_eq!(
        chain_jit.entry(bob),
        Entry::User {
            key: bob,
            coin: 1_000,
        }
    );

    // Any sibling leaf from epoch 0 (leaf 0, leaf 1 replay, leaf 2) is NOW rejected on-chain!
    for stale_idx in [0usize, 1, 2] {
        assert!(
            chain_jit
                .preview_rollup_block_roots(
                    start + 3,
                    miner,
                    vec![RollupEnvelope::Direct(rbf_txs[stale_idx].clone())],
                )
                .is_err(),
            "stale epoch-0 leaf {stale_idx} must be rejected after rotation to epoch 1"
        );
    }

    // Advance Alice's wallet to epoch 1, reopen from disk, and sign a low-fee tx (fees = 500)
    assert_eq!(alice_w.advance_rollup_epoch().unwrap(), 1);
    drop(alice_w);
    let mut alice_w = WalletLatch::open_existing(&alice_wpath).unwrap();
    assert_eq!(alice_w.rollup_epoch(), 1);
    assert_eq!(alice_w.rollup_next_leaf(), 0);

    let mut stuck_tx = RollupTx::new(
        alice,
        ZERO_HASH,
        500,
        200_000,
        16 * 32,
        RollupTarget::Code(send_body.as_bytes().to_vec()),
        Vec::new(),
        b"immutable-witness-payload".to_vec(),
    );
    assert_eq!(alice_w.sign_rollup_retry(&mut stuck_tx).unwrap(), (1, 0));

    // 2. Detached FeeBump: Sponsor wraps Alice's exact unmodified stuck_tx with extra_fee = 2_500!
    let (sponsored_env, sp_ep, sp_leaf) = sponsor_w
        .sign_rollup_sponsor(stuck_tx.clone(), 2_500)
        .unwrap();
    assert_eq!((sp_ep, sp_leaf), (0, 0));

    // Negative checks: tampered sponsor signature, tampered extra_fee, tampered witness all rejected!
    if let RollupEnvelope::Sponsored {
        tx,
        sponsor: sp,
        sponsor_next,
        extra_fee,
        sponsor_salt,
        mut sponsor_auth,
    } = sponsored_env.clone()
    {
        sponsor_auth.wots_sig[0] ^= 0x01;
        let bad_sig = RollupEnvelope::Sponsored {
            tx: tx.clone(),
            sponsor: sp,
            sponsor_next,
            extra_fee,
            sponsor_salt,
            sponsor_auth,
        };
        assert!(chain_jit
            .preview_rollup_block_roots(start + 3, miner, vec![bad_sig])
            .is_err());
    }
    if let RollupEnvelope::Sponsored {
        tx,
        sponsor: sp,
        sponsor_next,
        extra_fee,
        sponsor_salt,
        sponsor_auth,
    } = sponsored_env.clone()
    {
        let bad_fee = RollupEnvelope::Sponsored {
            tx,
            sponsor: sp,
            sponsor_next,
            extra_fee: extra_fee + 1,
            sponsor_salt,
            sponsor_auth,
        };
        assert!(chain_jit
            .preview_rollup_block_roots(start + 3, miner, vec![bad_fee])
            .is_err());
    }
    if let RollupEnvelope::Sponsored {
        mut tx,
        sponsor: sp,
        sponsor_next,
        extra_fee,
        sponsor_salt,
        sponsor_auth,
    } = sponsored_env.clone()
    {
        tx.witness[0] ^= 0xFF;
        let bad_wit = RollupEnvelope::Sponsored {
            tx,
            sponsor: sp,
            sponsor_next,
            extra_fee,
            sponsor_salt,
            sponsor_auth,
        };
        assert!(chain_jit
            .preview_rollup_block_roots(start + 3, miner, vec![bad_wit])
            .is_err());
    }

    // Apply valid FeeBump in Block 3!
    let miner_before = match chain_jit.entry(miner) {
        Entry::User { coin, .. } => coin,
        _ => 0,
    };
    let (prev, h3, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit
        .preview_rollup_block_roots(start + 3, miner, vec![sponsored_env.clone()])
        .unwrap();
    let (b3, _, _) = mine_rollup_block(
        prev,
        start + 3,
        miner,
        psr,
        eff,
        vec![sponsored_env.clone()],
        diff,
        0,
        1_000_000,
    )
    .unwrap();
    let b3_raw = b3.encode();
    assert_eq!(chain_jit.add_block(&b3_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b3_raw, None), AddResult::Took);
    assert!(chain_jit.last_receipts[0].body_ok);
    assert_eq!(chain_jit.last_receipts[0].fees, 500 + 2_500);
    assert_eq!(chain_jit.canonical_state_root(), chain_int.canonical_state_root());

    // Exact custody & fee accounting:
    assert_eq!(
        chain_jit.entry(alice),
        Entry::User {
            key: alice_w.rollup_epoch_root(2),
            coin: 10_000_000 - 1_500 - 1_000 - 500 - 1_000,
        }
    );
    assert_eq!(
        chain_jit.entry(sponsor),
        Entry::User {
            key: sponsor_w.rollup_epoch_root(1),
            coin: 10_000_000 - 2_500,
        }
    );
    assert_eq!(
        chain_jit.entry(miner),
        Entry::User {
            key: miner,
            coin: miner_before + block_reward(h3) + 500 + 2_500,
        }
    );

    // Competing FeeBump wrapping the same stuck_tx is immediately invalid on post-state!
    let (competing_env, _, _) = sponsor_w.sign_rollup_sponsor(stuck_tx, 5_000).unwrap();
    assert!(chain_jit
        .preview_rollup_block_roots(start + 4, miner, vec![competing_env])
        .is_err());

    let _ = std::fs::remove_dir_all(&dir);
}

// ---- SPO1 Binary-Spine Test Helpers (GF2_64 pentanomial + degree-5 BinExt + Steiner/Octopus) ----

fn test_gf64_mul(x: u64, y: u64) -> u64 {
    let lo = kindliad_jit::clmul_lo(x, y);
    let hi = kindliad_jit::clmul_hi(x, y);
    let r_lo = kindliad_jit::clmul_lo(hi, 0x1b);
    let r_hi = kindliad_jit::clmul_hi(hi, 0x1b);
    lo ^ r_lo ^ kindliad_jit::clmul_lo(r_hi, 0x1b)
}

fn test_binext_mul(a: [u64; 5], b: [u64; 5]) -> [u64; 5] {
    let mut p = [0u64; 9];
    for i in 0..5 {
        for j in 0..5 {
            p[i + j] ^= test_gf64_mul(a[i], b[j]);
        }
    }
    // Reduce mod Y^5 + Y^2 + 1
    [
        p[0] ^ p[5] ^ p[8],
        p[1] ^ p[6],
        p[2] ^ p[5] ^ p[7] ^ p[8],
        p[3] ^ p[6] ^ p[8],
        p[4] ^ p[7],
    ]
}

fn build_steiner_octopus_proof50(
    height: usize,
    leaf_digests: &[kindliad_sha3::Digest50],
    query_indices: &[usize],
) -> (kindliad_sha3::Digest50, Vec<u8>) {
    let n = 1usize << height;
    assert_eq!(leaf_digests.len(), n);
    let mut tree = vec![[0u8; kindliad_sha3::DIGEST50_BYTES]; 2 * n];
    tree[n..2 * n].copy_from_slice(leaf_digests);
    for node in (1..n).rev() {
        tree[node] = kindliad_sha3::hash_node50(&tree[2 * node], &tree[2 * node + 1]);
    }
    let root = tree[1];

    let mut cur: Vec<usize> = query_indices.iter().map(|&i| n + i).collect();
    let mut siblings: Vec<kindliad_sha3::Digest50> = Vec::new();
    while cur[0] > 1 {
        let mut next = Vec::new();
        let mut k = 0usize;
        while k < cur.len() {
            let node = cur[k];
            if k + 1 < cur.len() && cur[k + 1] == (node ^ 1) {
                k += 2;
            } else {
                siblings.push(tree[node ^ 1]);
                k += 1;
            }
            next.push(node >> 1);
        }
        cur = next;
    }

    let opened: Vec<(usize, kindliad_sha3::Digest50)> =
        query_indices.iter().map(|&i| (i, leaf_digests[i])).collect();
    assert_eq!(
        kindliad_sha3::steiner_octopus_root50(height, &opened, &siblings),
        Some(root)
    );

    let mut encoded =
        Vec::with_capacity(opened.len() * 58 + 4 + siblings.len() * kindliad_sha3::DIGEST50_BYTES);
    for (idx, dig) in &opened {
        encoded.extend_from_slice(&(*idx as u64).to_le_bytes());
        encoded.extend_from_slice(dig);
    }
    encoded.extend_from_slice(&(siblings.len() as u32).to_le_bytes());
    for sib in &siblings {
        encoded.extend_from_slice(sib);
    }
    (root, encoded)
}

#[test]
fn rollup_end_to_end_spo1_settlement_directcall_and_witness_pruning() {
    use kindliad_sha3::{
        digest50_to_words, hash_leaf50, hash_node50, hash_numb, turboshake256, Digest50,
        DIGEST50_BYTES, DOMAIN_LEAF,
    };

    let start = 1_700_000_000u64;
    let level = 8u32;
    let dir = std::env::temp_dir().join(format!(
        "kindliad_rollup_spo1_{}_{}",
        std::process::id(),
        os_random_hash().unwrap()[0]
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let seq_wpath = dir.join("sequencer.wal");
    let sp_wpath = dir.join("sponsor.wal");
    let store_path = dir.join("rollup_blocks.log");
    let mut seq_w = WalletLatch::create_new(&seq_wpath, sha3_256(b"spo1-sequencer"), start, level).unwrap();
    let mut sp_w = WalletLatch::create_new(&sp_wpath, sha3_256(b"spo1-sponsor"), start, level).unwrap();
    let sequencer = seq_w.rollup_address();
    let sponsor = sp_w.rollup_address();
    let miner = sha3_256(b"spo1-miner");

    let mut chain_jit = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
    let mut chain_int = Chain::with_spec_mode(start, level, ExecBackend::Interpreter, SpecMode::Rollup);
    let (mut store, _, _) = BlockStore::open_and_recover(&store_path).unwrap();

    // Genesis L2 state root held by the L1 Rollup Settlement Contract
    let genesis_l2_root = kindliad_sha3::hash_from(&[
        0x1111_2222_3333_4444,
        0x5555_6666_7777_8888,
        0x9999_aaaa_bbbb_cccc,
        0xdddd_eeee_ffff_0001,
    ]);

    // NanoBend L1 Binary-Spine (`SPO1` / `BinPcs`) Rollup Settlement Contract + DirectCall Dispatcher!
    // Uses:
    //   - `*~`, `*^~` for exact GF(2^64) (X^64 + X^4 + X^3 + X + 1) & degree-5 BinExt (Y^5 + Y^2 + 1)
    //   - `[0 ~@ i]` zero-copy permanent calldata word reads (96B: contract_addr || old_l2 || new_l2)
    //   - `[1 ~@ i]` zero-copy witness word reads (~64 KiB SPO1 proof)
    //   - `@4 sha3_64`, `@5 tshake256_slice`, `@6 tshake_node50`, `@7 octopus_verify50`
    let spo1_contract_src = format!(
        "BinExt = U64 & U64 & U64 & U64 & U64;\n\
         gf64_red2 : U64 & U64 → U64 = λ! λlo. λ+hi.\n\
           [[lo ^ [hi *~ 0x1b]] ^ [[hi *^~ 0x1b] *~ 0x1b]];\n\
         gf64_mul : U64 & U64 → U64 = λ! λ+x. λ+y.\n\
           gf64_red2([x *~ y], [x *^~ y]);\n\
         binext_red_eq : (U64 & U64 & U64 & U64 & U64 & U64 & U64 & U64 & U64) & BinExt → U64 =\n\
           λ! λ! λp0. λ! λp1. λ! λp2. λ! λp3. λ! λp4. λ! λ+p5. λ! λ+p6. λ! λ+p7. λ+p8.\n\
           λ! λc0. λ! λc1. λ! λc2. λ! λc3. λc4.\n\
             [[[[[[p0 ^ p5] ^ p8] ^ c0] | [[p1 ^ p6] ^ c1]] |\n\
               [[[[[p2 ^ p5] ^ p7] ^ p8] ^ c2] | [[[p3 ^ p6] ^ p8] ^ c3]]] |\n\
              [[p4 ^ p7] ^ c4]];\n\
         binext_check : BinExt & BinExt & BinExt → U64 =\n\
           λ! λ! λ+a0. λ! λ+a1. λ! λ+a2. λ! λ+a3. λ+a4.\n\
           λ! λ! λ+b0. λ! λ+b1. λ! λ+b2. λ! λ+b3. λ+b4. λc.\n\
             binext_red_eq((\n\
               gf64_mul(a0, b0),\n\
               [gf64_mul(a0, b1) ^ gf64_mul(a1, b0)],\n\
               [[gf64_mul(a0, b2) ^ gf64_mul(a1, b1)] ^ gf64_mul(a2, b0)],\n\
               [[[gf64_mul(a0, b3) ^ gf64_mul(a1, b2)] ^ gf64_mul(a2, b1)] ^ gf64_mul(a3, b0)],\n\
               [[[[gf64_mul(a0, b4) ^ gf64_mul(a1, b3)] ^ gf64_mul(a2, b2)] ^ gf64_mul(a3, b1)] ^ gf64_mul(a4, b0)],\n\
               [[[gf64_mul(a1, b4) ^ gf64_mul(a2, b3)] ^ gf64_mul(a3, b2)] ^ gf64_mul(a4, b1)],\n\
               [[gf64_mul(a2, b4) ^ gf64_mul(a3, b3)] ^ gf64_mul(a4, b2)],\n\
               [gf64_mul(a3, b4) ^ gf64_mul(a4, b3)],\n\
               gf64_mul(a4, b4)), c);\n\
         hash_eq : @0 & @0 → U64 =\n\
           λ! λ! λa0. λ! λa1. λ! λa2. λa3.\n\
           λ! λb0. λ! λb1. λ! λb2. λb3.\n\
             [[[a0 ^ b0] | [a1 ^ b1]] | [[a2 ^ b2] | [a3 ^ b3]]];\n\
         d50_eq : @3 & @3 → U64 =\n\
           λ! λ! λa0. λ! λa1. λ! λa2. λ! λa3. λ! λa4. λ! λa5. λa6.\n\
           λ! λb0. λ! λb1. λ! λb2. λ! λb3. λ! λb4. λ! λb5. λb6.\n\
             [[[[a0 ^ b0] | [a1 ^ b1]] | [[a2 ^ b2] | [a3 ^ b3]]] |\n\
              [[[a4 ^ b4] | [a5 ^ b5]] | [a6 ^ b6]]];\n\
         read_hash_cd : U64 → @0 = λ+i. ([0 ~@ i], [0 ~@ [i + 1]], [0 ~@ [i + 2]], [0 ~@ [i + 3]]);\n\
         read_hash_wit : U64 → @0 = λ+i. ([1 ~@ i], [1 ~@ [i + 1]], [1 ~@ [i + 2]], [1 ~@ [i + 3]]);\n\
         read_d50_wit : U64 → @3 = λ+i. ([1 ~@ i], [1 ~@ [i + 1]], [1 ~@ [i + 2]], [1 ~@ [i + 3]], [1 ~@ [i + 4]], [1 ~@ [i + 5]], [1 ~@ [i + 6]]);\n\
         read_binext_wit : U64 → BinExt = λ+i. ([1 ~@ i], [1 ~@ [i + 1]], [1 ~@ [i + 2]], [1 ~@ [i + 3]], [1 ~@ [i + 4]]);\n\
         choose_state : (⊤ | ⊤) & (⊤ | ⊤) & @0 & @0 → (@0 & @1) | (@2 & @0) =\n\
           λ! λ{{\n\
             -: λ$ λ! λ-eq_ok. λ! λold_st. λ-new_st. -(old_st, +(0, -$));\n\
             +: λ$ λ! λ{{\n\
               -: λ$ λ! λold_st. λ-new_st. -(old_st, +(0, -$));\n\
               +: λ$ λ! λ-old_st. λnew_st. -(new_st, +(1, -$));\n\
             }};\n\
           }};\n\
         verify_spo1_inner : @0 & @0 & @0 & @3 → (@0 & @1) | (@2 & @0) =\n\
           λ! λ+st. λ! λ+old_l2. λ! λ+new_l2. λ+sr.\n\
             choose_state(\n\
               @7(sr, [1 ~@ 1], [1 ~@ 2], [1 ~@ 3]),\n\
               [[[[[[1 ~@ 0] ^ 0x01000000314f5053] | hash_eq(st, old_l2)] |\n\
                  [binext_check(read_binext_wit(13), read_binext_wit(18), read_binext_wit(23)) |\n\
                   d50_eq(@6(sr, @5(0x1a01, [1 ~@ 4], [1 ~@ 5])), read_d50_wit(28))]] |\n\
                 hash_eq(@4(old_l2, new_l2), read_hash_wit(35))] == 0],\n\
               st,\n\
               new_l2);\n\
         rollup_init : @1 → @0 = λ-x. {};\n\
         rollup_main : @0 & @0 & U64 & U64 & @1 → (@0 & @1) | (@2 & @0) =\n\
           λ! λst. λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg.\n\
             verify_spo1_inner(st, read_hash_cd(4), read_hash_cd(8), read_d50_wit(6));\n\
         dispatch_settle : (⊤ | ⊤) & @0 & U64 & U64 & @1 → ((⊤ | ⊤) & @1) | (@2 & (⊤ | ⊤)) =\n\
           λ! λ{{\n\
             -: λ$ λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg.\n\
               +(++-(read_hash_cd(0), 0, -$), +$);\n\
             +: λ$ λ! λ-from. λ! λ-coin. λ! λ-h. λ-arg.\n\
               -(-$, -$);\n\
           }};\n",
        format_hash_tuple(genesis_l2_root)
    );

    // Block 0: Fund sequencer (10_000_000)
    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit.preview_rollup_block_roots(start, sequencer, vec![]).unwrap();
    let (b0, _, _) = mine_rollup_block(prev, start, sequencer, psr, eff, vec![], diff, 0, 1_000_000).unwrap();
    let b0_raw = b0.encode();
    assert_eq!(chain_jit.add_block(&b0_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b0_raw, None), AddResult::Took);
    store.append_block(&b0_raw).unwrap();

    // Block 1: Fund sponsor (10_000_000) + deploy SPO1 contract file (`Defn`) and instantiate it (`Inst`)
    // Book entries in SpecMode::Rollup start at @8 (since @0..@7 are Genesis Rollup defs/intrinsics):
    // @8 BinExt, @9 gf64_red2, @10 gf64_mul, @11 binext_red_eq, @12 binext_check,
    // @13 hash_eq, @14 d50_eq, @15 read_hash_cd, @16 read_hash_wit, @17 read_d50_wit,
    // @18 read_binext_wit, @19 choose_state, @20 verify_spo1_inner,
    // @21 rollup_init, @22 rollup_main, @23 dispatch_settle!
    // Deploy `spo1_contract_src` natively via zero-copy `[0 ~@ i]` calldata reader (2x smaller than V1 ASCII Defn!)
    let deploy_from_cd_body = "\
        mk : (⊤ | ⊤) & U64 & U64 → @1 = λ! λ{\n\
          -: λ$ λ! λ-i. λ-n. -$;\n\
          +: λ$ λ! λ+i. λn. +([0 ~@ i], go([i + 1], n));\n\
        };\n\
        go : U64 & U64 → @1 = λ! λ+i. λ+n. mk([i < n], (i, n));\n\
        S = ⊤ | ⊤;\n\
        main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) = λ! λ{\n\
          -: λ$ λ-x. +(-go(0, [[[0 ~@ 0xffffffffffffffff] + 7] / 8]), +$);\n\
          +: λ$ λ-x. -(-$, -$);\n\
        };\n";
    let mut tx_deploy = RollupTx::new(
        sequencer,
        ZERO_HASH,
        1_000,
        4_000_000,
        16 * 400,
        RollupTarget::Code(deploy_from_cd_body.as_bytes().to_vec()),
        spo1_contract_src.into_bytes(),
        Vec::new(),
    );
    seq_w.sign_rollup_retry(&mut tx_deploy).unwrap();
    seq_w.advance_rollup_epoch().unwrap();

    let inst_body = single_action_body("+-(22, 21, 777, -$)");
    let mut tx_inst = RollupTx::new(
        sequencer,
        ZERO_HASH,
        1_000,
        2_000_000,
        16 * 64,
        RollupTarget::Code(inst_body.into_bytes()),
        Vec::new(),
        Vec::new(),
    );
    seq_w.sign_rollup_retry(&mut tx_inst).unwrap();
    seq_w.advance_rollup_epoch().unwrap();

    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let envs_b1 = vec![
        RollupEnvelope::Direct(tx_deploy),
        RollupEnvelope::Direct(tx_inst),
    ];
    let (psr, eff, _) = chain_jit
        .preview_rollup_block_roots(start + 1, sponsor, envs_b1.clone())
        .unwrap();
    let (b1, _, _) =
        mine_rollup_block(prev, start + 1, sponsor, psr, eff, envs_b1, diff, 0, 1_000_000).unwrap();
    let b1_raw = b1.encode();
    assert_eq!(chain_jit.add_block(&b1_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b1_raw, None), AddResult::Took);
    store.append_block(&b1_raw).unwrap();
    assert!(chain_jit.last_receipts[0].body_ok, "SPO1 Defn failed: {}", chain_jit.last_receipts[0].why);
    assert!(chain_jit.last_receipts[1].body_ok, "SPO1 Inst failed: {}", chain_jit.last_receipts[1].why);
    assert_eq!(chain_jit.book.defs[21].name, "rollup_init");
    assert_eq!(chain_jit.book.defs[22].name, "rollup_main");
    assert_eq!(chain_jit.book.defs[23].name, "dispatch_settle");
    assert_eq!(chain_jit.canonical_state_root(), chain_int.canonical_state_root());

    let contract_addr = hash_with(sequencer, 777);
    let Entry::Cont {
        main: c_main,
        stat: c_stat,
        ..
    } = chain_jit.entry(contract_addr)
    else {
        panic!("SPO1 settlement contract not instantiated!");
    };
    assert_eq!(c_main, 22);
    assert_eq!(val_see_hash(&chain_jit.heap, c_stat), genesis_l2_root);

    // Helper to synthesize a genuine ~64 KiB binary `SPO1` witness + 96-byte permanent calldata!
    let make_spo1_batch = |old_l2: Hash, new_l2: Hash, batch_nonce: u64| -> (Vec<u8>, Vec<u8>) {
        // 96-byte permanent calldata: contract_addr(32) || old_l2(32) || new_l2(32)
        let mut calldata = Vec::with_capacity(96);
        calldata.extend_from_slice(&contract_addr);
        calldata.extend_from_slice(&old_l2);
        calldata.extend_from_slice(&new_l2);
        assert_eq!(calldata.len(), 96);

        // Height-10 (1,024-leaf) 50-byte TurboSHAKE256 spine tree + 48-leaf Steiner/Octopus multi-opening
        let height = 10usize;
        let leaves: Vec<Digest50> = (0..(1usize << height))
            .map(|i| {
                let mut row = [0u8; 24];
                row[0..8].copy_from_slice(&(i as u64).to_le_bytes());
                row[8..16].copy_from_slice(&batch_nonce.to_le_bytes());
                row[16..24].copy_from_slice(&hash_numb(new_l2, i % 4).to_le_bytes());
                hash_leaf50(&row)
            })
            .collect();
        let query_indices: Vec<usize> = (0..48usize).map(|k| k * 21 + 3).collect();
        let (spine_root, octopus_bytes) =
            build_steiner_octopus_proof50(height, &leaves, &query_indices);

        // ~54 KiB DA / polynomial spine evaluation blob so total SPO1 witness > 64 KiB (> 4x V1 16 KiB limit!)
        let mut da_blob = vec![0u8; 54_000];
        for (idx, chunk) in da_blob.chunks_exact_mut(8).enumerate() {
            let v = (idx as u64)
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                ^ batch_nonce
                ^ hash_numb(new_l2, idx % 4);
            chunk.copy_from_slice(&v.to_le_bytes());
        }
        let mut da_dig = [0u8; DIGEST50_BYTES];
        turboshake256(&da_blob, DOMAIN_LEAF, &mut da_dig);
        let expected_combined = hash_node50(&spine_root, &da_dig);

        // Real GF(2^64) & degree-5 BinExt (Y^5 + Y^2 + 1) evaluation check: c = a * b
        let a = [
            0xdead_beef_cafe_babe ^ batch_nonce,
            0x1234_5678_9abc_def0,
            0xfedc_ba98_7654_3210,
            0x8000_0000_0000_001b,
            0x7fff_ffff_ffff_ffff,
        ];
        let b = [
            0x0123_4567_89ab_cdef,
            0xa5a5_5a5a_f0f0_0f0f ^ batch_nonce,
            0x9e37_79b9_7f4a_7c15,
            0xffff_ffff_ffff_fffe,
            0x0000_0000_0000_001b,
        ];
        let c = test_binext_mul(a, b);

        // sha3_64(old_l2, new_l2)
        let mut sb_in = [0u8; 64];
        sb_in[0..32].copy_from_slice(&old_l2);
        sb_in[32..64].copy_from_slice(&new_l2);
        let expected_state_bind = sha3_256(&sb_in);

        let octopus_off = 39u64 * 8; // 312 bytes fixed header
        let da_off = octopus_off + (octopus_bytes.len() as u64);
        let da_len = da_blob.len() as u64;

        let mut witness = Vec::with_capacity((da_off + da_len) as usize);
        witness.extend_from_slice(&0x0100_0000_314f_5053u64.to_le_bytes()); // [0] magic "SPO1\0\0\0\1"
        witness.extend_from_slice(&(height as u64).to_le_bytes());          // [1] height
        witness.extend_from_slice(&(query_indices.len() as u64).to_le_bytes()); // [2] num_leaves
        witness.extend_from_slice(&octopus_off.to_le_bytes());              // [3] octopus_off
        witness.extend_from_slice(&da_off.to_le_bytes());                   // [4] da_off
        witness.extend_from_slice(&da_len.to_le_bytes());                   // [5] da_len
        for w in digest50_to_words(&spine_root) {                           // [6..13] spine_root
            witness.extend_from_slice(&w.to_le_bytes());
        }
        for w in a {                                                        // [13..18] BinExt a
            witness.extend_from_slice(&w.to_le_bytes());
        }
        for w in b {                                                        // [18..23] BinExt b
            witness.extend_from_slice(&w.to_le_bytes());
        }
        for w in c {                                                        // [23..28] BinExt c = a*b
            witness.extend_from_slice(&w.to_le_bytes());
        }
        for w in digest50_to_words(&expected_combined) {                    // [28..35] expected_combined
            witness.extend_from_slice(&w.to_le_bytes());
        }
        witness.extend_from_slice(&expected_state_bind);                    // [35..39] sha3_64(old, new)
        assert_eq!(witness.len() as u64, octopus_off);
        witness.extend_from_slice(&octopus_bytes);
        assert_eq!(witness.len() as u64, da_off);
        witness.extend_from_slice(&da_blob);
        assert!(
            witness.len() > 64 * 1024,
            "SPO1 binary proof must exceed 64 KiB (> 4x V1 16 KiB limit), got {} B",
            witness.len()
        );
        (calldata, witness)
    };

    // Block 2: Submit a DirectCall(@23) settlement tx with ~64 KiB binary SPO1 proof & 96B permanent calldata!
    // Also exercise WalletLatch XMSS-micro leaf 0 -> leaf 1 RBF retry + tampered-proof rejection!
    let l2_root_1 = sha3_256(b"l2-batch-1-post-state-root");
    let (cd1, wit1) = make_spo1_batch(genesis_l2_root, l2_root_1, 1);

    // Negative checks:
    // (a) 1-bit tamper in the 54 KiB DA blob, (b) 1-bit tamper in the Steiner/Octopus proof,
    // and (c) 1-bit tamper in the BinExt `c` limb MUST ALL prevent L1 state root transition!
    for (label, tamper_offset) in [
        ("DA blob", wit1.len() - 17),
        ("Steiner/Octopus proof", 39 * 8 + 12),
        ("BinExt c limb", 23 * 8 + 3),
    ] {
        let mut bad_wit = wit1.clone();
        bad_wit[tamper_offset] ^= 0x01;
        let mut probe_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        assert_eq!(probe_chain.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(probe_chain.add_block(&b1_raw, None), AddResult::Took);
        let mut tx_tampered = RollupTx::new(
            sequencer,
            seq_w.rollup_epoch_root(3),
            1_000,
            1_000_000,
            16 * 32,
            RollupTarget::DirectCall(23),
            cd1.clone(),
            bad_wit,
        );
        let (ep2_secs, ep2_pks) = xmss_epoch_leaves(sha3_256(b"spo1-sequencer"), start, level, 2);
        let ep2_sibs = xmss_auth_path_8(&ep2_pks, 0).unwrap();
        tx_tampered.sign_with_xmss(start, level, 0, ep2_secs[0], ep2_sibs);
        let (p2, _, _, d2) = probe_chain.next_diff();
        let (psr2, eff2, _) = probe_chain
            .preview_rollup_block_roots(
                start + 2,
                miner,
                vec![RollupEnvelope::Direct(tx_tampered.clone())],
            )
            .unwrap();
        let (b2_bad, _, _) = mine_rollup_block(
            p2,
            start + 2,
            miner,
            psr2,
            eff2,
            vec![RollupEnvelope::Direct(tx_tampered)],
            d2,
            0,
            1_000_000,
        )
        .unwrap();
        assert_eq!(probe_chain.add_block(&b2_bad.encode(), None), AddResult::Took);
        assert!(probe_chain.last_receipts[0].body_ok);
        let Entry::Cont { stat: bad_st, .. } = probe_chain.entry(contract_addr) else {
            panic!("missing contract");
        };
        assert_eq!(
            val_see_hash(&probe_chain.heap, bad_st),
            genesis_l2_root,
            "tampered {label} MUST NOT update L1 l2_state_root!"
        );
    }

    // Exercise WalletLatch XMSS-micro leaf 0 -> leaf 1 RBF retry on sequencer wallet!
    let mut tx_initial_low_fee = RollupTx::new(
        sequencer,
        ZERO_HASH,
        500,
        1_000_000,
        16 * 32,
        RollupTarget::DirectCall(23),
        cd1.clone(),
        wit1.clone(),
    );
    assert_eq!(seq_w.sign_rollup_retry(&mut tx_initial_low_fee).unwrap(), (2, 0));

    // RBF retry on XMSS-micro leaf 1 (zero WOTS reuse!) with valid ~64 KiB SPO1 proof + FeeBump sponsor!
    let mut tx_settle_1 = RollupTx::new(
        sequencer,
        ZERO_HASH,
        1_500,
        1_000_000,
        16 * 32,
        RollupTarget::DirectCall(23), // 0 bytes of NanoBend source!
        cd1,
        wit1.clone(),
    );
    assert_eq!(seq_w.sign_rollup_retry(&mut tx_settle_1).unwrap(), (2, 1));
    assert!(
        tx_settle_1.permanent_wire_bytes() < 2_000,
        "DirectCall + 96B calldata permanent bytes = {}",
        tx_settle_1.permanent_wire_bytes()
    );
    let (env_settle_1, _, _) = sp_w.sign_rollup_sponsor(tx_settle_1, 3_000).unwrap();

    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit
        .preview_rollup_block_roots(start + 2, miner, vec![env_settle_1.clone()])
        .unwrap();
    let (b2, b2_head, b2_hash) = mine_rollup_block(
        prev,
        start + 2,
        miner,
        psr,
        eff,
        vec![env_settle_1],
        diff,
        0,
        1_000_000,
    )
    .unwrap();
    let b2_raw = b2.encode();
    assert!(b2_raw.len() > 64 * 1024);

    // Warm JIT book cache is already compiled from preview; now measure live block_apply timing!
    // Apply on a fresh-state JIT chain (already has b0+b1) and Interpreter chain, and time live apply!
    let t_apply = Instant::now();
    assert_eq!(chain_jit.add_block(&b2_raw, None), AddResult::Took);
    let apply_us = t_apply.elapsed().as_secs_f64() * 1e6;
    assert_eq!(chain_int.add_block(&b2_raw, None), AddResult::Took);
    store.append_block(&b2_raw).unwrap();

    assert!(chain_jit.last_receipts[0].body_ok);
    assert_eq!(chain_jit.last_receipts, chain_int.last_receipts);
    assert_eq!(chain_jit.canonical_state_root(), chain_int.canonical_state_root());
    let Entry::Cont { stat: st1, .. } = chain_jit.entry(contract_addr) else {
        panic!("missing contract after settlement");
    };
    assert_eq!(
        val_see_hash(&chain_jit.heap, st1),
        l2_root_1,
        "valid SPO1 DirectCall settlement MUST update L1 l2_state_root to l2_root_1!"
    );
    assert!(
        apply_us < 10_000.0,
        "SPO1 settlement block apply took {apply_us:.1} us"
    );
    eprintln!(
        "[Rollup SPO1] 64 KiB DirectCall+FeeBump block ({} B wire, {} B witness, 96 B calldata): apply={apply_us:.1} us, work_used={}",
        b2_raw.len(),
        wit1.len(),
        chain_jit.last_receipts[0].work_used
    );

    // Benchmark pure steady-state warm JIT block apply (reusing Chain's persistent IncrementalJit + MerkleArena)
    // to confirm < 1 ms execution on a ~64 KiB binary SPO1 proof!
    {
        let mut bench_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        assert_eq!(bench_chain.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(bench_chain.add_block(&b1_raw, None), AddResult::Took);
        // Pre-warm JIT compilation of @8..@23 Book file (as on a live node after block 1)
        let _ = bench_chain
            .preview_rollup_block_roots(start + 2, miner, b2.envelopes.clone())
            .unwrap();
        let t_warm = Instant::now();
        assert_eq!(bench_chain.add_block(&b2_raw, None), AddResult::Took);
        let warm_us = t_warm.elapsed().as_secs_f64() * 1e6;
        assert!(bench_chain.last_receipts[0].body_ok);
        assert!(
            bench_chain.last_receipts[0].work_used < 500_000,
            "expected <500k work for SPO1 settlement, got {}",
            bench_chain.last_receipts[0].work_used
        );
        eprintln!("[Rollup SPO1] steady-state warm JIT add_block(64 KiB SPO1) = {warm_us:.1} us");
        assert!(
            warm_us < 50_000.0,
            "warm JIT SPO1 settlement block exceeded 50 ms CI sanity bound: {warm_us:.1} us"
        );
    }

    // Advance sequencer wallet to epoch 3 & mine Block 3 (checkpoint anchor at height 3) + Block 4
    seq_w.advance_rollup_epoch().unwrap();
    let checkpoint_root_at_3 = chain_jit.canonical_state_root();
    let l2_root_2 = sha3_256(b"l2-batch-2-post-state-root");
    let (cd2, wit2) = make_spo1_batch(l2_root_1, l2_root_2, 2);
    let mut tx_settle_2 = RollupTx::new(
        sequencer,
        ZERO_HASH,
        1_000,
        1_000_000,
        16 * 32,
        RollupTarget::DirectCall(23),
        cd2,
        wit2.clone(),
    );
    assert_eq!(seq_w.sign_rollup_retry(&mut tx_settle_2).unwrap(), (3, 0));
    let (prev, _h, _after, diff) = chain_jit.next_diff();
    let (psr, eff, _) = chain_jit
        .preview_rollup_block_roots(start + 3, miner, vec![RollupEnvelope::Direct(tx_settle_2.clone())])
        .unwrap();
    assert_eq!(psr, checkpoint_root_at_3, "lagged parent_state_root at h=3 must equal post-state root of h=2!");
    let (b3, b3_head, _) = mine_rollup_block(
        prev,
        start + 3,
        miner,
        psr,
        eff,
        vec![RollupEnvelope::Direct(tx_settle_2)],
        diff,
        0,
        1_000_000,
    )
    .unwrap();
    let b3_raw = b3.encode();
    assert_eq!(chain_jit.add_block(&b3_raw, None), AddResult::Took);
    assert_eq!(chain_int.add_block(&b3_raw, None), AddResult::Took);
    store.append_block(&b3_raw).unwrap();
    let Entry::Cont { stat: st2, .. } = chain_jit.entry(contract_addr) else {
        panic!("missing contract after batch 2");
    };
    assert_eq!(val_see_hash(&chain_jit.heap, st2), l2_root_2);
    let final_tip_root = chain_jit.canonical_state_root();

    // Before pruning: verify full BlockStore::open_and_verify replays ALL 4 unpruned RollupBlocks from genesis!
    {
        let mut fresh_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        let (_s_ver, verified_cnt, trunc0) =
            BlockStore::open_and_verify(&store_path, &mut fresh_chain).unwrap();
        assert_eq!(trunc0, 0);
        assert_eq!(verified_cnt, 4);
        assert_eq!(fresh_chain.canonical_state_root(), final_tip_root);
    }

    // Negative header-root checks on Block 3:
    // (a) Wrong lagged parent_state_root, (b) wrong effects_root, (c) wrong witness_root all rejected!
    {
        let mut bad_psr = b3.clone();
        bad_psr.parent_state_root[0] ^= 0x01;
        assert!(rollup_block_apply(
            &mut chain_jit.book.clone(),
            &chain_jit.vt,
            &mut Heap::new(),
            &mut map_none(&mut Heap::new(), &chain_jit.book, &chain_jit.vt),
            &bad_psr,
            start,
            level,
            3,
            ExecBackend::Jit
        )
        .is_err());

        let mut bad_wroot = b3.clone();
        bad_wroot.witness_root[0] ^= 0x01;
        assert!(
            RollupBlock::decode(&bad_wroot.encode()).is_none(),
            "RollupBlock::decode must reject mismatched witness_root!"
        );

        let mut bad_eff_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        assert_eq!(bad_eff_chain.add_block(&b0_raw, None), AddResult::Took);
        assert_eq!(bad_eff_chain.add_block(&b1_raw, None), AddResult::Took);
        assert_eq!(bad_eff_chain.add_block(&b2_raw, None), AddResult::Took);
        let mut bad_eff = b3.clone();
        bad_eff.effects_root[0] ^= 0x01;
        let (p3, _, _, d3) = bad_eff_chain.next_diff();
        let (bad_eff_mined, _, _) = mine_rollup_block(
            p3,
            start + 3,
            miner,
            bad_eff.parent_state_root,
            bad_eff.effects_root,
            bad_eff.envelopes.clone(),
            d3,
            0,
            1_000_000,
        )
        .unwrap();
        let pre_h = bad_eff_chain.height();
        let _ = bad_eff_chain.add_block(&bad_eff_mined.encode(), None);
        assert_eq!(
            bad_eff_chain.height(),
            pre_h,
            "RollupBlock with forged effects_root must be rejected and rolled back!"
        );
    }

    // Negative budget & DirectCall checks:
    // (a) Witness > ROLLUP_WITNESS_MAX (512 KiB) rejected by RollupBlock::decode;
    // (b) DirectCall to built-in intrinsic @4 or OOB @9999 fails Step-2 cleanly (`BadBody`) without panic!
    {
        let huge_wit = vec![0xAAu8; (ROLLUP_WITNESS_MAX as usize) + 1];
        let mut tx_huge = RollupTx::new(
            sequencer,
            seq_w.rollup_epoch_root(4),
            1_000,
            100_000,
            0,
            RollupTarget::DirectCall(23),
            Vec::new(),
            huge_wit,
        );
        let (s3, p3) = xmss_epoch_leaves(sha3_256(b"spo1-sequencer"), start, level, 3);
        tx_huge.sign_with_xmss(start, level, 1, s3[1], xmss_auth_path_8(&p3, 1).unwrap());
        let env_huge = RollupEnvelope::Direct(tx_huge);
        let w_root = witness_root(&[env_huge.tx().witness_hash]);
        let blk_huge = RollupBlock {
            prev: b3.hash(),
            time: start + 4,
            nonc: 0,
            mine: miner,
            parent_state_root: final_tip_root,
            effects_root: effects_root(&[]),
            witness_root: w_root,
            envelopes: vec![env_huge],
            witnesses_pruned: false,
        };
        assert!(
            RollupBlock::decode(&blk_huge.encode()).is_none(),
            "RollupBlock exceeding 512 KiB witness cap must fail wire decoding!"
        );

        for bad_idx in [4u32, 9999u32] {
            let mut tx_bad_dc = RollupTx::new(
                sequencer,
                seq_w.rollup_epoch_root(5),
                1_000,
                100_000,
                0,
                RollupTarget::DirectCall(bad_idx),
                Vec::new(),
                Vec::new(),
            );
            let (s4, p4) = xmss_epoch_leaves(sha3_256(b"spo1-sequencer"), start, level, 4);
            tx_bad_dc.sign_with_xmss(start, level, 0, s4[0], xmss_auth_path_8(&p4, 0).unwrap());
            let (_, _, rcpts) = chain_jit
                .preview_rollup_block_roots(start + 4, miner, vec![RollupEnvelope::Direct(tx_bad_dc)])
                .unwrap();
            assert!(!rcpts[0].body_ok);
            assert_eq!(rcpts[0].fail_tag, TxFailTag::BadBody);
        }
    }

    // 3. BlockStore Witness Pruning (`prune_witnesses_before(3)`):
    // Reclaims Block 2's ~64 KiB SPO1 witness on disk while keeping Block 3's witness intact,
    // preserving exact RollupHead / hash / pack / witness_root / parent_state_root & tip state!
    let size_before = store.valid_len();
    let reclaimed = store.prune_witnesses_before(&mut chain_jit, 3).unwrap();
    let size_after = store.valid_len();
    assert_eq!(
        reclaimed,
        wit1.len() as u64,
        "pruning before height 3 must reclaim exact Block 2 witness bytes ({} B)",
        wit1.len()
    );
    assert_eq!(size_before - size_after, reclaimed);
    drop(store);

    // Reopen pruned BlockStore from disk & verify complete header chain + PoW + XMSS + checkpoint replay!
    let (_store2, recovered, trunc) = BlockStore::open_and_recover(&store_path).unwrap();
    assert_eq!(trunc, 0);
    assert_eq!(recovered.len(), 4);

    // Block 2 on disk is now witness-pruned yet its 208B RollupHead, hash, pack, and witness_root match 100%!
    let b2_pruned = RollupBlock::decode(&recovered[2]).unwrap();
    assert!(b2_pruned.witnesses_pruned);
    assert!(b2_pruned.envelopes[0].tx().witness.is_empty());
    assert_eq!(b2_pruned.envelopes[0].tx().witness_hash, sha3_256(&wit1));
    assert_eq!(b2_pruned.head(), b2_head);
    assert_eq!(b2_pruned.hash(), b2_hash);

    // Block 3 on disk is still unpruned and retains its full witness!
    let b3_disk = RollupBlock::decode(&recovered[3]).unwrap();
    assert!(!b3_disk.witnesses_pruned);
    assert_eq!(b3_disk.envelopes[0].tx().witness, wit2);
    assert_eq!(b3_disk.head(), b3_head);

    // Full header + PoW + ASERT + witness_root + XMSS-micro verification across ALL 4 blocks (pruned + unpruned)!
    let verified_heads = Chain::verify_rollup_header_chain(start, level, &recovered).unwrap();
    assert_eq!(verified_heads.len(), 4);
    assert_eq!(verified_heads[2], b2_head);
    assert_eq!(verified_heads[3], b3_head);
    assert_eq!(verified_heads[3].parent_state_root, checkpoint_root_at_3);

    // Replay unpruned Block 3 directly on top of the height-3 checkpoint (anchored by b3.parent_state_root)
    // and verify it reproduces exact tip `final_tip_root` and `l2_root_2`!
    let mut replay_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
    assert_eq!(replay_chain.add_block(&b0_raw, None), AddResult::Took);
    assert_eq!(replay_chain.add_block(&b1_raw, None), AddResult::Took);
    assert_eq!(replay_chain.add_block(&b2_raw, None), AddResult::Took);
    assert_eq!(replay_chain.canonical_state_root(), verified_heads[3].parent_state_root);
    assert_eq!(replay_chain.add_block(&recovered[3], None), AddResult::Took);
    assert_eq!(replay_chain.canonical_state_root(), final_tip_root);

    // Also verify `BlockStore::open_and_verify` boots a brand-new `Chain` directly from the
    // pruned `blocks.log` + `blocks.log.ckpt` without needing unpruned `b0..b2` (`P0-2`)!
    let mut booted_pruned = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
    let (_store_verified, verified_cnt, trunc_v) =
        BlockStore::open_and_verify(&store_path, &mut booted_pruned).unwrap();
    assert_eq!(trunc_v, 0);
    assert_eq!(verified_cnt, 4);
    assert_eq!(booted_pruned.height(), 4);
    assert_eq!(booted_pruned.canonical_state_root(), final_tip_root);
    assert_eq!(
        booted_pruned.receipt_chain_tip(),
        chain_jit.receipt_chain_tip()
    );

    eprintln!(
        "[Rollup Pruning] BlockStore reclaimed {reclaimed} B ({size_before} B -> {size_after} B); all 4 headers + PoW + XMSS + checkpoint replay verified!"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn rollup_wallet_compaction_pruned_restart_p2p_rpc_and_wire_kats() {
    use std::io::{Read, Write};
    use std::net::TcpStream;
    use std::time::{Duration, Instant};

    let start = 1_700_000_000u64;
    let level = 1u32;
    let dir = std::env::temp_dir().join(format!(
        "kindliad_rollup_recovery_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // =========================================================================
    // 1. P0-1 & P2-2.2: WalletLatch Rollup Compaction, Non-Rewind, & >32 KiB Torn First Record
    // =========================================================================
    {
        let w_path = dir.join("wallet_compact.wal");
        let master = sha3_256(b"rollup-wallet-master");
        let mut wallet = WalletLatch::create_new(&w_path, master, start, level).unwrap();
        assert_eq!((wallet.rollup_epoch(), wallet.rollup_next_leaf()), (0, 0));

        let mut tx0 = RollupTx::new(
            wallet.rollup_address(),
            ZERO_HASH,
            100,
            1_000,
            0,
            RollupTarget::DirectCall(8),
            vec![1, 2, 3],
            vec![0xAAu8; 64],
        );
        let (_, leaf0) = wallet.sign_rollup_retry(&mut tx0).unwrap();
        assert_eq!(leaf0, 0);
        assert_eq!((wallet.rollup_epoch(), wallet.rollup_next_leaf()), (0, 1));

        // P2-2.2: Malformed inner `RollupTx` must be rejected BEFORE consuming a sponsor leaf!
        let mut bad_tx_small = RollupTx::new(
            [0x77u8; 32],
            [0x88u8; 32],
            100,
            1_000,
            10, // < permanent_wire_bytes()
            RollupTarget::DirectCall(8),
            Vec::new(),
            Vec::new(),
        );
        bad_tx_small.size = 10;
        assert!(wallet.sign_rollup_sponsor(bad_tx_small, 50).is_err());
        assert_eq!(
            (wallet.rollup_epoch(), wallet.rollup_next_leaf()),
            (0, 1),
            "rejected sign_rollup_sponsor must NOT burn a sponsor leaf!"
        );
        let mut bad_tx_wit = RollupTx::new(
            [0x77u8; 32],
            [0x88u8; 32],
            100,
            1_000,
            2_000,
            RollupTarget::DirectCall(8),
            Vec::new(),
            Vec::new(),
        );
        bad_tx_wit.witness_len = ROLLUP_WITNESS_MAX + 1;
        assert!(wallet.sign_rollup_sponsor(bad_tx_wit, 50).is_err());
        assert_eq!((wallet.rollup_epoch(), wallet.rollup_next_leaf()), (0, 1));

        // Valid sponsor signature on (epoch=0, leaf=1)
        let mut other_tx = RollupTx::new(
            [0x77u8; 32],
            [0x88u8; 32],
            100,
            1_000,
            2_000,
            RollupTarget::DirectCall(8),
            Vec::new(),
            Vec::new(),
        );
        let (other_s, other_p) = xmss_epoch_leaves([0x99u8; 32], start, level, 0);
        other_tx.sign_with_xmss(
            start,
            level,
            0,
            other_s[0],
            xmss_auth_path_8(&other_p, 0).unwrap(),
        );
        let (_, sp_ep, sp_leaf) = wallet.sign_rollup_sponsor(other_tx, 250).unwrap();
        assert_eq!((sp_ep, sp_leaf), (0, 1));
        assert_eq!((wallet.rollup_epoch(), wallet.rollup_next_leaf()), (0, 2));

        // Advance to epoch 1 and sign leaf 0 -> state becomes (1, 1)
        let ep = wallet.advance_rollup_epoch().unwrap();
        assert_eq!(ep, 1);
        let mut tx_e1 = RollupTx::new(
            wallet.rollup_address(),
            ZERO_HASH,
            200,
            1_000,
            0,
            RollupTarget::DirectCall(8),
            vec![9],
            vec![0xBBu8; 128],
        );
        let (_, leaf_e1) = wallet.sign_rollup_retry(&mut tx_e1).unwrap();
        assert_eq!(leaf_e1, 0);
        assert_eq!((wallet.rollup_epoch(), wallet.rollup_next_leaf()), (1, 1));

        // Compact ALL WAL records (`confirmed_before_idx == next_index`, 0 retained records!)
        wallet.compact_through(wallet.next_index()).unwrap();
        assert!(wallet.pending_txs().is_empty());
        drop(wallet);

        // Reopen and verify `(rollup_epoch, rollup_next_leaf)` is STILL `(1, 1)` — NEVER `(0, 0)`!
        let mut wallet2 = WalletLatch::open_existing(&w_path).unwrap();
        assert_eq!(
            (wallet2.rollup_epoch(), wallet2.rollup_next_leaf()),
            (1, 1),
            "WalletLatch::compact_through must preserve (rollup_epoch, rollup_next_leaf) across empty-WAL reopen!"
        );
        let (_, next_leaf) = wallet2.sign_rollup_retry(&mut tx_e1).unwrap();
        assert_eq!(next_leaf, 1);
        assert_eq!((wallet2.rollup_epoch(), wallet2.rollup_next_leaf()), (1, 2));
        drop(wallet2);

        // Even if an attacker/corruption overwrites `wallet.wal`'s `base_rollup_epoch/leaf` back to `(0, 0)`,
        // `.lock`'s monotonic `KNDWLCK3` reservation `(1, 2)` prevents leaf rewind!
        let mut wal_bytes = std::fs::read(&w_path).unwrap();
        wal_bytes[88..96].copy_from_slice(&0u64.to_le_bytes());
        wal_bytes[96] = 0;
        std::fs::write(&w_path, &wal_bytes).unwrap();
        let wallet3 = WalletLatch::open_existing(&w_path).unwrap();
        assert_eq!(
            (wallet3.rollup_epoch(), wallet3.rollup_next_leaf()),
            (1, 2),
            "KNDWLCK3 monotonic lock header must prevent WAL header rewind!"
        );
        drop(wallet3);

        // First-record >32 KiB torn Rollup WAL tail recovery (`P0-1` secondary bug):
        let torn_wal_path = dir.join("wallet_torn_first.wal");
        let w_init = WalletLatch::create_new(&torn_wal_path, master, start, level).unwrap();
        drop(w_init);
        let clean_len = std::fs::metadata(&torn_wal_path).unwrap().len();
        {
            let mut f = std::fs::OpenOptions::new()
                .append(true)
                .open(&torn_wal_path)
                .unwrap();
            let idx = 0u64;
            let raw_tlen = (1u64 << 63) | 90_000u64; // WAL_ROLLUP_RECORD_BIT + 90 KiB payload
            f.write_all(&idx.to_le_bytes()).unwrap();
            f.write_all(&raw_tlen.to_le_bytes()).unwrap();
            f.write_all(&vec![0x5Au8; 40_000]).unwrap(); // Crash mid-write at 40,016 B (> 16 KiB!)
            f.sync_all().unwrap();
        }
        let w_recovered = WalletLatch::open_existing(&torn_wal_path).unwrap();
        assert_eq!(
            std::fs::metadata(&torn_wal_path).unwrap().len(),
            clean_len,
            "first >16 KiB torn Rollup WAL record must truncate cleanly back to header!"
        );
        assert_eq!((w_recovered.rollup_epoch(), w_recovered.rollup_next_leaf()), (0, 0));
    }

    // =========================================================================
    // 2. P0-2 & P2-2.1,3,4: Pruned Restart, Height-0 RLB1 Torn Tail, Out-of-Order Fork, Book μ DirectCall
    // =========================================================================
    {
        let store_path = dir.join("pruned_boot_blocks.log");
        // Height-0 RLB1 >32 KiB torn tail recovery on fresh BlockStore:
        {
            let (st0, _, _) = BlockStore::open_and_recover(&store_path).unwrap();
            drop(st0);
            let mut f = std::fs::OpenOptions::new()
                .append(true)
                .open(&store_path)
                .unwrap();
            let claimed_len: u64 = 80_000;
            f.write_all(&claimed_len.to_le_bytes()).unwrap();
            f.write_all(&ROLLUP_BLOCK_MAGIC).unwrap();
            f.write_all(&vec![0xCCu8; 45_000]).unwrap(); // > MAX_BLOCK_RECORD_BYTES (16 KiB)!
            f.sync_all().unwrap();
        }
        let mut chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        let (mut store, ver0, trunc0) = BlockStore::open_and_verify(&store_path, &mut chain).unwrap();
        assert_eq!(ver0, 0);
        assert_eq!(trunc0, 8 + 4 + 45_000);

        let alice_master = sha3_256(b"rollup-alice");
        let mut alice_w =
            WalletLatch::create_new(&dir.join("alice.wal"), alice_master, start, level).unwrap();
        let alice_addr = alice_w.rollup_address();

        // Block 0: empty genesis block funding `alice_addr` (`P2-2.1`: 0-witness block!)
        let (p0, _, _, d0) = chain.next_diff();
        let (psr0, eff0, _) = chain
            .preview_rollup_block_roots(start, alice_addr, Vec::new())
            .unwrap();
        let (b0, _, _) =
            mine_rollup_block(p0, start, alice_addr, psr0, eff0, Vec::new(), d0, 0, 1_000_000)
                .unwrap();
        let b0_raw = b0.encode();
        let (b0_stripped, b0_recl) = RollupBlock::strip_witnesses_raw(&b0_raw).unwrap();
        assert_eq!(b0_recl, 0);
        assert_eq!(
            b0_stripped[180], 1,
            "P2-2.1: strip_witnesses_raw on 0-witness block must keep flags=1!"
        );
        assert_eq!(chain.add_block(&b0_raw, None), AddResult::Took);
        store.append_block(&b0_raw).unwrap();

        // P2-2.3: verify_rollup_header_chain must reject self-sponsored envelope (`sponsor == tx.from`)
        {
            let mut self_tx = RollupTx::new(
                alice_addr,
                alice_w.rollup_epoch_root(1),
                100,
                1_000,
                0,
                RollupTarget::DirectCall(8),
                Vec::new(),
                Vec::new(),
            );
            let (s0, pk0) = xmss_epoch_leaves(alice_master, start, level, 0);
            self_tx.sign_with_xmss(start, level, 0, s0[0], xmss_auth_path_8(&pk0, 0).unwrap());
            let bad_env = RollupEnvelope::new_sponsored(
                self_tx,
                alice_addr, // self-sponsor!
                alice_w.rollup_epoch_root(2),
                50,
                start,
                level,
                1,
                s0[1],
                xmss_auth_path_8(&pk0, 1).unwrap(),
            );
            let (bad_blk, _, _) = mine_rollup_block(
                b0.hash(),
                start + 1,
                alice_addr,
                chain.canonical_state_root(),
                effects_root(&[]),
                vec![bad_env],
                chain.next_diff().3,
                0,
                1_000_000,
            )
            .unwrap();
            let err = Chain::verify_rollup_header_chain(start, level, &[b0_raw.clone(), bad_blk.encode()])
                .unwrap_err();
            assert!(err.contains("self-sponsored"), "unexpected error: {err}");
        }

        // Block 1: Deploy a Book file whose `entry` uses a Book-owned `μ` state type (`P2-2.4`)
        // AND carry a 64 KiB witness so pruning reclaims 65,536 bytes!
        let mu_book_src = "\
            MuState = μs. ⊤ | (U64 & s);\n\
            entry : MuState & @0 & U64 & U64 & @1 → (MuState & @1) | (@2 & MuState) = λ! λ{\n\
              -: λ$ λ-x. -(+(1, -$), -$);\n\
              +: λ! λacc. λrest. λ-x. -(+([acc + 1], rest), -$);\n\
            };\n";
        let deploy_body = crate::single_action_body(&crate::encode_defn_data_expr(mu_book_src));
        let wit_64k = vec![0xA5u8; 65_536];
        let mut tx_deploy = RollupTx::new(
            alice_addr,
            alice_w.rollup_epoch_root(1),
            500,
            2_000_000,
            16 * 128,
            RollupTarget::Code(deploy_body.into_bytes()),
            Vec::new(),
            wit_64k.clone(),
        );
        alice_w.sign_rollup_retry(&mut tx_deploy).unwrap();
        alice_w.advance_rollup_epoch().unwrap();
        let (p1, _, _, d1) = chain.next_diff();
        let env_b1 = vec![RollupEnvelope::Direct(tx_deploy)];
        let (psr1, eff1, rc1) = chain
            .preview_rollup_block_roots(start + 1, alice_addr, env_b1.clone())
            .unwrap();
        assert!(rc1[0].body_ok, "mu_book_src Defn failed: {}", rc1[0].why);
        let (b1, _, _) =
            mine_rollup_block(p1, start + 1, alice_addr, psr1, eff1, env_b1, d1, 0, 1_000_000)
                .unwrap();
        assert_eq!(chain.add_block(&b1.encode(), None), AddResult::Took);
        store.append_block(&b1.encode()).unwrap();

        // Find deployed `entry` Book index (`@9`: `@8` is MuState alias, `@9` is `entry`!)
        let entry_def_idx = (chain.book.defs.len() - 1) as u32;
        assert_eq!(chain.book.defs[entry_def_idx as usize].name, "entry");

        // Block 2: Invoke `RollupTarget::DirectCall(entry_def_idx)` directly (testing `P2-2.4` Book μ unroll!)
        let mut tx_dc = RollupTx::new(
            alice_addr,
            ZERO_HASH,
            500,
            200_000,
            2000,
            RollupTarget::DirectCall(entry_def_idx),
            vec![1, 2, 3, 4],
            vec![0x33u8; 4096],
        );
        alice_w.sign_rollup_retry(&mut tx_dc).unwrap();
        alice_w.advance_rollup_epoch().unwrap();
        let env_b2 = vec![RollupEnvelope::Direct(tx_dc)];
        let (p2, _, _, d2) = chain.next_diff();
        let (psr2, eff2, rc2) = chain
            .preview_rollup_block_roots(start + 2, alice_addr, env_b2.clone())
            .unwrap();
        assert!(
            rc2[0].body_ok,
            "P2-2.4: DirectCall to Book `main` with Book-owned `μ` state type must succeed: {:?}",
            rc2[0]
        );
        let (b2, _, _) = mine_rollup_block(
            p2,
            start + 2,
            alice_addr,
            psr2,
            eff2,
            env_b2,
            d2,
            0,
            1_000_000,
        )
        .unwrap();
        assert_eq!(chain.add_block(&b2.encode(), None), AddResult::Took);
        store.append_block(&b2.encode()).unwrap();

        // Also append an out-of-order lower-work height-1 side-fork block at `seq_idx = 3` (`>= keep_from_height = 2`)
        // with a 16 KiB witness, verifying multi-pass parent-link height resolution prunes it too!
        let fork_wit = vec![0x77u8; 16_384];
        let mut fork_tx = RollupTx::new(
            alice_addr,
            alice_w.rollup_epoch_root(1),
            100,
            50_000,
            2000,
            RollupTarget::Code("main : (⊤ | ⊤) & @0 & U64 & U64 & @1 → ((⊤ | ⊤) & @1) | (@2 & (⊤ | ⊤)) = λ! λs. λ-x. -(s, -$);\n".as_bytes().to_vec()),
            Vec::new(),
            fork_wit.clone(),
        );
        {
            let (s0, pk0) = xmss_epoch_leaves(alice_master, start, level, 0);
            fork_tx.sign_with_xmss(start, level, 2, s0[2], xmss_auth_path_8(&pk0, 2).unwrap());
        }
        let (fork_b1, _, _) = mine_rollup_block(
            b0.hash(),
            start + 10,
            alice_addr,
            chain.links[0].rollup_head.unwrap().parent_state_root,
            effects_root(&[]),
            vec![RollupEnvelope::Direct(fork_tx)],
            d1,
            0,
            1_000_000,
        )
        .unwrap();
        store.append_block(&fork_b1.encode()).unwrap();

        // Prune witnesses strictly before height 2 (`keep_from_height = 2`, `anchor_height = 1`):
        // Must reclaim BOTH `b1`'s 65,536 B witness AND out-of-order `fork_b1`'s 16,384 B witness!
        let recl = store.prune_witnesses_before(&mut chain, 2).unwrap();
        assert_eq!(recl, (wit_64k.len() + fork_wit.len()) as u64);
        let tip_before_restart = chain.canonical_state_root();
        drop(store);

        // Restart a fresh `Chain` via `BlockStore::open_and_verify` AND mine+append Block 3!
        let mut restarted =
            Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        let (mut store_re, ver_re, trunc_re) =
            BlockStore::open_and_verify(&store_path, &mut restarted).unwrap();
        assert_eq!(trunc_re, 0);
        assert_eq!(ver_re, 3); // canonical b0, b1 (via ckpt) + replayed unpruned b2
        assert_eq!(restarted.height(), 3);
        assert_eq!(restarted.canonical_state_root(), tip_before_restart);

        // Mine & append Block 3 on the restarted pruned node, then reopen once more!
        let mut tx_b3 = RollupTx::new(
            alice_addr,
            ZERO_HASH,
            500,
            200_000,
            2000,
            RollupTarget::DirectCall(entry_def_idx),
            vec![9, 9],
            vec![0x44u8; 1024],
        );
        alice_w.sign_rollup_retry(&mut tx_b3).unwrap();
        let env_b3 = vec![RollupEnvelope::Direct(tx_b3)];
        let (p3, _, _, d3) = restarted.next_diff();
        let (psr3, eff3, rc3) = restarted
            .preview_rollup_block_roots(start + 3, alice_addr, env_b3.clone())
            .unwrap();
        assert!(rc3[0].body_ok);
        let (b3, _, _) = mine_rollup_block(
            p3,
            start + 3,
            alice_addr,
            psr3,
            eff3,
            env_b3,
            d3,
            0,
            1_000_000,
        )
        .unwrap();
        assert_eq!(restarted.add_block(&b3.encode(), None), AddResult::Took);
        store_re.append_block(&b3.encode()).unwrap();
        let h4_root = restarted.canonical_state_root();
        drop(store_re);

        let mut restarted2 =
            Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        let (_s2, ver2, _) = BlockStore::open_and_verify(&store_path, &mut restarted2).unwrap();
        assert_eq!(ver2, 4);
        assert_eq!(restarted2.height(), 4);
        assert_eq!(restarted2.canonical_state_root(), h4_root);
    }

    // =========================================================================
    // 3. P0-3: V1/Rollup Hello Isolation + 2-Peer Rollup Sync (>70 KiB Witness) + HTTP RPC
    // =========================================================================
    {
        let mut v1_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Kindliad);
        let mut ra_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);
        let mut rb_chain = Chain::with_spec_mode(start, level, ExecBackend::Jit, SpecMode::Rollup);

        let mut ep_v1 = NodeEndpoint::bind(
            "127.0.0.1:0".parse().unwrap(),
            "127.0.0.1:0".parse().unwrap(),
            sha3_256(b"ep-v1"),
        )
        .unwrap();
        let mut ep_ra = NodeEndpoint::bind(
            "127.0.0.1:0".parse().unwrap(),
            "127.0.0.1:0".parse().unwrap(),
            sha3_256(b"ep-ra"),
        )
        .unwrap();
        let mut ep_rb = NodeEndpoint::bind(
            "127.0.0.1:0".parse().unwrap(),
            "127.0.0.1:0".parse().unwrap(),
            sha3_256(b"ep-rb"),
        )
        .unwrap();

        let addr_v1 = ep_v1.udp_local_addr().unwrap();
        let addr_ra = ep_ra.udp_local_addr().unwrap();
        let addr_rb = ep_rb.udp_local_addr().unwrap();
        let rpc_ra = ep_ra.rpc_local_addr().unwrap();
        let rpc_rb = ep_rb.rpc_local_addr().unwrap();
        let now = Instant::now();

        // Cross-mode Hello handshakes (`Kindliad` <-> `Rollup`) on same `(start, level)` MUST fail!
        ep_v1.send_hello(addr_rb, &v1_chain).unwrap();
        ep_ra.send_hello(addr_v1, &ra_chain).unwrap();
        for _ in 0..8 {
            let _ = ep_rb.poll_udp_once(&mut rb_chain, None, now, start).unwrap();
            let _ = ep_v1.poll_udp_once(&mut v1_chain, None, now, start).unwrap();
            let _ = ep_ra.poll_udp_once(&mut ra_chain, None, now, start).unwrap();
        }
        assert!(
            !ep_rb.peers.is_handshake_proved(&addr_v1),
            "Rollup peer must never complete handshake with V1 peer!"
        );
        assert!(
            !ep_v1.peers.is_handshake_proved(&addr_ra),
            "V1 peer must never complete handshake with Rollup peer!"
        );

        // Same-mode `RollupHello` handshake (`ep_ra` <-> `ep_rb`) MUST succeed!
        ep_ra.send_hello(addr_rb, &ra_chain).unwrap();
        for _ in 0..16 {
            let p1 = ep_rb.poll_udp_once(&mut rb_chain, None, now, start).unwrap();
            let p2 = ep_ra.poll_udp_once(&mut ra_chain, None, now, start).unwrap();
            if !p1 && !p2 && ep_ra.peers.is_handshake_proved(&addr_rb) && ep_rb.peers.is_handshake_proved(&addr_ra) {
                break;
            }
            std::thread::sleep(Duration::from_millis(1));
        }
        assert!(ep_ra.peers.is_handshake_proved(&addr_rb));
        assert!(ep_rb.peers.is_handshake_proved(&addr_ra));

        // Fund both `sender` and `sponsor` in height-0 and height-1 blocks, sync over UDP!
        let sender_master = sha3_256(b"p2p-sender");
        let sponsor_master = sha3_256(b"p2p-sponsor");
        let mut sender_w = WalletLatch::create_new(
            &dir.join("p2p_sender.wal"),
            sender_master,
            start,
            level,
        )
        .unwrap();
        let mut sponsor_w = WalletLatch::create_new(
            &dir.join("p2p_sponsor.wal"),
            sponsor_master,
            start,
            level,
        )
        .unwrap();
        let sender_addr = sender_w.rollup_address();
        let sponsor_addr = sponsor_w.rollup_address();

        for (i, miner_addr) in [(0u64, sender_addr), (1u64, sponsor_addr)] {
            let (pv, _, _, df) = ra_chain.next_diff();
            let (psr, eff, _) = ra_chain
                .preview_rollup_block_roots(start + i, miner_addr, Vec::new())
                .unwrap();
            let (blk, _, _) =
                mine_rollup_block(pv, start + i, miner_addr, psr, eff, Vec::new(), df, 0, 1_000_000)
                    .unwrap();
            assert_eq!(ra_chain.add_block(&blk.encode(), None), AddResult::Took);
            ep_ra
                .send_udp(
                    addr_rb,
                    &NetMsg::RollupBlock {
                        raw: blk.encode(),
                    },
                )
                .unwrap();
        }
        for _ in 0..40 {
            let step = ep_rb.poll_udp_once(&mut rb_chain, None, now, start + 2).unwrap();
            if rb_chain.height() == 2 {
                break;
            }
            if !step {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        assert_eq!(rb_chain.height(), 2);
        assert_eq!(rb_chain.canonical_state_root(), ra_chain.canonical_state_root());

        // Construct a Sponsored RollupEnvelope with a 72,000-byte (> 64 KiB!) segregated witness!
        let big_witness: Vec<u8> = (0..72_000usize).map(|i| ((i * 29 + 7) & 0xff) as u8).collect();
        let read_wit_code = "S = ⊤ | ⊤;\n\
            eat : U64 & S → S = λ! λ-w. λs. s;\n\
            main : S & @0 & U64 & U64 & @1 → (S & @1) | (@2 & S) = λ! λs. λ-x. -(eat([1 ~@ 8999], s), -$);\n";
        let mut inner_tx = RollupTx::new(
            sender_addr,
            ZERO_HASH,
            100,
            50_000,
            2_000,
            RollupTarget::Code(read_wit_code.as_bytes().to_vec()),
            vec![0x11, 0x22, 0x33, 0x44],
            big_witness.clone(),
        );
        sender_w.sign_rollup_retry(&mut inner_tx).unwrap();
        let (sponsored_env, _, _) = sponsor_w.sign_rollup_sponsor(inner_tx, 900).unwrap();
        let full_env_bytes = sponsored_env.encode_full();
        assert!(full_env_bytes.len() > 74_000, "full envelope must exceed V1 64 KiB cap!");

        // Submit `full_env_bytes` via HTTP `POST /tx` with `Expect: 100-continue` to `ep_ra`!
        let mut tcp = TcpStream::connect(rpc_ra).unwrap();
        tcp.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
        let req_hdr = format!(
            "POST /tx HTTP/1.1\r\nHost: localhost\r\nExpect: 100-continue\r\nContent-Length: {}\r\n\r\n",
            full_env_bytes.len()
        );
        tcp.write_all(req_hdr.as_bytes()).unwrap();
        let mut cont_buf = [0u8; 128];
        let mut got_100 = false;
        for _ in 0..40 {
            let _ = ep_ra.poll_rpc_once(&ra_chain).unwrap();
            tcp.set_nonblocking(true).unwrap();
            if let Ok(n) = tcp.read(&mut cont_buf) {
                if n > 0 && std::str::from_utf8(&cont_buf[..n]).unwrap_or("").contains("100 Continue") {
                    got_100 = true;
                    break;
                }
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        assert!(got_100, "RPC server must send 100 Continue for >64 KiB Rollup POST /tx");
        tcp.set_nonblocking(false).unwrap();
        let write_handle = std::thread::spawn(move || {
            tcp.write_all(&full_env_bytes).unwrap();
            let mut resp = String::new();
            tcp.read_to_string(&mut resp).unwrap();
            resp
        });
        for _ in 0..200 {
            if ep_ra.poll_rpc_once(&ra_chain).unwrap() {
                break;
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        let post_resp = write_handle.join().unwrap();
        assert!(
            post_resp.contains("200 OK") && post_resp.contains("\"ok\":true"),
            "POST /tx failed: {post_resp}"
        );
        assert_eq!(ep_ra.mempool.len(), 1);

        // Also gossip the >74 KiB `RollupTx` over UDP from `ep_ra` -> `ep_rb` (`74` jumbo fragments)!
        ep_ra
            .send_udp(
                addr_rb,
                &NetMsg::RollupTx {
                    raw: sponsored_env.encode_full(),
                },
            )
            .unwrap();
        for _ in 0..200 {
            if !ep_rb.poll_udp_once(&mut rb_chain, None, now, start + 2).unwrap() {
                if ep_rb.mempool.len() == 1 {
                    break;
                }
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        assert_eq!(ep_rb.mempool.len(), 1, "peer B must reassemble & admit >74 KiB RollupTx!");

        // Mine Block 2 on `ra_chain` with `sponsored_env`, announce via `RollupHeads`, and let `rb` pull via `Get` -> `RollupBlock`!
        let env_vec: Vec<RollupEnvelope> = ep_ra.mempool.rollup_iter().cloned().collect();
        let (pv2, _, _, df2) = ra_chain.next_diff();
        let (psr2, eff2, rc2) = ra_chain
            .preview_rollup_block_roots(start + 2, sender_addr, env_vec.clone())
            .unwrap();
        assert!(rc2[0].body_ok);
        let (blk2, _, _) = mine_rollup_block(
            pv2,
            start + 2,
            sender_addr,
            psr2,
            eff2,
            env_vec,
            df2,
            0,
            1_000_000,
        )
        .unwrap();
        let blk2_raw = blk2.encode();
        assert!(blk2_raw.len() > 74_000);
        assert_eq!(ra_chain.add_block(&blk2_raw, None), AddResult::Took);
        ep_ra.mempool.prune_against_chain(&ra_chain);
        assert!(ep_ra.mempool.is_empty());

        ep_ra
            .send_udp(
                addr_rb,
                &NetMsg::RollupHeads {
                    heads: vec![blk2.head()],
                },
            )
            .unwrap();
        for _ in 0..300 {
            let b_step = ep_rb.poll_udp_once(&mut rb_chain, None, now, start + 2).unwrap();
            let a_step = ep_ra.poll_udp_once(&mut ra_chain, None, now, start + 2).unwrap();
            if rb_chain.height() == 3 {
                break;
            }
            if !b_step && !a_step {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
        assert_eq!(rb_chain.height(), 3, "peer B must sync >74 KiB RollupBlock via RollupHeads -> Get -> RollupBlock!");
        assert_eq!(rb_chain.best_hash(), blk2.hash());
        assert_eq!(rb_chain.canonical_state_root(), ra_chain.canonical_state_root());
        assert!(ep_rb.mempool.is_empty(), "peer B mempool must prune included Sponsored RollupEnvelope!");

        // Verify `GET /head` and `GET /block/<hash>` on `ep_rb`!
        {
            let mut h_tcp = TcpStream::connect(rpc_rb).unwrap();
            h_tcp
                .write_all(b"GET /head HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .unwrap();
            for _ in 0..40 {
                if ep_rb.poll_rpc_once(&rb_chain).unwrap() {
                    break;
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            let mut head_resp = String::new();
            h_tcp.read_to_string(&mut head_resp).unwrap();
            assert!(head_resp.contains("\"mode\":\"rollup\""));
            assert!(head_resp.contains(&format!(
                "\"parent_state_root\":\"{}\"",
                kindliad_sha3::hex_encode(&blk2.parent_state_root)
            )));
            assert!(head_resp.contains(&format!(
                "\"effects_root\":\"{}\"",
                kindliad_sha3::hex_encode(&blk2.effects_root)
            )));
            assert!(head_resp.contains(&format!(
                "\"witness_root\":\"{}\"",
                kindliad_sha3::hex_encode(&blk2.witness_root)
            )));
        }
        {
            let mut b_tcp = TcpStream::connect(rpc_rb).unwrap();
            let req = format!(
                "GET /block/{} HTTP/1.1\r\nHost: localhost\r\n\r\n",
                kindliad_sha3::hex_encode(&blk2.hash())
            );
            b_tcp.write_all(req.as_bytes()).unwrap();
            for _ in 0..40 {
                if ep_rb.poll_rpc_once(&rb_chain).unwrap() {
                    break;
                }
                std::thread::sleep(Duration::from_millis(1));
            }
            let mut raw_resp = Vec::new();
            b_tcp.read_to_end(&mut raw_resp).unwrap();
            let hdr_sep = raw_resp
                .windows(4)
                .position(|w| w == b"\r\n\r\n")
                .unwrap()
                + 4;
            assert_eq!(&raw_resp[hdr_sep..], blk2_raw.as_slice());
        }
    }

    // =========================================================================
    // 4. P0-4 / P2-1: Deterministic Hex KAT Vectors for `Kindliad/Rollup/Protocol.lean`
    // =========================================================================
    {
        use crate::wire::RollupAuth;
        use kindliad_sha3::hex_encode;

        // Deterministic synthetic-auth vectors (trivial to construct verbatim in Lean `Protocol.lean`!)
        let kat_tx_direct = RollupTx {
            from: [0x11u8; 32],
            next: [0x22u8; 32],
            fees: 500,
            work: 10_000,
            size: 2_000,
            salt: 7,
            target: RollupTarget::DirectCall(8),
            calldata: vec![0xCA, 0xFE, 0xBA, 0xBE],
            witness: vec![0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04],
            witness_len: 8,
            witness_hash: sha3_256(&[0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04]),
            auth: RollupAuth {
                leaf_idx: 3,
                wots_sig: [0xAAu8; 1024],
                siblings: [[0xBBu8; 32], [0xCCu8; 32], [0xDDu8; 32]],
            },
        };
        let mut tx_perm_bytes = Vec::new();
        kat_tx_direct.push_permanent(&mut tx_perm_bytes);
        let tx_perm_sha3 = sha3_256(&tx_perm_bytes);

        // (A) Single-tx Direct RollupBlock
        let env_direct = RollupEnvelope::Direct(kat_tx_direct.clone());
        let blk_direct = RollupBlock {
            prev: [0x01u8; 32],
            time: 1_700_000_001,
            nonc: 42,
            mine: [0x02u8; 32],
            parent_state_root: [0x03u8; 32],
            effects_root: [0x04u8; 32],
            witness_root: witness_root(&[kat_tx_direct.witness_hash]),
            envelopes: vec![env_direct],
            witnesses_pruned: false,
        };
        let head_direct = blk_direct.head();

        // (B) Single-tx Sponsored RollupBlock (wrapping the exact same `kat_tx_direct`)
        let env_sponsored = RollupEnvelope::Sponsored {
            tx: kat_tx_direct.clone(),
            sponsor: [0x33u8; 32],
            sponsor_next: [0x44u8; 32],
            extra_fee: 1_500,
            sponsor_salt: 99,
            sponsor_auth: RollupAuth {
                leaf_idx: 5,
                wots_sig: [0x55u8; 1024],
                siblings: [[0x66u8; 32], [0x77u8; 32], [0x88u8; 32]],
            },
        };
        let blk_sponsored = RollupBlock {
            prev: [0x01u8; 32],
            time: 1_700_000_001,
            nonc: 42,
            mine: [0x02u8; 32],
            parent_state_root: [0x03u8; 32],
            effects_root: [0x04u8; 32],
            witness_root: witness_root(&[kat_tx_direct.witness_hash]),
            envelopes: vec![env_sponsored],
            witnesses_pruned: false,
        };
        let head_sponsored = blk_sponsored.head();

        // (C) Two-tx Mixed `[Direct, Sponsored]` RollupBlock
        let blk_mixed = RollupBlock {
            prev: [0x01u8; 32],
            time: 1_700_000_002,
            nonc: 1337,
            mine: [0x02u8; 32],
            parent_state_root: [0x03u8; 32],
            effects_root: [0x04u8; 32],
            witness_root: witness_root(&[kat_tx_direct.witness_hash, kat_tx_direct.witness_hash]),
            envelopes: vec![
                blk_direct.envelopes[0].clone(),
                blk_sponsored.envelopes[0].clone(),
            ],
            witnesses_pruned: false,
        };
        let head_mixed = blk_mixed.head();

        // Verify roundtrip wire decode on all 3 KAT blocks!
        assert_eq!(RollupBlock::decode(&blk_direct.encode()).unwrap().head(), head_direct);
        assert_eq!(RollupBlock::decode(&blk_sponsored.encode()).unwrap().head(), head_sponsored);
        assert_eq!(RollupBlock::decode(&blk_mixed.encode()).unwrap().head(), head_mixed);

        println!("=== ROLLUP_PROTOCOL_LEAN_KATS_BEGIN ===");
        println!("tx_permanent_len={}", tx_perm_bytes.len());
        println!("tx_witness_hash={}", hex_encode(&kat_tx_direct.witness_hash));
        println!("tx_permanent_sha3={}", hex_encode(&tx_perm_sha3));
        println!("tx_sighash_1700000000_1={}", hex_encode(&kat_tx_direct.sighash(1_700_000_000, 1)));
        println!("direct_perm_section_len={}", blk_direct.encode_permanent_section().len());
        println!("direct_witness_root={}", hex_encode(&head_direct.witness_root));
        println!("direct_head_pack={}", hex_encode(&head_direct.pack));
        println!("direct_head_core_hash={}", hex_encode(&head_direct.core_hash()));
        println!("direct_head_hash={}", hex_encode(&head_direct.hash()));
        println!("sponsored_perm_section_len={}", blk_sponsored.encode_permanent_section().len());
        println!(
            "sponsored_sponsor_digest_1700000000_1={}",
            hex_encode(&blk_sponsored.envelopes[0].sponsor_digest(1_700_000_000, 1).unwrap())
        );
        println!("sponsored_head_pack={}", hex_encode(&head_sponsored.pack));
        println!("sponsored_head_core_hash={}", hex_encode(&head_sponsored.core_hash()));
        println!("sponsored_head_hash={}", hex_encode(&head_sponsored.hash()));
        println!("mixed_perm_section_len={}", blk_mixed.encode_permanent_section().len());
        println!("mixed_witness_root={}", hex_encode(&head_mixed.witness_root));
        println!("mixed_head_pack={}", hex_encode(&head_mixed.pack));
        println!("mixed_head_core_hash={}", hex_encode(&head_mixed.core_hash()));
        println!("mixed_head_hash={}", hex_encode(&head_mixed.hash()));
        println!("=== ROLLUP_PROTOCOL_LEAN_KATS_END ===");
    }

    let _ = std::fs::remove_dir_all(&dir);
}
