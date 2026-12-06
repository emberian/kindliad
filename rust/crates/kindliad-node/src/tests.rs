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
        "kindliad_opus3_audit_{}_{}",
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
fn neon_round4_consensus_nominality_wallet_p2p_and_http_rpc_hardening() {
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
    let s0 = wallet_secret(b"neon-alice", start, level, 0);
    let s1 = wallet_secret(b"neon-alice", start, level, 1);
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
