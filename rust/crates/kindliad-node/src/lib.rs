//! Wire-compatible `kindliad` consensus node library: wire codecs, canonical SHA3-256 crit-bit
//! state trie + `WitnessedReceipt`, `tx_apply` / `block_apply` over 1-pass Native JIT or
//! Reference Interpreter, ASERT fork choice, crash-safe `BlockStore` + `WalletLatch`, and P2P/RPC.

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
    json_escape, validate_mempool_tx, Mempool, MempoolReject, NodeEndpoint, PeerEntry, PeerManager,
    Penalty, RequestBackoff, SubnetBucket, TrafficClass, COOKIE_ROTATION_INTERVAL,
    DEFAULT_RPC_PORT, DEFAULT_UDP_PORT, MAX_PEERS, MAX_PEERS_PER_SUBNET,
};
pub use state::{
    check_main_sig, check_main_sig_in_scope, data_val, def_init, def_main, effects_root,
    encode_entry, encode_nat, encode_val, encode_val_with_body_types, encode_val_with_scratch,
    entry_digest, entry_digest_scratch, entry_digest_user, hash_val, map_none, state_get,
    state_put, state_root, state_set, state_take, trie_empty_hash, trie_leaf_hash, trie_node_hash,
    type_body, val_see_hash, vm_init, Entry, MerkleArena, TxFailTag, TxReceipt, VmTypes,
    WitnessedReceipt, EMPTY_CHAIN_TAG, EMPTY_DATA, GENESIS_SOURCE, RECEIPT_BYTES,
    RECEIPT_DOMAIN_TAG, SIZE_USER,
};
pub use storage::{
    full_fsync, os_random_bytes, os_random_hash, sync_parent_dir, BlockStore, WalletLatch,
};
pub use wire::{
    block_reward, max_fragments_for_kind, Block, Head, NetMsg, PeerReassembler, Sha3Hasher, Tx,
    BLOCK_BYTES, BLOCK_SIZE, BLOCK_WORK, CHUNK_MAX, HALVE_SHIFT, HEAD_BYTES, KI, LEAD_SECS,
    MAX_PACKET_COUNT, PACKET_MAX, REASSEMBLY_TTL, REWARD_KI, TX_BYTES,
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

/// Encode source text as a NanoBend `Data` list literal (`+(0x..., ... -$)`) for a `Defn` action.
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
    use kindliad_sha3::hash_numb as n;
    format!("({}, {}, {}, {})", n(h, 0), n(h, 1), n(h, 2), n(h, 3))
}

#[cfg(test)]
mod tests;
