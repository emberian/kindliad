//! Crash-safe append-only [`BlockStore`] (`F_FULLFSYNC` / `fdatasync` + torn-tail recovery,
//! never trusting unverified cached signing keys on disk) and durable anti-clone [`WalletLatch`]
//! (`O_NOFOLLOW`, `0600`, `flock(LOCK_EX | LOCK_NB)`, `st_dev || st_ino` inode seal).

use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use kindliad_sha3::{sha3_256, Hash};

use crate::chain::{AddResult, Chain};
use crate::wire::{Block, Tx, BLOCK_BYTES, BLOCK_SIZE, TX_BYTES};

const BLOCK_STORE_MAGIC: &[u8; 8] = b"KNDBLK01";
const WALLET_LOCK_MAGIC: &[u8; 8] = b"KNDWLCK1";
const WALLET_STATE_MAGIC: &[u8; 8] = b"KNDWSTT1";

#[cfg(unix)]
unsafe extern "C" {
    fn flock(fd: core::ffi::c_int, operation: core::ffi::c_int) -> core::ffi::c_int;
    #[cfg(target_os = "macos")]
    fn fcntl(fd: core::ffi::c_int, cmd: core::ffi::c_int, ...) -> core::ffi::c_int;
    #[cfg(target_os = "linux")]
    fn fdatasync(fd: core::ffi::c_int) -> core::ffi::c_int;
}

/// Force-drain volatile disk caches (`fcntl(F_FULLFSYNC)` on macOS, `fdatasync` on Linux).
pub fn full_fsync(file: &File) -> io::Result<()> {
    #[cfg(target_os = "macos")]
    {
        use std::os::fd::AsRawFd;
        const F_FULLFSYNC: core::ffi::c_int = 51;
        if unsafe { fcntl(file.as_raw_fd(), F_FULLFSYNC) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::AsRawFd;
        if unsafe { fdatasync(file.as_raw_fd()) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        file.sync_all()
    }
}

/// Sync the parent directory of `path` so file creation/rename is durable across power loss.
pub fn sync_parent_dir(path: &Path) -> io::Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let dir = File::open(parent)?;
    dir.sync_all()
}

/// Platform `O_NOFOLLOW | O_NONBLOCK` flags (zero external crates).
const fn nofollow_nonblock_flags() -> Option<i32> {
    #[cfg(target_os = "macos")]
    {
        Some(0x100 | 0x4)
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        Some(0x20000 | 0x800)
    }
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        Some(0x8000 | 0x800)
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))
    )))]
    {
        None
    }
}

fn no_follow_0600() -> io::Result<OpenOptions> {
    let flags = nofollow_nonblock_flags().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::Unsupported,
            "no-follow durable open unavailable on this platform",
        )
    })?;
    let mut opts = OpenOptions::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600).custom_flags(flags);
        Ok(opts)
    }
    #[cfg(not(unix))]
    {
        let _ = flags;
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "unix required",
        ))
    }
}

fn check_private_mode(meta: &fs::Metadata) -> io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if meta.permissions().mode() & 0o077 != 0 {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "wallet file must have 0600 permissions",
            ));
        }
    }
    Ok(())
}

fn dev_ino_bytes(meta: &fs::Metadata) -> [u8; 16] {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let mut out = [0u8; 16];
        out[..8].copy_from_slice(&meta.dev().to_le_bytes());
        out[8..].copy_from_slice(&meta.ino().to_le_bytes());
        out
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        [0u8; 16]
    }
}

fn read_os_random(dst: &mut [u8]) -> io::Result<()> {
    let mut f = File::open("/dev/urandom")?;
    f.read_exact(dst)
}

// ============================================================================
// 1. Crash-Safe Append-Only BlockStore (with Torn-Tail Recovery)
// ============================================================================

/// Append-only block log with 8-byte SHA3-256 record trailers and torn-tail recovery.
///
/// Unlike caching opened signing keys on disk, this store records ONLY raw block bytes and a
/// framing checksum: on startup every block is re-verified from scratch (PoW + WOTS via SIMD),
/// so a tampered disk file can never smuggle an unsigned transaction.
pub struct BlockStore {
    file: File,
    valid_len: u64,
}

impl BlockStore {
    /// Open or create a block store at `path`, scanning all intact records and truncating any
    /// crash-torn trailing bytes. Returns `(store, recovered_raw_blocks, truncated_bytes)`.
    pub fn open_and_recover(path: &Path) -> io::Result<(Self, Vec<Vec<u8>>, u64)> {
        let mut file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .open(path)?;
        let total_len = file.metadata()?.len();
        if total_len == 0 {
            file.write_all(BLOCK_STORE_MAGIC)?;
            full_fsync(&file)?;
            sync_parent_dir(path)?;
            return Ok((
                Self {
                    file,
                    valid_len: BLOCK_STORE_MAGIC.len() as u64,
                },
                Vec::new(),
                0,
            ));
        }

        let mut magic = [0u8; 8];
        if total_len < 8 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "corrupt block store header",
            ));
        }
        file.seek(SeekFrom::Start(0))?;
        file.read_exact(&mut magic)?;
        if &magic != BLOCK_STORE_MAGIC {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "bad block store magic",
            ));
        }

        let mut pos = 8u64;
        let mut blocks = Vec::new();
        while pos.checked_add(8).is_some_and(|end| end <= total_len) {
            let mut len_buf = [0u8; 8];
            if file.read_exact(&mut len_buf).is_err() {
                break;
            }
            let blen = u64::from_le_bytes(len_buf);
            // Sanity bound: a Kindelia block is at most BLOCK_BYTES + BLOCK_SIZE (16,472 bytes)
            let Some(record_end) = pos
                .checked_add(8)
                .and_then(|p| p.checked_add(blen))
                .and_then(|p| p.checked_add(8))
            else {
                break;
            };
            if blen < BLOCK_BYTES
                || blen > BLOCK_BYTES + BLOCK_SIZE
                || record_end > total_len
            {
                break;
            }
            let Ok(blen_usize) = usize::try_from(blen) else {
                break;
            };
            let mut raw = vec![0u8; blen_usize];
            if file.read_exact(&mut raw).is_err() {
                break;
            }
            let mut csum = [0u8; 8];
            if file.read_exact(&mut csum).is_err() {
                break;
            }
            let expected = record_checksum(&raw);
            if csum != expected || Block::decode(&raw).is_none() {
                break;
            }
            blocks.push(raw);
            pos = record_end;
        }

        let truncated = total_len.saturating_sub(pos);
        if truncated > 0 {
            file.set_len(pos)?;
            full_fsync(&file)?;
        }
        file.seek(SeekFrom::Start(pos))?;

        Ok((
            Self {
                file,
                valid_len: pos,
            },
            blocks,
            truncated,
        ))
    }

    /// Open or create a block store at `path`, truncate any crash-torn trailing bytes, and
    /// re-verify EVERY recovered block from scratch against `chain` (PoW + ASERT + WOTS
    /// signatures + NanoBend execution, including side-fork blocks), substantiating `H2`.
    pub fn open_and_verify(path: &Path, chain: &mut Chain) -> io::Result<(Self, usize, u64)> {
        let (store, raw_blocks, truncated) = Self::open_and_recover(path)?;
        let mut verified = 0usize;
        for raw in &raw_blocks {
            let Some(blk) = Block::decode(raw) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "stored block failed wire decode",
                ));
            };
            let bhash = blk.hash();
            let res = chain.add_block(raw, None);
            if !matches!(res, AddResult::Took | AddResult::Have) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("stored block rejected by consensus header/PoW check ({res:?})"),
                ));
            }
            let Some(&place) = chain.index.get(&bhash) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "stored block missing from chain index",
                ));
            };
            if !chain.verify_link_applied(place) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "stored block failed WOTS signature or state execution verification",
                ));
            }
            verified += 1;
        }
        Ok((store, verified, truncated))
    }

    /// Append one block record durably (`F_FULLFSYNC` / `fdatasync`).
    pub fn append_block(&mut self, raw: &[u8]) -> io::Result<()> {
        let raw_len_u64 = raw.len() as u64;
        let added = 16u64.checked_add(raw_len_u64).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "block record length overflow")
        })?;
        let new_valid_len = self.valid_len.checked_add(added).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "block store offset overflow")
        })?;
        let len_le = raw_len_u64.to_le_bytes();
        let csum = record_checksum(raw);
        self.file.seek(SeekFrom::Start(self.valid_len))?;
        self.file.write_all(&len_le)?;
        self.file.write_all(raw)?;
        self.file.write_all(&csum)?;
        full_fsync(&self.file)?;
        self.valid_len = new_valid_len;
        Ok(())
    }

    pub fn valid_len(&self) -> u64 {
        self.valid_len
    }
}

fn record_checksum(raw: &[u8]) -> [u8; 8] {
    let h = sha3_256(raw);
    h[..8].try_into().unwrap()
}

fn tx_log_checksum(idx: u64, raw: &[u8]) -> [u8; 8] {
    let mut buf = Vec::with_capacity(8usize.saturating_add(raw.len()));
    buf.extend_from_slice(&idx.to_le_bytes());
    buf.extend_from_slice(raw);
    let h = sha3_256(&buf);
    h[..8].try_into().unwrap()
}

// ============================================================================
// 2. Durable Anti-Clone One-Time-Key WalletLatch
// ============================================================================

/// One-time-key wallet latch enforcing strict monotonic WOTS signing with anti-copy inode sealing.
///
/// Protection properties:
/// 1. Sidecar `.lock` opened with `O_NOFOLLOW | O_NONBLOCK`, `0600`, exclusive `flock(LOCK_EX | LOCK_NB)`.
/// 2. `.lock` header stores `WALLET_LOCK_MAGIC(8) || random_seal(8) || st_dev_le8 || st_ino_le8`.
/// 3. State file binds the exact same `seal(8) || st_dev_le8 || st_ino_le8` and monotonic `next_index`.
/// 4. Copying wallet files to another path/inode (clone/backup restore) fails closed with
///    `InvalidData` so a copied wallet can NEVER silently double-sign a Winternitz one-time key!
/// 5. Before returning any signed `Tx`, the incremented `next_index` and raw signed Tx are
///    durably persisted with `full_fsync`.
pub struct WalletLatch {
    state_path: PathBuf,
    lock_path: PathBuf,
    lock_file: File,
    seal: [u8; 8],
    inode: [u8; 16],
    master_secret: Hash,
    start: u64,
    level: u32,
    next_index: u64,
    latched_log: Vec<(u64, Vec<u8>)>,
    poisoned: bool,
}

fn lock_path_for(state_path: &Path) -> PathBuf {
    let mut s = state_path.as_os_str().to_os_string();
    s.push(".lock");
    s.into()
}

fn verify_fd_matches_path(file: &File, path: &Path) -> io::Result<fs::Metadata> {
    let held = file.metadata()?;
    check_private_mode(&held)?;
    let named = fs::symlink_metadata(path)?;
    if !held.is_file() || !named.is_file() || dev_ino_bytes(&held) != dev_ino_bytes(&named) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "wallet sidecar path/inode mismatch (possible copy or swap)",
        ));
    }
    check_private_mode(&named)?;
    Ok(held)
}

impl WalletLatch {
    /// Provision a brand-new durable wallet at `state_path` for network `(start, level)`.
    pub fn create_new(
        state_path: impl Into<PathBuf>,
        master_secret: Hash,
        start: u64,
        level: u32,
    ) -> io::Result<Self> {
        let state_path = state_path.into();
        let lock_path = lock_path_for(&state_path);
        if fs::symlink_metadata(&state_path).is_ok() {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "wallet state already exists",
            ));
        }

        let mut lock_file = no_follow_0600()?
            .read(true)
            .write(true)
            .create_new(true)
            .open(&lock_path)?;
        #[cfg(unix)]
        {
            use std::os::fd::AsRawFd;
            if unsafe { flock(lock_file.as_raw_fd(), 2 | 4) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        let meta = verify_fd_matches_path(&lock_file, &lock_path)?;
        let inode = dev_ino_bytes(&meta);
        let mut seal = [0u8; 8];
        read_os_random(&mut seal)?;

        let mut lock_hdr = [0u8; 32];
        lock_hdr[0..8].copy_from_slice(WALLET_LOCK_MAGIC);
        lock_hdr[8..16].copy_from_slice(&seal);
        lock_hdr[16..32].copy_from_slice(&inode);
        lock_file.write_all(&lock_hdr)?;
        full_fsync(&lock_file)?;
        sync_parent_dir(&lock_path)?;

        let mut latch = Self {
            state_path,
            lock_path,
            lock_file,
            seal,
            inode,
            master_secret,
            start,
            level,
            next_index: 0,
            latched_log: Vec::new(),
            poisoned: false,
        };
        latch.persist_state()?;
        Ok(latch)
    }

    /// Re-open an existing durable wallet. Fails closed if the `.lock` inode or seal was copied
    /// or altered.
    pub fn open_existing(state_path: impl Into<PathBuf>) -> io::Result<Self> {
        let state_path = state_path.into();
        let lock_path = lock_path_for(&state_path);
        let mut lock_file = no_follow_0600()?.read(true).write(true).open(&lock_path)?;
        #[cfg(unix)]
        {
            use std::os::fd::AsRawFd;
            if unsafe { flock(lock_file.as_raw_fd(), 2 | 4) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        let meta = verify_fd_matches_path(&lock_file, &lock_path)?;
        let inode = dev_ino_bytes(&meta);
        let mut lock_hdr = [0u8; 32];
        lock_file.read_exact(&mut lock_hdr)?;
        if &lock_hdr[0..8] != WALLET_LOCK_MAGIC || lock_hdr[16..32] != inode || meta.len() != 32 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet lock sidecar inode seal mismatch — refusing to open copied wallet",
            ));
        }
        let seal: [u8; 8] = lock_hdr[8..16].try_into().unwrap();

        let mut st_file = no_follow_0600()?.read(true).open(&state_path)?;
        let st_meta = verify_fd_matches_path(&st_file, &state_path)?;
        let total_len = st_meta.len();
        if !(88..=64 * 1024 * 1024).contains(&total_len) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "corrupt wallet state length",
            ));
        }
        let mut all = vec![0u8; total_len as usize];
        st_file.read_exact(&mut all)?;
        let buf = &all[..88];
        if &buf[0..8] != WALLET_STATE_MAGIC
            || buf[8..16] != seal
            || buf[16..32] != inode
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet state anti-clone seal mismatch",
            ));
        }
        let mut master_secret = [0u8; 32];
        master_secret.copy_from_slice(&buf[32..64]);
        let start = u64::from_le_bytes(buf[64..72].try_into().unwrap());
        let level = u32::from_le_bytes(buf[72..76].try_into().unwrap());
        let next_index = u64::from_le_bytes(buf[80..88].try_into().unwrap());

        let mut latched_log: Vec<(u64, Vec<u8>)> = Vec::new();
        let mut pos = 88usize;
        while pos < all.len() {
            let Some(min_end) = pos.checked_add(24) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "truncated wallet signed-tx log record",
                ));
            };
            if min_end > all.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "truncated wallet signed-tx log record",
                ));
            }
            let mid = pos + 8;
            let raw_start = pos + 16;
            let idx = u64::from_le_bytes(all[pos..mid].try_into().unwrap());
            let tlen = u64::from_le_bytes(all[mid..raw_start].try_into().unwrap());
            let Ok(tlen_usize) = usize::try_from(tlen) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid wallet signed-tx log length",
                ));
            };
            let Some(raw_end) = raw_start.checked_add(tlen_usize) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid wallet signed-tx log length",
                ));
            };
            let Some(rec_end) = raw_end.checked_add(8) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid wallet signed-tx log length",
                ));
            };
            if tlen < TX_BYTES || tlen > BLOCK_SIZE || rec_end > all.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid wallet signed-tx log length",
                ));
            }
            let raw = all[raw_start..raw_end].to_vec();
            let csum: [u8; 8] = all[raw_end..rec_end].try_into().unwrap();
            if csum != tx_log_checksum(idx, &raw)
                || Tx::decode_exact(&raw).is_none()
                || idx >= next_index
                || latched_log.iter().any(|(seen, _)| *seen == idx)
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "corrupt or out-of-invariant wallet signed-tx log entry",
                ));
            }
            latched_log.push((idx, raw));
            pos = rec_end;
        }

        Ok(Self {
            state_path,
            lock_path,
            lock_file,
            seal,
            inode,
            master_secret,
            start,
            level,
            next_index,
            latched_log,
            poisoned: false,
        })
    }

    fn verify_lock(&self) -> io::Result<()> {
        if self.poisoned {
            return Err(io::Error::other("wallet latch is poisoned"));
        }
        let meta = verify_fd_matches_path(&self.lock_file, &self.lock_path)?;
        if dev_ino_bytes(&meta) != self.inode || meta.len() != 32 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet lock inode changed",
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::FileExt;
            let mut hdr = [0u8; 32];
            self.lock_file.read_exact_at(&mut hdr, 0)?;
            if &hdr[0..8] != WALLET_LOCK_MAGIC
                || hdr[8..16] != self.seal
                || hdr[16..32] != self.inode
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "wallet lock header tampered",
                ));
            }
        }
        Ok(())
    }

    fn persist_state(&mut self) -> io::Result<()> {
        let mut tmp_name = self.state_path.as_os_str().to_os_string();
        tmp_name.push(".tmp");
        let tmp_path: PathBuf = tmp_name.into();

        let mut out = Vec::with_capacity(
            88usize.saturating_add(self.latched_log.len().saturating_mul(1200)),
        );
        let mut hdr = [0u8; 88];
        hdr[0..8].copy_from_slice(WALLET_STATE_MAGIC);
        hdr[8..16].copy_from_slice(&self.seal);
        hdr[16..32].copy_from_slice(&self.inode);
        hdr[32..64].copy_from_slice(&self.master_secret);
        hdr[64..72].copy_from_slice(&self.start.to_le_bytes());
        hdr[72..76].copy_from_slice(&self.level.to_le_bytes());
        hdr[80..88].copy_from_slice(&self.next_index.to_le_bytes());
        out.extend_from_slice(&hdr);
        for (idx, raw) in &self.latched_log {
            let csum = tx_log_checksum(*idx, raw);
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(&(raw.len() as u64).to_le_bytes());
            out.extend_from_slice(raw);
            out.extend_from_slice(&csum);
        }

        let mut f = no_follow_0600()?
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp_path)?;
        f.write_all(&out)?;
        full_fsync(&f)?;
        drop(f);
        fs::rename(&tmp_path, &self.state_path)?;
        sync_parent_dir(&self.state_path)?;
        Ok(())
    }

    /// Derive the `n`-th one-time WOTS secret (`kindelia.c` `wallet_nth`: `H(wallet | start | level | n)`).
    pub fn nth_secret(&self, n: u64) -> Hash {
        let mut buf = [0u8; 56];
        buf[0..32].copy_from_slice(&self.master_secret);
        buf[32..40].copy_from_slice(&self.start.to_le_bytes());
        buf[40..48].copy_from_slice(&(self.level as u64).to_le_bytes());
        buf[48..56].copy_from_slice(&n.to_le_bytes());
        sha3_256(&buf)
    }

    /// Wallet's genesis account address: `sign_key(nth_secret(0))`.
    pub fn address(&self) -> Hash {
        kindliad_sha3::sign_key(self.nth_secret(0))
    }

    #[inline]
    pub fn next_index(&self) -> u64 {
        self.next_index
    }

    /// Look up the durably persisted wire bytes of a previously signed transaction by index `idx`
    /// (`DurableWallet.latchedLog` / `rebroadcast` in `Kindliad/Crypto/Winternitz.lean`).
    pub fn latched_tx(&self, idx: u64) -> Option<&[u8]> {
        self.latched_log
            .iter()
            .find(|(i, _)| *i == idx)
            .map(|(_, raw)| raw.as_slice())
    }

    /// All durably logged `(idx, signed_tx_wire_bytes)` entries available for crash-safe rebroadcast.
    pub fn pending_txs(&self) -> &[(u64, Vec<u8>)] {
        &self.latched_log
    }

    /// Atomically sign `tx` with one-time key `n`, rotate `tx.next` to key `n + 1`, and durably
    /// persist BOTH `next_index = n + 1` and `(n, signed_tx_bytes)` via `full_fsync` + atomic
    /// rename BEFORE releasing any signature bytes to the caller!
    ///
    /// - Crash before `rename`: disk retains `next_index = n`, zero signature bytes ever left.
    /// - Crash after `rename` (pre-broadcast): `open_existing` recovers `(n, signed_tx_bytes)` in
    ///   [`Self::pending_txs`] / [`Self::latched_tx`] so key `n` is rebroadcast without re-signing.
    pub fn sign_next_tx(&mut self, tx: &mut Tx) -> io::Result<u64> {
        self.verify_lock()?;
        let n = self.next_index;
        let next_n = n.checked_add(1).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "wallet one-time key index overflow")
        })?;
        let cur_secret = self.nth_secret(n);
        let next_secret = self.nth_secret(next_n);
        let mut staged = tx.clone();
        staged.from = self.address();
        staged.next = kindliad_sha3::sign_key(next_secret);
        staged.sign_with(self.start, self.level, cur_secret);
        let raw = staged.encode();

        self.next_index = next_n;
        self.latched_log.push((n, raw));
        if let Err(e) = self.persist_state() {
            self.poisoned = true;
            return Err(e);
        }

        *tx = staged;
        Ok(n)
    }
}
