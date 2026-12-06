//! Crash-safe append-only [`BlockStore`] (`F_FULLFSYNC` / `fdatasync` + torn-tail recovery,
//! never trusting unverified cached signing keys on disk) and durable anti-clone [`WalletLatch`]
//! (`O_NOFOLLOW`, `0600`, `flock(LOCK_EX | LOCK_NB)`, `st_dev || st_ino` inode seal).

use std::collections::HashMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, IoSlice, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};

use kindliad_sha3::{sha3_256, Hash};

use crate::chain::{AddResult, Chain};
use crate::wire::{Block, Sha3Hasher, Tx, BLOCK_BYTES, BLOCK_SIZE, TX_BYTES};

const BLOCK_STORE_MAGIC: &[u8; 8] = b"KNDBLK01";
const WALLET_LOCK_MAGIC: &[u8; 8] = b"KNDWLCK2";
const WALLET_WAL_MAGIC: &[u8; 8] = b"KNDWWAL1";
const WALLET_LOCK_HDR_BYTES: usize = 80;
const MAX_BLOCK_RECORD_BYTES: u64 = 16 + BLOCK_BYTES + BLOCK_SIZE;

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

/// Sync the parent directory of `path` so file creation/rename is durable across power loss
/// (`fcntl(F_FULLFSYNC)` on macOS, `fdatasync`/`fsync` on Linux).
pub fn sync_parent_dir(path: &Path) -> io::Result<()> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let dir = File::open(parent)?;
    match full_fsync(&dir) {
        Ok(()) => Ok(()),
        // Fall back to `sync_all` only on filesystems where `F_FULLFSYNC`/`fdatasync` rejects dir fds.
        Err(e) if matches!(e.raw_os_error(), Some(22 | 25 | 45)) => dir.sync_all(),
        Err(e) => Err(e),
    }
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

/// Fill `dst` from the OS CSPRNG (`/dev/urandom`).
pub fn os_random_bytes(dst: &mut [u8]) -> io::Result<()> {
    let mut f = File::open("/dev/urandom")?;
    f.read_exact(dst)
}

/// Sample 32 random bytes from the OS CSPRNG (`/dev/urandom`).
pub fn os_random_hash() -> io::Result<Hash> {
    let mut out = [0u8; 32];
    os_random_bytes(&mut out)?;
    Ok(out)
}

fn read_os_random(dst: &mut [u8]) -> io::Result<()> {
    os_random_bytes(dst)
}

fn write_all_vectored(file: &mut File, mut bufs: &mut [IoSlice<'_>]) -> io::Result<()> {
    IoSlice::advance_slices(&mut bufs, 0);
    while !bufs.is_empty() {
        match file.write_vectored(bufs) {
            Ok(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "failed to write whole vectored record",
                ));
            }
            Ok(n) => IoSlice::advance_slices(&mut bufs, n),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(e) => return Err(e),
        }
    }
    Ok(())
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
    at_valid_end: bool,
}

impl BlockStore {
    /// Open or create a block store at `path`, scanning all intact records via a 1 MiB buffered
    /// reader and truncating any crash-torn trailing bytes. Returns `(store, recovered_raw_blocks, truncated_bytes)`.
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
                    at_valid_end: true,
                },
                Vec::new(),
                0,
            ));
        }

        if total_len < 8 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "corrupt block store header",
            ));
        }
        file.seek(SeekFrom::Start(0))?;
        let mut reader = BufReader::with_capacity(1 << 20, &mut file);
        let mut magic = [0u8; 8];
        reader.read_exact(&mut magic)?;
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
            if reader.read_exact(&mut len_buf).is_err() {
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
            if reader.read_exact(&mut raw).is_err() {
                break;
            }
            let mut csum = [0u8; 8];
            if reader.read_exact(&mut csum).is_err() {
                break;
            }
            let expected = record_checksum(&raw);
            if csum != expected || Block::decode(&raw).is_none() {
                break;
            }
            blocks.push(raw);
            pos = record_end;
        }
        drop(reader);

        let truncated = total_len.saturating_sub(pos);
        if truncated > 0 {
            if truncated > MAX_BLOCK_RECORD_BYTES {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "corrupt mid-file block store record (exceeds single-block torn tail bound)",
                ));
            }
            file.set_len(pos)?;
            full_fsync(&file)?;
        }
        file.seek(SeekFrom::Start(pos))?;

        Ok((
            Self {
                file,
                valid_len: pos,
                at_valid_end: true,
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
            let prev_best_work = chain.best_work();
            let (res, place_opt) = chain.add_block_with_place(raw, None);
            if !matches!(res, AddResult::Took | AddResult::Have) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("stored block rejected by consensus header/PoW check ({res:?})"),
                ));
            }
            let Some(place) = place_opt else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "stored block missing from chain index",
                ));
            };
            let would_extend_tip = chain.links[place].work > prev_best_work;
            if !chain.verify_link_applied(place) {
                // Fail closed if genesis or a canonical/heavier block is tampered (`tests.rs:753`),
                // while quarantining (`bad = true`) any legacy lower-work side-fork entry without
                // bricking node startup (`P0-2`).
                if would_extend_tip || chain.height() == 0 {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "stored block failed WOTS signature or state execution verification",
                    ));
                }
                continue;
            }
            verified += 1;
        }
        assert_eq!(
            chain.merkle.root_hash(chain.merkle_root),
            crate::state::state_root(&chain.heap, &chain.book, &chain.vt, chain.root),
            "MerkleArena root_hash diverged from canonical state_root after BlockStore::open_and_verify"
        );
        Ok((store, verified, truncated))
    }

    /// Append one block record durably via vectored `writev` + `F_FULLFSYNC` / `fdatasync`.
    pub fn append_block(&mut self, raw: &[u8]) -> io::Result<()> {
        let raw_len_u64 = raw.len() as u64;
        let added = 16u64.checked_add(raw_len_u64).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "block record length overflow")
        })?;
        let new_valid_len = self.valid_len.checked_add(added).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "block store offset overflow")
        })?;
        if !self.at_valid_end {
            self.file.seek(SeekFrom::Start(self.valid_len))?;
            self.at_valid_end = true;
        }
        let len_le = raw_len_u64.to_le_bytes();
        let csum = record_checksum(raw);
        let mut bufs = [
            IoSlice::new(&len_le),
            IoSlice::new(raw),
            IoSlice::new(&csum),
        ];
        if let Err(e) = write_all_vectored(&mut self.file, &mut bufs) {
            let _ = self.file.set_len(self.valid_len);
            self.at_valid_end = false;
            return Err(e);
        }
        if let Err(e) = full_fsync(&self.file) {
            let _ = self.file.set_len(self.valid_len);
            self.at_valid_end = false;
            return Err(e);
        }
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
    let mut h = Sha3Hasher::new();
    h.update(&idx.to_le_bytes());
    h.update(raw);
    let dig = h.finalize();
    dig[..8].try_into().unwrap()
}

fn derive_nth_secret(master_secret: Hash, start: u64, level: u32, n: u64) -> Hash {
    let mut buf = [0u8; 56];
    buf[0..32].copy_from_slice(&master_secret);
    buf[32..40].copy_from_slice(&start.to_le_bytes());
    buf[40..48].copy_from_slice(&(level as u64).to_le_bytes());
    buf[48..56].copy_from_slice(&n.to_le_bytes());
    sha3_256(&buf)
}

// ============================================================================
// 2. Durable Anti-Clone One-Time-Key WalletLatch (O(1) Append-Only WAL)
// ============================================================================

/// One-time-key wallet latch enforcing strict monotonic WOTS signing with dual-inode anti-copy /
/// anti-restore sealing (`st_dev || st_ino` + `nlink == 1` on both `.lock` and WAL), monotonic
/// `reserved_next_index` high-water mark, and `O(1)` append-only write-ahead logging.
pub struct WalletLatch {
    state_path: PathBuf,
    lock_path: PathBuf,
    state_file: File,
    lock_file: File,
    seal: [u8; 8],
    inode: [u8; 16],
    state_inode: [u8; 16],
    master_secret: Hash,
    address: Hash,
    start: u64,
    level: u32,
    base_index: u64,
    next_index: u64,
    valid_len: u64,
    at_valid_end: bool,
    latched_log: Vec<(u64, Vec<u8>)>,
    latched_index: HashMap<u64, usize>,
    last_truncated_bytes: u64,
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
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if held.nlink() != 1 || named.nlink() != 1 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet file must not be hard-linked (nlink != 1)",
            ));
        }
    }
    check_private_mode(&named)?;
    Ok(held)
}

fn encode_wallet_lock_header(
    seal: [u8; 8],
    lock_inode: [u8; 16],
    state_inode: [u8; 16],
    pending_state_inode: [u8; 16],
    reserved_next_idx: u64,
) -> [u8; WALLET_LOCK_HDR_BYTES] {
    let mut hdr = [0u8; WALLET_LOCK_HDR_BYTES];
    hdr[0..8].copy_from_slice(WALLET_LOCK_MAGIC);
    hdr[8..16].copy_from_slice(&seal);
    hdr[16..32].copy_from_slice(&lock_inode);
    hdr[32..48].copy_from_slice(&state_inode);
    hdr[48..64].copy_from_slice(&pending_state_inode);
    hdr[64..72].copy_from_slice(&reserved_next_idx.to_le_bytes());
    let csum = record_checksum(&hdr[0..72]);
    hdr[72..80].copy_from_slice(&csum);
    hdr
}

fn decode_wallet_lock_header(
    hdr: &[u8; WALLET_LOCK_HDR_BYTES],
    expected_lock_inode: [u8; 16],
) -> io::Result<([u8; 8], [u8; 16], [u8; 16], u64)> {
    if &hdr[0..8] != WALLET_LOCK_MAGIC
        || hdr[16..32] != expected_lock_inode
        || hdr[72..80] != record_checksum(&hdr[0..72])
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "wallet lock sidecar inode/checksum seal mismatch — refusing to open copied or tampered wallet",
        ));
    }
    let seal: [u8; 8] = hdr[8..16].try_into().unwrap();
    let state_inode: [u8; 16] = hdr[32..48].try_into().unwrap();
    let pending_state_inode: [u8; 16] = hdr[48..64].try_into().unwrap();
    let reserved_next_idx = u64::from_le_bytes(hdr[64..72].try_into().unwrap());
    Ok((seal, state_inode, pending_state_inode, reserved_next_idx))
}

fn write_wallet_lock_header(
    lock_file: &mut File,
    seal: [u8; 8],
    lock_inode: [u8; 16],
    state_inode: [u8; 16],
    pending_state_inode: [u8; 16],
    reserved_next_idx: u64,
) -> io::Result<()> {
    let hdr = encode_wallet_lock_header(
        seal,
        lock_inode,
        state_inode,
        pending_state_inode,
        reserved_next_idx,
    );
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt;
        lock_file.write_all_at(&hdr, 0)?;
    }
    #[cfg(not(unix))]
    {
        lock_file.seek(SeekFrom::Start(0))?;
        lock_file.write_all(&hdr)?;
    }
    full_fsync(lock_file)
}

fn encode_wallet_wal_header(
    seal: [u8; 8],
    inode: [u8; 16],
    master_secret: Hash,
    start: u64,
    level: u32,
    base_index: u64,
) -> [u8; 88] {
    let mut hdr = [0u8; 88];
    hdr[0..8].copy_from_slice(WALLET_WAL_MAGIC);
    hdr[8..16].copy_from_slice(&seal);
    hdr[16..32].copy_from_slice(&inode);
    hdr[32..64].copy_from_slice(&master_secret);
    hdr[64..72].copy_from_slice(&start.to_le_bytes());
    hdr[72..76].copy_from_slice(&level.to_le_bytes());
    hdr[80..88].copy_from_slice(&base_index.to_le_bytes());
    hdr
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
                let err = io::Error::last_os_error();
                let _ = fs::remove_file(&lock_path);
                return Err(err);
            }
        }
        let meta = match verify_fd_matches_path(&lock_file, &lock_path) {
            Ok(m) => m,
            Err(e) => {
                let _ = fs::remove_file(&lock_path);
                return Err(e);
            }
        };
        let inode = dev_ino_bytes(&meta);
        let mut seal = [0u8; 8];
        if let Err(e) = read_os_random(&mut seal) {
            let _ = fs::remove_file(&lock_path);
            return Err(e);
        }

        let mut state_file = match no_follow_0600()?
            .read(true)
            .write(true)
            .create_new(true)
            .open(&state_path)
        {
            Ok(f) => f,
            Err(e) => {
                let _ = fs::remove_file(&lock_path);
                return Err(e);
            }
        };
        let state_meta = match verify_fd_matches_path(&state_file, &state_path) {
            Ok(m) => m,
            Err(e) => {
                let _ = fs::remove_file(&state_path);
                let _ = fs::remove_file(&lock_path);
                return Err(e);
            }
        };
        let state_inode = dev_ino_bytes(&state_meta);

        let hdr = encode_wallet_wal_header(seal, inode, master_secret, start, level, 0);
        if let Err(e) = state_file.write_all(&hdr).and_then(|()| full_fsync(&state_file)) {
            let _ = fs::remove_file(&state_path);
            let _ = fs::remove_file(&lock_path);
            return Err(e);
        }
        if let Err(e) = write_wallet_lock_header(&mut lock_file, seal, inode, state_inode, [0u8; 16], 0) {
            let _ = fs::remove_file(&state_path);
            let _ = fs::remove_file(&lock_path);
            return Err(e);
        }
        sync_parent_dir(&state_path)?;

        let address = kindliad_sha3::sign_key(derive_nth_secret(master_secret, start, level, 0));

        Ok(Self {
            state_path,
            lock_path,
            state_file,
            lock_file,
            seal,
            inode,
            state_inode,
            master_secret,
            address,
            start,
            level,
            base_index: 0,
            next_index: 0,
            valid_len: 88,
            at_valid_end: true,
            latched_log: Vec::new(),
            latched_index: HashMap::new(),
            last_truncated_bytes: 0,
            poisoned: false,
        })
    }

    /// Re-open an existing durable wallet, recovering all intact WAL records in `O(W)` and
    /// truncating ONLY an incomplete crash-torn un-committed tail record. Fails closed if either
    /// `.lock` or `state_path` inode/seal was copied, restored from backup, hard-linked, or if
    /// any committed WAL record (`< reserved_next_idx` or full-length `rec_end <= total_len`) is corrupt.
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
        if meta.len() != WALLET_LOCK_HDR_BYTES as u64 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet lock sidecar length mismatch — refusing to open wallet",
            ));
        }
        let inode = dev_ino_bytes(&meta);
        let mut lock_hdr = [0u8; WALLET_LOCK_HDR_BYTES];
        lock_file.read_exact(&mut lock_hdr)?;
        let (seal, locked_state_inode, pending_state_inode, reserved_next_idx) =
            decode_wallet_lock_header(&lock_hdr, inode)?;

        let mut state_file = no_follow_0600()?.read(true).write(true).open(&state_path)?;
        let st_meta = verify_fd_matches_path(&state_file, &state_path)?;
        let actual_state_inode = dev_ino_bytes(&st_meta);
        let matches_active = actual_state_inode == locked_state_inode;
        let matches_pending =
            pending_state_inode != [0u8; 16] && actual_state_inode == pending_state_inode;
        if !matches_active && !matches_pending {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet state inode mismatch (refusing to open backup-restored or replaced WAL)",
            ));
        }
        let total_len = st_meta.len();
        if total_len < 88 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "corrupt wallet state length",
            ));
        }
        state_file.seek(SeekFrom::Start(0))?;
        let mut reader = BufReader::with_capacity(64 * 1024, &mut state_file);
        let mut buf = [0u8; 88];
        reader.read_exact(&mut buf)?;
        if &buf[0..8] != WALLET_WAL_MAGIC
            || buf[8..16] != seal
            || buf[16..32] != inode
            || buf[76..80] != [0u8; 4]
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
        let base_index = u64::from_le_bytes(buf[80..88].try_into().unwrap());

        let mut latched_log: Vec<(u64, Vec<u8>)> = Vec::new();
        let mut latched_index: HashMap<u64, usize> = HashMap::new();
        let mut expected_idx = base_index;
        let mut pos = 88u64;
        let mut corrupt_complete_record = false;

        while pos < total_len {
            let Some(hdr_end) = pos.checked_add(16) else {
                corrupt_complete_record = true;
                break;
            };
            if hdr_end > total_len {
                // Incomplete <16-byte record header at EOF (crash-torn tail).
                break;
            }
            let mut rec_hdr = [0u8; 16];
            if reader.read_exact(&mut rec_hdr).is_err() {
                break;
            }
            let idx = u64::from_le_bytes(rec_hdr[0..8].try_into().unwrap());
            let tlen = u64::from_le_bytes(rec_hdr[8..16].try_into().unwrap());
            if !(TX_BYTES..=BLOCK_SIZE).contains(&tlen) {
                // If `rec_end` fits inside `total_len`, or if there are > 24 + BLOCK_SIZE bytes
                // left, or if `expected_idx < reserved_next_idx`, we fail closed below; an
                // incomplete un-committed crash tail at `expected_idx == reserved_next_idx` breaks here.
                if idx == expected_idx
                    && hdr_end
                        .checked_add(tlen)
                        .and_then(|p| p.checked_add(8))
                        .is_some_and(|re| re <= total_len)
                {
                    corrupt_complete_record = true;
                }
                break;
            }
            let Some(rec_end) = hdr_end
                .checked_add(tlen)
                .and_then(|p| p.checked_add(8))
            else {
                corrupt_complete_record = true;
                break;
            };
            if rec_end > total_len {
                // Incomplete partial record body/trailer at EOF (`rec_end > total_len`).
                break;
            }
            let Ok(tlen_usize) = usize::try_from(tlen) else {
                corrupt_complete_record = true;
                break;
            };
            let mut raw = vec![0u8; tlen_usize];
            if reader.read_exact(&mut raw).is_err() {
                corrupt_complete_record = true;
                break;
            }
            let mut csum = [0u8; 8];
            if reader.read_exact(&mut csum).is_err() {
                corrupt_complete_record = true;
                break;
            }
            if idx != expected_idx
                || csum != tx_log_checksum(idx, &raw)
                || Tx::decode_exact(&raw).is_none()
            {
                // Full-length record (`rec_end <= total_len`) failed index, checksum, or wire
                // decode — NEVER truncate a full-length corrupted record (`P1-2`)!
                corrupt_complete_record = true;
                break;
            }
            let next_exp = expected_idx.checked_add(1).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "wallet index overflow")
            })?;
            let slot = latched_log.len();
            latched_log.push((idx, raw));
            latched_index.insert(idx, slot);
            expected_idx = next_exp;
            pos = rec_end;
        }
        drop(reader);

        // Enforce strict WOTS key non-rewind (`P1-2`): NEVER open if WAL ends below `.lock`'s
        // committed high-water mark `reserved_next_idx`, or if any complete record was corrupted!
        if corrupt_complete_record || expected_idx < reserved_next_idx {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "corrupt wallet WAL record or missing committed transaction below reserved_next_index",
            ));
        }

        let trailing = total_len.saturating_sub(pos);
        if trailing > 0 {
            if trailing > 24 + BLOCK_SIZE {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "corrupt mid-file wallet WAL record",
                ));
            }
            state_file.set_len(pos)?;
            full_fsync(&state_file)?;
        }
        state_file.seek(SeekFrom::Start(pos))?;

        // If a crash occurred after `state_file` fsynced a complete record (so `expected_idx > reserved_next_idx`)
        // or right after `compact_through`'s `rename` (`matches_pending`), advance/heal `.lock` durably now.
        if expected_idx > reserved_next_idx || !matches_active || pending_state_inode != [0u8; 16] {
            write_wallet_lock_header(
                &mut lock_file,
                seal,
                inode,
                actual_state_inode,
                [0u8; 16],
                expected_idx,
            )?;
        }

        let address = kindliad_sha3::sign_key(derive_nth_secret(master_secret, start, level, 0));

        Ok(Self {
            state_path,
            lock_path,
            state_file,
            lock_file,
            seal,
            inode,
            state_inode: actual_state_inode,
            master_secret,
            address,
            start,
            level,
            base_index,
            next_index: expected_idx,
            valid_len: pos,
            at_valid_end: true,
            latched_log,
            latched_index,
            last_truncated_bytes: trailing,
            poisoned: false,
        })
    }

    fn verify_lock(&self) -> io::Result<()> {
        if self.poisoned {
            return Err(io::Error::other("wallet latch is poisoned"));
        }
        let meta = verify_fd_matches_path(&self.lock_file, &self.lock_path)?;
        if dev_ino_bytes(&meta) != self.inode || meta.len() != WALLET_LOCK_HDR_BYTES as u64 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet lock inode changed",
            ));
        }
        let st_meta = verify_fd_matches_path(&self.state_file, &self.state_path)?;
        if dev_ino_bytes(&st_meta) != self.state_inode {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "wallet state inode changed",
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::FileExt;
            let mut hdr = [0u8; WALLET_LOCK_HDR_BYTES];
            self.lock_file.read_exact_at(&mut hdr, 0)?;
            let (seal, locked_st_ino, _, reserved) = decode_wallet_lock_header(&hdr, self.inode)?;
            if seal != self.seal || locked_st_ino != self.state_inode || reserved != self.next_index
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "wallet lock header tampered",
                ));
            }
        }
        Ok(())
    }

    /// Bytes truncated by torn-tail recovery when this `WalletLatch` was opened (`0` if clean).
    #[inline]
    pub fn last_truncated_bytes(&self) -> u64 {
        self.last_truncated_bytes
    }

    /// Compact finalized WAL history strictly below `confirmed_before_idx` (`<= next_index`).
    pub fn compact_through(&mut self, confirmed_before_idx: u64) -> io::Result<()> {
        self.verify_lock()?;
        let new_base = confirmed_before_idx.min(self.next_index).max(self.base_index);
        if new_base == self.base_index {
            return Ok(());
        }

        let mut tmp_name = self.state_path.as_os_str().to_os_string();
        tmp_name.push(".tmp");
        let tmp_path: PathBuf = tmp_name.into();

        // Remove any stale `.tmp` so `create_new(true)` enforces fresh `0600` inode permissions (`P1-4`).
        match fs::remove_file(&tmp_path) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(e),
        }

        let retained: Vec<(u64, Vec<u8>)> = self
            .latched_log
            .iter()
            .filter(|(idx, _)| *idx >= new_base)
            .cloned()
            .collect();
        let mut out =
            Vec::with_capacity(88usize.saturating_add(retained.len().saturating_mul(1200)));
        out.extend_from_slice(&encode_wallet_wal_header(
            self.seal,
            self.inode,
            self.master_secret,
            self.start,
            self.level,
            new_base,
        ));
        for (idx, raw) in &retained {
            let csum = tx_log_checksum(*idx, raw);
            out.extend_from_slice(&idx.to_le_bytes());
            out.extend_from_slice(&(raw.len() as u64).to_le_bytes());
            out.extend_from_slice(raw);
            out.extend_from_slice(&csum);
        }

        let mut f = no_follow_0600()?
            .read(true)
            .write(true)
            .create_new(true)
            .open(&tmp_path)?;
        let tmp_meta = match verify_fd_matches_path(&f, &tmp_path) {
            Ok(m) => m,
            Err(e) => {
                let _ = fs::remove_file(&tmp_path);
                return Err(e);
            }
        };
        let new_state_inode = dev_ino_bytes(&tmp_meta);

        if let Err(e) = f.write_all(&out).and_then(|()| full_fsync(&f)) {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }

        // Pre-register `new_state_inode` in `.lock` before `rename` so mid-compaction power loss
        // remains crash-consistent while still rejecting arbitrary backup restores (`P1-1`).
        if let Err(e) = write_wallet_lock_header(
            &mut self.lock_file,
            self.seal,
            self.inode,
            self.state_inode,
            new_state_inode,
            self.next_index,
        ) {
            let _ = fs::remove_file(&tmp_path);
            self.poisoned = true;
            return Err(e);
        }

        if let Err(e) = fs::rename(&tmp_path, &self.state_path) {
            let _ = fs::remove_file(&tmp_path);
            let _ = write_wallet_lock_header(
                &mut self.lock_file,
                self.seal,
                self.inode,
                self.state_inode,
                [0u8; 16],
                self.next_index,
            );
            return Err(e);
        }

        // `state_path` now points to `new_state_inode`: any error past this point MUST poison!
        self.state_file = f;
        self.state_inode = new_state_inode;
        if let Err(e) = sync_parent_dir(&self.state_path)
            .and_then(|()| {
                write_wallet_lock_header(
                    &mut self.lock_file,
                    self.seal,
                    self.inode,
                    new_state_inode,
                    [0u8; 16],
                    self.next_index,
                )
            })
            .and_then(|()| self.state_file.seek(SeekFrom::Start(out.len() as u64)).map(|_| ()))
        {
            self.poisoned = true;
            return Err(e);
        }

        self.base_index = new_base;
        self.valid_len = out.len() as u64;
        self.at_valid_end = true;
        self.latched_index.clear();
        for (slot, (idx, _)) in retained.iter().enumerate() {
            self.latched_index.insert(*idx, slot);
        }
        self.latched_log = retained;
        Ok(())
    }

    /// Derive the `n`-th one-time WOTS secret (`kindelia.c` `wallet_nth`: `H(wallet | start | level | n)`).
    #[inline]
    pub fn nth_secret(&self, n: u64) -> Hash {
        derive_nth_secret(self.master_secret, self.start, self.level, n)
    }

    /// Wallet's cached genesis account address (`sign_key(nth_secret(0))`, `O(1)` / 0 SHA3 calls).
    #[inline]
    pub fn address(&self) -> Hash {
        self.address
    }

    #[inline]
    pub fn next_index(&self) -> u64 {
        self.next_index
    }

    /// `O(1)` lookup of the durably persisted wire bytes of a previously signed transaction by `idx`
    /// (`DurableWallet.latchedLog` / `rebroadcast` in `Kindliad/Crypto/Winternitz.lean`).
    #[inline]
    pub fn latched_tx(&self, idx: u64) -> Option<&[u8]> {
        self.latched_index
            .get(&idx)
            .map(|&slot| self.latched_log[slot].1.as_slice())
    }

    /// All durably logged `(idx, signed_tx_wire_bytes)` entries available for crash-safe rebroadcast.
    pub fn pending_txs(&self) -> &[(u64, Vec<u8>)] {
        &self.latched_log
    }

    /// Atomically sign `tx` with one-time key `n`, rotate `tx.next` to key `n + 1`, and durably
    /// append `(n, signed_tx_bytes)` to the WAL via vectored `writev` + `full_fsync` in `O(1)`
    /// BEFORE releasing any signature bytes to the caller!
    pub fn sign_next_tx(&mut self, tx: &mut Tx) -> io::Result<u64> {
        if tx.wire_bytes() > BLOCK_SIZE {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "transaction wire size exceeds BLOCK_SIZE (16,384 bytes)",
            ));
        }
        self.verify_lock()?;
        let n = self.next_index;
        let next_n = n.checked_add(1).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "wallet one-time key index overflow")
        })?;
        let cur_secret = self.nth_secret(n);
        let next_secret = self.nth_secret(next_n);
        let mut staged = tx.clone();
        staged.from = self.address;
        staged.next = kindliad_sha3::sign_key(next_secret);
        staged.sign_with(self.start, self.level, cur_secret);
        let raw = staged.encode();
        if raw.len() as u64 > BLOCK_SIZE {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "encoded transaction exceeds BLOCK_SIZE (16,384 bytes)",
            ));
        }

        let rec_bytes = 24u64.checked_add(raw.len() as u64).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "wallet WAL record size overflow")
        })?;
        let new_valid_len = self.valid_len.checked_add(rec_bytes).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "wallet WAL offset overflow")
        })?;

        if !self.at_valid_end {
            if let Err(e) = self.state_file.seek(SeekFrom::Start(self.valid_len)) {
                self.poisoned = true;
                return Err(e);
            }
            self.at_valid_end = true;
        }

        let idx_le = n.to_le_bytes();
        let len_le = (raw.len() as u64).to_le_bytes();
        let csum = tx_log_checksum(n, &raw);
        let mut bufs = [
            IoSlice::new(&idx_le),
            IoSlice::new(&len_le),
            IoSlice::new(&raw),
            IoSlice::new(&csum),
        ];
        if let Err(e) = write_all_vectored(&mut self.state_file, &mut bufs) {
            let _ = self.state_file.set_len(self.valid_len);
            self.at_valid_end = false;
            self.poisoned = true;
            return Err(e);
        }
        if let Err(e) = full_fsync(&self.state_file) {
            self.at_valid_end = false;
            self.poisoned = true;
            return Err(e);
        }
        // Durably advance `reserved_next_idx` in `.lock` BEFORE releasing any WOTS signature bytes!
        if let Err(e) = write_wallet_lock_header(
            &mut self.lock_file,
            self.seal,
            self.inode,
            self.state_inode,
            [0u8; 16],
            next_n,
        ) {
            self.poisoned = true;
            return Err(e);
        }

        self.valid_len = new_valid_len;
        self.next_index = next_n;
        let slot = self.latched_log.len();
        self.latched_log.push((n, raw));
        self.latched_index.insert(n, slot);

        *tx = staged;
        Ok(n)
    }
}
