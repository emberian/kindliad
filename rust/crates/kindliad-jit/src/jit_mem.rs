//! Minimal `libc`-free POSIX FFI for executable W^X JIT pages (`MAP_JIT` +
//! `pthread_jit_write_protect_np` + `sys_icache_invalidate` on macOS, `mmap`/`mprotect` on Linux)
//! and demand-paged `mmap` arenas.

use core::ffi::c_void;
use std::io;
use std::ptr::NonNull;

const PROT_READ: i32 = 1;
const PROT_WRITE: i32 = 2;
const PROT_EXEC: i32 = 4;

#[cfg(target_os = "macos")]
const MAP_PRIVATE: i32 = 0x0002;
#[cfg(target_os = "macos")]
const MAP_ANON: i32 = 0x1000;
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
const MAP_JIT: i32 = 0x0800;
#[cfg(target_os = "macos")]
const MAP_NORESERVE_DATA: i32 = 0;

#[cfg(target_os = "linux")]
const MAP_PRIVATE: i32 = 0x0002;
#[cfg(target_os = "linux")]
const MAP_ANON: i32 = 0x0020;
#[cfg(target_os = "linux")]
const MAP_NORESERVE_DATA: i32 = 0x4000;

const MAP_FAILED: *mut c_void = !0usize as *mut c_void;

unsafe extern "C" {
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        offset: i64,
    ) -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
    fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn pthread_jit_write_protect_np(enabled: i32);

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn sys_icache_invalidate(start: *mut c_void, len: usize);

    #[cfg(all(unix, not(target_arch = "aarch64"), not(target_arch = "x86_64")))]
    fn __clear_cache(start: *mut c_void, end: *mut c_void);
}

#[inline]
fn page_align_up(len: usize) -> io::Result<usize> {
    let page = 16384usize; // safe multiple of both 4 KiB and 16 KiB pages
    len.max(1)
        .checked_add(page - 1)
        .map(|n| n & !(page - 1))
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "mmap length overflow"))
}

/// Demand-paged read-write anonymous `mmap` arena (automatically `munmap`ped on drop).
///
/// Intentionally `Send` without `Sync` because [`MmapArena::as_mut_ptr`] exposes raw mutable
/// access without internal synchronization.
pub struct MmapArena {
    ptr: NonNull<u8>,
    len: usize,
}

unsafe impl Send for MmapArena {}

impl MmapArena {
    pub fn new(min_bytes: usize) -> io::Result<Self> {
        let len = page_align_up(min_bytes)?;
        let raw = unsafe {
            mmap(
                core::ptr::null_mut(),
                len,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANON | MAP_NORESERVE_DATA,
                -1,
                0,
            )
        };
        if raw == MAP_FAILED || raw.is_null() {
            return Err(io::Error::last_os_error());
        }
        Ok(Self {
            ptr: NonNull::new(raw.cast::<u8>()).unwrap(),
            len,
        })
    }

    #[inline]
    pub fn as_ptr(&self) -> *const u8 {
        self.ptr.as_ptr()
    }

    #[inline]
    pub fn as_mut_ptr(&self) -> *mut u8 {
        self.ptr.as_ptr()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }
}

impl Drop for MmapArena {
    fn drop(&mut self) {
        unsafe {
            let _ = munmap(self.ptr.as_ptr().cast::<c_void>(), self.len);
        }
    }
}

/// W^X-compliant executable JIT code buffer (`MAP_JIT` on macOS, `mprotect` RW -> RX on Linux).
pub struct JitCodeBuffer {
    ptr: NonNull<u8>,
    cap: usize,
    written: usize,
    #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
    is_writable: bool,
}

unsafe impl Send for JitCodeBuffer {}
unsafe impl Sync for JitCodeBuffer {}

impl JitCodeBuffer {
    /// Allocate a W^X-safe executable buffer of at least `min_bytes`.
    pub fn new(min_bytes: usize) -> io::Result<Self> {
        let cap = page_align_up(min_bytes)?;
        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        let (prot, flags) = (
            PROT_READ | PROT_WRITE | PROT_EXEC,
            MAP_PRIVATE | MAP_ANON | MAP_JIT,
        );
        #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
        let (prot, flags) = (PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON);

        let raw = unsafe { mmap(core::ptr::null_mut(), cap, prot, flags, -1, 0) };
        if raw == MAP_FAILED || raw.is_null() {
            return Err(io::Error::last_os_error());
        }
        Ok(Self {
            ptr: NonNull::new(raw.cast::<u8>()).unwrap(),
            cap,
            written: 0,
            #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
            is_writable: true,
        })
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.cap
    }

    #[inline]
    pub fn base_ptr(&self) -> *const u8 {
        self.ptr.as_ptr()
    }

    /// Write compiled machine code bytes under proper W^X protection and flush instruction cache.
    pub fn publish(&mut self, bytes: &[u8]) -> io::Result<()> {
        if bytes.len() > self.cap {
            return Err(io::Error::new(
                io::ErrorKind::OutOfMemory,
                "JIT code exceeds executable buffer capacity",
            ));
        }

        #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
        unsafe {
            pthread_jit_write_protect_np(0);
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), self.ptr.as_ptr(), bytes.len());
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(self.ptr.as_ptr().cast::<c_void>(), bytes.len());
        }

        #[cfg(not(all(target_os = "macos", target_arch = "aarch64")))]
        unsafe {
            if !self.is_writable {
                if mprotect(
                    self.ptr.as_ptr().cast::<c_void>(),
                    self.cap,
                    PROT_READ | PROT_WRITE,
                ) != 0
                {
                    return Err(io::Error::last_os_error());
                }
                self.is_writable = true;
            }
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), self.ptr.as_ptr(), bytes.len());
            if mprotect(
                self.ptr.as_ptr().cast::<c_void>(),
                self.cap,
                PROT_READ | PROT_EXEC,
            ) != 0
            {
                return Err(io::Error::last_os_error());
            }
            self.is_writable = false;
            #[cfg(target_arch = "aarch64")]
            {
                // Query architectural minimum cache line sizes from CTR_EL0.
                let ctr: u64;
                core::arch::asm!(
                    "mrs {ctr}, ctr_el0",
                    ctr = out(reg) ctr,
                    options(nomem, nostack, preserves_flags)
                );
                let dline = 4usize << ((ctr >> 16) & 0xF);
                let iline = 4usize << (ctr & 0xF);
                let base = self.ptr.as_ptr() as usize;
                let end = base + bytes.len();
                let mut p = base & !(dline - 1);
                while p < end {
                    core::arch::asm!("dc cvau, {p}", p = in(reg) p, options(nostack));
                    p += dline;
                }
                core::arch::asm!("dsb ish", options(nostack));
                let mut p = base & !(iline - 1);
                while p < end {
                    core::arch::asm!("ic ivau, {p}", p = in(reg) p, options(nostack));
                    p += iline;
                }
                core::arch::asm!("dsb ish; isb", options(nostack));
            }
            #[cfg(all(unix, not(target_arch = "aarch64"), not(target_arch = "x86_64")))]
            {
                let start = self.ptr.as_ptr().cast::<c_void>();
                let end = self.ptr.as_ptr().add(bytes.len()).cast::<c_void>();
                __clear_cache(start, end);
            }
        }

        self.written = bytes.len();
        Ok(())
    }
}

impl Drop for JitCodeBuffer {
    fn drop(&mut self) {
        unsafe {
            let _ = munmap(self.ptr.as_ptr().cast::<c_void>(), self.cap);
        }
    }
}
