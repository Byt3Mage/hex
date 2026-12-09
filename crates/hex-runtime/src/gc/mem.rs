//! Bounds-checked little-endian access to VM linear memory.
//!
//! Every access that falls outside memory becomes a `MemoryOOB` trap. Inconsistent
//! collector metadata can therefore stop a task, but it can never panic the host.

use hex_vm::{Trap, word};

pub type R<T> = Result<T, Trap>;

pub struct Mem<'a>(pub &'a mut [u8]);

/// The little-endian word at `addr` in `memory`, read without borrowing it mutably.
#[inline(always)]
pub fn read64(memory: &[u8], addr: usize) -> R<u64> {
    match memory.get(addr..).and_then(|s| s.first_chunk::<8>()) {
        Some(bytes) => Ok(u64::from_le_bytes(*bytes)),
        None => Err(Trap::MemoryOOB),
    }
}

impl Mem<'_> {
    #[inline(always)]
    fn read<const N: usize>(&self, addr: usize) -> R<[u8; N]> {
        match self.0.get(addr..).and_then(|s| s.first_chunk::<N>()) {
            Some(bytes) => Ok(*bytes),
            None => Err(Trap::MemoryOOB),
        }
    }

    #[inline(always)]
    fn write<const N: usize>(&mut self, addr: usize, bytes: [u8; N]) -> R<()> {
        match self.0.get_mut(addr..).and_then(|s| s.first_chunk_mut::<N>()) {
            Some(dst) => {
                *dst = bytes;
                Ok(())
            }
            None => Err(Trap::MemoryOOB),
        }
    }

    #[inline(always)]
    pub fn r8(&self, addr: usize) -> R<u8> {
        Ok(self.read::<1>(addr)?[0])
    }

    #[inline(always)]
    pub fn r16(&self, addr: usize) -> R<u16> {
        Ok(u16::from_le_bytes(self.read(addr)?))
    }

    #[inline(always)]
    pub fn r32(&self, addr: usize) -> R<u32> {
        Ok(u32::from_le_bytes(self.read(addr)?))
    }

    #[inline(always)]
    pub fn r64(&self, addr: usize) -> R<u64> {
        Ok(u64::from_le_bytes(self.read(addr)?))
    }

    #[inline(always)]
    pub fn w8(&mut self, addr: usize, v: u8) -> R<()> {
        self.write(addr, [v])
    }

    #[inline(always)]
    pub fn w16(&mut self, addr: usize, v: u16) -> R<()> {
        self.write(addr, v.to_le_bytes())
    }

    #[inline(always)]
    pub fn w32(&mut self, addr: usize, v: u32) -> R<()> {
        self.write(addr, v.to_le_bytes())
    }

    #[inline(always)]
    pub fn w64(&mut self, addr: usize, v: u64) -> R<()> {
        self.write(addr, v.to_le_bytes())
    }

    /// The `len` bytes starting at `addr`.
    #[inline(always)]
    pub fn slice_mut(&mut self, addr: usize, len: usize) -> R<&mut [u8]> {
        self.0
            .get_mut(addr..)
            .and_then(|s| s.get_mut(..len))
            .ok_or(Trap::MemoryOOB)
    }

    #[inline(always)]
    pub fn fill(&mut self, addr: usize, len: usize, byte: u8) -> R<()> {
        self.slice_mut(addr, len)?.fill(byte);
        Ok(())
    }

    #[inline(always)]
    pub fn copy_in(&mut self, addr: usize, src: &[u8]) -> R<()> {
        self.slice_mut(addr, src.len())?.copy_from_slice(src);
        Ok(())
    }
}

/// `base + by`, for an address or an offset read from memory, which may be anything: past
/// the end of the addresses it is a `MemoryOOB` trap, as an access there would be.
#[inline(always)]
pub fn offset(base: usize, by: usize) -> R<usize> {
    base.checked_add(by).ok_or(Trap::MemoryOOB)
}

/// A VM word used as an address.
#[inline(always)]
pub fn addr(w: word) -> R<usize> {
    usize::try_from(w).map_err(|_| Trap::MemoryOOB)
}
