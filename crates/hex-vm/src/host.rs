use crate::{AsWord, Error, Reg, Trap, word};

pub type Syscode = u16;

/// Native function can never suspend.
pub type NativeFn = fn(Ctx<'_>) -> Flow<!>;

/// What `SYSCALL` calls: the host answers syscall `code` with the
/// arguments and returns in `ctx`'s window.
pub trait Host {
    type Suspend;
    fn syscall(&mut self, code: Syscode, ctx: Ctx) -> Result<Flow<Self::Suspend>, Error>;
}

/// A syscall as the host answers it: the syscode `SYSCALL` hands the host,
/// its signature tag, and the registers it takes and gives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SyscallInfo {
    pub code: Syscode,
    pub sig: u64,
    pub narg: Reg,
    pub nret: Reg,
}

/// The syscalls a host answers, by name: what [`crate::link_syscalls`]
/// resolves each module's syscall table against.
pub trait Syscalls {
    /// The syscall `name`, if the host answers it.
    fn find(&self, name: &str) -> Option<SyscallInfo>;

    /// A number that changes whenever any syscall's name, code, tag or
    /// counts would, so a host can tell whether a set was linked against
    /// syscodes it gives the same meaning ([`crate::ModuleSet::host`]).
    fn fingerprint(&self) -> u64;
}

#[derive(Debug, Copy, Clone)]
pub enum Flow<V = !> {
    /// Continue VM execution to next instruction.
    Continue,
    /// Suspend VM, [crate::run] returns Suspended.
    Suspend(V),
    /// Trap VM, VM handles the fault and may unwind.
    Trap(Trap),
}

pub struct Ctx<'a> {
    pub regs: &'a mut [word],
    pub mem: &'a mut [u8],
    pub(crate) base: usize,
    pub(crate) narg: Reg,
    pub(crate) nret: Reg,
}

impl<'v> Ctx<'v> {
    #[inline(always)]
    pub fn new(regs: &'v mut [word], mem: &'v mut [u8], base: usize, narg: Reg, nret: Reg) -> Self {
        Self { regs, mem, base, narg, nret }
    }

    #[inline(always)]
    pub fn nargs(&self) -> Reg {
        self.narg
    }

    #[inline(always)]
    pub fn nrets(&self) -> Reg {
        self.nret
    }

    pub fn arg_base(&self) -> usize {
        self.base
    }

    #[inline(always)]
    pub fn args(&self) -> &[word] {
        &self.regs[self.base..self.base + self.narg as usize]
    }

    #[inline(always)]
    pub fn arg_raw(&self, i: Reg) -> Result<word, Error> {
        if i >= self.narg {
            return Err(Error::ArgOutOfBounds { index: i, narg: self.narg });
        }
        Ok(self.regs[self.base + i as usize])
    }

    #[inline(always)]
    pub fn arg<T: AsWord>(&self, i: Reg) -> Result<T, Error> {
        if i >= self.narg {
            return Err(Error::ArgOutOfBounds { index: i, narg: self.narg });
        }
        Ok(T::from_word(self.regs[self.base + i as usize]))
    }

    #[inline(always)]
    pub fn ret_raw(&mut self, i: Reg, v: word) -> Result<(), Error> {
        if i >= self.nret {
            return Err(Error::RetOutOfBounds { index: i, nret: self.nret });
        }
        self.regs[self.base + i as usize] = v;
        Ok(())
    }

    #[inline(always)]
    pub fn ret<T: AsWord>(&mut self, i: Reg, v: T) -> Result<(), Error> {
        self.ret_raw(i, v.into_word())
    }

    /// Write a result slice into the return window (truncated to nret).
    #[inline]
    pub fn rets(&mut self) -> &mut [word] {
        &mut self.regs[self.base..self.base + self.nret as usize]
    }
}
