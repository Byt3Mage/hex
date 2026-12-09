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

/// A native's or a syscall's view of its call: the register file, with
/// the call's window in it, and VM memory. The window, `max(narg, nret)`
/// registers from `base`, lies inside the register file: `new` makes no
/// `Ctx` otherwise, and the fields are private, so it stays so.
pub struct Ctx<'a> {
    regs: &'a mut [word],
    mem: &'a mut [u8],
    base: usize,
    narg: Reg,
    nret: Reg,
}

/// A call's parts, taken apart: the whole register file, which a
/// collection marks as roots, where the call's window lies in it, and VM
/// memory.
pub struct Parts<'a> {
    pub regs: &'a mut [word],
    pub window: core::ops::Range<usize>,
    pub mem: &'a mut [u8],
}

impl<'v> Ctx<'v> {
    /// The call whose window is `narg` arguments and `nret` results from
    /// register `base`, or `None` when the window does not lie inside
    /// `regs`.
    #[inline(always)]
    pub fn new(regs: &'v mut [word], mem: &'v mut [u8], base: usize, narg: Reg, nret: Reg) -> Option<Self> {
        let end = base.checked_add(usize::from(narg.max(nret)))?;
        (end <= regs.len()).then_some(Self { regs, mem, base, narg, nret })
    }

    /// The same call, lent for a shorter time.
    #[inline(always)]
    pub fn reborrow(&mut self) -> Ctx<'_> {
        Ctx {
            regs: &mut *self.regs,
            mem: &mut *self.mem,
            base: self.base,
            narg: self.narg,
            nret: self.nret,
        }
    }

    /// The call taken apart.
    #[inline(always)]
    pub fn into_parts(self) -> Parts<'v> {
        let window = self.base..(self.base + usize::from(self.narg.max(self.nret)));
        Parts { regs: self.regs, window, mem: self.mem }
    }

    /// VM memory.
    #[inline(always)]
    pub fn memory(&mut self) -> &mut [u8] {
        self.mem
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

    /// The call's window: its arguments, overwritten by its results.
    #[inline(always)]
    pub fn window(&mut self) -> &mut [word] {
        // Inside the register file: checked by `new`.
        let end = self.base + usize::from(self.narg.max(self.nret));
        &mut self.regs[self.base..end]
    }

    /// The call's arguments.
    #[inline(always)]
    pub fn args(&self) -> &[word] {
        // Inside the register file: checked by `new`.
        &self.regs[self.base..(self.base + usize::from(self.narg))]
    }

    #[inline(always)]
    pub fn arg_raw(&self, i: Reg) -> Result<word, Error> {
        match self.args().get(usize::from(i)) {
            Some(&value) => Ok(value),
            None => Err(Error::ArgOutOfBounds { index: i, narg: self.narg }),
        }
    }

    #[inline(always)]
    pub fn arg<T: AsWord>(&self, i: Reg) -> Result<T, Error> {
        self.arg_raw(i).map(T::from_word)
    }

    #[inline(always)]
    pub fn ret_raw(&mut self, i: Reg, v: word) -> Result<(), Error> {
        let nret = self.nret;
        match self.rets().get_mut(usize::from(i)) {
            Some(slot) => {
                *slot = v;
                Ok(())
            }
            None => Err(Error::RetOutOfBounds { index: i, nret }),
        }
    }

    #[inline(always)]
    pub fn ret<T: AsWord>(&mut self, i: Reg, v: T) -> Result<(), Error> {
        self.ret_raw(i, v.into_word())
    }

    /// The call's results.
    #[inline]
    pub fn rets(&mut self) -> &mut [word] {
        // Inside the register file: checked by `new`.
        &mut self.regs[self.base..(self.base + usize::from(self.nret))]
    }
}
