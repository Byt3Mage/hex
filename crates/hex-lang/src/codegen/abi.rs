//! The calling convention. A call `CALL a` puts the arguments in the
//! caller's registers from `a` on, and the callee finds them in its own
//! registers from 0 on; results come back the same way.
//!
//! - an argument held in registers is passed in its registers, in order;
//! - a `Memory` argument is passed as one register holding the address of
//!   a copy the caller owns until the call returns;
//! - a result held in registers comes back in registers 0 on;
//! - a `Memory` result is written by the callee to an address the caller
//!   passes first, before every argument; the function then returns
//!   nothing in registers;
//! - a zero-sized argument or result takes no register.
//!
//! `#[native]` and `#[syscall]` functions, the runtime's included, follow
//! the same rules: a `SYSCALL` passes its window as a call does. Each is
//! linked with its typed signature tag, as a package's exports are.

use super::repr::{Form, Reprs};
use crate::{db::Db, sema::ty::TyId};

/// How one argument or the result is passed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pass {
    Zero,
    /// In this many registers.
    Regs(u8),
    /// By the address of a copy.
    Address,
}

/// How a function with given parameter and result types is called. Its
/// arguments and its result each fit the 255 registers a call window can
/// pass, so every register offset in it is a `u8`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Abi {
    pub params: Vec<Pass>,
    pub ret: Pass,
    /// Registers the arguments take, the result's address included.
    pub narg: u8,
    /// Registers the result takes.
    pub nret: u8,
}

/// A signature whose arguments or result take more than 255 registers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TooManyWords;

impl Abi {
    pub fn new(db: &mut Db, reprs: &mut Reprs, params: &[TyId], ret: TyId) -> Result<Abi, TooManyWords> {
        let mut pass = |ty: TyId| match reprs.of(db, ty) {
            Form::Memory => Pass::Address,
            Form::Regs(repr) => match repr.width() {
                0 => Pass::Zero,
                width => Pass::Regs(width),
            },
        };
        let params: Vec<Pass> = params.iter().map(|&ty| pass(ty)).collect();
        let ret = pass(ret);
        let words = params.iter().map(|&param| u32::from(pass_width(param))).sum::<u32>();
        let narg = u32::from(ret == Pass::Address) + words;
        let nret = match ret {
            Pass::Regs(width) => width,
            Pass::Zero | Pass::Address => 0,
        };
        Ok(Abi {
            params,
            ret,
            narg: u8::try_from(narg).map_err(|_| TooManyWords)?,
            nret,
        })
    }

    /// The registers a call window for this signature takes.
    pub fn window(&self) -> u8 {
        self.narg.max(self.nret)
    }

    /// The register each parameter starts in, counted from the window:
    /// after the result's address, when there is one, each parameter
    /// follows the one before. Each is below `narg`, or equal to it for
    /// parameters with no registers at the end.
    pub fn param_regs(&self) -> Vec<u8> {
        let mut reg = u8::from(self.ret == Pass::Address);
        self.params
            .iter()
            .map(|&param| {
                let at = reg;
                // The sum of the widths is `narg`, which fits.
                reg = reg.saturating_add(pass_width(param));
                at
            })
            .collect()
    }

    /// The signature without its first parameter, a one-register
    /// reference: how a closure body is called as a function value, which
    /// passes the closure's environment itself. `None` when the first
    /// parameter is not one register.
    pub fn without_environment(&self) -> Option<Abi> {
        let (&Pass::Regs(1), rest) = self.params.split_first()? else { return None };
        Some(Abi {
            params: rest.to_vec(),
            ret: self.ret,
            narg: self.narg.checked_sub(1)?,
            nret: self.nret,
        })
    }
}

/// Registers `pass` takes.
fn pass_width(pass: Pass) -> u8 {
    match pass {
        Pass::Zero => 0,
        Pass::Regs(width) => width,
        Pass::Address => 1,
    }
}
