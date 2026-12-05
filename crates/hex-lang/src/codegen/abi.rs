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
//! `#[host]` functions and the runtime's functions follow the same rules.
//! A `#[host]` function is imported with its typed signature tag, as a
//! package's exports are; the runtime's functions take only words, and are
//! imported with their word counts (`hex_runtime::tags::word_tag`).

use super::repr::{Repr, Reprs};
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

/// How a function with given parameter and result types is called.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Abi {
    pub params: Vec<Pass>,
    pub ret: Pass,
    /// Registers the arguments take, the result's address included. More
    /// than 255 is an error the caller reports.
    pub narg: u32,
    /// Registers the result takes.
    pub nret: u32,
}

impl Abi {
    pub fn new(db: &mut Db, reprs: &mut Reprs, params: &[TyId], ret: TyId) -> Abi {
        let mut pass = |ty: TyId| match reprs.of(db, ty).as_ref() {
            Repr::Zero => Pass::Zero,
            Repr::Memory => Pass::Address,
            repr => Pass::Regs(repr.width()),
        };
        let params: Vec<Pass> = params.iter().map(|&ty| pass(ty)).collect();
        let ret = pass(ret);
        let mut narg: u32 = u32::from(ret == Pass::Address);
        for param in &params {
            narg += width(*param);
        }
        let nret = match ret {
            Pass::Regs(width) => u32::from(width),
            Pass::Zero | Pass::Address => 0,
        };
        Abi { params, ret, narg, nret }
    }

    /// Whether the arguments and the result each fit the VM's 255 registers.
    pub fn fits(&self) -> bool {
        (self.narg <= 255) && (self.nret <= 255)
    }

    /// The register each parameter starts in, after the result's address
    /// when there is one. Only for an `Abi` that `fits`.
    pub fn param_regs(&self) -> Vec<u8> {
        let mut reg = u32::from(self.ret == Pass::Address);
        self.params
            .iter()
            .map(|&param| {
                let at = reg as u8;
                reg += width(param);
                at
            })
            .collect()
    }
}

/// Registers `pass` takes.
fn width(pass: Pass) -> u32 {
    match pass {
        Pass::Zero => 0,
        Pass::Regs(width) => u32::from(width),
        Pass::Address => 1,
    }
}
