//! Calls. The arguments go in a window of registers above every register
//! in use, since the callee's registers start at the window: whatever the
//! caller keeps across the call lies below it. `Memory` arguments are first
//! copied to temporary shadow stack, and the window holds their addresses.
//!
//! - a call of a known function is `CALL`;
//! - a call of a `#[syscall]` function is `SYSCALL` on the same window,
//!   naming the module's syscall table entry;
//! - a call of a function value is `CALLR` on the packed reference;
//! - a call through a vtable follows the method's route (`mir::vtable`)
//!   to the vtable holding it, loads its reference and calls it with
//!   `CALLR`, passing the object's data address first.

use hex_vm::{call, callr, copy, syscall};

use super::{
    FnGen,
    loc::{At, Loc},
};
use crate::{
    codegen::{
        abi::{Abi, Pass},
        data::VTABLE_SLOTS,
    },
    mir::{Operand, stmt::Callee, types},
    sema::ty::{Prim, TyId, TyKind},
};

/// What a call calls.
enum Target {
    Function(hex_vm::FunctionId),
    /// An entry of the module's syscall table.
    Syscall(hex_vm::SyscallId),
    /// A register holding a packed function reference.
    Reference(u8),
}

impl FnGen<'_, '_> {
    /// Calls `callee` with `args`, leaving the result in the fresh storage
    /// `dst`.
    pub fn call(&mut self, callee: &Callee, args: &[Operand], dst: &Loc) {
        let arg_tys: Vec<TyId> = args
            .iter()
            .map(|arg| types::operand_ty(self.g.db, &self.body, arg).expect("lowered operands are valid"))
            .collect();
        let (target, abi, receiver) = match callee {
            Callee::Fn(instance) => {
                let abi = self.g.abi(*instance);
                let target = match self.g.syscall_of(*instance) {
                    Some(index) => Target::Syscall(index),
                    None => Target::Function(self.g.function(*instance)),
                };
                (target, abi, None)
            }
            Callee::Value(function) => {
                let reg = self.operand_reg(function);
                let abi = Abi::new(self.g.db, &mut self.g.reprs, &arg_tys, dst.ty);
                (Target::Reference(reg), abi, None)
            }
            Callee::Dynamic { route, slot, object } => {
                // `&any` is the data address, then the vtables'.
                let object_ty = types::operand_ty(self.g.db, &self.body, object).expect("lowered operands are valid");
                let fat = self.value_loc(object_ty);
                self.operand_to(object, &fat);
                let data = self.fat_word(&fat, 0);
                let vtable = self.route(&fat, route);
                let reference = self.reg();
                self.load_word(reference, vtable, VTABLE_SLOTS + (8 * u64::from(*slot)));
                let receiver_ty = self.thin_ref();
                let params: Vec<TyId> = std::iter::once(receiver_ty).chain(arg_tys.iter().copied()).collect();
                let abi = Abi::new(self.g.db, &mut self.g.reprs, &params, dst.ty);
                (Target::Reference(reference), abi, Some(data))
            }
        };
        self.call_with(target, &abi, receiver, args, &arg_tys, dst);
    }

    /// A register holding word `index` of the reference at `fat`.
    pub fn fat_word(&mut self, fat: &Loc, index: u32) -> u8 {
        match fat.at {
            At::Regs(first) => first + (index as u8),
            At::Mem { base, offset, .. } => {
                let reg = self.reg();
                self.load_word(reg, base, offset + (8 * u64::from(index)));
                reg
            }
            At::Zero => unreachable!("a reference has bytes"),
        }
    }

    /// A register holding the address of the vtable `route` reaches from
    /// the reference to `any(..)` at `fat`.
    pub fn route(&mut self, fat: &Loc, route: &crate::mir::vtable::Route) -> u8 {
        let mut vtable = self.fat_word(fat, 1 + route.part);
        for &slot in route.loads.iter() {
            let next = self.reg();
            self.load_word(next, vtable, VTABLE_SLOTS + (8 * u64::from(slot)));
            vtable = next;
        }
        vtable
    }

    /// The type of a reference to a sized value, which is one address.
    fn thin_ref(&mut self) -> TyId {
        let byte = self.g.db.types.prim(Prim::U8);
        self.g.db.types.intern(TyKind::Ref { mutable: false, to: byte })
    }

    fn call_with(
        &mut self,
        target: Target,
        abi: &Abi,
        receiver: Option<u8>,
        args: &[Operand],
        arg_tys: &[TyId],
        dst: &Loc,
    ) {
        // `Memory` arguments are copied before the window is taken.
        let params = match receiver {
            Some(_) => &abi.params[1..],
            None => &abi.params[..],
        };
        let mut copies: Vec<Option<Loc>> = Vec::with_capacity(args.len());
        for ((arg, &ty), &pass) in args.iter().zip(arg_tys).zip(params) {
            copies.push(match pass {
                Pass::Address => {
                    let copy = self.temp(ty);
                    self.operand_to(arg, &copy);
                    Some(copy)
                }
                Pass::Zero | Pass::Regs(_) => None,
            });
        }

        let size = abi.narg.max(abi.nret);
        let window = self.regs(size);
        let mut next = window;
        if abi.ret == Pass::Address {
            let At::Mem { base, offset, .. } = dst.at else { unreachable!("a `Memory` result goes to memory") };
            let address = self.address(base, offset);
            self.asm.op(copy(next, address));
            next += 1;
        }
        if let Some(data) = receiver {
            self.asm.op(copy(next, data));
            next += 1;
        }
        for (((arg, &ty), &pass), copied) in args.iter().zip(arg_tys).zip(params).zip(&copies) {
            match pass {
                Pass::Zero => {}
                Pass::Regs(width) => {
                    self.operand_to(arg, &Loc::regs(ty, next));
                    next += width;
                }
                Pass::Address => {
                    let Some(Loc { at: At::Mem { base, offset, .. }, .. }) = copied else {
                        unreachable!("copied above")
                    };
                    let address = self.address(*base, *offset);
                    self.asm.op(copy(next, address));
                    next += 1;
                }
            }
        }
        match target {
            Target::Function(function) => self.asm.op(call(window, u32::from(function))),
            Target::Syscall(index) => {
                let (narg, nret) = (abi.narg.min(255) as u8, abi.nret.min(255) as u8);
                self.asm.ops(&syscall(window, narg, nret, index));
            }
            Target::Reference(reg) => self.asm.op(callr(window, reg)),
        }
        self.reach(window, size);
        if let Pass::Regs(_) = abi.ret {
            self.move_to(&Loc::regs(dst.ty, window), dst);
        }
    }
}
