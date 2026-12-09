//! Calls. The arguments go in a window of registers above every register
//! in use, since the callee's registers start at the window: whatever the
//! caller keeps across the call lies below it. Arguments held in memory are
//! first copied to temporary shadow stack, and the window holds their addresses.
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
    Emit, FnGen, Malformed,
    loc::{At, Loc, Mem, Stored},
};
use crate::{
    codegen::{
        abi::{Abi, Pass},
        data::VTABLE_SLOTS,
    },
    mir::{Operand, stmt::Callee},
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

/// How one argument reaches the window.
enum Arg {
    Zero,
    /// In registers, moved straight into the window.
    Regs,
    /// Copied to temporary shadow stack, whose address the window holds.
    Copied(Mem),
}

impl FnGen<'_, '_> {
    /// Writes a call of `callee` with `args`, its result going to `dst`.
    pub fn call(&mut self, callee: &Callee, args: &[Operand], dst: &Loc) -> Emit {
        let mut arg_tys: Vec<TyId> = Vec::with_capacity(args.len());
        for arg in args {
            arg_tys.push(self.operand_ty(arg)?);
        }
        let (target, abi, receiver) = match callee {
            Callee::Fn(instance) => {
                // A signature past the call window is reported at its
                // definition, and the module discarded.
                let Some(abi) = self.g.abi(*instance) else { return Ok(()) };
                let target = match self.g.syscall_of(*instance) {
                    Some(index) => Target::Syscall(index),
                    None => Target::Function(self.g.function(*instance)),
                };
                (target, abi, None)
            }
            Callee::Value(function) => {
                let reg = self.operand_reg(function)?;
                let Ok(abi) = Abi::new(self.g.db, &mut self.g.reprs, &arg_tys, dst.ty) else {
                    self.g.calls_too_many_words(self.instance);
                    return Ok(());
                };
                (Target::Reference(reg), abi, None)
            }
            Callee::Dynamic { route, slot, object } => {
                // `&any` is the data address, then the vtables'.
                let object_ty = self.operand_ty(object)?;
                let fat = self.value_loc(object_ty);
                self.operand_to(object, &fat)?;
                let data = self.fat_word(&fat, 0)?;
                let vtable = self.route(&fat, route)?;
                let reference = self.reg();
                self.load_word(reference, vtable, VTABLE_SLOTS + (8 * u64::from(*slot)));
                let receiver_ty = self.thin_ref();
                let params: Vec<TyId> = std::iter::once(receiver_ty).chain(arg_tys.iter().copied()).collect();
                let Ok(abi) = Abi::new(self.g.db, &mut self.g.reprs, &params, dst.ty) else {
                    self.g.calls_too_many_words(self.instance);
                    return Ok(());
                };
                (Target::Reference(reference), abi, Some(data))
            }
        };
        self.call_with(target, &abi, receiver, args, &arg_tys, dst)
    }

    /// A register holding word `index` of the reference at `fat`.
    pub fn fat_word(&mut self, fat: &Loc, index: u32) -> Emit<u8> {
        Ok(match self.reference_words(fat)? {
            Stored::Regs(first) => first.wrapping_add(index as u8),
            Stored::Mem { base, offset, .. } => {
                let reg = self.reg();
                self.load_word(reg, base, offset + (8 * u64::from(index)));
                reg
            }
        })
    }

    /// A register holding the address of the vtable `route` reaches from
    /// the reference to `any(..)` at `fat`.
    pub fn route(&mut self, fat: &Loc, route: &crate::mir::vtable::Route) -> Emit<u8> {
        let mut vtable = self.fat_word(fat, 1 + route.part)?;
        for &slot in route.loads.iter() {
            let next = self.reg();
            self.load_word(next, vtable, VTABLE_SLOTS + (8 * u64::from(slot)));
            vtable = next;
        }
        Ok(vtable)
    }

    /// The type of a reference to a sized value, which is one address.
    fn thin_ref(&mut self) -> TyId {
        let byte = self.g.db.types.prim(Prim::U8);
        self.g.db.types.intern(TyKind::Ref { mutable: false, to: byte })
    }

    /// Writes the call itself: arguments held in memory copied, then the
    /// window filled, each argument at its register in `abi` counted from
    /// the window, then the call, then the result moved to `dst`.
    fn call_with(
        &mut self,
        target: Target,
        abi: &Abi,
        receiver: Option<u8>,
        args: &[Operand],
        arg_tys: &[TyId],
        dst: &Loc,
    ) -> Emit {
        // `abi` passes the receiver, when there is one, as its first
        // parameter, before the arguments.
        let offsets = abi.param_regs();
        let skip = usize::from(receiver.is_some());
        let params = abi.params.iter().zip(&offsets).skip(skip);

        // Arguments passed by address are copied before the window is
        // taken.
        let mut passed: Vec<Arg> = Vec::with_capacity(args.len());
        for ((arg, &ty), (&pass, _)) in args.iter().zip(arg_tys).zip(params.clone()) {
            passed.push(match pass {
                Pass::Address => {
                    let copy = self.temp_mem(ty);
                    self.operand_to(arg, &Loc::at_mem(ty, copy))?;
                    Arg::Copied(copy)
                }
                Pass::Regs(_) => Arg::Regs,
                Pass::Zero => Arg::Zero,
            });
        }

        // The window holds `abi.window()` registers from `window`, so each
        // offset, below `narg`, names a register of it.
        let size = abi.window();
        let window = self.regs(size);
        if abi.ret == Pass::Address {
            // `dst` has the call's result type, held in memory, and is its
            // fresh storage (`value_loc`, temporary shadow stack) or a local
            // `rvalue::in_place` allows, on the stack: in memory either way.
            let At::Mem { base, offset, .. } = dst.at else {
                return Err(Malformed("a result passed by address goes to registers"));
            };
            let address = self.address(base, offset);
            self.asm.op(copy(window, address));
        }
        if let (Some(data), Some(&at)) = (receiver, offsets.first()) {
            self.asm.op(copy(window + at, data));
        }
        for (((arg, &ty), (_, &at)), passed) in args.iter().zip(arg_tys).zip(params).zip(&passed) {
            let reg = window + at;
            match passed {
                Arg::Zero => {}
                Arg::Regs => self.operand_to(arg, &Loc::regs(ty, reg))?,
                Arg::Copied(copy_at) => {
                    let address = self.address(copy_at.base, copy_at.offset);
                    self.asm.op(copy(reg, address));
                }
            }
        }
        match target {
            Target::Function(function) => self.asm.op(call(window, u32::from(function))),
            Target::Syscall(index) => self.asm.ops(&syscall(window, abi.narg, abi.nret, index)),
            Target::Reference(reg) => self.asm.op(callr(window, reg)),
        }
        self.reach(window, size);
        if let Pass::Regs(_) = abi.ret {
            self.move_to(&Loc::regs(dst.ty, window), dst)?;
        }
        Ok(())
    }
}
