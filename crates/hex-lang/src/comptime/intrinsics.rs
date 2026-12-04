//! Running intrinsics: the table in `tables::intrinsics` names the
//! function for each, and an intrinsic without a row cannot run at
//! compile time. The functions for `Vec`, `String` and `str` are in `vec`;
//! the rest are here.

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, ObjectKind, ObjectTy, word},
    tables::intrinsics::{Call, run},
};
use crate::{
    reflect::Viewer,
    sema::{
        tables::intrinsics::{self, Intrinsic},
        ty::{TyId, TyKind},
    },
};

type Out = Result<Vec<u8>, ComptimeError>;

impl Machine<'_> {
    /// Runs `which` on `args`, whose types are `tys`, for a result of type
    /// `ret`.
    pub(super) fn intrinsic(&mut self, which: Intrinsic, args: Vec<Vec<u8>>, tys: Vec<TyId>, ret: TyId) -> Out {
        match run(which) {
            Some(run) => run(self, Call { args, tys, ret }),
            None => {
                let what = format!("the intrinsic `{}`", intrinsics::name(which));
                self.fail(ComptimeErrorKind::NotAtCompileTime { what })
            }
        }
    }
}

/// The address argument `index` holds.
fn addr(call: &Call, index: usize) -> Address {
    Address(word(&call.args[index][..8]))
}

/// `@alloc(value)`: a new heap object holding the value.
pub(super) fn alloc(machine: &mut Machine, call: Call) -> Out {
    let value = &call.args[0];
    let ty = ObjectTy::Value(call.tys[0]);
    let object = machine.memory.alloc(value.len() as u64, ObjectKind::Heap, ty);
    let at = Address::new(object, 0);
    machine.memory.write(at, value);
    Ok(at.0.to_le_bytes().to_vec())
}

/// `@replace(p, x)`: stores `x` and gives back the old value.
pub(super) fn replace(machine: &mut Machine, call: Call) -> Out {
    let (p, value) = (addr(&call, 0), &call.args[1]);
    let old = machine.memory.read(p, value.len() as u64).to_vec();
    machine.memory.write(p, value);
    Ok(old)
}

/// `@swap(a, b)`: exchanges the two values.
pub(super) fn swap(machine: &mut Machine, call: Call) -> Out {
    let (a, b) = (addr(&call, 0), addr(&call, 1));
    let TyKind::Ref { to, .. } = machine.db.types.kind(call.tys[0]).clone() else {
        unreachable!("by reference")
    };
    let size = machine.size(to);
    let (x, y) = (
        machine.memory.read(a, size).to_vec(),
        machine.memory.read(b, size).to_vec(),
    );
    machine.memory.write(a, &y);
    machine.memory.write(b, &x);
    Ok(Vec::new())
}

/// `x.type_info()` on an `&any`: the description its vtable points at.
pub(super) fn any_type_info(machine: &mut Machine, call: Call) -> Out {
    let vtable = Address(word(&call.args[0][8..16]));
    let ObjectKind::Vtable { ty, .. } = machine.memory.object(vtable.object().expect("a vtable")).kind.clone() else {
        unreachable!("an `&any` carries a vtable")
    };
    Ok(machine.type_info(ty, Viewer::Everywhere).0.to_le_bytes().to_vec())
}

/// `to_bits` on a float: the value's own bits.
pub(super) fn to_bits(_: &mut Machine, call: Call) -> Out {
    Ok(call.args[0].clone())
}

/// `char::from_u32(c)`: present when `c` is a Unicode scalar value.
pub(super) fn char_from_u32(machine: &mut Machine, call: Call) -> Out {
    let value = word(&call.args[0]) as u32;
    match char::from_u32(value) {
        Some(_) => Ok(machine.optional(call.ret, Some(&call.args[0]))),
        None => Ok(machine.optional(call.ret, None)),
    }
}
