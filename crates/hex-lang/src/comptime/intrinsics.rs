//! Running intrinsics: the table in `tables::intrinsics` names the
//! function for each, and an intrinsic without a row cannot run at
//! compile time. `vec`, `string` and `str` are written in `core` over
//! `allocn`, `@copy` and `read`, so the interpreter runs them as it runs
//! any other code.
//!
//! A `vec` is `{ buf, cap, len }`: its buffer's address and length, then
//! the number of elements in use. A buffer is a heap object of a count
//! word, then the elements; an empty one is the machine's empty object.

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, ObjectKind, ObjectTy, word},
    tables::intrinsics::{Call, run},
};
use crate::{
    reflect::Viewer,
    sema::tables::traps::Trap,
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
    let TyKind::Ref { to, .. } = machine.db.types.kind(call.tys[0]) else {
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

/// `any_ref<T>(x)` and `any_mut<T>(x)`: the data address when the value's
/// type is `T`, the type the result refers to, and `null` otherwise.
pub(super) fn any_cast(machine: &mut Machine, call: Call) -> Out {
    let wanted = match machine.db.types.kind(call.ret) {
        TyKind::Optional(inner) => match machine.db.types.kind(inner) {
            TyKind::Ref { to, .. } => to,
            _ => unreachable!("a cast gives an optional reference"),
        },
        _ => unreachable!("a cast gives an optional reference"),
    };
    let vtable = Address(word(&call.args[0][8..16]));
    let ObjectKind::Vtable { ty, .. } = machine.memory.object(vtable.object().expect("a vtable")).kind.clone() else {
        unreachable!("an `&any` carries a vtable")
    };
    let data = match ty == wanted {
        true => word(&call.args[0][..8]),
        false => 0,
    };
    Ok(data.to_le_bytes().to_vec())
}

/// A conversion that keeps the bits: the argument itself.
pub(super) fn same(_: &mut Machine, call: Call) -> Out {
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

/// `write(b)`: the bytes, to the output.
pub(super) fn write(machine: &mut Machine, call: Call) -> Out {
    let (bytes, len) = (addr(&call, 0), word(&call.args[0][8..16]));
    let text = machine.memory.read(bytes, len).to_vec();
    machine.output.extend_from_slice(&text);
    Ok(Vec::new())
}

/// `float_text(bits, flags, precision, out)`: the float's text, as much as
/// fits in `out`, and its whole length, by the runtime's own function so
/// both ways of running a program print alike.
pub(super) fn float_text(machine: &mut Machine, call: Call) -> Out {
    let (bits, flags, precision) = (word(&call.args[0]), word(&call.args[1]), word(&call.args[2]) as i64);
    let (out, len) = (addr(&call, 3), word(&call.args[3][8..16]));
    let mut text = vec![0; len as usize];
    let needed = hex_runtime::text::float(bits, flags, precision, &mut text);
    machine.memory.write(out, &text);
    Ok((needed as u64).to_le_bytes().to_vec())
}

/// The element type of the slice a reference of type `ty` refers to.
fn slice_elem(machine: &Machine, ty: TyId) -> TyId {
    let TyKind::Ref { to, .. } = machine.db.types.kind(ty) else {
        unreachable!("a reference to a slice")
    };
    let TyKind::Slice(elem) = machine.db.types.kind(to) else { unreachable!("a reference to a slice") };
    elem
}

/// `@copy(dst, src)`: the bytes of every element, read whole first, so the
/// two may overlap.
pub(super) fn copy(machine: &mut Machine, call: Call) -> Out {
    let (dst, src) = (addr(&call, 0), addr(&call, 1));
    let (dst_len, src_len) = (word(&call.args[0][8..16]), word(&call.args[1][8..16]));
    if dst_len != src_len {
        return machine.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds));
    }
    let elem = slice_elem(machine, call.tys[0]);
    let bytes = src_len * machine.size(elem);
    let moved = machine.memory.read(src, bytes).to_vec();
    machine.memory.write(dst, &moved);
    Ok(Vec::new())
}

/// `allocn(n)`: a zeroed buffer of `n` elements after its count word, or
/// the empty object for none.
pub(super) fn allocn(machine: &mut Machine, call: Call) -> Out {
    let n = word(&call.args[0]) as i64;
    if n < 0 {
        return machine.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds));
    }
    if n == 0 {
        return Ok(machine.fat(machine.empty, 0));
    }
    let n = n as u64;
    let elem = slice_elem(machine, call.ret);
    let stride = machine.size(elem);
    // The count word, then the elements, within the memory left.
    let size = n.checked_mul(stride).and_then(|bytes| bytes.checked_add(8));
    let Some(size) = size.filter(|&size| machine.memory.has_room(size)) else {
        return machine.fail(ComptimeErrorKind::Trap(Trap::OutOfMemory));
    };
    let ty = ObjectTy::Elements { elem, header: true };
    let object = machine.memory.alloc(size, ObjectKind::Heap, ty);
    let buf = Address::new(object, 0);
    machine.memory.write_word(buf, 8, n);
    Ok(machine.fat(buf.plus(8), n))
}

/// `read(p)`: the value at `p`.
pub(super) fn read(machine: &mut Machine, call: Call) -> Out {
    let size = machine.size(call.ret);
    Ok(machine.memory.read(addr(&call, 0), size).to_vec())
}

/// Where a `vec`'s capacity and length are.
const VEC_CAP: u64 = 8;
const VEC_LEN: u64 = 16;

pub(super) fn vec_len(machine: &mut Machine, call: Call) -> Out {
    Ok(machine.memory.read(addr(&call, 0).plus(VEC_LEN), 8).to_vec())
}

pub(super) fn vec_capacity(machine: &mut Machine, call: Call) -> Out {
    Ok(machine.memory.read(addr(&call, 0).plus(VEC_CAP), 8).to_vec())
}

pub(super) fn vec_is_empty(machine: &mut Machine, call: Call) -> Out {
    Ok(vec![u8::from(
        machine.memory.read_word(addr(&call, 0).plus(VEC_LEN), 8) == 0,
    )])
}
