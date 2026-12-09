//! Running intrinsics: the table in `tables::intrinsics` names the
//! function for each, and an intrinsic without a row cannot run at
//! compile time. `List`, `String` and `str` are written in `core` over
//! `allocn`, `@copy` and `read`, so the interpreter runs them as it runs
//! any other code. A buffer from `allocn` is a heap object of a count
//! word, then the elements; an empty one is the machine's empty object.
//!
//! `mir::verify` checked each call's argument and result types against
//! what its function below reads them as (`Verifier::intrinsic`); a call
//! where they differ stops with an internal error (`Machine::verified`).

use super::{
    Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, ObjectKind, ObjectTy, word},
    tables::intrinsics::{Call, run},
};
use crate::{
    mir::tables::intrinsic_ops::same_words,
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

    /// The `len` bytes from `start` of argument `index`.
    fn arg<'c>(&mut self, call: &'c Call, index: usize, start: usize, len: usize) -> Result<&'c [u8], ComptimeError> {
        let bytes = call.args.get(index).and_then(|arg| arg.get(start..(start + len)));
        self.verified(bytes)
    }

    /// The word from byte `start` of argument `index`: an address, a
    /// length or a number.
    fn arg_word(&mut self, call: &Call, index: usize, start: usize) -> Result<u64, ComptimeError> {
        Ok(word(self.arg(call, index, start, 8)?))
    }

    /// The type of argument `index`.
    fn arg_ty(&mut self, call: &Call, index: usize) -> Result<TyId, ComptimeError> {
        let ty = call.tys.get(index).copied();
        self.verified(ty)
    }

    /// The element type of the slice a reference of type `ty` refers to.
    fn slice_elem(&mut self, ty: TyId) -> Result<TyId, ComptimeError> {
        let elem = match self.db.types.kind(ty) {
            TyKind::Ref { to, .. } => match self.db.types.kind(to) {
                TyKind::Slice(elem) => Some(elem),
                _ => None,
            },
            _ => None,
        };
        self.verified(elem)
    }
}

/// `@alloc(value)`: a new heap object holding the value.
pub(super) fn alloc(machine: &mut Machine, call: Call) -> Out {
    let ty = machine.arg_ty(&call, 0)?;
    let size = machine.size(ty);
    let value = machine.arg(&call, 0, 0, size as usize)?.to_vec();
    let object = machine.alloc(size, ObjectKind::Heap, ObjectTy::Value(ty))?;
    let at = Address::new(object, 0);
    machine.write(at, &value)?;
    Ok(at.0.to_le_bytes().to_vec())
}

/// `x.type_info()` on an `&any`: the description its vtable points at.
pub(super) fn any_type_info(machine: &mut Machine, call: Call) -> Out {
    let vtable = Address(machine.arg_word(&call, 0, 8)?);
    let (ty, _, _) = machine.vtable_at(vtable)?;
    Ok(machine.type_info(ty, Viewer::Everywhere)?.0.to_le_bytes().to_vec())
}

/// `any_ref<T>(x)` and `any_mut<T>(x)`: the data address when the value's
/// type is `T`, the type the result refers to, and `null` otherwise.
pub(super) fn any_cast(machine: &mut Machine, call: Call) -> Out {
    let wanted = match machine.db.types.kind(call.ret) {
        TyKind::Optional(inner) => match machine.db.types.kind(inner) {
            TyKind::Ref { to, .. } => Some(to),
            _ => None,
        },
        _ => None,
    };
    let wanted = machine.verified(wanted)?;
    let vtable = Address(machine.arg_word(&call, 0, 8)?);
    let (ty, _, _) = machine.vtable_at(vtable)?;
    let data = match ty == wanted {
        true => machine.arg_word(&call, 0, 0)?,
        false => 0,
    };
    Ok(data.to_le_bytes().to_vec())
}

/// `@same(a, b)`: whether the references refer to the same place (spec
/// 7.7.17). An address is a word naming an object and an offset in it, so
/// equal words are the same place. A reference to a slice or `str` is its
/// address and its length, both compared; a trait object's second word,
/// its vtable, is not.
pub(super) fn same_place(machine: &mut Machine, call: Call) -> Out {
    let ty = machine.arg_ty(&call, 0)?;
    let words = match machine.verified(same_words(machine.db, ty))? {
        2 => 16,
        _ => 8,
    };
    let same = machine.arg(&call, 0, 0, words)? == machine.arg(&call, 1, 0, words)?;
    Ok(vec![u8::from(same)])
}

/// `bitcast(x)`: the same bytes, as the other type, whose layout is the
/// same (`mir::bitcast::same_layout`, which `mir::verify` checked).
pub(super) fn same(machine: &mut Machine, call: Call) -> Out {
    let value = call.args.first().cloned();
    machine.verified(value)
}

/// `write(b)`: the bytes, to the output.
pub(super) fn write(machine: &mut Machine, call: Call) -> Out {
    let (bytes, len) = (Address(machine.arg_word(&call, 0, 0)?), machine.arg_word(&call, 0, 8)?);
    let text = machine.read(bytes, len)?;
    machine.output.extend_from_slice(&text);
    Ok(Vec::new())
}

/// `float_text(bits, flags, precision, out)`: the float's text, as much as
/// fits in `out`, and its whole length, by the runtime's own function so
/// both ways of running a program print alike.
pub(super) fn float_text(machine: &mut Machine, call: Call) -> Out {
    let bits = machine.arg_word(&call, 0, 0)?;
    let flags = machine.arg_word(&call, 1, 0)?;
    let precision = machine.arg_word(&call, 2, 0)? as i64;
    let (out, len) = (Address(machine.arg_word(&call, 3, 0)?), machine.arg_word(&call, 3, 8)?);
    // The buffer is the program's own, which lies in memory, so its length
    // is within `MEMORY_LIMIT`.
    let len = usize::try_from(len).ok();
    let mut text = vec![0; machine.verified(len)?];
    let needed = hex_runtime::text::float(bits, flags, precision, &mut text);
    machine.write(out, &text)?;
    // Saturated as the runtime's native does (`builtins::float_text`).
    let needed = i64::try_from(needed).unwrap_or(i64::MAX);
    Ok(needed.to_le_bytes().to_vec())
}

/// `@copy(dst, src)`: the bytes of every element, read whole first, so the
/// two may overlap.
pub(super) fn copy(machine: &mut Machine, call: Call) -> Out {
    let (dst, src) = (
        Address(machine.arg_word(&call, 0, 0)?),
        Address(machine.arg_word(&call, 1, 0)?),
    );
    let (dst_len, src_len) = (machine.arg_word(&call, 0, 8)?, machine.arg_word(&call, 1, 8)?);
    if dst_len != src_len {
        return machine.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds));
    }
    let ty = machine.arg_ty(&call, 0)?;
    let elem = machine.slice_elem(ty)?;
    let bytes = src_len.saturating_mul(machine.size(elem));
    let moved = machine.read(src, bytes)?;
    machine.write(dst, &moved)?;
    Ok(Vec::new())
}

/// `allocn(n)`: a zeroed buffer of `n` elements after its count word, or
/// the empty object for none.
pub(super) fn allocn(machine: &mut Machine, call: Call) -> Out {
    let n = machine.arg_word(&call, 0, 0)? as i64;
    if n < 0 {
        return machine.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds));
    }
    if n == 0 {
        return Ok(machine.fat(machine.empty, 0));
    }
    let n = n as u64;
    let elem = machine.slice_elem(call.ret)?;
    let stride = machine.size(elem);
    // The count word, then the elements, within the memory left.
    let Some(size) = n.checked_mul(stride).and_then(|bytes| bytes.checked_add(8)) else {
        return machine.fail(ComptimeErrorKind::Trap(Trap::OutOfMemory));
    };
    let ty = ObjectTy::Elements { elem, header: true };
    let object = machine.alloc(size, ObjectKind::Heap, ty)?;
    let buf = Address::new(object, 0);
    machine.write_word(buf, 8, n)?;
    Ok(machine.fat(buf.plus(8), n))
}

/// `read(p)`: the value at `p`.
pub(super) fn read(machine: &mut Machine, call: Call) -> Out {
    let size = machine.size(call.ret);
    let at = Address(machine.arg_word(&call, 0, 0)?);
    machine.read(at, size)
}
