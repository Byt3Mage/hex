//! Computing rvalues. Each gives the bytes of its value, which the
//! statement then writes to its place, so an rvalue that reads the place
//! it is assigned to sees the old value.
//!
//! The types of operands, places and results are the ones `mir::verify`
//! checked: each operation applies to them, each coercion fits them, and
//! each aggregate has their fields. A step where one does not stops with an
//! internal error (`Machine::verified`). A subslice is checked against its
//! length here, and traps with code 3 past it, or 4 off a character
//! boundary of a `str`, as it does at run time (spec 9.7.6).

use super::{
    Function, Machine,
    arith::{self, Num, Undefined},
    errors::{ComptimeError, ComptimeErrorKind},
    exec::Frame,
    memory::{Address, ObjectKind, ObjectTy, bytes_of, word},
};
use crate::{
    layout::{LayoutKind, OptionalRepr, is_unsized},
    mir::{
        Callee, Operand, Rvalue,
        instance::{Instance, Item},
        types,
        vtable::{self, Word},
    },
    sema::{
        coerce::{Coercion, Pointee},
        tables::{casts::Cast, traps::Trap},
        ty::{Prim, TyId, TyKind},
    },
};

impl Machine<'_> {
    /// The value of `rvalue`, assigned to a place of type `dest`.
    pub(super) fn rvalue(&mut self, frame: &Frame, rvalue: &Rvalue, dest: TyId) -> Result<Vec<u8>, ComptimeError> {
        match rvalue {
            // Only a generic body holds one, which `mir::verify` refuses in
            // an instance.
            Rvalue::Abstract(_) => self.verified(None),
            Rvalue::Use(operand) => self.operand(frame, operand),
            Rvalue::Binary(op, a, b) => {
                let (num, rhs) = (self.operand_num(frame, a)?, self.operand_num(frame, b)?);
                let (x, y) = (word(&self.operand(frame, a)?), word(&self.operand(frame, b)?));
                match arith::checked_binary(*op, num, x, rhs, y) {
                    Ok(value) => Ok(bytes_of(value, self.size(dest))),
                    Err(Undefined::DivideByZero) => self.fail(ComptimeErrorKind::DivideByZero),
                    Err(Undefined::Mismatched) => self.verified(None),
                }
            }
            Rvalue::Overflows(op, a, b) => {
                let (num, rhs) = (self.operand_num(frame, a)?, self.operand_num(frame, b)?);
                let (x, y) = (word(&self.operand(frame, a)?), word(&self.operand(frame, b)?));
                let overflows = arith::overflows(*op, num, x, rhs, y);
                Ok(vec![u8::from(self.verified(overflows)?)])
            }
            Rvalue::Unary(op, a) => {
                let num = self.operand_num(frame, a)?;
                let value = arith::unary(*op, num, word(&self.operand(frame, a)?));
                Ok(bytes_of(value, self.size(dest)))
            }
            Rvalue::Cast(cast, a, to) => self.cast(frame, *cast, a, *to),
            Rvalue::Coerce(coercion, a, to) => self.coerce(frame, *coercion, a, *to),
            Rvalue::Ref { place, .. } => {
                let at = self.place(frame, place)?;
                let mut bytes = at.addr.0.to_le_bytes().to_vec();
                if is_unsized(self.db, at.ty) {
                    let words = crate::layout::meta_words(self.db, at.ty) as u64;
                    bytes.extend_from_slice(&self.read(at.meta_at, 8 * words)?);
                }
                Ok(bytes)
            }
            Rvalue::SubSlice { place, start, end, .. } => {
                let at = self.place(frame, place)?;
                let (data, len, stride) = self.elements(at.addr, at.ty, at.meta)?;
                let (start, end) = (word(&self.operand(frame, start)?), word(&self.operand(frame, end)?));
                if (start > end) || (end > len) {
                    return self.fail(ComptimeErrorKind::Trap(Trap::OutOfBounds));
                }
                if matches!(self.db.types.kind(at.ty), TyKind::Prim(Prim::Str))
                    && !(self.char_boundary(data, len, start)? && self.char_boundary(data, len, end)?)
                {
                    return self.fail(ComptimeErrorKind::Trap(Trap::CharBoundary));
                }
                Ok(self.fat(data.plus(start * stride), end - start))
            }
            Rvalue::Aggregate(ty, operands) => self.aggregate(frame, *ty, operands),
            Rvalue::Variant { ty, index, payload } => {
                let layout = self.db.layout(*ty);
                let LayoutKind::Union(union) = &layout.kind else { return self.verified(None) };
                let mut bytes = vec![0; layout.size as usize];
                let payload = self.operand(frame, payload)?;
                let written = write_at(&mut bytes, union.tag, &index.to_le_bytes())
                    .and_then(|()| write_at(&mut bytes, union.payload, &payload));
                self.verified(written)?;
                Ok(bytes)
            }
            // The local the value goes to was made with these bytes' room,
            // within `MEMORY_LIMIT`, so they fit it too.
            Rvalue::Repeat(value, count) => {
                let value = self.operand(frame, value)?;
                let count = usize::try_from(*count).ok();
                let count = self.verified(count)?;
                Ok(value.repeat(count))
            }
            // Zero bytes are `null` in both representations: a 0 address,
            // or tag 0 with nothing after it.
            Rvalue::Null(ty) => Ok(vec![0; self.size(*ty) as usize]),
            Rvalue::IsPresent(place) => {
                let at = self.place(frame, place)?;
                let present = self.is_present(at.addr, at.ty)?;
                Ok(vec![u8::from(present)])
            }
            Rvalue::VariantIndex(place) => {
                let at = self.place(frame, place)?;
                let layout = self.db.layout(at.ty);
                let LayoutKind::Union(union) = &layout.kind else { return self.verified(None) };
                let tag = union.tag;
                self.read(at.addr.plus(tag), 4)
            }
            Rvalue::Len(place) => {
                let at = self.place(frame, place)?;
                let (_, len, _) = self.elements(at.addr, at.ty, at.meta)?;
                Ok(len.to_le_bytes().to_vec())
            }
            Rvalue::Call(callee, operands) => self.call_value(frame, callee, operands),
            Rvalue::Intrinsic(which, operands) => {
                let mut args = Vec::with_capacity(operands.len());
                let mut tys = Vec::with_capacity(operands.len());
                for operand in operands.iter() {
                    args.push(self.operand(frame, operand)?);
                    tys.push(self.operand_ty(frame, operand)?);
                }
                self.intrinsic(*which, args, tys, dest)
            }
        }
    }

    /// The bytes an operand reads or names.
    pub(super) fn operand(&mut self, frame: &Frame, operand: &Operand) -> Result<Vec<u8>, ComptimeError> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let at = self.place(frame, place)?;
                let size = self.size(at.ty);
                self.read(at.addr, size)
            }
            Operand::Const(constant) => self.constant(constant),
        }
    }

    /// The type of an operand in `frame`'s body, which `mir::verify`
    /// checked.
    pub(super) fn operand_ty(&mut self, frame: &Frame, operand: &Operand) -> Result<TyId, ComptimeError> {
        let ty = types::operand_ty(self.db, &frame.body, operand);
        self.verified(ty)
    }

    /// How an operand's bits are read.
    fn operand_num(&mut self, frame: &Frame, operand: &Operand) -> Result<Num, ComptimeError> {
        let ty = self.operand_ty(frame, operand)?;
        Ok(self.num(ty))
    }

    pub(super) fn num(&mut self, ty: TyId) -> Num {
        let layout = self.db.layout(ty);
        Num::of(&layout.kind, layout.size)
    }

    fn cast(&mut self, frame: &Frame, cast: Cast, a: &Operand, to: TyId) -> Result<Vec<u8>, ComptimeError> {
        if matches!(cast, Cast::RefToRaw | Cast::RawToRaw) {
            let what = "a raw pointer".to_string();
            return self.fail(ComptimeErrorKind::NotAtCompileTime { what });
        }
        let from = self.operand_num(frame, a)?;
        let value = word(&self.operand(frame, a)?);
        let target = self.num(to);
        let cast = arith::cast(cast, from, value, target);
        let value = self.verified(cast)?;
        Ok(bytes_of(value, self.size(to)))
    }

    fn coerce(&mut self, frame: &Frame, coercion: Coercion, a: &Operand, to: TyId) -> Result<Vec<u8>, ComptimeError> {
        let value = self.operand(frame, a)?;
        let from = self.operand_ty(frame, a)?;
        match coercion {
            Coercion::Never => self.fail(ComptimeErrorKind::Unreachable),
            Coercion::WrapOptional => self.optional(to, Some(&value)),
            Coercion::ClosureToFn => {
                let TyKind::Closure { id, args, .. } = self.db.types.kind(from) else { return self.verified(None) };
                let Ok(instance) = Instance::new(self.db, Item::Closure(id), args) else {
                    return self.internal("a closure's generic arguments are not concrete at compile time");
                };
                let instance = self.db.instances.intern(instance);
                let function = self.function(Function { instance, closure: true });
                Ok(function.to_le_bytes().to_vec())
            }
            Coercion::Ref { pointee, .. } => {
                let (Some(from), Some(target)) = (referent(self, from), referent(self, to)) else {
                    return self.verified(None);
                };
                let Some(addr) = value.get(..8).map(word).map(Address) else { return self.verified(None) };
                match pointee {
                    Pointee::Same => Ok(value),
                    Pointee::Upcast => {
                        let mut bytes = value[..8].to_vec();
                        for route in vtable::upcast_routes(self.db, from, target) {
                            let at = self.route(&value, &route)?;
                            bytes.extend_from_slice(&at.0.to_le_bytes());
                        }
                        Ok(bytes)
                    }
                    Pointee::ArrayToSlice => {
                        let TyKind::Array(_, len) = self.db.types.kind(from) else { return self.verified(None) };
                        let len = self
                            .db
                            .types
                            .poly(len)
                            .as_constant()
                            .and_then(|len| u64::try_from(len).ok());
                        let len = self.verified(len)?;
                        Ok(self.fat(addr, len))
                    }
                    // The checker writes a deref as a call, and `mir::verify`
                    // refuses one.
                    Pointee::Deref => self.verified(None),
                    Pointee::ToAny => {
                        let mut bytes = value;
                        for part in vtable::parts(self.db, target) {
                            let at = self.vtable(from, part)?;
                            bytes.extend_from_slice(&at.0.to_le_bytes());
                        }
                        Ok(bytes)
                    }
                }
            }
        }
    }

    fn aggregate(&mut self, frame: &Frame, ty: TyId, operands: &[Operand]) -> Result<Vec<u8>, ComptimeError> {
        let mut values = Vec::with_capacity(operands.len());
        for operand in operands {
            values.push(self.operand(frame, operand)?);
        }
        let layout = self.db.layout(ty);
        let mut bytes = vec![0; layout.size as usize];
        let written = match &layout.kind {
            LayoutKind::Fields(offsets) if offsets.len() == values.len() => values
                .iter()
                .zip(offsets.iter())
                .try_for_each(|(value, &offset)| write_at(&mut bytes, offset, value)),
            LayoutKind::Array { stride, count, .. } if *count == (values.len() as u64) => values
                .iter()
                .enumerate()
                .try_for_each(|(index, value)| write_at(&mut bytes, (index as u64) * stride, value)),
            // Every field has no bytes.
            LayoutKind::Zero => Some(()),
            _ => None,
        };
        self.verified(written)?;
        Ok(bytes)
    }

    fn call_value(&mut self, frame: &Frame, callee: &Callee, operands: &[Operand]) -> Result<Vec<u8>, ComptimeError> {
        let mut args = Vec::with_capacity(operands.len() + 1);
        let instance = match callee {
            Callee::Fn(instance) => *instance,
            Callee::Value(value) => {
                let function = word(&self.operand(frame, value)?);
                let function = self.function_of(function)?;
                if function.closure {
                    args.push(self.empty.0.to_le_bytes().to_vec());
                }
                function.instance
            }
            Callee::Dynamic { route, slot, object } => {
                let object = self.operand(frame, object)?;
                let at = self.route(&object, route)?;
                let (_, _, words) = self.vtable_at(at)?;
                // `mir::verify` checked that the slot holds a method
                // (`vtable::follow`); `Word::Unresolved` is an internal
                // error kept with the database already.
                let Some(&Word::Method(method)) = words.get(*slot as usize) else {
                    return self.internal("a dynamic call's slot holds no method");
                };
                let Some(data) = object.get(..8) else { return self.verified(None) };
                args.push(data.to_vec());
                method
            }
        };
        for operand in operands {
            args.push(self.operand(frame, operand)?);
        }
        self.run(instance, args)
    }

    /// The bytes of a value of the optional type `ty`: present with
    /// `value`, or `null`.
    pub(super) fn optional(&mut self, ty: TyId, value: Option<&[u8]>) -> Result<Vec<u8>, ComptimeError> {
        let layout = self.db.layout(ty);
        let mut bytes = vec![0; layout.size as usize];
        let written = match (&layout.kind, value) {
            (LayoutKind::Optional(_), None) => Some(()),
            (LayoutKind::Optional(OptionalRepr::Null), Some(value)) => write_at(&mut bytes, 0, value),
            (LayoutKind::Optional(OptionalRepr::Tagged(union)), Some(value)) => {
                write_at(&mut bytes, union.tag, &1u32.to_le_bytes())
                    .and_then(|()| write_at(&mut bytes, union.payload, value))
            }
            _ => None,
        };
        self.verified(written)?;
        Ok(bytes)
    }

    /// Whether the optional of type `ty` at `addr` holds a value.
    fn is_present(&mut self, addr: Address, ty: TyId) -> Result<bool, ComptimeError> {
        match self.db.layout(ty).kind.clone() {
            LayoutKind::Optional(OptionalRepr::Null) => Ok(self.read_word(addr, 8)? != 0),
            LayoutKind::Optional(OptionalRepr::Tagged(union)) => Ok(self.read_word(addr.plus(union.tag), 4)? == 1),
            _ => self.verified(None),
        }
    }

    /// Where the elements of an array, a slice or a `str` at `addr` start,
    /// how many there are, and the size of one. A slice or `str` is reached
    /// through a reference, whose length is `meta`.
    pub(super) fn elements(
        &mut self,
        addr: Address,
        ty: TyId,
        meta: u64,
    ) -> Result<(Address, u64, u64), ComptimeError> {
        match self.db.types.kind(ty) {
            TyKind::Array(elem, len) => {
                let len = self
                    .db
                    .types
                    .poly(len)
                    .as_constant()
                    .and_then(|len| u64::try_from(len).ok());
                let len = self.verified(len)?;
                Ok((addr, len, self.size(elem)))
            }
            TyKind::Slice(elem) => Ok((addr, meta, self.size(elem))),
            TyKind::Prim(Prim::Str) => Ok((addr, meta, 1)),
            _ => self.verified(None),
        }
    }

    /// Whether byte `at` of the `len` bytes of a `str` at `data` starts a
    /// character: it is the start or the end, or not a UTF-8 continuation
    /// byte.
    fn char_boundary(&mut self, data: Address, len: u64, at: u64) -> Result<bool, ComptimeError> {
        if (at == 0) || (at == len) {
            return Ok(true);
        }
        let byte = self.read_word(data.plus(at), 1)?;
        Ok((byte & 0xC0) != 0x80)
    }

    /// A reference to `len` elements at `addr`: two words.
    pub(super) fn fat(&self, addr: Address, len: u64) -> Vec<u8> {
        let mut bytes = addr.0.to_le_bytes().to_vec();
        bytes.extend_from_slice(&len.to_le_bytes());
        bytes
    }

    /// The value of a function, given on first use.
    pub(super) fn function(&mut self, function: Function) -> u64 {
        if let Some(&id) = self.function_ids.get(&function) {
            return id;
        }
        self.functions.push(function);
        let id = self.functions.len() as u64;
        self.function_ids.insert(function, id);
        id
    }

    /// The vtable of `ty` seen as `any`, which is `any(X)` or the bare
    /// `any`, built once. Its supertrait words name `any(Y)`, whose vtable
    /// is built when a route first loads it.
    pub(super) fn vtable(&mut self, ty: TyId, any: TyId) -> Result<Address, ComptimeError> {
        if let Some(&addr) = self.vtables.get(&(ty, any)) {
            return Ok(addr);
        }
        let table = vtable::vtable(self.db, ty, any);
        let kind = ObjectKind::Vtable { ty, any, words: table.words };
        let object = self.alloc(0, kind, ObjectTy::Bytes)?;
        let addr = Address::new(object, 0);
        self.vtables.insert((ty, any), addr);
        Ok(addr)
    }

    /// The vtable `route` reaches from the reference to `any(..)` whose
    /// bytes are `object`: `mir::verify` checked that each step names a
    /// vtable and a supertrait slot (`vtable::follow`).
    fn route(&mut self, object: &[u8], route: &vtable::Route) -> Result<Address, ComptimeError> {
        let part = 8 * (1 + (route.part as usize));
        let Some(first) = object.get(part..(part + 8)) else { return self.verified(None) };
        let mut at = Address(word(first));
        for &slot in route.loads.iter() {
            let (ty, _, words) = self.vtable_at(at)?;
            let Some(&Word::Super(sup)) = words.get(slot as usize) else { return self.verified(None) };
            at = self.vtable(ty, sup)?;
        }
        Ok(at)
    }
}

/// What a reference type points at, or `None` for another type.
fn referent(machine: &Machine, ty: TyId) -> Option<TyId> {
    match machine.db.types.kind(ty) {
        TyKind::Ref { to, .. } => Some(to),
        _ => None,
    }
}

/// Copies `value` into `bytes` at `offset`, or `None` when it does not fit
/// there: the parts of a value fit its layout.
pub(super) fn write_at(bytes: &mut [u8], offset: u64, value: &[u8]) -> Option<()> {
    let start = usize::try_from(offset).ok()?;
    let end = start.checked_add(value.len())?;
    bytes.get_mut(start..end)?.copy_from_slice(value);
    Some(())
}
