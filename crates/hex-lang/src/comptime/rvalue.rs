//! Computing rvalues. Each gives the bytes of its value, which the
//! statement then writes to its place, so an rvalue that reads the place
//! it is assigned to sees the old value.

use super::{
    Function, Machine,
    arith::{self, Num},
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
        tables::casts::Cast,
        ty::{Prim, TyId, TyKind},
    },
};

impl Machine<'_> {
    /// The value of `rvalue`, assigned to a place of type `dest`.
    pub(super) fn rvalue(&mut self, frame: &Frame, rvalue: &Rvalue, dest: TyId) -> Result<Vec<u8>, ComptimeError> {
        match rvalue {
            Rvalue::Use(operand) => self.operand(frame, operand),
            Rvalue::Binary(op, a, b) => {
                let (num, rhs) = (self.operand_num(frame, a), self.operand_num(frame, b));
                let (x, y) = (word(&self.operand(frame, a)?), word(&self.operand(frame, b)?));
                match arith::binary(*op, num, x, rhs, y) {
                    Some(value) => Ok(bytes_of(value, self.size(dest))),
                    None => self.fail(ComptimeErrorKind::DivideByZero),
                }
            }
            Rvalue::Overflows(op, a, b) => {
                let (num, rhs) = (self.operand_num(frame, a), self.operand_num(frame, b));
                let (x, y) = (word(&self.operand(frame, a)?), word(&self.operand(frame, b)?));
                Ok(vec![u8::from(arith::overflows(*op, num, x, rhs, y))])
            }
            Rvalue::Unary(op, a) => {
                let num = self.operand_num(frame, a);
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
                    bytes.extend_from_slice(self.memory.read(at.meta_at, 8 * words));
                }
                Ok(bytes)
            }
            Rvalue::SubSlice { place, start, end, .. } => {
                let at = self.place(frame, place)?;
                let (data, _, stride) = self.elements(at.addr, at.ty, at.meta);
                let (start, end) = (word(&self.operand(frame, start)?), word(&self.operand(frame, end)?));
                Ok(self.fat(data.plus(start * stride), end - start))
            }
            Rvalue::Aggregate(ty, operands) => self.aggregate(frame, *ty, operands),
            Rvalue::Variant { ty, index, payload } => {
                let size = self.size(*ty);
                let LayoutKind::Union(union) = self.db.layout(*ty).kind.clone() else {
                    unreachable!("a variant is of a union")
                };
                let mut bytes = vec![0; size as usize];
                write_at(&mut bytes, union.tag, &index.to_le_bytes());
                let payload = self.operand(frame, payload)?;
                write_at(&mut bytes, union.payload, &payload);
                Ok(bytes)
            }
            Rvalue::Repeat(value, count) => Ok(self.operand(frame, value)?.repeat(*count as usize)),
            // Zero bytes are `null` in both representations: a 0 address,
            // or tag 0 with nothing after it.
            Rvalue::Null(ty) => Ok(vec![0; self.size(*ty) as usize]),
            Rvalue::IsPresent(place) => {
                let at = self.place(frame, place)?;
                Ok(vec![u8::from(self.is_present(at.addr, at.ty))])
            }
            Rvalue::VariantIndex(place) => {
                let at = self.place(frame, place)?;
                let LayoutKind::Union(union) = self.db.layout(at.ty).kind.clone() else {
                    unreachable!("a variant index is read from a union")
                };
                Ok(self.memory.read(at.addr.plus(union.tag), 4).to_vec())
            }
            Rvalue::Len(place) => {
                let at = self.place(frame, place)?;
                let (_, len, _) = self.elements(at.addr, at.ty, at.meta);
                Ok(len.to_le_bytes().to_vec())
            }
            Rvalue::Call(callee, operands) => self.call_value(frame, callee, operands),
            Rvalue::Intrinsic(which, operands) => {
                let mut args = Vec::with_capacity(operands.len());
                let mut tys = Vec::with_capacity(operands.len());
                for operand in operands.iter() {
                    args.push(self.operand(frame, operand)?);
                    tys.push(self.operand_ty(frame, operand));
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
                Ok(self.memory.read(at.addr, size).to_vec())
            }
            Operand::Const(constant) => self.constant(constant),
        }
    }

    pub(super) fn operand_ty(&mut self, frame: &Frame, operand: &Operand) -> TyId {
        types::operand_ty(self.db, &frame.body, operand).expect("lowered operands are valid")
    }

    /// How an operand's bits are read.
    fn operand_num(&mut self, frame: &Frame, operand: &Operand) -> Num {
        let ty = self.operand_ty(frame, operand);
        self.num(ty)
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
        let from = self.operand_num(frame, a);
        let value = word(&self.operand(frame, a)?);
        let target = self.num(to);
        Ok(bytes_of(arith::cast(cast, from, value, target), self.size(to)))
    }

    fn coerce(&mut self, frame: &Frame, coercion: Coercion, a: &Operand, to: TyId) -> Result<Vec<u8>, ComptimeError> {
        let value = self.operand(frame, a)?;
        match coercion {
            Coercion::Never => self.fail(ComptimeErrorKind::Unreachable),
            Coercion::WrapOptional => Ok(self.optional(to, Some(&value))),
            Coercion::ClosureToFn => {
                let from = self.operand_ty(frame, a);
                let TyKind::Closure { id, args, .. } = self.db.types.kind(from) else {
                    unreachable!("only a closure converts to a function")
                };
                let instance = self.db.instances.intern(Instance { item: Item::Closure(id), args });
                let function = self.function(Function { instance, closure: true });
                Ok(function.to_le_bytes().to_vec())
            }
            Coercion::Ref { pointee, .. } => {
                let addr = Address(word(&value[..8]));
                let from = self.operand_ty(frame, a);
                let from = referent(self, from);
                match pointee {
                    Pointee::Same => Ok(value),
                    Pointee::Upcast => {
                        let (from_any, to_any) = (from, referent(self, to));
                        let mut bytes = value[..8].to_vec();
                        for route in vtable::upcast_routes(self.db, from_any, to_any) {
                            let at = self.route(&value, &route);
                            bytes.extend_from_slice(&at.0.to_le_bytes());
                        }
                        Ok(bytes)
                    }
                    Pointee::ArrayToSlice => {
                        let TyKind::Array(_, len) = self.db.types.kind(from) else {
                            unreachable!("an array converts to a slice")
                        };
                        let len = self
                            .db
                            .types
                            .poly(len)
                            .as_constant()
                            .expect("array lengths are concrete") as u64;
                        Ok(self.fat(addr, len))
                    }
                    Pointee::VecToSlice | Pointee::StringToStr => {
                        let (data, len, _) = self.elements(addr, from, 0);
                        Ok(self.fat(data, len))
                    }
                    Pointee::ToAny => {
                        let any = referent(self, to);
                        let mut bytes = value;
                        for part in vtable::parts(self.db, any) {
                            let at = self.vtable(from, part);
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
        match &layout.kind {
            LayoutKind::Fields(offsets) => {
                for (value, &offset) in values.iter().zip(offsets.iter()) {
                    write_at(&mut bytes, offset, value);
                }
            }
            LayoutKind::Array { stride, .. } => {
                for (index, value) in values.iter().enumerate() {
                    write_at(&mut bytes, (index as u64) * stride, value);
                }
            }
            // Every field has no bytes.
            LayoutKind::Zero => {}
            other => unreachable!("an aggregate is a struct, a tuple, a closure or an array, not {other:?}"),
        }
        Ok(bytes)
    }

    fn call_value(&mut self, frame: &Frame, callee: &Callee, operands: &[Operand]) -> Result<Vec<u8>, ComptimeError> {
        let mut args = Vec::with_capacity(operands.len() + 1);
        let instance = match callee {
            Callee::Fn(instance) => *instance,
            Callee::Value(value) => {
                let function = word(&self.operand(frame, value)?);
                let function = self.functions[(function - 1) as usize];
                if function.closure {
                    args.push(self.empty.0.to_le_bytes().to_vec());
                }
                function.instance
            }
            Callee::Dynamic { route, slot, object } => {
                let object = self.operand(frame, object)?;
                let at = self.route(&object, route);
                let ObjectKind::Vtable { words, .. } = &self.memory.object(at.object().expect("a vtable")).kind else {
                    unreachable!("an `&any` carries vtables")
                };
                let Word::Method(method) = words[*slot as usize] else {
                    unreachable!("a dynamic call's slot holds a method")
                };
                args.push(object[..8].to_vec());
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
    pub(super) fn optional(&mut self, ty: TyId, value: Option<&[u8]>) -> Vec<u8> {
        let layout = self.db.layout(ty);
        let mut bytes = vec![0; layout.size as usize];
        match (&layout.kind, value) {
            (_, None) => {}
            (LayoutKind::Optional(OptionalRepr::Null), Some(value)) => write_at(&mut bytes, 0, value),
            (LayoutKind::Optional(OptionalRepr::Tagged(union)), Some(value)) => {
                write_at(&mut bytes, union.tag, &1u32.to_le_bytes());
                write_at(&mut bytes, union.payload, value);
            }
            (other, _) => unreachable!("an optional lays out as one, not {other:?}"),
        }
        bytes
    }

    /// Whether the optional of type `ty` at `addr` holds a value.
    fn is_present(&mut self, addr: Address, ty: TyId) -> bool {
        match self.db.layout(ty).kind.clone() {
            LayoutKind::Optional(OptionalRepr::Null) => self.memory.read_word(addr, 8) != 0,
            LayoutKind::Optional(OptionalRepr::Tagged(union)) => self.memory.read_word(addr.plus(union.tag), 4) == 1,
            other => unreachable!("an optional lays out as one, not {other:?}"),
        }
    }

    /// Where the elements of an array, a slice, a `str`, a `vec` or a
    /// `string` at `addr` start, how many there are, and the size of one.
    /// A slice or `str` is reached through a reference, whose length is
    /// `meta`. A `vec` is its buffer's address and length, then the number
    /// of elements in use.
    pub(super) fn elements(&mut self, addr: Address, ty: TyId, meta: u64) -> (Address, u64, u64) {
        match self.db.types.kind(ty) {
            TyKind::Array(elem, len) => {
                let len = self
                    .db
                    .types
                    .poly(len)
                    .as_constant()
                    .expect("array lengths are concrete") as u64;
                (addr, len, self.size(elem))
            }
            TyKind::Slice(elem) => (addr, meta, self.size(elem)),
            TyKind::Prim(Prim::Str) => (addr, meta, 1),
            _ => {
                let stride = match types::element(self.db, ty) {
                    Some(elem) => self.size(elem),
                    // `string` holds bytes.
                    None => 1,
                };
                let data = Address(self.memory.read_word(addr, 8));
                let len = self.memory.read_word(addr.plus(16), 8);
                (data, len, stride)
            }
        }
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
    pub(super) fn vtable(&mut self, ty: TyId, any: TyId) -> Address {
        if let Some(&addr) = self.vtables.get(&(ty, any)) {
            return addr;
        }
        let table = vtable::vtable(self.db, ty, any);
        let kind = ObjectKind::Vtable { ty, any, words: table.words };
        let object = self.memory.alloc(0, kind, ObjectTy::Bytes);
        let addr = Address::new(object, 0);
        self.vtables.insert((ty, any), addr);
        addr
    }

    /// The vtable `route` reaches from the reference to `any(..)` whose
    /// bytes are `object`.
    fn route(&mut self, object: &[u8], route: &vtable::Route) -> Address {
        let part = (8 * (1 + route.part)) as usize;
        let mut at = Address(word(&object[part..(part + 8)]));
        for &slot in route.loads.iter() {
            let ObjectKind::Vtable { ty, words, .. } = &self.memory.object(at.object().expect("a vtable")).kind else {
                unreachable!("an `&any` carries vtables")
            };
            let (ty, Word::Super(sup)) = (*ty, &words[slot as usize]) else {
                unreachable!("a route loads supertrait vtables")
            };
            let sup = *sup;
            at = self.vtable(ty, sup);
        }
        at
    }
}

/// What a reference type points at.
fn referent(machine: &Machine, ty: TyId) -> TyId {
    match machine.db.types.kind(ty) {
        TyKind::Ref { to, .. } => to,
        other => unreachable!("a reference is converted, not {other:?}"),
    }
}

/// Copies `value` into `bytes` at `offset`.
pub(super) fn write_at(bytes: &mut [u8], offset: u64, value: &[u8]) {
    let start = offset as usize;
    bytes[start..(start + value.len())].copy_from_slice(value);
}
