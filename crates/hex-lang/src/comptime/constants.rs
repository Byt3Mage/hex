//! The bytes of constants: MIR's `Const` operands, and the values of
//! `const` items.
//!
//! - a scalar is its bits, cut to its size;
//! - a string literal is a reference to a static object holding its
//!   bytes, built once per literal;
//! - a function is its function value (`Machine::function`);
//! - a `TypeInfo` is the address of a static object holding the
//!   description, built from `reflect` and written with the layouts of the
//!   core reflection types. Descriptions point at each other, so each gets
//!   its object before its value is written;
//! - a `const` item's value comes from the `const_eval` query, as static
//!   data, and is loaded into memory the first time it is read.

use super::{
    ConstError, Function, Machine,
    errors::{ComptimeError, ComptimeErrorKind},
    memory::{Address, ObjectId, ObjectKind, ObjectTy, bytes_of},
    rvalue::write_at,
    statics::{Static, Target},
};
use crate::{
    layout::LayoutKind,
    mir::{Const, InstanceId},
    reflect::{InfoId, Value, Viewer},
    sema::ty::TyId,
    syntax::symbol::Symbol,
};

impl Machine<'_> {
    pub(super) fn constant(&mut self, constant: &Const) -> Result<Vec<u8>, ComptimeError> {
        Ok(match constant {
            Const::Scalar { ty, bits } => bytes_of(*bits, self.size(*ty)),
            Const::Void => Vec::new(),
            Const::Str(text) => {
                let (addr, len) = self.string(*text)?;
                self.fat(addr, len)
            }
            Const::Fn(instance) => self
                .function(Function { instance: *instance, closure: false })
                .to_le_bytes()
                .to_vec(),
            Const::TypeInfo { ty, viewer } => self.type_info(*ty, *viewer)?.0.to_le_bytes().to_vec(),
            Const::Type(ty) => u64::from(ty.index()).to_le_bytes().to_vec(),
            Const::Static(id) => {
                let value = self.db.statics.get(*id).clone();
                let addr = self.load(&value)?;
                let size = self.size(value.ty);
                self.read(addr, size)?
            }
        })
    }

    /// The address of the value of the `const` item instance `id`,
    /// computed once by the `const_eval` query and loaded into this
    /// machine's memory on first use.
    pub(super) fn const_item(&mut self, id: InstanceId) -> Result<Address, ComptimeError> {
        if let Some(&addr) = self.loaded.get(&id) {
            return Ok(addr);
        }
        match &*self.db.const_eval(id) {
            Ok(value) => {
                let value = value.clone();
                let addr = self.load(&value)?;
                self.loaded.insert(id, addr);
                Ok(addr)
            }
            Err(ConstError::Cycle) => self.fail(ComptimeErrorKind::ConstCycle),
            Err(ConstError::Reported(reported)) => self.fail(ComptimeErrorKind::Broken(*reported)),
            // The constant reports its own problem; it is kept with the
            // database too, in case nothing checks the constant itself.
            Err(ConstError::Error(diagnostic)) => {
                let reported = self.db.late_diagnostic(diagnostic.clone());
                self.fail(ComptimeErrorKind::Broken(reported))
            }
        }
    }

    /// Copies static data into this machine's memory, filling in its
    /// relocations, and gives the address of the value. Its relocations
    /// were listed by `extract` as it copied the objects, so each lies in
    /// its object and names one of them.
    pub(super) fn load(&mut self, value: &Static) -> Result<Address, ComptimeError> {
        let mut objects: Vec<ObjectId> = Vec::with_capacity(value.objects().len());
        for object in value.objects() {
            let id = self.alloc(object.bytes.len() as u64, ObjectKind::Static, object.ty)?;
            self.write(Address::new(id, 0), &object.bytes)?;
            objects.push(id);
        }
        for (&object, data) in objects.iter().zip(value.objects()) {
            for relocation in &data.relocations {
                let word = match &relocation.target {
                    Target::Object { index, offset } => {
                        let target = objects.get(*index as usize).copied();
                        let Some(target) = target else {
                            return self.internal("static data relocates to an object it does not hold");
                        };
                        Address::new(target, *offset).0
                    }
                    Target::Function { instance, closure } => {
                        self.function(Function { instance: *instance, closure: *closure })
                    }
                    Target::Vtable { ty, any } => self.vtable(*ty, *any)?.0,
                };
                self.write_word(Address::new(object, relocation.offset), 8, word)?;
            }
        }
        // A `Static` always holds its value, object 0 (`Static::new`).
        match objects.first() {
            Some(&first) => Ok(Address::new(first, 0)),
            None => self.internal("static data has no value"),
        }
    }

    /// Where a string literal's bytes are, and how many there are.
    pub(super) fn string(&mut self, text: Symbol) -> Result<(Address, u64), ComptimeError> {
        let bytes = self.db.name(text).as_bytes().to_vec();
        let len = bytes.len() as u64;
        if len == 0 {
            return Ok((self.empty, 0));
        }
        if let Some(&addr) = self.strings.get(&text) {
            return Ok((addr, len));
        }
        let addr = Address::new(self.alloc(len, ObjectKind::Static, ObjectTy::Bytes)?, 0);
        self.write(addr, &bytes)?;
        self.strings.insert(text, addr);
        Ok((addr, len))
    }

    /// The address of the description of `ty` that `viewer` sees.
    pub(super) fn type_info(&mut self, ty: TyId, viewer: Viewer) -> Result<Address, ComptimeError> {
        if let Some(past) = crate::reflect::past_limit(self.db, ty, viewer) {
            let error = past.error(self.db, ty);
            return self.fail(ComptimeErrorKind::PastLimit(Box::new(error)));
        }
        match self.reflection.info(self.db, ty, viewer) {
            Ok(Some(id)) => self.info_address(id),
            Ok(None) => self.internal("a description within the limits went past them"),
            Err(mismatch) => self.internal(mismatch.what()),
        }
    }

    fn info_address(&mut self, id: InfoId) -> Result<Address, ComptimeError> {
        if let Some(&addr) = self.infos.get(&id) {
            return Ok(addr);
        }
        let info_ty = crate::reflect::type_info_ty(self.db);
        let size = self.size(info_ty);
        let addr = Address::new(self.alloc(size, ObjectKind::Static, ObjectTy::Value(info_ty))?, 0);
        self.infos.insert(id, addr);
        let value = self.reflection.list().get(id.0 as usize).map(|info| info.value.clone());
        let Some(value) = value else {
            return self.internal("a description is not in the list it came from");
        };
        let bytes = self.reflected(&value, info_ty)?;
        self.write(addr, &bytes)?;
        Ok(addr)
    }

    /// The bytes of a reflected value of type `ty`. Its shape is the core
    /// reflection types' own (`reflect::shape`), which `reflect::validate`
    /// checked against their declarations.
    fn reflected(&mut self, value: &Value, ty: TyId) -> Result<Vec<u8>, ComptimeError> {
        crate::stack::deep(|| match value {
            Value::Scalar { ty, bits } => Ok(bytes_of(*bits, self.size(*ty))),
            Value::Str(text) => {
                let (addr, len) = self.string(*text)?;
                Ok(self.fat(addr, len))
            }
            Value::Info(id) => Ok(self.info_address(*id)?.0.to_le_bytes().to_vec()),
            Value::Slice { elem, items } => {
                if items.is_empty() {
                    return Ok(self.fat(self.empty, 0));
                }
                let stride = self.size(*elem);
                let ty = ObjectTy::Elements { elem: *elem, header: false };
                let object = self.alloc(stride * (items.len() as u64), ObjectKind::Static, ty)?;
                let start = Address::new(object, 0);
                for (index, item) in items.iter().enumerate() {
                    let bytes = self.reflected(item, *elem)?;
                    self.write(start.plus((index as u64) * stride), &bytes)?;
                }
                Ok(self.fat(start, items.len() as u64))
            }
            Value::Struct { ty, fields } => {
                let layout = self.db.layout(*ty);
                let mut bytes = vec![0; layout.size as usize];
                let declared = crate::reflect::declared_fields(self.db, *ty);
                let offsets = match &layout.kind {
                    LayoutKind::Fields(offsets) => offsets.to_vec(),
                    _ => vec![0; fields.len()],
                };
                if (declared.len() != fields.len()) || (offsets.len() != fields.len()) {
                    return self.internal(SHAPE);
                }
                for ((field, (_, field_ty)), offset) in fields.iter().zip(declared).zip(offsets) {
                    let value = self.reflected(field, field_ty)?;
                    if write_at(&mut bytes, offset, &value).is_none() {
                        return self.internal(SHAPE);
                    }
                }
                Ok(bytes)
            }
            Value::Union { ty: union_ty, tag, payload } => {
                let layout = self.db.layout(*union_ty);
                let LayoutKind::Union(union) = layout.kind.clone() else { return self.internal(SHAPE) };
                let mut bytes = vec![0; layout.size as usize];
                let declared = crate::reflect::declared_fields(self.db, *union_ty);
                let Some(&(_, payload_ty)) = declared.get(*tag as usize) else { return self.internal(SHAPE) };
                let payload = self.reflected(payload, payload_ty)?;
                let written = write_at(&mut bytes, union.tag, &tag.to_le_bytes())
                    .and_then(|()| write_at(&mut bytes, union.payload, &payload));
                match written {
                    Some(()) => Ok(bytes),
                    None => self.internal(SHAPE),
                }
            }
            Value::Void => match self.size(ty) {
                0 => Ok(Vec::new()),
                _ => self.internal(SHAPE),
            },
        })
    }
}

/// A reflected value does not have the shape of its core type, which
/// `reflect::validate` rules out.
const SHAPE: &str = "a description does not have the shape of its core type";
