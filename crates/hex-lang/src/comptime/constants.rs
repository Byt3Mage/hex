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
                let (addr, len) = self.string(*text);
                self.fat(addr, len)
            }
            Const::Fn(instance) => self
                .function(Function { instance: *instance, closure: false })
                .to_le_bytes()
                .to_vec(),
            Const::TypeInfo { ty, viewer } => self.type_info(*ty, *viewer).0.to_le_bytes().to_vec(),
            Const::Type(ty) => u64::from(ty.index()).to_le_bytes().to_vec(),
            Const::Static(id) => {
                let value = self.db.statics.get(*id).clone();
                let addr = self.load(&value);
                let size = self.size(value.ty);
                self.memory.read(addr, size).to_vec()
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
                let addr = self.load(&value);
                self.loaded.insert(id, addr);
                Ok(addr)
            }
            Err(ConstError::Cycle) => self.fail(ComptimeErrorKind::ConstCycle),
            // The constant's own problem is reported with it.
            Err(ConstError::Reported | ConstError::Error(_)) => self.fail(ComptimeErrorKind::Broken),
        }
    }

    /// Copies static data into this machine's memory, filling in its
    /// relocations, and gives the address of the value.
    pub(super) fn load(&mut self, value: &Static) -> Address {
        let objects: Vec<ObjectId> = value
            .objects
            .iter()
            .map(|object| {
                let id = self
                    .memory
                    .alloc(object.bytes.len() as u64, ObjectKind::Static, object.ty);
                self.memory.write(Address::new(id, 0), &object.bytes);
                id
            })
            .collect();
        for (object, data) in objects.iter().zip(&value.objects) {
            for relocation in &data.relocations {
                let word = match &relocation.target {
                    Target::Object { index, offset } => Address::new(objects[*index as usize], *offset).0,
                    Target::Function { instance, closure } => {
                        self.function(Function { instance: *instance, closure: *closure })
                    }
                    Target::Vtable { ty, any } => self.vtable(*ty, *any).0,
                };
                self.memory
                    .write_word(Address::new(*object, relocation.offset), 8, word);
            }
        }
        Address::new(objects[0], 0)
    }

    /// Where a string literal's bytes are, and how many there are.
    pub(super) fn string(&mut self, text: Symbol) -> (Address, u64) {
        let bytes = self.db.name(text).as_bytes().to_vec();
        let len = bytes.len() as u64;
        if len == 0 {
            return (self.empty, 0);
        }
        if let Some(&addr) = self.strings.get(&text) {
            return (addr, len);
        }
        let addr = Address::new(self.memory.alloc(len, ObjectKind::Static, ObjectTy::Bytes), 0);
        self.memory.write(addr, &bytes);
        self.strings.insert(text, addr);
        (addr, len)
    }

    /// The address of the description of `ty` that `viewer` sees.
    pub(super) fn type_info(&mut self, ty: TyId, viewer: Viewer) -> Address {
        let id = self.reflection.info(self.db, ty, viewer);
        self.info_address(id)
    }

    fn info_address(&mut self, id: InfoId) -> Address {
        if let Some(&addr) = self.infos.get(&id) {
            return addr;
        }
        let info_ty = crate::reflect::type_info_ty(self.db);
        let size = self.size(info_ty);
        let addr = Address::new(self.memory.alloc(size, ObjectKind::Static, ObjectTy::Value(info_ty)), 0);
        self.infos.insert(id, addr);
        let value = self.reflection.list()[id.0 as usize].value.clone();
        let bytes = self.reflected(&value, info_ty);
        self.memory.write(addr, &bytes);
        addr
    }

    /// The bytes of a reflected value of type `ty`.
    fn reflected(&mut self, value: &Value, ty: TyId) -> Vec<u8> {
        match value {
            Value::Scalar { ty, bits } => bytes_of(*bits, self.size(*ty)),
            Value::Str(text) => {
                let (addr, len) = self.string(*text);
                self.fat(addr, len)
            }
            Value::Info(id) => self.info_address(*id).0.to_le_bytes().to_vec(),
            Value::Slice { elem, items } => {
                if items.is_empty() {
                    return self.fat(self.empty, 0);
                }
                let stride = self.size(*elem);
                let ty = ObjectTy::Elements { elem: *elem, header: false };
                let object = self.memory.alloc(stride * (items.len() as u64), ObjectKind::Static, ty);
                let start = Address::new(object, 0);
                for (index, item) in items.iter().enumerate() {
                    let bytes = self.reflected(item, *elem);
                    self.memory.write(start.plus((index as u64) * stride), &bytes);
                }
                self.fat(start, items.len() as u64)
            }
            Value::Struct { ty, fields } => {
                let layout = self.db.layout(*ty);
                let mut bytes = vec![0; layout.size as usize];
                let declared = crate::reflect::declared_fields(self.db, *ty);
                let offsets = match &layout.kind {
                    LayoutKind::Fields(offsets) => offsets.to_vec(),
                    _ => vec![0; fields.len()],
                };
                for ((field, (_, field_ty)), offset) in fields.iter().zip(declared).zip(offsets) {
                    let value = self.reflected(field, field_ty);
                    write_at(&mut bytes, offset, &value);
                }
                bytes
            }
            Value::Union { ty: union_ty, tag, payload } => {
                let layout = self.db.layout(*union_ty);
                let LayoutKind::Union(union) = layout.kind.clone() else { unreachable!("`TypeInfo` is a union") };
                let mut bytes = vec![0; layout.size as usize];
                write_at(&mut bytes, union.tag, &tag.to_le_bytes());
                let payload_ty = crate::reflect::declared_fields(self.db, *union_ty)[*tag as usize].1;
                let payload = self.reflected(payload, payload_ty);
                write_at(&mut bytes, union.payload, &payload);
                bytes
            }
            Value::Void => {
                debug_assert_eq!(self.size(ty), 0);
                Vec::new()
            }
        }
    }
}
