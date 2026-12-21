//! The bytes of constants: MIR's `Const` operands, and the values of
//! `const` items.
//!
//! - a scalar is its bits, cut to its size;
//! - a string literal is a reference to a static object holding its
//!   bytes, built once per literal;
//! - a function is its function value (`Machine::function`);
//! - a `TypeInfo` is the description `reflect::describe` builds, written
//!   with the layouts of the core reflection types; the objects its slices
//!   and strings point at are built once per type and module. A `type` in
//!   it is the type's index, as `Const::Type` is;
//! - a `Layout` is `reflect::layout`'s value, written the same way;
//! - a `TypeId` is the hash of the type's name (`codegen::hash::type_id`),
//!   the id its vtables carry;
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
    reflect::Value,
    resolve::DefId,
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
            Const::TypeInfo { ty, module } => self.type_info(*ty, *module)?,
            Const::Layout(ty) => {
                let value = crate::reflect::layout(self.db, *ty);
                let value = match value {
                    Ok(value) => value,
                    Err(mismatch) => return self.internal(mismatch.what()),
                };
                let layout_ty = crate::reflect::layout_ty(self.db);
                self.reflected(&value, layout_ty)?
            }
            Const::TypeId(ty) => self.type_id(*ty)?.to_le_bytes().to_vec(),
            Const::Type(ty) => u64::from(ty.index()).to_le_bytes().to_vec(),
            Const::Module(def) => (def.index() as u64).to_le_bytes().to_vec(),
            Const::Decls { from, module } => self.decls(*from, *module)?,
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
            Err(error) => {
                let error = error.clone();
                self.failed_value(error)
            }
        }
    }

    /// The error of using a value computed on its own that could not be
    /// computed: a constant, or a user attribute.
    fn failed_value<T>(&mut self, error: ConstError) -> Result<T, ComptimeError> {
        match error {
            ConstError::Cycle => self.fail(ComptimeErrorKind::ConstCycle),
            ConstError::Reported(reported) => self.fail(ComptimeErrorKind::Broken(reported)),
            // The value reports its own problem; it is kept with the
            // database too, in case nothing checks the value itself.
            ConstError::Error(diagnostic) => {
                let reported = self.db.late_diagnostic(diagnostic);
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

    /// The bytes of the `TypeInfo` of `ty` that code in `module` sees.
    pub(super) fn type_info(&mut self, ty: TyId, module: DefId) -> Result<Vec<u8>, ComptimeError> {
        if let Some(bytes) = self.infos.get(&(ty, module)) {
            return Ok(bytes.clone());
        }
        let value = match crate::reflect::describe(self.db, ty, module) {
            Ok(value) => value,
            Err(crate::reflect::DescribeError::Mismatch(mismatch)) => return self.internal(mismatch.what()),
            // An attribute computed for this instance failed: its error is
            // the program's (spec 4.6.12).
            Err(crate::reflect::DescribeError::Attr(error)) => return self.failed_value(error),
        };
        let info_ty = crate::reflect::type_info_ty(self.db);
        let bytes = self.reflected(&value, info_ty)?;
        self.infos.insert((ty, module), bytes.clone());
        Ok(bytes)
    }

    /// The bytes of the `&[Decl]` that `@decls` written in `module` gives
    /// for `from`.
    pub(super) fn decls(&mut self, from: crate::reflect::Source, module: DefId) -> Result<Vec<u8>, ComptimeError> {
        if let Some(bytes) = self.decl_lists.get(&(from, module)) {
            return Ok(bytes.clone());
        }
        let value = match crate::reflect::decls(self.db, from, module) {
            Ok(value) => value,
            Err(crate::reflect::DescribeError::Mismatch(mismatch)) => return self.internal(mismatch.what()),
            Err(crate::reflect::DescribeError::Attr(error)) => return self.failed_value(error),
        };
        let ty = crate::reflect::decls_ty(self.db);
        let bytes = self.reflected(&value, ty)?;
        self.decl_lists.insert((from, module), bytes.clone());
        Ok(bytes)
    }

    /// The `TypeId` of `ty`: the hash of its name, as its vtables carry.
    pub(super) fn type_id(&mut self, ty: TyId) -> Result<u64, ComptimeError> {
        match crate::codegen::hash::type_id(self.db, ty) {
            Ok(id) => Ok(id),
            Err(malformed) => self.internal(malformed.0),
        }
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
            Value::Type(of) => Ok(u64::from(of.index()).to_le_bytes().to_vec()),
            Value::Module(of) => Ok((of.index() as u64).to_le_bytes().to_vec()),
            Value::AnyRef { of, value } => {
                let value = self.db.statics.get(*value).clone();
                let addr = self.load(&value)?;
                let any = self
                    .db
                    .types
                    .intern(crate::sema::ty::TyKind::Any(crate::sema::ty::List::EMPTY));
                let vtable = self.vtable(*of, any)?;
                let mut bytes = addr.0.to_le_bytes().to_vec();
                bytes.extend_from_slice(&vtable.0.to_le_bytes());
                Ok(bytes)
            }
            Value::Optional { ty, value } => {
                let inner = match value {
                    Some(value) => {
                        let LayoutKind::Optional(_) = self.db.layout(*ty).kind else { return self.internal(SHAPE) };
                        let crate::sema::ty::TyKind::Optional(inner_ty) = self.db.types.kind(*ty) else {
                            return self.internal(SHAPE);
                        };
                        Some(self.reflected(value, inner_ty)?)
                    }
                    None => None,
                };
                self.optional(*ty, inner.as_deref())
            }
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
