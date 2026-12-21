//! The data section: every value code reads from static data, placed once
//! per module and reached with `DADDR`.
//!
//! - a string literal is its bytes;
//! - a value computed at compile time (`Const::Static`, a `const` item, a
//!   comptime argument) is the objects of its `comptime::statics::Static`,
//!   one after another, with their relocations;
//! - a vtable is `[type id][size]`, then its slots
//!   (`mir::vtable`): a function reference per method and the address of
//!   the same type's vtable per supertrait reached by address. Vtables of
//!   traits that require each other point at each other, so each is
//!   placed before it is written;
//! - a `Layout` is written with the layout of the core `Layout` type, as
//!   the comptime interpreter lays it out in memory. A `TypeInfo` exists
//!   only at compile time, so none reaches static data;
//! - `empty` is eight zero bytes whose address an empty slice or `str`
//!   uses, since a reference is never 0.
//!
//! Each word holding an address is a relocation, filled in when the
//! module's data is loaded: the address of another part of the data, or a
//! function reference.

use hex_vm::{RelocTarget, Relocation};

use super::{Gen, errors::Limit};
use crate::{
    comptime::statics::StaticId,
    comptime::statics::{Static, Target},
    layout::LayoutKind,
    mir::{
        InstanceId,
        vtable::{self, Word},
    },
    reflect::{Value, declared_fields},
    sema::ty::TyId,
    syntax::symbol::Symbol,
};

/// Offset of a vtable's first slot.
pub const VTABLE_SLOTS: u64 = 8 * (vtable::HEADER_WORDS as u64);

/// What a piece of static data holds, so it is placed once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StaticKey {
    Str(Symbol),
    Static(StaticId),
    Const(InstanceId),
    Vtable(TyId, TyId),
    Layout(TyId),
    Empty,
}

impl Gen<'_> {
    /// Reserves `size` zeroed bytes aligned to `align` and gives their
    /// offset. Data past the module's limit is reported once and not
    /// reserved, and offset 0 stands in; the module is discarded, and
    /// writes outside the data are dropped (`write`).
    pub fn reserve(&mut self, size: u64, align: u64) -> u32 {
        let len = self.module.data.len() as u64;
        let at = len.checked_next_multiple_of(align.max(1));
        let end = at.and_then(|at| at.checked_add(size));
        match (at, end) {
            (Some(at), Some(end)) if end <= Limit::Data.max() => {
                // Both fit `u32`, the data's limit.
                self.module.data.resize(end as usize, 0);
                at as u32
            }
            _ => {
                self.module_too_large(Limit::Data);
                0
            }
        }
    }

    fn write(&mut self, at: u32, bytes: &[u8]) {
        let start = at as usize;
        if let Some(slot) = self.module.data.get_mut(start..(start + bytes.len())) {
            slot.copy_from_slice(bytes);
        }
    }

    fn write_word(&mut self, at: u32, value: u64) {
        self.write(at, &value.to_le_bytes());
    }

    /// Makes the word at `at` hold the address of data offset `target`.
    fn point(&mut self, at: u32, target: u32) {
        self.module.relocations.push(Relocation {
            offset: at,
            target: RelocTarget::Data { offset: target },
        });
    }

    /// The offset of eight zero bytes, the address of anything empty.
    pub fn empty(&mut self) -> u32 {
        if let Some(&at) = self.placed.get(&StaticKey::Empty) {
            return at;
        }
        let at = self.reserve(8, 8);
        self.placed.insert(StaticKey::Empty, at);
        at
    }

    /// The offset of a string literal's bytes, and their count.
    pub fn string(&mut self, text: Symbol) -> (u32, u64) {
        let bytes = self.db.name(text).as_bytes().to_vec();
        if bytes.is_empty() {
            return (self.empty(), 0);
        }
        if let Some(&at) = self.placed.get(&StaticKey::Str(text)) {
            return (at, bytes.len() as u64);
        }
        let at = self.reserve(bytes.len() as u64, 1);
        self.write(at, &bytes);
        self.placed.insert(StaticKey::Str(text), at);
        (at, bytes.len() as u64)
    }

    /// The offset of the value of an interned static.
    pub fn static_value(&mut self, id: StaticId) -> u32 {
        if let Some(&at) = self.placed.get(&StaticKey::Static(id)) {
            return at;
        }
        let value = self.db.statics.get(id).clone();
        let at = self.place_static(&value);
        self.placed.insert(StaticKey::Static(id), at);
        at
    }

    /// The offset of the value of a `const` item or comptime expression
    /// instance, or `None` when computing it failed; the failure joins the
    /// module's diagnostics.
    pub fn const_value(&mut self, id: InstanceId) -> Option<u32> {
        if let Some(&at) = self.placed.get(&StaticKey::Const(id)) {
            return Some(at);
        }
        match self.db.const_eval(id).as_ref().clone() {
            Ok(value) => {
                let at = self.place_static(&value);
                self.placed.insert(StaticKey::Const(id), at);
                Some(at)
            }
            Err(crate::comptime::ConstError::Error(diagnostic)) => {
                if !self.diagnostics.contains(&diagnostic) {
                    self.diagnostics.push(diagnostic);
                }
                None
            }
            // Reported where it happened, or by the evaluation that closed
            // the loop.
            Err(crate::comptime::ConstError::Reported(_) | crate::comptime::ConstError::Cycle) => None,
        }
    }

    /// Places every object of `value` and gives the offset of its value,
    /// object 0.
    fn place_static(&mut self, value: &Static) -> u32 {
        let offsets: Vec<u32> = value
            .objects()
            .iter()
            .map(|object| self.reserve(object.bytes.len().max(1) as u64, 8))
            .collect();
        for (object, &at) in value.objects().iter().zip(&offsets) {
            self.write(at, &object.bytes);
            for relocation in &object.relocations {
                let word = at + (relocation.offset as u32);
                match &relocation.target {
                    Target::Object { index, offset } => {
                        let target = offsets[*index as usize] + (*offset as u32);
                        self.point(word, target);
                    }
                    Target::Function { instance, closure } => {
                        let function = match closure {
                            true => self.thunk(*instance),
                            false => self.function(*instance),
                        };
                        self.module.relocations.push(Relocation {
                            offset: word,
                            target: RelocTarget::Function { function },
                        });
                    }
                    Target::Vtable { ty, any } => {
                        let target = self.vtable(*ty, *any);
                        self.point(word, target);
                    }
                }
            }
        }
        offsets[0]
    }

    /// The offset of the vtable of `ty` seen as `any`, which is `any(X)`
    /// for one trait or the bare `any`.
    pub fn vtable(&mut self, ty: TyId, any: TyId) -> u32 {
        crate::stack::deep(|| {
            if let Some(&at) = self.placed.get(&StaticKey::Vtable(ty, any)) {
                return at;
            }
            // `any` is a part of an `any(..)` (`vtable::parts`) or a
            // vtable's supertrait word, which `vtable::vtable` serves. One
            // that is not is a compiler bug, and gets an empty vtable.
            let table = match vtable::vtable(self.db, ty, any) {
                Some(table) => table,
                None => {
                    let what = "a vtable is asked for a type that is no part of an `any`";
                    let _ = self
                        .db
                        .internal_error(crate::diagnostics::Diagnostic::internal(None, what));
                    vtable::Vtable { ty, any, words: Box::new([]) }
                }
            };
            let at = self.reserve(VTABLE_SLOTS + (8 * table.words.len() as u64), 8);
            self.placed.insert(StaticKey::Vtable(ty, any), at);
            let id = self.type_id(ty);
            self.write_word(at, id);
            let size = self.db.layout(ty).size;
            self.write_word(at + 8, size);
            for (slot, word) in table.words.iter().enumerate() {
                let offset = at + (VTABLE_SLOTS as u32) + (8 * slot as u32);
                match *word {
                    Word::Method(method) => {
                        let function = self.function(method);
                        self.module
                            .relocations
                            .push(Relocation { offset, target: RelocTarget::Function { function } });
                    }
                    Word::Super(sup) => {
                        let target = self.vtable(ty, sup);
                        self.point(offset, target);
                    }
                    // Kept as an internal error, which stops the compile before
                    // the module is used.
                    Word::Unresolved => {}
                }
            }
            at
        })
    }

    /// The offset of the `Layout` of `ty`, placed once per type.
    pub fn layout_value(&mut self, ty: TyId) -> u32 {
        if let Some(&at) = self.placed.get(&StaticKey::Layout(ty)) {
            return at;
        }
        let layout_ty = crate::reflect::layout_ty(self.db);
        let layout = self.db.layout(layout_ty);
        let at = self.reserve(layout.size, layout.align);
        self.placed.insert(StaticKey::Layout(ty), at);
        match crate::reflect::layout(self.db, ty) {
            Ok(value) => self.write_value(&value, layout_ty, at),
            Err(mismatch) => self.refuse(mismatch.what()),
        }
        at
    }

    /// Keeps a reflection value that does not fit its type as an internal
    /// error, which stops the compile, so the static data it was written
    /// into is discarded. `reflect` builds each value from its type's own
    /// declaration (`reflect::declared_fields`) and checks it against the
    /// layout (`Mismatch`), so none reaches here.
    fn refuse(&mut self, what: &'static str) {
        let _ = self
            .db
            .internal_error(crate::diagnostics::Diagnostic::internal(None, what));
    }

    /// Writes a reflection value of type `ty` at `at`.
    fn write_value(&mut self, value: &Value, ty: TyId, at: u32) {
        crate::stack::deep(|| match value {
            Value::Scalar { bits, .. } => {
                let size = self.db.layout(ty).size as usize;
                let bytes = bits.to_le_bytes();
                match bytes.get(..size) {
                    Some(bytes) => self.write(at, bytes),
                    None => self.refuse("a scalar of static data is wider than a word"),
                }
            }
            Value::Str(text) => {
                let (bytes, len) = self.string(*text);
                self.point(at, bytes);
                self.write_word(at + 8, len);
            }
            Value::Optional { ty, value } => {
                let Some(value) = value else { return };
                let LayoutKind::Optional(repr) = self.db.layout(*ty).kind.clone() else {
                    return self.refuse("an optional of static data is not laid out as an optional");
                };
                let crate::sema::ty::TyKind::Optional(inner) = self.db.types.kind(*ty) else {
                    return self.refuse("an optional of static data is not of an optional type");
                };
                match repr {
                    crate::layout::OptionalRepr::Null => self.write_value(value, inner, at),
                    crate::layout::OptionalRepr::Tagged(union) => {
                        self.write(at + (union.tag as u32), &1u32.to_le_bytes());
                        self.write_value(value, inner, at + (union.payload as u32));
                    }
                }
            }
            // A `type` exists only at compile time, and the values written
            // here, `Layout`s, hold none, nor any attribute.
            Value::Type(_) => self.refuse("a `type` reaches static data"),
            Value::AnyRef { .. } => self.refuse("a user attribute reaches static data"),
            Value::Module(_) => self.refuse("a `module` value reaches static data"),
            Value::Slice { elem, items } => {
                if items.is_empty() {
                    let empty = self.empty();
                    self.point(at, empty);
                    return;
                }
                let layout = self.db.layout(*elem);
                let start = self.reserve(layout.size * (items.len() as u64), layout.align);
                for (index, item) in items.iter().enumerate() {
                    self.write_value(item, *elem, start + ((index as u64 * layout.size) as u32));
                }
                self.point(at, start);
                self.write_word(at + 8, items.len() as u64);
            }
            Value::Struct { ty, fields } => {
                let layout = self.db.layout(*ty);
                let declared = declared_fields(self.db, *ty);
                let offsets = match &layout.kind {
                    LayoutKind::Fields(offsets) => offsets.to_vec(),
                    _ => vec![0; fields.len()],
                };
                for ((field, (_, field_ty)), offset) in fields.iter().zip(declared).zip(offsets) {
                    self.write_value(field, field_ty, at + (offset as u32));
                }
            }
            Value::Union { ty, tag, payload } => {
                let layout = self.db.layout(*ty);
                let LayoutKind::Union(union) = layout.kind.clone() else {
                    return self.refuse("a union of static data is not laid out as a union");
                };
                let Some(&(_, payload_ty)) = declared_fields(self.db, *ty).get(*tag as usize) else {
                    return self.refuse("a union of static data has a tag past its variants");
                };
                self.write(at + (union.tag as u32), &tag.to_le_bytes());
                self.write_value(payload, payload_ty, at + (union.payload as u32));
            }
            Value::Void => {}
        })
    }
}
