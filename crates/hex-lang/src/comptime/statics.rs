//! Static data: the form a constant's value takes once it is computed,
//! and the form the hex back end places in a module's data section.
//!
//! A value may hold references, so it is a list of objects: object 0 is
//! the value itself, and the rest are what it reaches, each copied whole
//! (a string's bytes, a `Vec`'s buffer, an object from `@alloc`, another
//! `TypeInfo`). Each word that holds an address is listed as a
//! relocation, to be filled in where the objects end up: the address of
//! an object (plus an offset into it), a function, or a vtable.
//!
//! Extraction follows the value by its type, the same way the collector
//! traces it, and reads each object it reaches by that object's own type
//! (`ObjectTy`). An object reached twice is copied once, so references
//! between objects, cycles included, are kept.

use std::collections::HashMap;

use super::{
    Machine,
    memory::{Address, ObjectId, ObjectKind, ObjectTy, word},
};
use crate::{
    layout::{LayoutKind, OptionalRepr},
    mir::{InstanceId, types},
    resolve::DefKind,
    sema::{
        tables::intrinsics::Intrinsic,
        ty::{TyId, TyKind},
    },
};

/// A computed value and every object it reaches.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Static {
    /// The value's type.
    pub ty: TyId,
    /// Object 0 is the value.
    pub objects: Vec<StaticObject>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StaticObject {
    pub bytes: Box<[u8]>,
    /// What the bytes hold, so a constant that reaches another
    /// constant's objects can be followed through them in turn.
    pub ty: ObjectTy,
    pub relocations: Vec<Relocation>,
}

/// A word of an object that holds an address.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Relocation {
    pub offset: u64,
    pub target: Target,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    /// `offset` bytes into object `index` of the same `Static`.
    Object { index: u32, offset: u64 },
    /// A function value. `closure` marks a closure's body, which takes a
    /// reference to the closure first (see `Machine::function`).
    Function { instance: InstanceId, closure: bool },
    /// The vtable of `ty` seen as the `any(..)` type `any`.
    Vtable { ty: TyId, any: TyId },
}

impl Static {
    /// The text of a `&str` value, read from the object its address points
    /// into; `None` for a value of any other type.
    pub fn text(&self, db: &crate::db::Db) -> Option<String> {
        let TyKind::Ref { to, .. } = db.types.kind(self.ty) else { return None };
        if *db.types.kind(*to) != TyKind::Prim(crate::sema::ty::Prim::Str) {
            return None;
        }
        let value = &self.objects[0];
        let len = word(&value.bytes[8..16]) as usize;
        let relocation = value.relocations.iter().find(|r| r.offset == 0)?;
        let Target::Object { index, offset } = relocation.target else { return None };
        let bytes = &self.objects[index as usize].bytes;
        let start = offset as usize;
        String::from_utf8(bytes.get(start..(start + len))?.to_vec()).ok()
    }
}

/// An interned `Static`: a value computed at compile time, such as a
/// comptime argument that is not a number or a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StaticId(u32);

/// Every interned `Static`, each stored once. Two values with the same
/// bytes and the same objects behind them are one value, so a comptime
/// argument is identified by what it holds, not by where it was made.
#[derive(Default)]
pub struct Statics {
    list: Vec<Static>,
    ids: HashMap<Static, StaticId>,
}

impl Statics {
    pub fn intern(&mut self, value: Static) -> StaticId {
        if let Some(&id) = self.ids.get(&value) {
            return id;
        }
        let id = StaticId(u32::try_from(self.list.len()).expect("fewer than 2^32 static values"));
        self.list.push(value.clone());
        self.ids.insert(value, id);
        id
    }

    pub fn get(&self, id: StaticId) -> &Static {
        &self.list[id.0 as usize]
    }
}

/// The objects copied so far, by the machine object they came from.
struct Extraction {
    objects: Vec<StaticObject>,
    copied: HashMap<ObjectId, u32>,
    /// Whether a `&mut` was met: static data is never written, so a
    /// constant cannot hold one.
    mutable: bool,
}

impl Machine<'_> {
    /// `bytes`, a value of type `ty`, and everything it reaches; `None`
    /// when it reaches a `&mut`.
    pub(super) fn extract(&mut self, bytes: &[u8], ty: TyId) -> Option<Static> {
        let mut out = Extraction {
            objects: vec![StaticObject {
                bytes: bytes.into(),
                ty: ObjectTy::Value(ty),
                relocations: Vec::new(),
            }],
            copied: HashMap::new(),
            mutable: false,
        };
        self.follow(&mut out, 0, 0, ty);
        match out.mutable {
            true => None,
            false => Some(Static { ty, objects: out.objects }),
        }
    }

    /// Lists the addresses inside the value of type `ty` at `offset` in
    /// copied object `index`, copying what they reach.
    fn follow(&mut self, out: &mut Extraction, index: u32, offset: u64, ty: TyId) {
        let read = |out: &Extraction, at: u64, len: u64| {
            let bytes = &out.objects[index as usize].bytes;
            word(&bytes[(at as usize)..((at + len) as usize)])
        };
        let layout = self.db.layout(ty);
        match self.db.types.kind(ty).clone() {
            TyKind::Ref { to, mutable } => {
                out.mutable |= mutable;
                let addr = Address(read(out, offset, 8));
                self.relocate_object(out, index, offset, addr);
                if let TyKind::Any(_) = self.db.types.kind(to) {
                    let vtable = Address(read(out, offset + 8, 8));
                    let object = vtable.object().expect("an `&any` carries a vtable");
                    let ObjectKind::Vtable { ty: concrete, .. } = self.memory.object(object).kind.clone() else {
                        unreachable!("an `&any` carries a vtable")
                    };
                    let target = Target::Vtable { ty: concrete, any: to };
                    out.objects[index as usize]
                        .relocations
                        .push(Relocation { offset: offset + 8, target });
                }
            }
            TyKind::Fn { .. } => {
                let id = read(out, offset, 8);
                let function = self.functions[(id - 1) as usize];
                let target = Target::Function {
                    instance: function.instance,
                    closure: function.closure,
                };
                out.objects[index as usize]
                    .relocations
                    .push(Relocation { offset, target });
            }
            TyKind::Optional(inner) => match layout.kind.clone() {
                LayoutKind::Optional(OptionalRepr::Null) if read(out, offset, 8) != 0 => {
                    self.follow(out, index, offset, inner);
                }
                LayoutKind::Optional(OptionalRepr::Tagged(union)) if read(out, offset + union.tag, 4) == 1 => {
                    self.follow(out, index, offset + union.payload, inner);
                }
                _ => {}
            },
            TyKind::Array(elem, _) => {
                let LayoutKind::Array { stride, count, .. } = layout.kind.clone() else { return };
                for at in 0..count {
                    self.follow(out, index, offset + (at * stride), elem);
                }
            }
            TyKind::Named { def, .. }
                if matches!(
                    self.db.adt(def).attrs.intrinsic,
                    Some(Intrinsic::Vec | Intrinsic::String)
                ) =>
            {
                // The buffer, which carries its own type.
                let buf = Address(read(out, offset, 8));
                self.relocate_object(out, index, offset, buf);
            }
            TyKind::Named { def, .. } if self.db.def(def).kind == DefKind::Enum => {}
            TyKind::Named { .. } | TyKind::Record { .. } | TyKind::Closure { .. } => {
                let (fields, union) = types::fields(self.db, ty).expect("structs, unions and closures have fields");
                match (union, layout.kind.clone()) {
                    (true, LayoutKind::Union(at)) => {
                        let tag = read(out, offset + at.tag, 4) as usize;
                        self.follow(out, index, offset + at.payload, fields[tag]);
                    }
                    (false, LayoutKind::Fields(offsets)) => {
                        for (field, at) in fields.into_iter().zip(offsets.iter()) {
                            self.follow(out, index, offset + at, field);
                        }
                    }
                    // Every field has no bytes.
                    _ => {}
                }
            }
            // Numbers, `bool`, `char`, `void` and plain enums hold no
            // address; raw pointers never reach a result.
            _ => {}
        }
    }

    /// Lists the address `addr`, written at `offset` in copied object
    /// `index`, copying the object it points into. Address 0 is not
    /// listed: it is `null`, or a `Vec` without a buffer.
    fn relocate_object(&mut self, out: &mut Extraction, index: u32, offset: u64, addr: Address) {
        let Some(object) = addr.object() else { return };
        let target = self.copy_object(out, object);
        let target = Target::Object { index: target, offset: addr.offset() };
        out.objects[index as usize]
            .relocations
            .push(Relocation { offset, target });
    }

    /// The index of the copy of `object`, copying it on first use.
    fn copy_object(&mut self, out: &mut Extraction, object: ObjectId) -> u32 {
        if let Some(&copied) = out.copied.get(&object) {
            return copied;
        }
        let copied = out.objects.len() as u32;
        out.copied.insert(object, copied);
        let source = self.memory.object(object).clone();
        out.objects.push(StaticObject {
            bytes: source.bytes.clone().into(),
            ty: source.ty,
            relocations: Vec::new(),
        });
        match source.ty {
            ObjectTy::Value(ty) => self.follow(out, copied, 0, ty),
            ObjectTy::Elements { elem, header } => {
                let start = if header { 8 } else { 0 };
                let stride = self.size(elem);
                let count = match (header, stride) {
                    (true, _) => word(&source.bytes[..8]),
                    (false, 0) => 0,
                    (false, _) => ((source.bytes.len() as u64) - start) / stride,
                };
                for at in 0..count {
                    self.follow(out, copied, start + (at * stride), elem);
                }
            }
            ObjectTy::Bytes => {}
        }
        copied
    }
}
