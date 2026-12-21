//! Static data: the form a constant's value takes once it is computed,
//! and the form the hex back end places in a module's data section.
//!
//! A value may hold references, so it is a list of objects: object 0 is
//! the value itself, and the rest are what it reaches, each copied whole
//! (a string's bytes, a `List`'s buffer, an object from `@alloc`, another
//! `TypeInfo`). Each word that holds an address is listed as a
//! relocation, to be filled in where the objects end up: the address of
//! an object (plus an offset into it), a function, or a vtable.
//!
//! Extraction follows the value by its type, the same way the collector
//! traces it, and reads each object it reaches by that object's own type
//! (`ObjectTy`). An object reached twice is copied once, so references
//! between objects, cycles included, are kept.

use crate::fx::HashMap;

use super::{
    Machine,
    errors::ComptimeError,
    memory::{Address, ObjectId, ObjectTy, word},
};
use crate::{
    layout::{LayoutKind, OptionalRepr},
    mir::{InstanceId, types},
    resolve::DefKind,
    sema::ty::{Prim, TyId, TyKind, Types},
};

/// A computed value and every object it reaches. Object 0, the value,
/// always exists: a `Static` is only made with it (`Static::new`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Static {
    /// The value's type.
    pub ty: TyId,
    objects: Vec<StaticObject>,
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
    /// The vtable of `ty` seen as `any`, which is `any(X)` or the bare `any`.
    Vtable { ty: TyId, any: TyId },
}

impl Static {
    /// The value `value` of type `ty`, and the objects it reaches, which
    /// its relocations count from 1.
    pub fn new(ty: TyId, value: StaticObject, reached: Vec<StaticObject>) -> Static {
        let mut objects = Vec::with_capacity(1 + reached.len());
        objects.push(value);
        objects.extend(reached);
        Static { ty, objects }
    }

    /// Object 0: the value's own bytes.
    pub fn value(&self) -> &StaticObject {
        &self.objects[0]
    }

    /// Every object, the value first.
    pub fn objects(&self) -> &[StaticObject] {
        &self.objects
    }

    /// The value's bits zero-extended to 64, for a scalar.
    pub fn bits(&self) -> u64 {
        word(&self.value().bytes)
    }

    /// The text of a `&str` value, read from the object its address points
    /// into; `None` for a value of any other type, or one whose objects do
    /// not hold a `&str`'s.
    pub fn text(&self, db: &crate::db::Db) -> Option<String> {
        let TyKind::Ref { to, .. } = db.types.kind(self.ty) else { return None };
        if db.types.kind(to) != TyKind::Prim(Prim::Str) {
            return None;
        }
        self.str_at(0)
    }

    /// The text of the `&str` at byte `at` of the value, such as a field of
    /// a struct: its address, relocated to the object holding the bytes,
    /// and its length in the word after it. `None` when the bytes there are
    /// not a `&str`'s.
    pub fn str_at(&self, at: u64) -> Option<String> {
        self.str_in(0, at)
    }

    /// The text of the `&str` at byte `at` of object `object`, as
    /// `str_at` reads one in the value.
    pub fn str_in(&self, object: usize, at: u64) -> Option<String> {
        let len = usize::try_from(self.word_in(object, at.checked_add(8)?, 8)?).ok()?;
        if len == 0 {
            return Some(String::new());
        }
        let (target, offset) = self.target_in(object, at)?;
        let bytes = &self.objects.get(target)?.bytes;
        let start = usize::try_from(offset).ok()?;
        String::from_utf8(bytes.get(start..start.checked_add(len)?)?.to_vec()).ok()
    }

    /// The `size` bytes at byte `at` of object `object`, as a word
    /// zero-extended to 64; `None` when they are not all in the object.
    pub fn word_in(&self, object: usize, at: u64, size: u64) -> Option<u64> {
        let bytes = &self.objects.get(object)?.bytes;
        let start = usize::try_from(at).ok()?;
        let end = start.checked_add(usize::try_from(size).ok()?)?;
        Some(word(bytes.get(start..end)?))
    }

    /// Where the address at byte `at` of object `object` points: another
    /// object of this value, and the offset in it. `None` for a word that
    /// holds no such address.
    pub fn target_in(&self, object: usize, at: u64) -> Option<(usize, u64)> {
        let relocation = self.objects.get(object)?.relocations.iter().find(|r| r.offset == at)?;
        match relocation.target {
            Target::Object { index, offset } => Some((usize::try_from(index).ok()?, offset)),
            _ => None,
        }
    }

    /// The value of a `bool`; `None` for a value of any other type, or one
    /// whose byte is not a `bool`'s.
    pub fn as_bool(&self, types: &Types) -> Option<bool> {
        if types.kind(self.ty) != TyKind::Prim(Prim::Bool) {
            return None;
        }
        match self.value().bytes.first()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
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
        // Each value kept takes more than 40 bytes here: before 2^32 of
        // them, 160 GiB, the compiler stops for lack of memory, as any
        // allocation that fails stops it, so the number never wraps.
        let id = StaticId(self.list.len() as u32);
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

impl Extraction {
    /// The word of `len` bytes at `at` in copied object `index`.
    fn read(&self, index: u32, at: u64, len: u64) -> Option<u64> {
        let bytes = &self.objects.get(index as usize)?.bytes;
        let start = usize::try_from(at).ok()?;
        let end = start.checked_add(usize::try_from(len).ok()?)?;
        Some(word(bytes.get(start..end)?))
    }

    fn relocate(&mut self, index: u32, relocation: Relocation) {
        if let Some(object) = self.objects.get_mut(index as usize) {
            object.relocations.push(relocation);
        }
    }
}

/// What extraction assumes of the value it follows: it was made by a body
/// `mir::verify` passed, so each part has the bytes its type's layout
/// gives it, and each address, function and vtable in it was made by this
/// machine (see `memory`). Breaking either is a compiler bug.
const MALFORMED: &str = "a computed value does not hold what its type says it holds";

impl Machine<'_> {
    /// `bytes`, a value of type `ty`, and everything it reaches; `None`
    /// when it reaches a `&mut`.
    pub(super) fn extract(&mut self, bytes: &[u8], ty: TyId) -> Result<Option<Static>, ComptimeError> {
        let mut out = Extraction {
            objects: vec![StaticObject {
                bytes: bytes.into(),
                ty: ObjectTy::Value(ty),
                relocations: Vec::new(),
            }],
            copied: HashMap::default(),
            mutable: false,
        };
        self.follow(&mut out, 0, 0, ty)?;
        if out.mutable {
            return Ok(None);
        }
        let mut objects = out.objects.into_iter();
        match objects.next() {
            Some(value) => Ok(Some(Static::new(ty, value, objects.collect()))),
            None => self.internal(MALFORMED),
        }
    }

    /// Lists the addresses inside the value of type `ty` at `offset` in
    /// copied object `index`, copying what they reach.
    fn follow(&mut self, out: &mut Extraction, index: u32, offset: u64, ty: TyId) -> Result<(), ComptimeError> {
        crate::stack::deep(|| {
            let layout = self.db.layout(ty);
            // A part that holds no address and no function value holds
            // nothing to follow, however large it is.
            if !layout.relocated {
                return Ok(());
            }
            match self.db.types.kind(ty) {
                TyKind::Ref { to, mutable } => {
                    out.mutable |= mutable;
                    let Some(addr) = out.read(index, offset, 8).map(Address) else { return self.internal(MALFORMED) };
                    self.relocate_object(out, index, offset, addr)?;
                    if let TyKind::Any(traits) = self.db.types.kind(to) {
                        for part in 1..=(crate::layout::vtable_count(traits) as u64) {
                            let at = offset + (8 * part);
                            let Some(vtable) = out.read(index, at, 8).map(Address) else {
                                return self.internal(MALFORMED);
                            };
                            let (concrete, any, _) = self.vtable_at(vtable)?;
                            out.relocate(
                                index,
                                Relocation {
                                    offset: at,
                                    target: Target::Vtable { ty: concrete, any },
                                },
                            );
                        }
                    }
                    Ok(())
                }
                TyKind::Fn { .. } => {
                    let Some(id) = out.read(index, offset, 8) else { return self.internal(MALFORMED) };
                    let function = self.function_of(id)?;
                    let target = Target::Function {
                        instance: function.instance,
                        closure: function.closure,
                    };
                    out.relocate(index, Relocation { offset, target });
                    Ok(())
                }
                TyKind::Optional(inner) => match layout.kind.clone() {
                    LayoutKind::Optional(OptionalRepr::Null) => match out.read(index, offset, 8) {
                        Some(0) => Ok(()),
                        Some(_) => self.follow(out, index, offset, inner),
                        None => self.internal(MALFORMED),
                    },
                    LayoutKind::Optional(OptionalRepr::Tagged(union)) => match out.read(index, offset + union.tag, 4) {
                        Some(1) => self.follow(out, index, offset + union.payload, inner),
                        Some(0) => Ok(()),
                        _ => self.internal(MALFORMED),
                    },
                    _ => self.internal(MALFORMED),
                },
                TyKind::Array(elem, _) => {
                    let LayoutKind::Array { stride, count, .. } = layout.kind.clone() else {
                        return self.internal(MALFORMED);
                    };
                    for at in 0..count {
                        self.follow(out, index, offset + (at * stride), elem)?;
                    }
                    Ok(())
                }
                TyKind::Named { def, .. } if self.db.def(def).kind == DefKind::Enum => Ok(()),
                TyKind::Named { .. } | TyKind::Record { .. } | TyKind::Closure { .. } => {
                    let Some((fields, union)) = types::fields(self.db, ty) else { return self.internal(MALFORMED) };
                    match (union, layout.kind.clone()) {
                        (true, LayoutKind::Union(at)) => {
                            let field = out
                                .read(index, offset + at.tag, 4)
                                .and_then(|tag| fields.get(usize::try_from(tag).ok()?).copied());
                            match field {
                                Some(field) => self.follow(out, index, offset + at.payload, field),
                                None => self.internal(MALFORMED),
                            }
                        }
                        (false, LayoutKind::Fields(offsets)) if offsets.len() == fields.len() => {
                            for (field, at) in fields.into_iter().zip(offsets.iter()) {
                                self.follow(out, index, offset + at, field)?;
                            }
                            Ok(())
                        }
                        _ => self.internal(MALFORMED),
                    }
                }
                // Numbers, `bool`, `char`, `void`, plain enums and raw
                // pointers trace nothing, so were passed above.
                _ => self.internal(MALFORMED),
            }
        })
    }

    /// Lists the address `addr`, written at `offset` in copied object
    /// `index`, copying the object it points into. Address 0 is not
    /// listed: it is `null`.
    fn relocate_object(
        &mut self,
        out: &mut Extraction,
        index: u32,
        offset: u64,
        addr: Address,
    ) -> Result<(), ComptimeError> {
        let Some(object) = addr.object() else { return Ok(()) };
        let target = self.copy_object(out, object)?;
        let target = Target::Object { index: target, offset: addr.offset() };
        out.relocate(index, Relocation { offset, target });
        Ok(())
    }

    /// The index of the copy of `object`, copying it on first use.
    fn copy_object(&mut self, out: &mut Extraction, object: ObjectId) -> Result<u32, ComptimeError> {
        if let Some(&copied) = out.copied.get(&object) {
            return Ok(copied);
        }
        let Some(source) = self.memory.object(object).cloned() else { return self.internal(MALFORMED) };
        let copied = out.objects.len() as u32;
        out.copied.insert(object, copied);
        out.objects.push(StaticObject {
            bytes: source.bytes.clone().into(),
            ty: source.ty,
            relocations: Vec::new(),
        });
        match source.ty {
            ObjectTy::Value(ty) => self.follow(out, copied, 0, ty)?,
            ObjectTy::Elements { elem, header } => {
                let start = if header { 8 } else { 0 };
                let stride = self.size(elem);
                let count = match (header, stride, source.bytes.get(..8)) {
                    (true, _, Some(count)) => word(count),
                    (true, _, None) => return self.internal(MALFORMED),
                    (false, 0, _) => 0,
                    (false, _, _) => (source.bytes.len() as u64) / stride,
                };
                // Elements that hold nothing to follow are not visited one
                // by one.
                if self.db.layout(elem).relocated {
                    for at in 0..count {
                        self.follow(out, copied, start + (at * stride), elem)?;
                    }
                }
            }
            ObjectTy::Bytes => {}
        }
        Ok(copied)
    }
}
