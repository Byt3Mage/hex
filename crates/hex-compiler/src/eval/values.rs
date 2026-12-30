//! Reads and writes of values: where a place is, and what an operand gives.

use hex_syntax::index::Idx;

use super::{
    Pointer, Run, Stop, To, Undefined, Vtable, Why,
    bytes::WORD,
    info::{Bits, Form, Info, Route, Tags},
    memory::{At, AtMut},
    run::{Here, Machine},
};
use crate::{
    mir::{
        ConstKind, ConstSlot, LocalId, Operand, PlaceId, Value,
        instance::{self, Code, Target},
    },
    types::{
        layout::Tag,
        ty::{TraitRefId, TyId},
    },
};

/// Where a value is.
#[derive(Clone, Copy, Debug)]
pub struct Found {
    pub pointer: Pointer,
    pub meta: Meta,
    /// It is these bits of the integer there, of so many bytes.
    pub bits: Option<(Bits, u64)>,
}

/// What a pointer to a type of no fixed size has beside the address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Meta {
    None,
    Len(u64),
    /// The type that an `any(...)` hides.
    Object(TyId),
}

/// A value on its way from one place to another.
#[derive(Clone, Copy, Debug)]
pub enum Given {
    Nothing,
    /// One word: a number, in as many of its lowest bytes as the type has, or a
    /// pointer.
    One(Pointer),
    Two(Pointer, Meta),
    /// What is in memory there. A value that is moved is gone afterwards.
    Memory {
        pointer: Pointer,
        moved: bool,
    },
}

/// The value of a constant that needs nothing else.
pub fn written(kind: ConstKind, info: &Info) -> Option<Given> {
    let number = |number: u64| Some(Given::One(Pointer::number(cut(number, info.size))));
    match kind {
        ConstKind::Void => Some(Given::Nothing),
        ConstKind::Int(value) => number(value as u64),
        ConstKind::Float(bits) => number(match info.size {
            4 => (f64::from_bits(bits) as f32).to_bits().into(),
            _ => bits,
        }),
        _ => None,
    }
}

/// The low `size` bytes of `number`.
pub fn cut(number: u64, size: u64) -> u64 {
    match size {
        0 => 0,
        size => number & (u64::MAX >> (64 - (size.min(8) * 8))),
    }
}

/// The number that the low `bits` bits of `number` are.
pub fn widen(number: u64, bits: u32, signed: bool) -> i128 {
    let unused = 64 - bits.clamp(1, 64);
    match signed {
        true => i128::from(((number << unused) as i64) >> unused),
        false => i128::from((number << unused) >> unused),
    }
}

impl Machine<'_> {
    // ---------------------------------------------------------------------
    // Memory

    /// A block for a value of the type.
    pub fn push(&mut self, info: &Info) -> Run<Pointer> {
        self.db.eval.memory.push(info.size, info.align)
    }

    /// `pointer`, but one to a static is to the data that the static is.
    pub fn with_data(&mut self, pointer: Pointer) -> Run<Pointer> {
        let To::Static(def) = pointer.base.to() else { return Ok(pointer) };
        let id = self.static_data(def)?;
        if self.db.data(id).changes() {
            return Err(Why::ChangingStatic(self.db.path(def)).into());
        }
        Ok(Pointer { base: To::Data(id).into(), ..pointer })
    }

    /// Where `pointer` is to, for a read of `size` bytes, which are not 0.
    pub fn reach(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<At> {
        let pointer = self.with_data(pointer)?;
        self.db.eval.memory.reach(pointer, size, align)
    }

    /// Where `pointer` is to, for a write of `size` bytes, which are not 0.
    pub fn reach_mut(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<AtMut> {
        let pointer = self.with_data(pointer)?;
        self.db.eval.memory.reach_mut(pointer, size, align)
    }

    pub fn read_number(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<u64> {
        let at = self.reach(pointer, size, align)?;
        self.db.eval.memory.number(at)
    }

    pub fn read_pointer(&mut self, pointer: Pointer) -> Run<Pointer> {
        let at = self.reach(pointer, WORD as u64, WORD as u64)?;
        self.db.eval.memory.pointer(at)
    }

    /// The pointer of the type that is at `pointer`, with its meta.
    pub fn read_wide(&mut self, pointer: Pointer, info: &Info) -> Run<(Pointer, Meta)> {
        let at = self.reach(pointer, info.size, info.align)?;
        let memory = &self.db.eval.memory;
        let to = memory.pointer(at)?;
        let meta = match info.form {
            Form::Wide(_) => Meta::Len(memory.number(at.part(WORD, WORD))?),
            Form::Object { .. } => match memory.pointer(at.part(WORD, WORD))?.base.to() {
                To::Vtable(id) => Meta::Object(self.db.vtable(id).ty),
                _ => return Err(self.invalid("a pointer without a vtable", info)),
            },
            _ => Meta::None,
        };
        if to == Pointer::number(0) {
            return Err(self.invalid("0", info));
        }
        Ok((to, meta))
    }

    pub fn invalid(&self, found: impl Into<String>, info: &Info) -> Stop {
        let ty = self.db.show(info.ty);
        Undefined::Invalid { found: found.into(), ty }.into()
    }

    /// Copies `size` bytes, as they are. The two may overlap.
    pub fn copy(&mut self, from: Pointer, to: Pointer, size: u64, align: u64) -> Run<()> {
        if size == 0 {
            return Ok(());
        }
        let from = self.reach(from, size, align)?;
        let to = self.reach_mut(to, size, align)?;
        self.db.eval.memory.copy(to, from);
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Places

    pub fn local_pointer(&self, here: &Here, local: LocalId) -> Pointer {
        self.locals[here.base + local.index()]
    }

    /// The `usize` in the local.
    pub fn index(&mut self, here: &Here, local: LocalId) -> Run<u64> {
        self.read_number(self.local_pointer(here, local), WORD as u64, WORD as u64)
    }

    pub fn place(&mut self, here: &Here, place: PlaceId) -> Run<Found> {
        let whole = |pointer| Found { pointer, meta: Meta::None, bits: None };
        Ok(match here.ready.routes[place.index()] {
            Route::Local { local, at } => whole(self.local_pointer(here, local).plus(at)),
            Route::Static(def) => whole(Pointer::to(To::Static(def))),
            Route::Part { parent, at } => whole(self.place(here, parent)?.pointer.plus(at)),
            Route::Bits { parent, bits } => {
                let above = self.place(here, parent)?;
                let size = here.info(parent).size;
                let (from, size) = above.bits.map_or((0, size), |(above, size)| (above.from, size));
                Found {
                    bits: Some((Bits { from: from + bits.from, ..bits }, size)),
                    ..above
                }
            }
            Route::Deref { parent } => {
                let above = self.place(here, parent)?;
                let (pointer, meta) = self.read_wide(above.pointer, here.info(parent))?;
                Found { pointer, meta, bits: None }
            }
            Route::Index { parent, index, size } => {
                let index = self.index(here, index)?;
                let len = self.len(here, parent)?;
                self.element(here, parent, index, len, size)?
            }
            Route::FromStart { parent, index, size } => {
                let len = self.len(here, parent)?;
                self.element(here, parent, index.into(), len, size)?
            }
            Route::FromEnd { parent, back, size } => {
                let len = self.len(here, parent)?;
                self.element(here, parent, len.wrapping_sub(back.into()), len, size)?
            }
            Route::Range { parent, start, end, size } => {
                let (start, end) = (self.index(here, start)?, self.index(here, end)?);
                self.part_of(here, parent, start, end, size)?
            }
            Route::Middle { parent, front, back, size } => {
                let len = self.len(here, parent)?;
                self.part_of(here, parent, front.into(), len.wrapping_sub(back.into()), size)?
            }
        })
    }

    fn element(&mut self, here: &Here, parent: PlaceId, index: u64, len: u64, size: u64) -> Run<Found> {
        if index >= len {
            return Err(Undefined::Unchecked.into());
        }
        let above = self.place(here, parent)?;
        Ok(Found {
            pointer: above.pointer.plus(index.wrapping_mul(size)),
            meta: Meta::None,
            bits: None,
        })
    }

    fn part_of(&mut self, here: &Here, parent: PlaceId, start: u64, end: u64, size: u64) -> Run<Found> {
        let len = self.len(here, parent)?;
        if (start > end) || (end > len) {
            return Err(Undefined::Unchecked.into());
        }
        let above = self.place(here, parent)?;
        Ok(Found {
            pointer: above.pointer.plus(start.wrapping_mul(size)),
            meta: Meta::Len(end - start),
            bits: None,
        })
    }

    /// How many elements the array, the slice, or the `str` in `place` has.
    pub fn len(&mut self, here: &Here, place: PlaceId) -> Run<u64> {
        if let Form::Array { len, .. } = here.info(place).form {
            return Ok(len);
        }
        match self.place(here, place)?.meta {
            Meta::Len(len) => Ok(len),
            _ => Err(Stop::Failed),
        }
    }

    /// The size and the alignment of what a pointer of the type `info` with
    /// `meta` is to.
    pub fn size_of(&mut self, info: &Info, meta: Meta) -> Run<(u64, u64)> {
        let to = match (&info.form, meta) {
            (_, Meta::Object(ty)) => ty,
            (&(Form::Thin(to) | Form::Wide(to) | Form::Object { to, .. }), _) => to,
            _ => return Ok((0, 1)),
        };
        let to = self.info(to)?;
        Ok(match (&to.form, meta) {
            (Form::Slice(elem), Meta::Len(len)) => (elem.size.saturating_mul(len), elem.align),
            (Form::Str, Meta::Len(len)) => (len, 1),
            _ => (to.size, to.align),
        })
    }

    // ---------------------------------------------------------------------
    // Values

    /// The value of the type `info` at `pointer`. What is no word or two stays
    /// where it is until it is stored.
    pub fn load(&mut self, pointer: Pointer, info: &Info) -> Run<Given> {
        Ok(match info.form {
            _ if info.size == 0 => Given::Nothing,
            Form::Thin(_) => Given::One(self.read_wide(pointer, info)?.0),
            Form::Wide(_) | Form::Object { .. } => {
                let (to, meta) = self.read_wide(pointer, info)?;
                Given::Two(to, meta)
            }
            Form::Fn => {
                let found = self.read_pointer(pointer)?;
                self.check_function(found, info)?;
                Given::One(found)
            }
            Form::Int { .. } | Form::Bool | Form::Char | Form::Float => {
                let number = self.read_number(pointer, info.size, info.align)?;
                self.check_number(number, info)?;
                Given::One(Pointer::number(number))
            }
            _ => Given::Memory { pointer, moved: false },
        })
    }

    pub fn check_function(&self, found: Pointer, info: &Info) -> Run<()> {
        match found.base.to() {
            To::Fn(_) | To::Foreign(_) if found.at == 0 => Ok(()),
            _ => Err(self.invalid("what is no pointer to a function", info)),
        }
    }

    /// Whether `number`, as it is stored, is a value of the type (spec
    /// 10.21.10).
    pub fn check_number(&self, number: u64, info: &Info) -> Run<()> {
        let is_valid = match info.form {
            Form::Bool => number < 2,
            Form::Char => u32::try_from(number).is_ok_and(|number| char::from_u32(number).is_some()),
            Form::Int { signed, bits } => cut(widen(number, bits, signed) as u64, info.size) == number,
            _ => true,
        };
        match is_valid {
            true => Ok(()),
            false => Err(self.invalid(number.to_string(), info)),
        }
    }

    /// What is in `found`, of the type `info`.
    fn load_from(&mut self, found: Found, info: &Info) -> Run<Given> {
        let Some((bits, size)) = found.bits else { return self.load(found.pointer, info) };
        let whole = self.read_number(found.pointer, size, size)?;
        let signed = matches!(info.form, Form::Int { signed: true, .. });
        let number = cut(widen(whole >> bits.from, bits.width, signed) as u64, info.size);
        self.check_number(number, info)?;
        Ok(Given::One(Pointer::number(number)))
    }

    pub fn operand<'h>(&mut self, here: &'h Here, operand: Operand) -> Run<(Given, &'h Info)> {
        let (place, moved) = match operand {
            Operand::Copy(place) => (place, false),
            Operand::Move(place) => (place, true),
            Operand::Const(slot) => return self.constant(here, slot),
        };
        let info = here.info(place);
        if info.size == 0 {
            return Ok((Given::Nothing, info));
        }
        // Most operands are a number in a local.
        if let (Route::Local { local, at }, true, false) = (here.ready.routes[place.index()], info.is_number(), moved) {
            let own = self.local_pointer(here, local).plus(at);
            let at = self.db.eval.memory.reach(own, info.size, 1)?;
            let number = self.db.eval.memory.number(at)?;
            self.check_number(number, info)?;
            return Ok((Given::One(Pointer::number(number)), info));
        }
        let found = self.place(here, place)?;
        let mut given = self.load_from(found, info)?;
        if moved && found.bits.is_none() {
            match &mut given {
                Given::Memory { moved, .. } => *moved = true,
                _ => self.forget(found.pointer, info.size)?,
            }
        }
        Ok((given, info))
    }

    /// Takes the value away that is moved out of `pointer`.
    fn forget(&mut self, pointer: Pointer, size: u64) -> Run<()> {
        let at = self.reach_mut(pointer, size, 1)?;
        self.db.eval.memory.forget(at);
        Ok(())
    }

    /// Writes a value of the type `info` to `to`.
    pub fn store(&mut self, to: Pointer, info: &Info, given: Given) -> Run<()> {
        if info.size == 0 {
            return Ok(());
        }
        match given {
            Given::Nothing => Err(Stop::Failed),
            Given::One(pointer) => {
                let at = self.reach_mut(to, info.size, info.align)?;
                match pointer.base.is_none() {
                    true => self.db.eval.memory.set_number(at, pointer.at),
                    false => self.db.eval.memory.set_pointer(at, pointer),
                }
                Ok(())
            }
            Given::Two(pointer, meta) => self.store_wide(to, info, pointer, meta),
            Given::Memory { pointer, moved } => {
                self.copy(pointer, to, info.size, info.align)?;
                let apart = (pointer.base != to.base)
                    || (pointer.at >= (to.at + info.size))
                    || (to.at >= (pointer.at + info.size));
                if moved && apart {
                    self.forget(pointer, info.size)?;
                }
                Ok(())
            }
        }
    }

    fn store_wide(&mut self, to: Pointer, info: &Info, pointer: Pointer, meta: Meta) -> Run<()> {
        let vtables: Vec<Pointer> = match (meta, &info.form) {
            (Meta::Object(ty), &Form::Object { traits, .. }) => {
                let traits = self.db.types.list(traits);
                let mut of: Vec<Option<TraitRefId>> = traits.iter().copied().map(Some).collect();
                // That of a bare `any` is for no trait.
                if of.is_empty() {
                    of.push(None);
                }
                of.into_iter()
                    .map(|of| self.db.pointer_to_vtable(Vtable { ty, of }))
                    .collect()
            }
            _ => Vec::new(),
        };
        let at = self.reach_mut(to, info.size, info.align)?;
        let memory = &mut self.db.eval.memory;
        memory.set_pointer(at, pointer);
        if let Meta::Len(len) = meta {
            memory.set_number(at.part(WORD, WORD), len);
        }
        for (index, vtable) in vtables.into_iter().enumerate() {
            memory.set_pointer(at.part(WORD * (index + 1), WORD), vtable);
        }
        Ok(())
    }

    /// Writes a value to `to`, which may be a field of a packed struct.
    pub fn store_in(&mut self, to: Found, info: &Info, given: Given) -> Run<()> {
        let Some((bits, size)) = to.bits else { return self.store(to.pointer, info, given) };
        let number = self.as_number(given, info)?;
        let whole = self.read_number(to.pointer, size, size)?;
        let mask = (u64::MAX >> (64 - bits.width.clamp(1, 64))) << bits.from;
        let whole = (whole & !mask) | ((number << bits.from) & mask);
        let at = self.reach_mut(to.pointer, size, size)?;
        self.db.eval.memory.set_number(at, whole);
        Ok(())
    }

    /// A value of at most eight bytes as it is stored.
    pub fn as_number(&mut self, given: Given, info: &Info) -> Run<u64> {
        match given {
            Given::Nothing => Ok(0),
            Given::One(Pointer { base, at }) if base.is_none() => Ok(at),
            Given::Memory { pointer, .. } => self.read_number(pointer, info.size, info.align),
            _ => Err(Undefined::PointerBytes.into()),
        }
    }

    /// The number that `given`, of the type `info`, is: that of a union is its
    /// tag.
    pub fn number_in(&mut self, given: Given, info: &Info) -> Run<i128> {
        let number = self.as_number(given, info)?;
        Ok(match info.form {
            Form::Int { signed, bits } => widen(number, bits, signed),
            Form::Union(Tags { signed, bits, .. }) => widen(number, bits, signed),
            _ => number.into(),
        })
    }

    pub fn number_of(&mut self, here: &Here, operand: Operand) -> Run<i128> {
        let (given, info) = self.operand(here, operand)?;
        self.number_in(given, info)
    }

    // ---------------------------------------------------------------------
    // Constants

    fn constant<'h>(&mut self, here: &'h Here, slot: ConstSlot) -> Run<(Given, &'h Info)> {
        let own = &here.ready.consts[slot.index()];
        let info: &Info = &own.info;
        if let Some(given) = own.given {
            return Ok((given, info));
        }
        let given = match here.ready.instance.tables[slot].kind {
            ConstKind::Void | ConstKind::Int(_) | ConstKind::Float(_) => return Err(Stop::Failed),
            ConstKind::Str(text) => {
                let id = self.db.text_data(text, false);
                let len = self.db.data(id).bytes().len() as u64;
                // An empty one has no bytes to point at, and is not 0.
                Given::Two(Pointer::to(To::Data(id)), Meta::Len(len))
            }
            ConstKind::CStr(text) => {
                let id = self.db.text_data(text, true);
                Given::One(Pointer::to(To::Data(id)))
            }
            ConstKind::Item { of, by_ref } => {
                let Target::Code(code) = instance::resolve(self.db, of) else { return Err(Stop::Failed) };
                self.computed(code, by_ref, info)?
            }
            ConstKind::Computed { index, by_ref } => {
                let code = Code::Computed { of: self.around(here), index };
                self.computed(code, by_ref, info)?
            }
            ConstKind::TypeId(ty) => Given::One(Pointer::number(self.db.type_id(ty))),
            ConstKind::Type(ty) => Given::One(Pointer::number(ty.to_bits())),
            ConstKind::Fn(_) if info.size == 0 => Given::Nothing,
            ConstKind::Fn(of) => Given::One(match instance::resolve(self.db, of) {
                Target::Code(code) => self.db.pointer_to_code(code),
                Target::Foreign(def) => Pointer::to(To::Foreign(def)),
                _ => return Err(Why::NotYet(self.db.path(of.def)).into()),
            }),
            ConstKind::Closure(ty) => {
                let code = Code::Glue(instance::Glue::Function(ty));
                Given::One(self.db.pointer_to_code(code))
            }
            ConstKind::Value(value) => return Err(Why::NotYet(self.db.show_value(value)).into()),
            ConstKind::TypeInfo { .. } | ConstKind::Offset { .. } | ConstKind::Satisfies { .. } => {
                unreachable!("an instance has the answer")
            }
        };
        Ok((given, info))
    }

    /// The value that `code` gives, or a reference to it.
    fn computed(&mut self, code: Code, by_ref: bool, info: &Info) -> Run<Given> {
        let id = self.db.value_of(code).ok_or(Stop::Failed)?;
        let pointer = Pointer::to(To::Data(id));
        match by_ref {
            true => Ok(Given::One(pointer)),
            false => self.load(pointer, info),
        }
    }

    // ---------------------------------------------------------------------
    // Unions

    /// The value of the tag of the union of the type `info` at `pointer`, as it
    /// is stored, and the variant it is of. An open union may hold none.
    pub fn tag_at(&mut self, pointer: Pointer, info: &Info) -> Run<(u64, Option<u32>)> {
        let tag = info.layout.as_ref().and_then(|layout| layout.tag.as_ref());
        let (Some(tag), Form::Union(tags)) = (tag, &info.form) else { return Err(Stop::Failed) };
        match *tag {
            Tag::Stored { bytes, .. } => {
                let tag = match bytes {
                    0 => 0,
                    _ => self.read_number(pointer, bytes, bytes)?,
                };
                let variant = tags.values.iter().position(|&value| value == tag);
                if variant.is_none() && !tags.is_open {
                    return Err(self.invalid(format!("the tag {tag}"), info));
                }
                Ok((tag, variant.map(|index| index as u32)))
            }
            // The tag of an `Option` may be a value that its payload never has.
            Tag::Unused { offset, bytes, none } => {
                let at = self.reach(pointer.plus(offset), bytes, 1)?;
                let is_none = match bytes as usize {
                    // A pointer into a block is never `.none`.
                    WORD => self.db.eval.memory.pointer(at)? == Pointer::number(none),
                    _ => self.db.eval.memory.number(at)? == none,
                };
                let variant = if is_none { tags.none } else { tags.some };
                Ok((tags.values[variant as usize], Some(variant)))
            }
        }
    }

    /// Writes the variant `index` with its payload to `to`.
    pub fn store_variant(&mut self, to: Pointer, info: &Info, index: u32, payload: Given, own: &Info) -> Run<()> {
        if info.size == 0 {
            return Ok(());
        }
        if let Form::Raw = info.form {
            // Every other byte is set to zero (spec 10.17.8).
            let at = self.reach_mut(to, info.size, info.align)?;
            self.db.eval.memory.set_zero(at);
            return self.store(to, own, payload);
        }
        let at = self.reach_mut(to, info.size, info.align)?;
        self.db.eval.memory.forget(at);
        match info.layout.as_ref().and_then(|layout| layout.tag.as_ref()) {
            Some(&Tag::Stored { bytes, ref values }) => {
                let tag = at.part(0, bytes as usize);
                self.db.eval.memory.set_number(tag, values[index as usize]);
                self.store(to.plus(info.offset(index)), own, payload)
            }
            Some(&Tag::Unused { offset, bytes, none }) => {
                match matches!(info.form, Form::Union(Tags { none, .. }) if none == index) {
                    true => {
                        let tag = at.part(offset as usize, bytes as usize);
                        self.db.eval.memory.set_number(tag, none);
                        Ok(())
                    }
                    false => self.store(to, own, payload),
                }
            }
            None => Err(Stop::Failed),
        }
    }

    // ---------------------------------------------------------------------
    // What a `Set` writes

    /// Whether a value that is read by `operands` may be in the block of `to`.
    fn may_overlap(&mut self, here: &Here, to: Pointer, operands: &[Operand]) -> Run<bool> {
        for place in operands.iter().filter_map(|operand| operand.place()) {
            if (here.info(place).size > 0) && (self.place(here, place)?.pointer.base == to.base) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Calls `write` to put a value of the type `info` where it is told: in `to`,
    /// or first beside it, when it is made of what is there.
    fn made(
        &mut self,
        here: &Here,
        to: Found,
        info: &Info,
        operands: &[Operand],
        write: impl FnOnce(&mut Self, Pointer) -> Run<()>,
    ) -> Run<()> {
        if to.bits.is_none() && !self.may_overlap(here, to.pointer, operands)? {
            return write(self, to.pointer);
        }
        let top = self.db.eval.memory.top();
        let beside = self.push(info)?;
        write(self, beside)?;
        self.store_in(to, info, Given::Memory { pointer: beside, moved: false })?;
        self.db.eval.memory.pop(top);
        Ok(())
    }

    pub fn set(&mut self, here: &Here, to: PlaceId, value: Value) -> Run<()> {
        let info = here.info(to);
        let body = here.ready.instance.body();
        let given = match value {
            Value::Use(operand) => self.operand(here, operand)?.0,
            Value::Build(parts) => {
                let to = self.place(here, to)?;
                let parts = &body[parts];
                return self.made(here, to, info, parts, |this, to| this.build(here, to, info, parts));
            }
            Value::Variant { index, payload } => {
                let to = self.place(here, to)?;
                return self.made(here, to, info, &[payload], |this, to| {
                    let (payload, own) = this.operand(here, payload)?;
                    this.store_variant(to, info, index, payload, own)
                });
            }
            Value::Repeat { value, .. } => {
                let to = self.place(here, to)?;
                return self.made(here, to, info, &[value], |this, to| this.repeat(here, to, info, value));
            }
            Value::Binary(crate::mir::BinOp::Concat, lhs, rhs) => {
                let to = self.place(here, to)?;
                return self.made(here, to, info, &[lhs, rhs], |this, to| {
                    let (first, own) = this.operand(here, lhs)?;
                    this.store(to, own, first)?;
                    let at = to.plus(own.size);
                    let (second, own) = this.operand(here, rhs)?;
                    this.store(at, own, second)
                });
            }
            Value::Borrow { place, .. } | Value::Address { place, .. } => {
                let found = self.place(here, place)?;
                if let Value::Borrow { .. } = value {
                    self.check_borrow(here, place, found)?;
                }
                match found.meta {
                    Meta::None => Given::One(found.pointer),
                    meta => Given::Two(found.pointer, meta),
                }
            }
            Value::Tag(place) => {
                let own = here.info(place);
                let found = self.place(here, place)?;
                let tag = match found.bits {
                    Some(_) => {
                        let given = self.load_from(found, own)?;
                        self.as_number(given, own)?
                    }
                    None => self.tag_at(found.pointer, own)?.0,
                };
                Given::One(Pointer::number(cut(tag, info.size)))
            }
            Value::Len(place) => Given::One(Pointer::number(self.len(here, place)?)),
            Value::TypeOf(place) => match self.place(here, place)?.meta {
                Meta::Object(ty) => Given::One(Pointer::number(self.db.type_id(ty))),
                _ => return Err(Stop::Failed),
            },
            Value::Unary(op, operand) => {
                let (operand, own) = self.operand(here, operand)?;
                self.unary(op, operand, own)?
            }
            Value::Binary(op, lhs, rhs) => {
                let (lhs, own) = self.operand(here, lhs)?;
                let (rhs, other) = self.operand(here, rhs)?;
                self.binary(op, (lhs, own), (rhs, other))?
            }
            Value::Convert(how, operand) => {
                let (operand, own) = self.operand(here, operand)?;
                self.convert(how, operand, own, info)?
            }
        };
        if let (Route::Local { local, at }, Given::One(value)) = (here.ready.routes[to.index()], given)
            && value.base.is_none()
        {
            let own = self.local_pointer(here, local).plus(at);
            let at = self.db.eval.memory.reach_mut(own, info.size, 1)?;
            self.db.eval.memory.set_number(at, value.at);
            return Ok(());
        }
        let to = self.place(here, to)?;
        self.store_in(to, info, given)
    }

    fn build(&mut self, here: &Here, to: Pointer, info: &Info, parts: &[Operand]) -> Run<()> {
        if let Form::Packed(bits) = &info.form {
            let mut whole = 0;
            for (&part, bits) in parts.iter().zip(bits) {
                let (given, own) = self.operand(here, part)?;
                let mask = u64::MAX >> (64 - bits.width.clamp(1, 64));
                whole |= (self.as_number(given, own)? & mask) << bits.from;
            }
            return self.store(to, info, Given::One(Pointer::number(whole)));
        }
        if info.size > 0 {
            let at = self.reach_mut(to, info.size, info.align)?;
            self.db.eval.memory.forget(at);
        }
        for (index, &part) in parts.iter().enumerate() {
            let (given, own) = self.operand(here, part)?;
            let offset = match info.form {
                Form::Array { .. } => (index as u64) * own.size,
                Form::Struct => info.offset(index as u32),
                _ => return Err(Why::NotYet(self.db.show(info.ty)).into()),
            };
            self.store(to.plus(offset), own, given)?;
        }
        Ok(())
    }

    fn repeat(&mut self, here: &Here, to: Pointer, info: &Info, value: Operand) -> Run<()> {
        let (given, own) = self.operand(here, value)?;
        if info.size == 0 {
            return Ok(());
        }
        self.store(to, own, given)?;
        // What is written so far is copied behind itself.
        let mut done = own.size;
        while done < info.size {
            let more = done.min(info.size - done);
            self.copy(to, to.plus(done), more, 1)?;
            done += more;
        }
        Ok(())
    }

    /// A reference must point at memory that it can be used for (spec 10.21.10).
    fn check_borrow(&mut self, here: &Here, place: PlaceId, found: Found) -> Run<()> {
        let info = here.info(place);
        let (size, align) = match (&info.form, found.meta) {
            (Form::Slice(elem), Meta::Len(len)) => (elem.size.saturating_mul(len), elem.align),
            (Form::Str, Meta::Len(len)) => (len, 1),
            (_, Meta::Object(ty)) => {
                let own = self.info(ty)?;
                (own.size, own.align)
            }
            _ => (info.size, info.align),
        };
        self.check_reference(found.pointer, size, align)
    }

    pub fn check_reference(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<()> {
        if size == 0 {
            return match pointer.at.is_multiple_of(align) {
                true => Ok(()),
                false => Err(Undefined::Misaligned(align).into()),
            };
        }
        match pointer.base.to() {
            // What is in a static is not looked at.
            To::Static(_) => Ok(()),
            _ => match self.reach(pointer, size, align) {
                Err(Stop::Why(Why::ChangingStatic(_))) => Ok(()),
                found => found.map(|_| ()),
            },
        }
    }
}
