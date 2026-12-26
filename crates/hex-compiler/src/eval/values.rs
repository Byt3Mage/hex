//! Reads and writes of values: where a place is, and what an operand gives.

use hex_syntax::index::Idx;

use super::{
    Base, Block, DataId, Pointer, Run, Stop, Undefined, Vtable, Why,
    info::{Bits, Form, Info, Route, Tags},
    memory::{Unreadable, WORD},
    run::{HeapState, Here, Machine},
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

/// The block that a pointer is used for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum At {
    Slot(usize),
    Heap(usize),
    Data(DataId),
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

    /// The block that `pointer` is into, and the offset there, for a use of
    /// `size` bytes, which are not 0.
    pub fn reach(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<(At, usize)> {
        let at = match pointer.base.ok_or(Undefined::Dangling)? {
            Base::Local { slot, uses } => {
                let slot = slot as usize;
                if (slot >= self.used) || (self.slots[slot].uses != uses) {
                    return Err(Undefined::EndedLocal.into());
                }
                At::Slot(slot)
            }
            Base::Heap(index) => {
                let index = index as usize;
                if self.heap[index].state == HeapState::Freed {
                    return Err(Undefined::Freed.into());
                }
                At::Heap(index)
            }
            Base::Data(id) => At::Data(id),
            Base::Static(def) => At::Data(self.static_data(def)?),
            Base::Fn(_) | Base::Foreign(_) | Base::Vtable(_) => return Err(Undefined::NoData.into()),
        };
        let block = self.block(at);
        let len = block.bytes.len() as u64;
        if (pointer.at > len) || (size > (len - pointer.at)) {
            return Err(Undefined::OutOfBlock {
                start: pointer.at,
                end: pointer.at.wrapping_add(size),
                size: len,
            }
            .into());
        }
        if (block.align < align) || !pointer.at.is_multiple_of(align) {
            return Err(Undefined::Misaligned(align).into());
        }
        if let At::Data(id) = at
            && self.db.data(id).changes
        {
            let name = match pointer.base {
                Some(Base::Static(def)) => self.db.path(def),
                _ => "static data".to_string(),
            };
            return Err(Why::ChangingStatic(name).into());
        }
        Ok((at, pointer.at as usize))
    }

    pub fn block(&self, at: At) -> &Block {
        match at {
            At::Slot(slot) => &self.slots[slot].block,
            At::Heap(index) => &self.heap[index].block,
            At::Data(id) => &self.db.data(id).block,
        }
    }

    /// The block to write to.
    fn block_mut(&mut self, at: At) -> Run<&mut Block> {
        match at {
            At::Slot(slot) => Ok(&mut self.slots[slot].block),
            At::Heap(index) if self.heap[index].state == HeapState::Live => Ok(&mut self.heap[index].block),
            At::Heap(_) | At::Data(_) => Err(Undefined::WritesStatic.into()),
        }
    }

    /// The block to write to for `pointer`, and the offset there.
    pub fn reach_mut(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<(&mut Block, usize)> {
        let (at, offset) = self.reach(pointer, size, align)?;
        Ok((self.block_mut(at)?, offset))
    }

    pub fn read_number(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<u64> {
        let (at, offset) = self.reach(pointer, size, align)?;
        unreadable(self.block(at).number(offset, size as usize))
    }

    pub fn read_pointer(&mut self, pointer: Pointer) -> Run<Pointer> {
        let (at, offset) = self.reach(pointer, WORD as u64, WORD as u64)?;
        unreadable(self.block(at).pointer(offset))
    }

    /// The pointer of the type that is at `pointer`, with its meta.
    pub fn read_wide(&mut self, pointer: Pointer, info: &Info) -> Run<(Pointer, Meta)> {
        let (at, offset) = self.reach(pointer, info.size, info.align)?;
        let block = self.block(at);
        let to = unreadable(block.pointer(offset))?;
        let meta = match info.form {
            Form::Wide(_) => Meta::Len(unreadable(block.number(offset + WORD, WORD))?),
            Form::Object { .. } => match unreadable(block.pointer(offset + WORD))?.base {
                Some(Base::Vtable(id)) => Meta::Object(self.db.vtable(id).ty),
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
        let (source, from) = self.reach(from, size, align)?;
        let (target, at) = self.reach(to, size, align)?;
        let size = size as usize;
        if source == target {
            self.block_mut(target)?.copy_within(at, from, size);
            return Ok(());
        }
        // The block is taken out, so that the other can be read beside it.
        let mut block = std::mem::take(self.block_mut(target)?);
        block.copy(at, self.block(source), from, size);
        *self.block_mut(target)? = block;
        Ok(())
    }

    // ---------------------------------------------------------------------
    // Places

    pub fn local_pointer(&self, here: &Here, local: LocalId) -> Pointer {
        self.slot_pointer(here.base + local.index())
    }

    /// The `usize` in the local.
    pub fn index(&mut self, here: &Here, local: LocalId) -> Run<u64> {
        self.read_number(self.local_pointer(here, local), WORD as u64, WORD as u64)
    }

    pub fn place(&mut self, here: &Here, place: PlaceId) -> Run<Found> {
        let whole = |pointer| Found { pointer, meta: Meta::None, bits: None };
        Ok(match here.ready.routes[place.index()] {
            Route::Local { local, at } => whole(self.local_pointer(here, local).plus(at)),
            Route::Static(def) => whole(Pointer::to(Base::Static(def))),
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
        match found.base {
            Some(Base::Fn(_) | Base::Foreign(_)) if found.at == 0 => Ok(()),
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
            let block = &self.slots[here.base + local.index()].block;
            let number = unreadable(block.number(at as usize, info.size as usize))?;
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
        let (block, at) = self.reach_mut(pointer, size, 1)?;
        block.forget(at, size as usize);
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
                let (block, at) = self.reach_mut(to, info.size, info.align)?;
                match pointer.base {
                    Some(_) => block.write_pointer(at, pointer),
                    None => block.write_number(at, info.size as usize, pointer.at),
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
        let vtables: Vec<Base> = match (meta, &info.form) {
            (Meta::Object(ty), &Form::Object { traits, .. }) => {
                let traits = self.db.types.list(traits);
                let mut of: Vec<Option<TraitRefId>> = traits.iter().copied().map(Some).collect();
                // That of a bare `any` is for no trait.
                if of.is_empty() {
                    of.push(None);
                }
                of.into_iter()
                    .map(|of| self.db.vtable_base(Vtable { ty, of }))
                    .collect()
            }
            _ => Vec::new(),
        };
        let (block, at) = self.reach_mut(to, info.size, info.align)?;
        block.write_pointer(at, pointer);
        if let Meta::Len(len) = meta {
            block.write_number(at + WORD, WORD, len);
        }
        for (index, vtable) in vtables.into_iter().enumerate() {
            block.write_pointer(at + (WORD * (index + 1)), Pointer::to(vtable));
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
        let (block, at) = self.reach_mut(to.pointer, size, size)?;
        block.write_number(at, size as usize, whole);
        Ok(())
    }

    /// A value of at most eight bytes as it is stored.
    pub fn as_number(&mut self, given: Given, info: &Info) -> Run<u64> {
        match given {
            Given::Nothing => Ok(0),
            Given::One(Pointer { base: None, at }) => Ok(at),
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
                let len = self.db.data(id).block.bytes.len() as u64;
                // An empty one has no bytes to point at, and is not 0.
                Given::Two(Pointer::to(Base::Data(id)), Meta::Len(len))
            }
            ConstKind::CStr(text) => {
                let id = self.db.text_data(text, true);
                Given::One(Pointer::to(Base::Data(id)))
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
                Target::Code(code) => Pointer::to(self.db.code_base(code)),
                Target::Foreign(def) => Pointer::to(Base::Foreign(def)),
                _ => return Err(Why::NotYet(self.db.path(of.def)).into()),
            }),
            ConstKind::Closure(ty) => {
                let code = Code::Glue(instance::Glue::Function(ty));
                Given::One(Pointer::to(self.db.code_base(code)))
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
        let pointer = Pointer::to(Base::Data(id));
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
                let (at, offset) = self.reach(pointer.plus(offset), bytes, 1)?;
                let block = self.block(at);
                let is_none = match bytes as usize {
                    // A pointer into a block is never `.none`.
                    WORD => unreadable(block.pointer(offset))? == Pointer::number(none),
                    bytes => unreadable(block.number(offset, bytes))? == none,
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
            let (block, at) = self.reach_mut(to, info.size, info.align)?;
            block.write(at, &vec![0; info.size as usize]);
            return self.store(to, own, payload);
        }
        let (block, at) = self.reach_mut(to, info.size, info.align)?;
        block.forget(at, info.size as usize);
        match info.layout.as_ref().and_then(|layout| layout.tag.as_ref()) {
            Some(&Tag::Stored { bytes, ref values }) => {
                block.write_number(at, bytes as usize, values[index as usize]);
                self.store(to.plus(info.offset(index)), own, payload)
            }
            Some(&Tag::Unused { offset, bytes, none }) => {
                match matches!(info.form, Form::Union(Tags { none, .. }) if none == index) {
                    true => {
                        let (block, at) = self.reach_mut(to.plus(offset), bytes, 1)?;
                        block.write_number(at, bytes as usize, none);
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
        let slot = self.new_slot(info)?;
        let beside = self.slot_pointer(slot);
        write(self, beside)?;
        self.store_in(to, info, Given::Memory { pointer: beside, moved: false })?;
        self.free_slots(slot);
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
            let block = &mut self.slots[here.base + local.index()].block;
            block.write_number(at as usize, info.size as usize, value.at);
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
            let (block, at) = self.reach_mut(to, info.size, info.align)?;
            block.forget(at, info.size as usize);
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
        match pointer.base {
            // What is in a static is not looked at.
            Some(Base::Static(_)) => Ok(()),
            _ => match self.reach(pointer, size, align) {
                Err(Stop::Why(Why::ChangingStatic(_))) => Ok(()),
                found => found.map(|_| ()),
            },
        }
    }
}

pub fn unreadable<T>(found: Result<T, Unreadable>) -> Run<T> {
    found.map_err(|what| {
        Stop::from(match what {
            Unreadable::Unknown => Undefined::NoValue,
            Unreadable::Pointer => Undefined::PointerBytes,
        })
    })
}
