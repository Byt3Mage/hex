//! Reads and writes of values through pointers, for rare operations and finished values. What
//! code does all the time has instructions of its own (`run`).

use super::{
    Pointer, Run, Stop, To, Undefined, Vtable, Why,
    info::{Form, Info, Tags},
    memory::{At, AtMut},
    run::Machine,
};
use crate::types::{
    layout::Tag,
    ty::{TraitRefId, TyId, TyKind},
};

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
    #[inline]
    pub fn reach(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<At> {
        match self.db.eval.memory.reach(pointer, size, align) {
            Ok(at) => Ok(at),
            Err(stop) => {
                let own = self.with_data(pointer)?;
                if own == pointer {
                    return Err(stop);
                }
                self.db.eval.memory.reach(own, size, align)
            }
        }
    }

    /// Where `pointer` is to, for a write of `size` bytes, which are not 0.
    #[inline]
    pub fn reach_mut(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<AtMut> {
        match self.db.eval.memory.reach_mut(pointer, size, align) {
            Ok(at) => Ok(at),
            Err(stop) => {
                let own = self.with_data(pointer)?;
                if own == pointer {
                    return Err(stop);
                }
                self.db.eval.memory.reach_mut(own, size, align)
            }
        }
    }

    pub fn read_number(&mut self, pointer: Pointer, size: u64, align: u64) -> Run<u64> {
        let at = self.reach(pointer, size, align)?;
        self.db.eval.memory.number(at)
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
    // Values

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

    /// The value of the type `info` at `pointer`. What is no word or two stays
    /// where it is until it is stored.
    pub fn load(&mut self, pointer: Pointer, info: &Info) -> Run<Given> {
        if info.size == 0 {
            return Ok(Given::Nothing);
        }
        if info.is_word() {
            let at = self.reach(pointer, info.size, info.align)?;
            return self.words_at(at, info);
        }
        Ok(Given::Memory { pointer, moved: false })
    }

    /// The value there of the type `info`, a number or a pointer.
    pub fn words_at(&mut self, at: At, info: &Info) -> Run<Given> {
        let memory = &self.db.eval.memory;
        if info.is_number() {
            let number = memory.number(at)?;
            self.check_number(number, info)?;
            return Ok(Given::One(Pointer::number(number)));
        }
        let word = memory.word();
        let to = memory.pointer(at)?;
        let given = match info.form {
            Form::Fn => {
                self.check_function(to, info)?;
                return Ok(Given::One(to));
            }
            Form::Wide(_) => Given::Two(to, Meta::Len(memory.number(at.part(word, word))?)),
            Form::Object { .. } => match memory.pointer(at.part(word, word))?.base.to() {
                To::Vtable(id) => Given::Two(to, Meta::Object(self.db.vtable(id).ty)),
                _ => return Err(self.invalid("a pointer without a vtable", info)),
            },
            _ => Given::One(to),
        };
        if to == Pointer::number(0) {
            return Err(self.invalid("0", info));
        }
        Ok(given)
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
        let value = match info.form {
            Form::Int { signed, bits } => widen(number, bits, signed),
            _ => number.into(),
        };
        let is_in = match self.db.types.kind(info.ty) {
            TyKind::Pattern { set, .. } => self.db.types.holds(set, value) != Some(false),
            _ => true,
        };
        match is_valid && is_in {
            true => Ok(()),
            false => Err(self.invalid(value.to_string(), info)),
        }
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
            Given::One(_) | Given::Two(..) => {
                let at = self.reach_mut(to, info.size, info.align)?;
                self.set_words_at(at, info, given);
                Ok(())
            }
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

    /// Writes a value of the type `info` there, a number or a pointer.
    pub fn set_words_at(&mut self, at: AtMut, info: &Info, given: Given) {
        let (pointer, meta) = match given {
            Given::One(pointer) if pointer.base.is_none() => {
                return self.db.eval.memory.set_number(at, pointer.at);
            }
            Given::One(pointer) => (pointer, Meta::None),
            Given::Two(pointer, meta) => (pointer, meta),
            Given::Nothing | Given::Memory { .. } => return,
        };
        let word = self.db.eval.memory.word();
        self.db.eval.memory.set_pointer(at, pointer);
        match (meta, &info.form) {
            (Meta::Len(len), _) => self.db.eval.memory.set_number(at.part(word, word), len),
            (Meta::Object(ty), &Form::Object { traits, .. }) => {
                // That of a bare `any` is for no trait.
                for index in 0..traits.len().max(1) {
                    let of: Option<TraitRefId> = self.db.types.list(traits).get(index).copied();
                    let vtable = self.db.pointer_to_vtable(Vtable { ty, of });
                    let at = at.part(word * (index + 1), word);
                    self.db.eval.memory.set_pointer(at, vtable);
                }
            }
            _ => {}
        }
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

    // ---------------------------------------------------------------------
    // Unions

    /// The value of the tag of the union of the type `info` at `pointer`, as it
    /// is stored, and the variant it is of. An open union may hold none.
    pub fn tag_at(&mut self, pointer: Pointer, info: &Info) -> Run<(u64, Option<u32>)> {
        if info.size == 0 {
            // It has one variant, and nothing says which.
            return Ok((0, Some(0)));
        }
        let at = self.reach(pointer, info.size, info.align)?;
        self.tag_in(at, info)
    }

    /// The same of the union there
    pub fn tag_in(&mut self, at: At, info: &Info) -> Run<(u64, Option<u32>)> {
        let tag = info.layout.as_ref().and_then(|layout| layout.tag.as_ref());
        let (Some(tag), Form::Union(tags)) = (tag, &info.form) else { return Err(Stop::Failed) };
        let memory = &self.db.eval.memory;
        match *tag {
            Tag::Stored { bytes, .. } => {
                let tag = match bytes {
                    0 => 0,
                    _ => memory.number(at.part(0, bytes as usize))?,
                };
                let variant = tags.values.iter().position(|&value| value == tag);
                if variant.is_none() && !tags.is_open {
                    return Err(self.invalid(format!("the tag {tag}"), info));
                }
                Ok((tag, variant.map(|index| index as u32)))
            }
            // The tag of an `Option` may be a value that its payload never has.
            Tag::Unused { offset, bytes, none } => {
                let at = at.part(offset as usize, bytes as usize);
                // A pointer into a block is never `.none`.
                let is_none = match (bytes as usize) == memory.word() {
                    true => memory.pointer(at)? == Pointer::number(none),
                    false => memory.number(at)? == none,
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

    /// A reference must point at memory that it can be used for (spec 10.21.10).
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
